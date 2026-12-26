/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode

/-!
# Fast Nat-Level AArch64 Instruction Decode Verification (`ProofLib.BV.FastDecode`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Proof`, `0` TCB).
- **Purpose**: O(1) kernel-friendly soundness theorems for `Arm64.decode (BitVec.ofNat 32 n) = some inst`
  via constructor-directed `Nat` bit-packing (`encodeFastNat`) and direct bitmask checking
  (`checkLogicalImmFast`). Shared by both `ProofLib.SymExec.Stepper` (`sym_step`/`sym_steps`/
  `sym_stxr`/`sym_call`/`BlockChunk`) and `ProofLib.VDec.Lift.FnCert` (`checkDecodeBytes4Fast`).
-/

set_option autoImplicit false

namespace AtomSep.FastDecode

open Arm64

public section

@[expose] def regZR? : Reg → Option Nat
  | .gpr r => match Nat.blt r.toFin.val 31 with | true => some r.toFin.val | false => none
  | .xzr => some 31
  | .sp => none

@[expose] def regSP? : Reg → Option Nat
  | .gpr r => match Nat.blt r.toFin.val 31 with | true => some r.toFin.val | false => none
  | .sp => some 31
  | .xzr => none

@[expose] def boolNat : Bool → Nat | false => 0 | true => 1
@[expose] def sfBit : RegWidth → Nat | .W32 => 0 | .W64 => 1

@[expose] def addSubOpBits : AddSubOp → Nat
  | .ADD => 0 | .ADDS => 1 | .SUB => 2 | .SUBS => 3

@[expose] def logicalOpOpc : LogicalOp → Nat
  | .AND | .BIC => 0 | .ORR | .ORN => 1 | .EOR | .EON => 2 | .ANDS | .BICS => 3

@[expose] def logicalOpN : LogicalOp → Nat
  | .AND | .ORR | .EOR | .ANDS => 0 | .BIC | .ORN | .EON | .BICS => 1

@[expose] def shiftTypeNat : ShiftType → Nat
  | .LSL => 0 | .LSR => 1 | .ASR => 2 | .ROR => 3

@[expose] def extendTypeNat : ExtendType → Nat
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

@[expose] def condCodeNat : CondCode → Nat
  | .EQ => 0  | .NE => 1  | .CS => 2  | .CC => 3
  | .MI => 4  | .PL => 5  | .VS => 6  | .VC => 7
  | .HI => 8  | .LS => 9  | .GE => 10 | .LT => 11
  | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

@[expose] def condSelectOpBit : CondSelectOp → Nat
  | .CSEL | .CSINC => 0 | .CSINV | .CSNEG => 1

@[expose] def condSelectO2Bit : CondSelectOp → Nat
  | .CSEL | .CSINV => 0 | .CSINC | .CSNEG => 1

@[expose] def unsignedImm12? (scale : Nat) (off : BitVec 64) : Option Nat :=
  let u := off.toFin.val
  let mask := (1 <<< scale) - 1
  match Nat.beq (Nat.land u mask) 0 with
  | false => none
  | true =>
      let imm := Nat.shiftRight u scale
      match Nat.blt imm 4096 with
      | true => some imm
      | false => none

@[expose] def signedImm? (bits scale : Nat) (off : BitVec 64) : Option Nat :=
  let u := off.toFin.val
  let mask := (1 <<< scale) - 1
  match Nat.beq (Nat.land u mask) 0 with
  | false => none
  | true =>
      let half := 1 <<< (bits - 1 + scale)
      match Nat.blt u half with
      | true => some (Nat.shiftRight u scale)
      | false =>
          match Nat.ble (0x10000000000000000 - half) u with
          | true => some (Nat.land (Nat.shiftRight u scale) ((1 <<< bits) - 1))
          | false => none

@[expose] def encodeLoadStoreAddr (sizeBits opc rt : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, unsignedImm12? sizeBits off with
      | some rn, some imm12 =>
          some (0x39000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm12 <<< 10) ||| (rn <<< 5) ||| rt)
      | _, _ => none
  | .UnscaledOffset base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (0 <<< 10) ||| (rn <<< 5) ||| rt)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          match Nat.beq rn 31 || !Nat.beq rt rn with
          | true =>
              some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (1 <<< 10) ||| (rn <<< 5) ||| rt)
          | false => none
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          match Nat.beq rn 31 || !Nat.beq rt rn with
          | true =>
              some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (3 <<< 10) ||| (rn <<< 5) ||| rt)
          | false => none
      | _, _ => none
  | .RegOffset base index ext amount =>
      match regSP? base, regZR? index with
      | some rn, some rm =>
          let extN := extendTypeNat ext
          match Nat.beq (Nat.land extN 2) 2 with
          | false => none
          | true =>
              let sBit? : Option Nat :=
                match Nat.beq amount 0 with
                | true => some 0
                | false =>
                    match !Nat.beq sizeBits 0 && Nat.beq amount sizeBits with
                    | true => some 1
                    | false => none
              match sBit? with
              | some sBit =>
                  some (0x38200800 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (rm <<< 16) |||
                        (extN <<< 13) ||| (sBit <<< 12) ||| (rn <<< 5) ||| rt)
              | none => none
      | _, _ => none

@[expose] def encodeSimdLoadStoreAddr (sizeBits opc scale vt : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, unsignedImm12? scale off with
      | some rn, some imm12 =>
          some (0x3d000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm12 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .UnscaledOffset base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (0 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (1 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (3 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .RegOffset base index ext amount =>
      match regSP? base, regZR? index with
      | some rn, some rm =>
          let extN := extendTypeNat ext
          match Nat.beq (Nat.land extN 2) 2 with
          | false => none
          | true =>
              let sBit? : Option Nat :=
                match Nat.beq amount 0 with
                | true => some 0
                | false =>
                    match !Nat.beq scale 0 && Nat.beq amount scale with
                    | true => some 1
                    | false => none
              match sBit? with
              | some sBit =>
                  some (0x3c200800 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (rm <<< 16) |||
                        (extN <<< 13) ||| (sBit <<< 12) ||| (rn <<< 5) ||| vt)
              | none => none
      | _, _ => none

@[expose] def encodePairAddr (baseWord opc isLoad scale rt1 rt2 : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (2 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (1 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (3 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | _ => none

@[expose] def memWidthNat : MemWidth → Nat
  | .B8 => 0 | .H16 => 1 | .W32 => 2 | .X64 => 3

@[expose] def atomicOpBits : AtomicOp → Nat
  | .ADD => 0 | .CLR => 1 | .EOR => 2 | .SET => 3
  | .SMAX => 4 | .SMIN => 5 | .UMAX => 6 | .UMIN => 7 | .SWP => 0

@[expose] def atomicOpIsSwp : AtomicOp → Nat
  | .SWP => 1 | _ => 0

@[expose] def aesOpNat : AesOp → Nat
  | .AESE => 0 | .AESD => 1 | .AESMC => 2 | .AESIMC => 3

@[expose] def ld1MultiOpcode? : Nat → Option Nat
  | 1 => some 7 | 2 => some 10 | 3 => some 6 | 4 => some 2 | _ => none

@[expose] def ldMultiOpcode? : Nat → Option Nat
  | 2 => some 8 | 3 => some 4 | 4 => some 0 | _ => none

@[expose] def simdElemIntU : SimdElemIntOp → Nat
  | .mlal false | .sqdmlal | .mlsl false | .sqdmlsl | .mul | .mull false | .sqdmull
  | .sqdmulh | .sqrdmulh => 0
  | .mla | .mlal true | .mls | .mlsl true | .mull true | .sqrdmlah | .sqrdmlsh => 1

@[expose] def simdElemIntOpc : SimdElemIntOp → Nat
  | .mlal false => 2  | .sqdmlal => 3  | .mlsl false => 6  | .sqdmlsl => 7
  | .mul => 8         | .mull false => 10 | .sqdmull => 11 | .sqdmulh => 12 | .sqrdmulh => 13
  | .mla => 0         | .mlal true => 2 | .mls => 4       | .mlsl true => 6
  | .mull true => 10  | .sqrdmlah => 13 | .sqrdmlsh => 15

@[expose] def encodeFastNat : Instr → Option Nat
  | .nop => some 0xd503201f
  | .adr page rd offset =>
      match regZR? rd, signedImm? 21 (match page with | true => 12 | false => 0) offset with
      | some rdN, some imm21 =>
          let immlo := Nat.land imm21 3
          let immhi := Nat.shiftRight imm21 2
          some (0x10000000 ||| (boolNat page <<< 31) ||| (immlo <<< 29) ||| (immhi <<< 5) ||| rdN)
      | _, _ => none
  | .addSubImm width op rd rn imm12 sh =>
      let rd? := match op.setsFlags with | true => regZR? rd | false => regSP? rd
      match rd?, regSP? rn with
      | some rdN, some rnN =>
          some (0x11000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (boolNat sh <<< 22) ||| (imm12.toFin.val <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _ => none
  | .moveWide width op rd imm16 hw =>
      match regZR? rd, Nat.beq (hw % 16) 0 with
      | some rdN, true =>
          let hwBits := hw / 16
          let okHw := match width with | .W64 => Nat.blt hwBits 4 | .W32 => Nat.blt hwBits 2
          match okHw with
          | false => none
          | true =>
              let opc := match op with | .MOVN => 0 | .MOVZ => 2 | .MOVK => 3
              some (0x12800000 ||| (sfBit width <<< 31) ||| (opc <<< 29) |||
                    (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN)
      | _, _ => none
  | .bitfield width op rd rn immr imms =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt immr lim && Nat.blt imms lim, regZR? rd, regZR? rn with
      | true, some rdN, some rnN =>
          let opc := match op with | .SBFM => 0 | .BFM => 1 | .UBFM => 2
          let sf := sfBit width
          some (0x13000000 ||| (sf <<< 31) ||| (opc <<< 29) ||| (sf <<< 22) |||
                (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .extr width rd rn rm imms =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt imms lim, regZR? rd, regZR? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          let sf := sfBit width
          some (0x13800000 ||| (sf <<< 31) ||| (sf <<< 22) |||
                (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .b offset =>
      match signedImm? 26 2 offset with
      | some imm26 => some (0x14000000 ||| imm26)
      | none => none
  | .bl offset =>
      match signedImm? 26 2 offset with
      | some imm26 => some (0x94000000 ||| imm26)
      | none => none
  | .cbz width isNonZero rt offset =>
      match regZR? rt, signedImm? 19 2 offset with
      | some rtN, some imm19 =>
          some (0x34000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
                (imm19 <<< 5) ||| rtN)
      | _, _ => none
  | .tbz width isNonZero rt bitPos offset =>
      let okBit := match width with
        | .W32 => Nat.blt bitPos 32
        | .W64 => Nat.ble 32 bitPos && Nat.blt bitPos 64
      match okBit, regZR? rt, signedImm? 14 2 offset with
      | true, some rtN, some imm14 =>
          let b40 := Nat.land bitPos 31
          some (0x36000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
                (b40 <<< 19) ||| (imm14 <<< 5) ||| rtN)
      | _, _, _ => none
  | .bCond cond offset =>
      match signedImm? 19 2 offset with
      | some imm19 => some (0x54000000 ||| (imm19 <<< 5) ||| condCodeNat cond)
      | none => none
  | .br rn =>
      match regZR? rn with | some rnN => some (0xd61f0000 ||| (rnN <<< 5)) | none => none
  | .blr rn =>
      match regZR? rn with | some rnN => some (0xd63f0000 ||| (rnN <<< 5)) | none => none
  | .ret rn =>
      match regZR? rn with | some rnN => some (0xd65f0000 ||| (rnN <<< 5)) | none => none
  | .logicalShift width op rd rn rm shift imm6 =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt imm6 lim, regZR? rd, regZR? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          some (0x0a000000 ||| (sfBit width <<< 31) ||| (logicalOpOpc op <<< 29) |||
                (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) |||
                (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .addSubShift width op rd rn rm shift imm6 =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match shift with
      | .ROR => none
      | _ =>
          match Nat.blt imm6 lim, regZR? rd, regZR? rn, regZR? rm with
          | true, some rdN, some rnN, some rmN =>
              some (0x0b000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                    (shiftTypeNat shift <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
                    (rnN <<< 5) ||| rdN)
          | _, _, _, _ => none
  | .addSubExt width op rd rn rm ext imm3 =>
      let rd? := match op.setsFlags with | true => regZR? rd | false => regSP? rd
      match Nat.ble imm3 4, rd?, regSP? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          some (0x0b200000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (imm3 <<< 10) |||
                (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .addSubCarry width op rd rn rm =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          some (0x1a000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (rmN <<< 16) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .condCompareReg width isSub rn rm nzcv cond =>
      match regZR? rn, regZR? rm with
      | some rnN, some rmN =>
          some (0x3a400000 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
                (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val)
      | _, _ => none
  | .condCompareImm width isSub rn imm5 nzcv cond =>
      match regZR? rn with
      | some rnN =>
          some (0x3a400800 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
                (imm5.toFin.val <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val)
      | none => none
  | .condSelect width op rd rn rm cond =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          some (0x1a800000 ||| (sfBit width <<< 31) ||| (condSelectOpBit op <<< 30) |||
                (rmN <<< 16) ||| (condCodeNat cond <<< 12) |||
                (condSelectO2Bit op <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .dataProc1 width op rd rn =>
      match regZR? rd, regZR? rn with
      | some rdN, some rnN =>
          let opc? : Option Nat := match width, op with
            | _, .RBIT => some 0
            | _, .REV16 => some 1
            | .W64, .REV32 => some 2
            | .W32, .REV => some 2
            | .W64, .REV => some 3
            | _, .CLZ => some 4
            | _, .CLS => some 5
            | .W32, .REV32 => none
          match opc? with
          | some opc => some (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)
          | none => none
      | _, _ => none
  | .dataProc2 width op rd rn rm =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          let opc := match op with
            | .UDIV => 2 | .SDIV => 3 | .LSLV => 8 | .LSRV => 9 | .ASRV => 10 | .RORV => 11
          some (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .dataProc3 width op rd rn rm ra =>
      match regZR? rd, regZR? rn, regZR? rm, regZR? ra with
      | some rdN, some rnN, some rmN, some raN =>
          let tail := (rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN
          match width, op with
          | _, .MADD => some (0x1b000000 ||| (sfBit width <<< 31) ||| tail)
          | _, .MSUB => some (0x1b008000 ||| (sfBit width <<< 31) ||| tail)
          | .W64, .SMADDL => some (0x9b200000 ||| tail)
          | .W64, .SMSUBL => some (0x9b208000 ||| tail)
          | .W64, .UMADDL => some (0x9ba00000 ||| tail)
          | .W64, .UMSUBL => some (0x9ba08000 ||| tail)
          | .W64, .SMULH => match Nat.beq raN 31 with | true => some (0x9b400000 ||| tail) | false => none
          | .W64, .UMULH => match Nat.beq raN 31 with | true => some (0x9bc00000 ||| tail) | false => none
          | .W32, _ => none
      | _, _, _, _ => none
  | .ldp width signed rt1 rt2 addr =>
      match regZR? rt1, regZR? rt2 with
      | some t1, some t2 =>
          match Nat.beq t1 t2 with
          | true => none
          | false =>
              let opcScale? : Option (Nat × Nat) := match width, signed with
                | .W32, false => some (0, 2)
                | .W64, true  => some (1, 2)
                | .W64, false => some (2, 3)
                | _, _ => none
              match opcScale? with
              | none => none
              | some (opc, scale) =>
                  match addr with
                  | .PostIndex base _ | .PreIndex base _ =>
                      match regSP? base with
                      | some rn =>
                          match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                          | true => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                          | false => none
                      | none => none
                  | .Offset _ _ => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                  | _ => none
      | _, _ => none
  | .stp width rt1 rt2 addr =>
      match regZR? rt1, regZR? rt2 with
      | some t1, some t2 =>
          let (opc, scale) := match width with | .W32 => (0, 2) | .W64 => (2, 3)
          match addr with
          | .PostIndex base _ | .PreIndex base _ =>
              match regSP? base with
              | some rn =>
                  match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                  | true => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
                  | false => none
              | none => none
          | .Offset _ _ => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
          | _ => none
      | _, _ => none
  | .ldr width memWidth signed rt addr =>
      match regZR? rt with
      | some rtN =>
          let szOpc? : Option (Nat × Nat) := match width, memWidth, signed with
            | .W32, .B8,  false => some (0, 1)
            | .W64, .B8,  true  => some (0, 2)
            | .W32, .B8,  true  => some (0, 3)
            | .W32, .H16, false => some (1, 1)
            | .W64, .H16, true  => some (1, 2)
            | .W32, .H16, true  => some (1, 3)
            | .W32, .W32, false => some (2, 1)
            | .W64, .W32, true  => some (2, 2)
            | .W64, .X64, false => some (3, 1)
            | _, _, _ => none
          match szOpc? with
          | some (sz, opc) => encodeLoadStoreAddr sz opc rtN addr
          | none => none
      | none => none
  | .str memWidth rt addr =>
      match regZR? rt with
      | some rtN =>
          let sz := match memWidth with | .B8 => 0 | .H16 => 1 | .W32 => 2 | .X64 => 3
          encodeLoadStoreAddr sz 0 rtN addr
      | none => none
  | .ldpSimd sz vt1 vt2 addr =>
      match Nat.beq vt1.toFin.val vt2.toFin.val with
      | true => none
      | false =>
          let opcScale? : Option (Nat × Nat) := match sz with
            | .S32 => some (0, 2) | .D64 => some (1, 3) | .Q128 => some (2, 4) | _ => none
          match opcScale? with
          | some (opc, scale) => encodePairAddr 0x2c000000 opc 1 scale vt1.toFin.val vt2.toFin.val addr
          | none => none
  | .stpSimd sz vt1 vt2 addr =>
      let opcScale? : Option (Nat × Nat) := match sz with
        | .S32 => some (0, 2) | .D64 => some (1, 3) | .Q128 => some (2, 4) | _ => none
      match opcScale? with
      | some (opc, scale) => encodePairAddr 0x2c000000 opc 0 scale vt1.toFin.val vt2.toFin.val addr
      | none => none
  | .ldrSimd sz vt addr =>
      let (sb, opc, scale) := match sz with
        | .B8 => (0, 1, 0) | .H16 => (1, 1, 1) | .S32 => (2, 1, 2) | .D64 => (3, 1, 3) | .Q128 => (0, 3, 4)
      encodeSimdLoadStoreAddr sb opc scale vt.toFin.val addr
  | .strSimd sz vt addr =>
      let (sb, opc, scale) := match sz with
        | .B8 => (0, 0, 0) | .H16 => (1, 0, 1) | .S32 => (2, 0, 2) | .D64 => (3, 0, 3) | .Q128 => (0, 2, 4)
      encodeSimdLoadStoreAddr sb opc scale vt.toFin.val addr
  | .fmovGprVec sfBit ftype rmode opcode rn rd =>
      some (0x1e200000 ||| (boolNat sfBit <<< 31) ||| (ftype.toFin.val <<< 22) |||
            (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdImmShift q op immh immb opcode rn rd =>
      some (0x0f000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
            (immh.toFin.val <<< 19) ||| (immb.toFin.val <<< 16) |||
            (opcode.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdInsDup q op imm5 imm4 rn rd =>
      some (0x0e000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
            (imm5.toFin.val <<< 16) ||| (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdThreeSame q u size rm opcode rn rd =>
      some (0x0e200400 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
            (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (opcode.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdTwoRegMisc q u size opcode rn rd =>
      some (0x0e200800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
            (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdPermute q size rm opcode rn rd =>
      some (0x0e000800 ||| (boolNat q <<< 30) ||| (size.toFin.val <<< 22) |||
            (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdExt q rm imm4 rn rd =>
      some (0x2e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
            (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  -- Group 7: Atomics, Exclusives, System, Barriers, Literal Loads
  | .ldarStlr sz isLoad rn rt =>
      match regSP? rn, regZR? rt with
      | some rnN, some rtN =>
          some (0x089ffc00 ||| (memWidthNat sz <<< 30) ||| (boolNat isLoad <<< 22) |||
                (rnN <<< 5) ||| rtN)
      | _, _ => none
  | .ldxr sz acq rn rt =>
      match regSP? rn, regZR? rt with
      | some rnN, some rtN =>
          some (0x085f7c00 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 15) |||
                (rnN <<< 5) ||| rtN)
      | _, _ => none
  | .stxr sz rel rs rn rt =>
      match regZR? rs, regSP? rn, regZR? rt with
      | some rsN, some rnN, some rtN =>
          match !Nat.beq rsN rtN && (Nat.beq rnN 31 || !Nat.beq rsN rnN) with
          | true =>
              some (0x08007c00 ||| (memWidthNat sz <<< 30) ||| (rsN <<< 16) |||
                    (boolNat rel <<< 15) ||| (rnN <<< 5) ||| rtN)
          | false => none
      | _, _, _ => none
  | .cas sz acq rel rs rn rt =>
      match regZR? rs, regSP? rn, regZR? rt with
      | some rsN, some rnN, some rtN =>
          some (0x08a07c00 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 22) |||
                (rsN <<< 16) ||| (boolNat rel <<< 15) ||| (rnN <<< 5) ||| rtN)
      | _, _, _ => none
  | .atomicRmw op sz acq rel rs rn rt =>
      match regZR? rs, regSP? rn, regZR? rt with
      | some rsN, some rnN, some rtN =>
          some (0x38200000 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 23) |||
                (boolNat rel <<< 22) ||| (rsN <<< 16) ||| (atomicOpIsSwp op <<< 15) |||
                (atomicOpBits op <<< 12) ||| (rnN <<< 5) ||| rtN)
      | _, _, _ => none
  | .ldapr sz rn rt =>
      match regSP? rn, regZR? rt with
      | some rnN, some rtN =>
          some (0x38bfc000 ||| (memWidthNat sz <<< 30) ||| (rnN <<< 5) ||| rtN)
      | _, _ => none
  | .sysReg isRead sysreg rt =>
      match regZR? rt with
      | some rtN =>
          some (0xd5100000 ||| (boolNat isRead <<< 21) ||| (sysreg.toFin.val <<< 5) ||| rtN)
      | none => none
  | .barrier crm op2 =>
      let o := op2.toFin.val
      match Nat.beq o 2 || Nat.beq o 4 || Nat.beq o 5 || Nat.beq o 6 with
      | true => some (0xd503301f ||| (crm.toFin.val <<< 8) ||| (o <<< 5))
      | false => none
  | .hint imm =>
      match Nat.beq imm.toFin.val 0 with
      | true => none
      | false => some (0xd503201f ||| (imm.toFin.val <<< 5))
  | .msrDitImm imm4 =>
      some (0xd503405f ||| (imm4.toFin.val <<< 8))
  | .dcZva rt =>
      match regZR? rt with
      | some rtN => some (0xd50b7420 ||| rtN)
      | none => none
  | .dcCvau rt =>
      match regZR? rt with
      | some rtN => some (0xd50b7b20 ||| rtN)
      | none => none
  | .icIvau rt =>
      match regZR? rt with
      | some rtN => some (0xd50b7520 ||| rtN)
      | none => none
  | .ldrLit width signed rt offset =>
      let opc? : Option Nat := match width, signed with
        | .W32, false => some 0 | .W64, false => some 1 | .W64, true => some 2 | _, _ => none
      match opc?, regZR? rt, signedImm? 19 2 offset with
      | some opc, some rtN, some imm19 =>
          some (0x18000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| rtN)
      | _, _, _ => none
  | .ldrSimdLit sz vt offset =>
      let opc? : Option Nat := match sz with
        | .S32 => some 0 | .D64 => some 1 | .Q128 => some 2 | _ => none
      match opc?, signedImm? 19 2 offset with
      | some opc, some imm19 =>
          some (0x1c000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| vt.toFin.val)
      | _, _ => none
  -- Group 8: Additional AdvSIMD, Structure Loads/Stores, & Crypto
  | .simdAcrossLanes q u size opcode rn rd =>
      some (0x0e300800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
            (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdTbl q rm len isTbx rn rd =>
      some (0x0e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
            (len.toFin.val <<< 13) ||| (boolNat isTbx <<< 12) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdDupScalar imm5 rn rd =>
      match Nat.beq (Nat.land imm5.toFin.val 15) 0 with
      | true => none
      | false =>
          some (0x5e000400 ||| (imm5.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdThreeDiff q u size rm opcode rn rd =>
      let s := size.toFin.val
      let o := opcode.toFin.val
      match !Nat.beq s 3 && (Nat.ble o 8 || Nat.beq o 10 || Nat.beq o 12) with
      | true =>
          some (0x0e200000 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
                (s <<< 22) ||| (rm.toFin.val <<< 16) ||| (o <<< 12) |||
                (rn.toFin.val <<< 5) ||| rd.toFin.val)
      | false => none
  | .simdPmull q is64 rm rn rd =>
      let s := match is64 with | true => 3 | false => 0
      some (0x0e20e000 ||| (boolNat q <<< 30) ||| (s <<< 22) |||
            (rm.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdLd1r q size rn postIdx rm vt =>
      match regSP? rn, postIdx || Nat.beq rm.toFin.val 0 with
      | some rnN, true =>
          some (0x0d40c000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .simdLd2r q size rn postIdx rm vt =>
      match regSP? rn, postIdx || Nat.beq rm.toFin.val 0 with
      | some rnN, true =>
          some (0x0d60c000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .simdLd3r q size rn postIdx rm vt =>
      match regSP? rn, postIdx || Nat.beq rm.toFin.val 0 with
      | some rnN, true =>
          some (0x0d40e000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .simdLd4r q size rn postIdx rm vt =>
      match regSP? rn, postIdx || Nat.beq rm.toFin.val 0 with
      | some rnN, true =>
          some (0x0d60e000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      match ld1MultiOpcode? nregs, regSP? rn, postIdx || Nat.beq rm.toFin.val 0 with
      | some opc, some rnN, true =>
          some (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
                (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _, _ => none
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      match ldMultiOpcode? selem, regSP? rn,
            (postIdx || Nat.beq rm.toFin.val 0) && (!Nat.beq size.toFin.val 3 || q) with
      | some opc, some rnN, true =>
          some (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
                (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _, _ => none
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      let o := opcode.toFin.val
      let sz := size.toFin.val
      let okOpc := Nat.beq o 0 || (Nat.beq o 2 && Nat.beq (Nat.land sz 1) 0) ||
        (Nat.beq o 4 && (Nat.beq sz 0 || (Nat.beq sz 1 && !sBit)))
      match regSP? rn, (postIdx || Nat.beq rm.toFin.val 0) && (isLoad || !postIdx) && okOpc with
      | some rnN, true =>
          some (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
                (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (o <<< 13) |||
                (boolNat sBit <<< 12) ||| (sz <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .st1SinglePost q rm opcode sBit size rn vt =>
      let o := opcode.toFin.val
      let sz := size.toFin.val
      let okOpc := Nat.beq o 0 || (Nat.beq o 2 && Nat.beq (Nat.land sz 1) 0) ||
        (Nat.beq o 4 && (Nat.beq sz 0 || (Nat.beq sz 1 && !sBit)))
      match regSP? rn, okOpc with
      | some rnN, true =>
          some (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
                (o <<< 13) ||| (boolNat sBit <<< 12) ||| (sz <<< 10) |||
                (rnN <<< 5) ||| vt.toFin.val)
      | _, _ => none
  | .aes op rd rn =>
      some (0x4e284800 ||| (aesOpNat op <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .cryptoSha2Reg opcode rn rd =>
      let o := opcode.toFin.val
      match Nat.beq o 0 || Nat.beq o 1 || Nat.beq o 2 with
      | true => some (0x5e280800 ||| (o <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
      | false => none
  | .cryptoSha3Reg opcode rm rn rd =>
      let o := opcode.toFin.val
      match !Nat.beq o 7 with
      | true =>
          some (0x5e000000 ||| (rm.toFin.val <<< 16) ||| (o <<< 12) |||
                (rn.toFin.val <<< 5) ||| rd.toFin.val)
      | false => none
  | .cryptoSha512Reg2 rn rd =>
      some (0xcec08000 ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .cryptoSha512Reg3 opcode rm rn rd =>
      some (0xce608000 ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 10) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .cryptoSha3FourReg isBcax rm ra rn rd =>
      some (0xce000000 ||| (boolNat isBcax <<< 21) ||| (rm.toFin.val <<< 16) |||
            (ra.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .cryptoXar rm imm6 rn rd =>
      some (0xce800000 ||| (rm.toFin.val <<< 16) ||| (imm6.toFin.val <<< 10) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdAddpScalar rn rd =>
      some (0x5ef1b800 ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdShlScalar shift rn rd =>
      some (0x5f405400 ||| (shift.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdFabdScalar is64 rm rn rd =>
      some (0x7ea0d400 ||| (boolNat is64 <<< 22) ||| (rm.toFin.val <<< 16) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdIntToFpScalar unsigned is64 rn rd =>
      some (0x5e21d800 ||| (boolNat unsigned <<< 29) ||| (boolNat is64 <<< 22) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdFpToIntScalar unsigned is64 rn rd =>
      some (0x5ea1b800 ||| (boolNat unsigned <<< 29) ||| (boolNat is64 <<< 22) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdFaddpScalar is64 rn rd =>
      some (0x7e30d800 ||| (boolNat is64 <<< 22) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdFmulElem2s idx rm rn rd =>
      let i0 := Nat.land idx.toFin.val 1
      let i1 := Nat.shiftRight idx.toFin.val 1
      some (0x0f809000 ||| (i0 <<< 21) ||| (rm.toFin.val <<< 16) ||| (i1 <<< 11) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdElem (.int scalar q iop is32 index rm rn rd) =>
      let okSc := !scalar || (q && iop.supportsScalar)
      let okIdx := match is32 with
        | true => Nat.blt index.toFin.val 4
        | false => Nat.blt rm.toFin.val 16
      match okSc && okIdx with
      | false => none
      | true =>
          let base := match scalar with
            | true => 0x5f000000
            | false => 0x0f000000 ||| (boolNat q <<< 30)
          let u := simdElemIntU iop
          let opc := simdElemIntOpc iop
          let rm4 := Nat.land rm.toFin.val 15
          let (sz, l, m, h) := match is32 with
            | true => (2, Nat.land index.toFin.val 1, Nat.shiftRight rm.toFin.val 4, Nat.land (Nat.shiftRight index.toFin.val 1) 1)
            | false => (1, Nat.land (Nat.shiftRight index.toFin.val 1) 1, Nat.land index.toFin.val 1, Nat.shiftRight index.toFin.val 2)
          some (base ||| (u <<< 29) ||| (sz <<< 22) ||| (l <<< 21) ||| (m <<< 20) |||
                (rm4 <<< 16) ||| (opc <<< 12) ||| (h <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  -- Group 9: Scalar Floating-Point
  | .fpDataProc1 ftype opcode rn rd =>
      some (0x1e204000 ||| (ftype.toFin.val <<< 22) ||| (opcode.toFin.val <<< 15) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .fpDataProc2 ftype rm opcode rn rd =>
      some (0x1e200800 ||| (ftype.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .fpCompare ftype rm op rn opcode2 =>
      some (0x1e202000 ||| (ftype.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (op.toFin.val <<< 14) ||| (rn.toFin.val <<< 5) ||| opcode2.toFin.val)
  | .fpImm ftype imm8 rd =>
      some (0x1e201000 ||| (ftype.toFin.val <<< 22) ||| (imm8.toFin.val <<< 13) ||| rd.toFin.val)
  | .fpCondCompare ftype rm cond rn op nzcv =>
      some (0x1e200400 ||| (ftype.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (cond.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) |||
            (boolNat op <<< 4) ||| nzcv.toFin.val)
  | .fpCondSelect ftype rm cond rn rd =>
      some (0x1e200c00 ||| (ftype.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (cond.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .fpDataProc3 ftype o1 rm o0 ra rn rd =>
      some (0x1f000000 ||| (ftype.toFin.val <<< 22) ||| (boolNat o1 <<< 21) |||
            (rm.toFin.val <<< 16) ||| (boolNat o0 <<< 15) ||| (ra.toFin.val <<< 10) |||
            (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .fpFixedConv sfBit ftype rmode opcode scale rn rd =>
      some (0x1e000000 ||| (boolNat sfBit <<< 31) ||| (ftype.toFin.val <<< 22) |||
            (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) |||
            (scale.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | _ => none

@[expose] def checkLogicalImmOpc (wNat : Nat) (width : RegWidth) (opc : Nat)
    (rd rn : Reg) (mask : BitVec 64) : Bool :=
  let rd? := match Nat.beq opc 3 with | true => regZR? rd | false => regSP? rd
  match rd?, regZR? rn with
  | some rdN, some rnN =>
      let fixed := 0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN
      match Nat.beq (Nat.land wNat 0xff8003ff) fixed with
      | false => false
      | true =>
          let immN := Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1
          let okN := match width with | .W64 => true | .W32 => !immN
          match okN with
          | false => false
          | true =>
              let immr := BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63)
              let imms := BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63)
              match decodeBitMasks immN imms immr with
              | some m => Nat.beq m.toFin.val mask.toFin.val
              | none => false
  | _, _ => false

@[expose] def checkLogicalImmFast (wNat : Nat) (width : RegWidth) (op : LogicalOp)
    (rd rn : Reg) (mask : BitVec 64) : Bool :=
  match op with
  | .AND  => checkLogicalImmOpc wNat width 0 rd rn mask
  | .ORR  => checkLogicalImmOpc wNat width 1 rd rn mask
  | .EOR  => checkLogicalImmOpc wNat width 2 rd rn mask
  | .ANDS => checkLogicalImmOpc wNat width 3 rd rn mask
  | _ => false

end

/-! ### Bit-packing soundness helpers -/

private theorem bv32_ofNat_lor (a b : Nat) :
    BitVec.ofNat 32 (a ||| b) = BitVec.ofNat 32 a ||| BitVec.ofNat 32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_mask_ne {w m1 p1 m2 p2 : BitVec 32}
    (hw : (w &&& m1) = p1) (hdisj : ((p1 &&& m2) == (p2 &&& m1)) = false) :
    ((w &&& m2) == p2) = false := by
  cases h : ((w &&& m2) == p2)
  · rfl
  · exfalso
    have h2 : w &&& m2 = p2 := beq_iff_eq.mp h
    have heq : p1 &&& m2 = p2 &&& m1 := by
      rw [← hw, ← h2, BitVec.and_assoc, BitVec.and_comm m1 m2, ← BitVec.and_assoc]
    rw [heq, beq_self_eq_true] at hdisj; cases hdisj

private theorem bv32_eq_ne {w m1 p1 c : BitVec 32}
    (hw : (w &&& m1) = p1) (hdisj : ((c &&& m1) == p1) = false) :
    (w == c) = false := by
  cases h : (w == c)
  · rfl
  · exfalso; have h2 : w = c := beq_iff_eq.mp h; subst h2
    rw [hw, beq_self_eq_true] at hdisj; cases hdisj

private theorem bv32_mask_eq {w m1 p1 m2 p2 : BitVec 32}
    (hw : (w &&& m1) = p1) (hsub : (m2 &&& m1) = m2) (hval : (p1 &&& m2) = p2) :
    ((w &&& m2) == p2) = true := by
  have : w &&& m2 = p2 := by
    calc w &&& m2 = w &&& (m2 &&& m1) := by rw [hsub]
      _ = (w &&& m1) &&& m2 := by rw [BitVec.and_comm m2 m1, BitVec.and_assoc]
      _ = p1 &&& m2 := by rw [hw]
      _ = p2 := hval
  rw [this, beq_self_eq_true]

private theorem bv32_and_shift_zero {x len lo : Nat} {m : BitVec 32}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo) &&& m) = 0#32) :
    (BitVec.ofNat 32 (x <<< lo) &&& m) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hi := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.zero_testBit,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi32, decide_true, Bool.true_and] at hi ⊢
  cases hm : m.getLsbD i
  · simp
  · simp only [hm, Bool.and_true] at hi ⊢
    by_cases hge : lo ≤ i
    · by_cases hlt : i - lo < len
      · simp [hge, hlt] at hi
      · simp only [hge, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
    · simp [hge]

private theorem bv32_and_zero {x len : Nat} {m : BitVec 32}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1) &&& m) = 0#32) :
    (BitVec.ofNat 32 x &&& m) = 0#32 := by
  simpa using bv32_and_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_extract_shift_zero {x len lo eLo eLen : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo)).extractLsb' eLo eLen = 0#eLen) :
    (BitVec.ofNat 32 (x <<< lo)).extractLsb' eLo eLen = 0#eLen := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLen
  have hi := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.zero_testBit,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hiLen, decide_true, Bool.true_and] at hi ⊢
  by_cases h32 : eLo + i < 32
  · simp only [h32, decide_true, Bool.true_and] at hi ⊢
    by_cases hge : lo ≤ eLo + i
    · simp only [hge, decide_true, Bool.true_and] at hi ⊢
      have hnot : ¬(eLo + i - lo < len) := by intro h; simp [h] at hi
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hnot)))
    · simp [hge]
  · simp [h32]

private theorem bv32_extract_zero {x len eLo eLen : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1)).extractLsb' eLo eLen = 0#eLen) :
    (BitVec.ofNat 32 x).extractLsb' eLo eLen = 0#eLen := by
  simpa using bv32_extract_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_extract_shift_self {x len lo : Nat} (hfit : lo + len ≤ 32) :
    (BitVec.ofNat 32 (x <<< lo)).extractLsb' lo len = BitVec.ofNat len x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLen
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  have h2 : lo + i < 32 := by omega
  have h3 : lo ≤ lo + i := Nat.le_add_right lo i
  have h4 : lo + i - lo = i := Nat.add_sub_cancel_left lo i
  simp [hiLen, h2, h3, h4]

private theorem bv32_extract_self0 {x len : Nat} (_hx : x < 2 ^ len) (hfit : len ≤ 32) :
    (BitVec.ofNat 32 x).extractLsb' 0 len = BitVec.ofNat len x := by
  simpa using bv32_extract_shift_self (x := x) (len := len) (lo := 0) (by omega)

private theorem bv32_getLsbD_shift_zero {x len lo k : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo)).getLsbD k = false) :
    (BitVec.ofNat 32 (x <<< lo)).getLsbD k = false := by
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hdisj ⊢
  by_cases h32 : k < 32
  · simp only [h32, decide_true, Bool.true_and] at hdisj ⊢
    by_cases hge : lo ≤ k
    · simp only [hge, decide_true, Bool.true_and] at hdisj ⊢
      have hnot : ¬(k - lo < len) := by intro h; simp [h] at hdisj
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hnot)))
    · simp [hge]
  · simp [h32]

private theorem bv32_getLsbD_zero' {x len k : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1)).getLsbD k = false) :
    (BitVec.ofNat 32 x).getLsbD k = false := by
  simpa using bv32_getLsbD_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_getLsbD_boolNat_self (b : Bool) {lo : Nat} (h : lo < 32) :
    (BitVec.ofNat 32 (boolNat b <<< lo)).getLsbD lo = b := by
  cases b <;> simp [boolNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, h]

private theorem bv32_getLsbD_sfBit_self (w : RegWidth) :
    (BitVec.ofNat 32 (sfBit w <<< 31)).getLsbD 31 = w.toBool := by cases w <;> decide

private theorem bv32_getLsbD_sfBit22_self (w : RegWidth) :
    (BitVec.ofNat 32 (sfBit w <<< 22)).getLsbD 22 = w.toBool := by cases w <;> decide

private theorem boolNat_lt (b : Bool) : boolNat b < 2 ^ 1 := by cases b <;> decide
private theorem sfBit_lt (w : RegWidth) : sfBit w < 2 ^ 1 := by cases w <;> decide
private theorem addSubOpBits_lt (op : AddSubOp) : addSubOpBits op < 2 ^ 2 := by cases op <;> decide
private theorem logicalOpOpc_lt (op : LogicalOp) : logicalOpOpc op < 2 ^ 2 := by cases op <;> decide
private theorem logicalOpN_lt (op : LogicalOp) : logicalOpN op < 2 ^ 1 := by cases op <;> decide
private theorem shiftTypeNat_lt (s : ShiftType) : shiftTypeNat s < 2 ^ 2 := by cases s <;> decide
private theorem extendTypeNat_lt (e : ExtendType) : extendTypeNat e < 2 ^ 3 := by cases e <;> decide
private theorem condCodeNat_lt (c : CondCode) : condCodeNat c < 2 ^ 4 := by cases c <;> decide
private theorem condSelectOpBit_lt (op : CondSelectOp) : condSelectOpBit op < 2 ^ 1 := by cases op <;> decide
private theorem condSelectO2Bit_lt (op : CondSelectOp) : condSelectO2Bit op < 2 ^ 1 := by cases op <;> decide

private theorem bv_ofNat_toFin {w : Nat} (v : BitVec w) : BitVec.ofNat w v.toFin.val = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt

private theorem regZR_sound {r : Reg} {n : Nat} (h : regZR? r = some n) :
    n < 2 ^ 5 ∧ Reg.fromZRBits (BitVec.ofNat 5 n) = r := by
  cases r with
  | gpr idx =>
    dsimp only [regZR?] at h; split at h
    · rename_i hlt; injection h with h; subst h
      have h31 : idx.toFin.val < 31 := Nat.blt_eq.mp hlt
      refine ⟨by omega, ?_⟩
      simp only [Reg.fromZRBits]
      have hne : BitVec.ofNat 5 idx.toFin.val ≠ 31#5 := by
        intro heq; have hval := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hval; omega
      have hbeq : (BitVec.ofNat 5 idx.toFin.val == 31#5) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact bv_ofNat_toFin idx
    · cases h
  | xzr => injection h with h; subst h; exact ⟨by decide, rfl⟩
  | sp => cases h

private theorem regSP_sound {r : Reg} {n : Nat} (h : regSP? r = some n) :
    n < 2 ^ 5 ∧ Reg.fromSPBits (BitVec.ofNat 5 n) = r := by
  cases r with
  | gpr idx =>
    dsimp only [regSP?] at h; split at h
    · rename_i hlt; injection h with h; subst h
      have h31 : idx.toFin.val < 31 := Nat.blt_eq.mp hlt
      refine ⟨by omega, ?_⟩
      simp only [Reg.fromSPBits]
      have hne : BitVec.ofNat 5 idx.toFin.val ≠ 31#5 := by
        intro heq; have hval := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hval; omega
      have hbeq : (BitVec.ofNat 5 idx.toFin.val == 31#5) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact bv_ofNat_toFin idx
    · cases h
  | sp => injection h with h; subst h; exact ⟨by decide, rfl⟩
  | xzr => cases h

private theorem unsignedImm12_sound {scale : Nat} {off : BitVec 64} {imm : Nat}
    (_hscale : scale ≤ 4) (h : unsignedImm12? scale off = some imm) :
    imm < 2 ^ 12 ∧ ((BitVec.ofNat 12 imm).zeroExtend 64) <<< scale = off := by
  dsimp only [unsignedImm12?] at h; split at h
  · cases h
  · rename_i hmod; split at h
    · rename_i hlt; injection h with h; subst h
      have himm : Nat.shiftRight off.toFin.val scale < 4096 := Nat.blt_eq.mp hlt
      have hmask : (1 <<< scale) - 1 = 2 ^ scale - 1 := by simp [Nat.shiftLeft_eq]
      have hdiv : off.toFin.val % 2 ^ scale = 0 := by
        have := Nat.eq_of_beq_eq_true hmod
        change (off.toFin.val &&& ((1 <<< scale) - 1)) = 0 at this
        rwa [hmask, Nat.and_two_pow_sub_one_eq_mod] at this
      have hsr : Nat.shiftRight off.toFin.val scale = off.toFin.val / 2 ^ scale := Nat.shiftRight_eq_div_pow _ _
      refine ⟨himm, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : (Nat.shiftRight off.toFin.val scale) % 2 ^ 12 = off.toFin.val / 2 ^ scale := by
        rw [hsr]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (off.toFin.val / 2 ^ scale) % 2 ^ 64 = off.toFin.val / 2 ^ scale := Nat.mod_eq_of_lt (by omega)
      have h3 : (off.toFin.val / 2 ^ scale) <<< scale = off.toFin.val := by
        rw [Nat.shiftLeft_eq]
        have := Nat.div_add_mod off.toFin.val (2 ^ scale)
        rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this
      rw [h1, h2, h3]; change off.toFin.val % 2 ^ 64 = off.toFin.val; exact Nat.mod_eq_of_lt off.isLt
    · cases h

private theorem signedImm_sound {bits scale : Nat} {off : BitVec 64} {imm : Nat}
    (hbits : 2 ≤ bits) (hfit : bits + scale ≤ 40) (h : signedImm? bits scale off = some imm) :
    imm < 2 ^ bits ∧ ((BitVec.ofNat bits imm).signExtend 64) <<< scale = off := by
  dsimp only [signedImm?] at h; split at h
  · cases h
  · rename_i hmod
    have hmask : (1 <<< scale) - 1 = 2 ^ scale - 1 := by simp [Nat.shiftLeft_eq]
    have hdiv : off.toFin.val % 2 ^ scale = 0 := by
      have := Nat.eq_of_beq_eq_true hmod
      change (off.toFin.val &&& ((1 <<< scale) - 1)) = 0 at this
      rwa [hmask, Nat.and_two_pow_sub_one_eq_mod] at this
    have hhalf_eq : 1 <<< (bits - 1 + scale) = 2 ^ (bits - 1) * 2 ^ scale := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add]
    have hpow_bits : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
      have h1 : bits = (bits - 1) + 1 := by omega
      calc 2 ^ bits = 2 ^ ((bits - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (bits - 1) * 2 := Nat.pow_succ _ _
    split at h
    · rename_i hlt; injection h with h
      have hlt' : off.toFin.val < 2 ^ (bits - 1) * 2 ^ scale := by
        have := Nat.blt_eq.mp hlt; rw [hhalf_eq] at this; exact this
      have hsr : imm = off.toFin.val / 2 ^ scale := by rw [← h]; exact Nat.shiftRight_eq_div_pow _ _
      have himm_half : imm < 2 ^ (bits - 1) := by
        rw [hsr]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      refine ⟨by omega, ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat,
        hi64, decide_true, Bool.true_and]
      by_cases his : i < scale
      · simp only [his, decide_true, Bool.not_true, Bool.false_and]
        have htb : off.toFin.val.testBit i = false := by
          have := Nat.testBit_mod_two_pow off.toFin.val scale i
          rw [hdiv, Nat.zero_testBit] at this; simpa [his] using this.symm
        exact htb.symm
      · have hj : i - scale < 64 := by omega
        simp only [his, decide_false, Bool.not_false, Bool.true_and, hj, decide_true]
        by_cases hjb : i - scale < bits
        · simp only [hjb, ↓reduceIte, decide_true, Bool.true_and, hsr, Nat.testBit_div_two_pow]
          have : i - scale + scale = i := by omega
          rw [this]; rfl
        · have hmsb : bits - 1 < bits := by omega
          simp only [hjb, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
            hmsb, decide_true, Bool.true_and]
          have hf1 : imm.testBit (bits - 1) = false := Nat.testBit_lt_two_pow himm_half
          have hf2 : off.toFin.val.testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc off.toFin.val < 2 ^ (bits - 1) * 2 ^ scale := hlt'
              _ = 2 ^ (bits - 1 + scale) := (Nat.pow_add 2 _ _).symm
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [hf1]; exact hf2.symm
    · split at h
      · rename_i hge; injection h with h
        have hle : 2 ^ 64 - 2 ^ (bits - 1) * 2 ^ scale ≤ off.toFin.val := by
          have := Nat.ble_eq.mp hge; rw [hhalf_eq] at this; exact this
        have hsr : imm = (off.toFin.val / 2 ^ scale) % 2 ^ bits := by
          rw [← h]; change (off.toFin.val >>> scale) &&& ((1 <<< bits) - 1) = _
          rw [Nat.shiftRight_eq_div_pow]
          have h1 : (1 <<< bits) - 1 = 2 ^ bits - 1 := by simp [Nat.shiftLeft_eq]
          rw [h1, Nat.and_two_pow_sub_one_eq_mod]
        refine ⟨by rw [hsr]; exact Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
        apply BitVec.eq_of_getLsbD_eq; intro i hi64
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat,
          hi64, decide_true, Bool.true_and]
        by_cases his : i < scale
        · simp only [his, decide_true, Bool.not_true, Bool.false_and]
          have htb : off.toFin.val.testBit i = false := by
            have := Nat.testBit_mod_two_pow off.toFin.val scale i
            rw [hdiv, Nat.zero_testBit] at this; simpa [his] using this.symm
          exact htb.symm
        · have hj : i - scale < 64 := by omega
          simp only [his, decide_false, Bool.not_false, Bool.true_and, hj, decide_true]
          by_cases hjb : i - scale < bits
          · simp only [hjb, ↓reduceIte, decide_true, Bool.true_and, hsr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            have : i - scale + scale = i := by omega
            rw [this]; rfl
          · have hmsb : bits - 1 < bits := by omega
            simp only [hjb, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
              hmsb, decide_true, Bool.true_and, hsr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            have hbit_true : ∀ k, bits - 1 + scale ≤ k → k < 64 → off.toFin.val.testBit k = true := by
              intro k hk1 hk2
              have hrem : off.toFin.val / 2 ^ k = (2 ^ 64 - 1) / 2 ^ k := by
                have hlo : 2 ^ 64 - 2 ^ k ≤ off.toFin.val := by
                  have hpk : 2 ^ (bits - 1) * 2 ^ scale ≤ 2 ^ k := by
                    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hk1
                  omega
                have hhi : off.toFin.val < 2 ^ 64 := off.isLt
                have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
                rcases Nat.pow_dvd_pow 2 (by omega : k ≤ 64) with ⟨q, hq⟩
                have h1 : (2 ^ 64 - 2 ^ k) / 2 ^ k = q - 1 := by
                  have : 2 ^ 64 - 2 ^ k = 2 ^ k * (q - 1) := by rw [hq, Nat.mul_sub_left_distrib, Nat.mul_one]
                  rw [this, Nat.mul_div_cancel_left _ hpow_pos]
                have h2 : (2 ^ 64 - 1) / 2 ^ k = q - 1 := by
                  have : 2 ^ 64 - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
                    rw [hq]; cases q with | zero => simp at hq | succ q' => simp [Nat.mul_succ]; omega
                  rw [this, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.add_zero]
                have h3 : (2 ^ 64 - 2 ^ k) / 2 ^ k ≤ off.toFin.val / 2 ^ k := Nat.div_le_div_right hlo
                have h4 : off.toFin.val / 2 ^ k ≤ (2 ^ 64 - 1) / 2 ^ k := Nat.div_le_div_right (by omega)
                omega
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hrem]
              have : (2 ^ 64 - 1).testBit k = true := by rw [Nat.testBit_two_pow_sub_one]; simp [hk2]
              simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using this
            rw [hbit_true (bits - 1 + scale) (by omega) (by omega)]
            exact (hbit_true i (by omega) hi64).symm
      · cases h

private theorem addSubOp_ofBits_eq (op : AddSubOp) :
    AddSubOp.ofBits ((BitVec.ofNat 32 (addSubOpBits op <<< 29)).getLsbD 30)
                    ((BitVec.ofNat 32 (addSubOpBits op <<< 29)).getLsbD 29) = op := by cases op <;> decide

private theorem logicalOp_ofBits_eq (op : LogicalOp) :
    LogicalOp.ofBits (BitVec.ofNat 2 (logicalOpOpc op))
                     ((BitVec.ofNat 32 (logicalOpN op <<< 21)).getLsbD 21) = op := by cases op <;> decide

private theorem shiftType_ofBits_eq (s : ShiftType) :
    ShiftType.ofBits (BitVec.ofNat 2 (shiftTypeNat s)) = s := by cases s <;> decide

private theorem extendType_ofBits_eq (e : ExtendType) :
    ExtendType.ofBits (BitVec.ofNat 3 (extendTypeNat e)) = e := by cases e <;> decide

private theorem condCode_ofBits_eq (c : CondCode) :
    CondCode.ofBits (BitVec.ofNat 4 (condCodeNat c)) = c := by cases c <;> decide

private theorem condSelectOp_ofBits_eq (op : CondSelectOp) :
    CondSelectOp.ofBits ((BitVec.ofNat 32 (condSelectOpBit op <<< 30)).getLsbD 30)
                        ((BitVec.ofNat 32 (condSelectO2Bit op <<< 10)).getLsbD 10) = op := by cases op <;> decide

private theorem regWidth_ofBool_toBool (w : RegWidth) : RegWidth.ofBool w.toBool = w := by cases w <;> rfl

private theorem adr_imm21_concat {imm21 : Nat} :
    (BitVec.ofNat 19 (Nat.shiftRight imm21 2) ++ BitVec.ofNat 2 (Nat.land imm21 3)) =
    BitVec.ofNat 21 imm21 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h2 : i < 2
  · simp only [h2, ↓reduceIte, decide_true, Bool.true_and]
    change (imm21 &&& 3).testBit i = imm21.testBit i
    rw [Nat.testBit_and]
    have h3 : (3 : Nat).testBit i = true := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
    simp [h3]
  · have h19 : i - 2 < 19 := by omega
    simp only [h2, ↓reduceIte, h19, decide_true, Bool.true_and]
    change (imm21 >>> 2).testBit (i - 2) = imm21.testBit i
    rw [Nat.testBit_shiftRight]; congr 1; omega

private theorem bv5_beq_of_nat {a b : Nat} (ha : a < 32) (hb : b < 32) :
    (BitVec.ofNat 5 a == BitVec.ofNat 5 b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := Nat.ne_of_beq_eq_false h
    apply beq_false_of_ne; intro heq
    have hval := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hne hval
  · rw [Nat.eq_of_beq_eq_true h, beq_self_eq_true]

private theorem bv5_bne_of_nat {a b : Nat} (ha : a < 32) (hb : b < 32) :
    (BitVec.ofNat 5 a != BitVec.ofNat 5 b) = !Nat.beq a b := by
  simp only [bne, bv5_beq_of_nat ha hb]

private theorem bv32_ne_of_extract {w : BitVec 32} (m p : BitVec 32) {s o : Nat}
    (h1 : (w.extractLsb' 30 2).toNat = s) (h2 : (w.extractLsb' 22 2).toNat = o)
    (hm1 : m.extractLsb' 30 2 = 3#2) (hm2 : m.extractLsb' 22 2 = 3#2)
    (hp1 : (p.extractLsb' 30 2).toNat = 3) (hp2 : (p.extractLsb' 22 2).toNat = 2)
    (hne : !(s == 3 && o == 2) = true) :
    ((w &&& m) == p) = false := by
  cases h : ((w &&& m) == p)
  · rfl
  · exfalso
    have heq := beq_iff_eq.mp h
    have he1 : (w &&& m).extractLsb' 30 2 = w.extractLsb' 30 2 := by
      rw [BitVec.extractLsb'_and, hm1]; exact BitVec.and_allOnes
    have he2 : (w &&& m).extractLsb' 22 2 = w.extractLsb' 22 2 := by
      rw [BitVec.extractLsb'_and, hm2]; exact BitVec.and_allOnes
    have hs3 : s = 3 := by rw [← h1, ← he1, heq, hp1]
    have ho2 : o = 2 := by rw [← h2, ← he2, heq, hp2]
    subst hs3; subst ho2; simp at hne

/-! ### Per-branch `Arm64.decode` dispatch lemmas (each 3 lines!) -/

private theorem decode_adr_of_mask {w : BitVec 32} (hw : (w &&& 0x1f000000#32) = 0x10000000#32) :
    Arm64.decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubImm_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x11000000#32) :
    Arm64.decode w = some (.addSubImm (RegWidth.ofBool (w.getLsbD 31))
      (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
      (if (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)).setsFlags
       then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
      (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_logicalImm_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x12000000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && w.getLsbD 22 then none
      else match decodeBitMasks (w.getLsbD 22) (w.extractLsb' 10 6) (w.extractLsb' 16 6) with
      | none => none
      | some mask =>
        some (.logicalImm (RegWidth.ofBool (w.getLsbD 31))
          (LogicalOp.ofBits (w.extractLsb' 29 2) false)
          (if w.extractLsb' 29 2 == 3#2 then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
          (Reg.fromZRBits (w.extractLsb' 5 5)) mask) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_moveWide_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x12800000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && decide ((w.extractLsb' 21 2).toNat ≥ 2) then none
      else match (w.extractLsb' 29 2).toNat with
      | 0 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVN (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | 2 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVZ (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | 3 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVK (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_bitfield_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x13000000#32) :
    Arm64.decode w =
      if w.getLsbD 31 != w.getLsbD 22 then none
      else if !w.getLsbD 31 && (decide ((w.extractLsb' 16 6).toNat ≥ 32) || decide ((w.extractLsb' 10 6).toNat ≥ 32)) then none
      else match (w.extractLsb' 29 2).toNat with
      | 0 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .SBFM (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | 1 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .BFM  (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | 2 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .UBFM (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_extr_of_mask {w : BitVec 32} (hw : (w &&& 0x7f800000#32) = 0x13800000#32) :
    Arm64.decode w =
      if w.getLsbD 31 != w.getLsbD 22 || w.getLsbD 21 || (!w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32)) then none
      else some (.extr (RegWidth.ofBool (w.getLsbD 31)) (Reg.fromZRBits (w.extractLsb' 0 5))
        (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_branchImm_of_mask {w : BitVec 32} (hw : (w &&& 0x7c000000#32) = 0x14000000#32) :
    Arm64.decode w =
      if w.getLsbD 31 then some (.bl (((w.extractLsb' 0 26).signExtend 64) <<< 2))
      else some (.b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cbz_of_mask {w : BitVec 32} (hw : (w &&& 0x7e000000#32) = 0x34000000#32) :
    Arm64.decode w = some (.cbz (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 24)
      (Reg.fromZRBits (w.extractLsb' 0 5)) (((w.extractLsb' 5 19).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_tbz_of_mask {w : BitVec 32} (hw : (w &&& 0x7e000000#32) = 0x36000000#32) :
    Arm64.decode w = some (.tbz (if w.getLsbD 31 then .W64 else .W32) (w.getLsbD 24)
      (Reg.fromZRBits (w.extractLsb' 0 5)) ((if w.getLsbD 31 then 32 else 0) + (w.extractLsb' 19 5).toNat)
      (((w.extractLsb' 5 14).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_bCond_of_mask {w : BitVec 32} (hw : (w &&& 0xff000010#32) = 0x54000000#32) :
    Arm64.decode w = some (.bCond (CondCode.ofBits (w.extractLsb' 0 4))
      (((w.extractLsb' 5 19).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_branchReg_of_mask {w : BitVec 32} (hw : (w &&& 0xff9ffc1f#32) = 0xd61f0000#32) :
    Arm64.decode w = match (w.extractLsb' 21 2).toNat with
      | 0 => some (.br (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 1 => some (.blr (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 2 => some (.ret (Reg.fromZRBits (w.extractLsb' 5 5)))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_logicalShift_of_mask {w : BitVec 32} (hw : (w &&& 0x1f000000#32) = 0x0a000000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32) then none
      else some (.logicalShift (RegWidth.ofBool (w.getLsbD 31))
        (LogicalOp.ofBits (w.extractLsb' 29 2) (w.getLsbD 21))
        (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
        (Reg.fromZRBits (w.extractLsb' 16 5)) (ShiftType.ofBits (w.extractLsb' 22 2))
        (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubShift_of_mask {w : BitVec 32} (hw : (w &&& 0x1f200000#32) = 0x0b000000#32) :
    Arm64.decode w =
      if w.extractLsb' 22 2 == 3#2 then none
      else if !w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32) then none
      else some (.addSubShift (RegWidth.ofBool (w.getLsbD 31))
        (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
        (Reg.fromZRBits (w.extractLsb' 16 5)) (ShiftType.ofBits (w.extractLsb' 22 2))
        (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubExt_of_mask {w : BitVec 32} (hw : (w &&& 0x1fe00000#32) = 0x0b200000#32) :
    Arm64.decode w =
      if (w.extractLsb' 10 3).toNat > 4 then none
      else some (.addSubExt (RegWidth.ofBool (w.getLsbD 31))
        (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (if (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)).setsFlags
         then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
        (ExtendType.ofBits (w.extractLsb' 13 3)) (w.extractLsb' 10 3).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubCarry_of_mask {w : BitVec 32} (hw : (w &&& 0x1fe0fc00#32) = 0x1a000000#32) :
    Arm64.decode w = some (.addSubCarry (RegWidth.ofBool (w.getLsbD 31))
      (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
      (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
      (Reg.fromZRBits (w.extractLsb' 16 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_condCompare_of_mask {w : BitVec 32} (hw : (w &&& 0x3fe00410#32) = 0x3a400000#32) :
    Arm64.decode w =
      if w.getLsbD 11 then
        some (.condCompareImm (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 30)
          (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 5) (w.extractLsb' 0 4)
          (CondCode.ofBits (w.extractLsb' 12 4)))
      else
        some (.condCompareReg (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 30)
          (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (w.extractLsb' 0 4)
          (CondCode.ofBits (w.extractLsb' 12 4))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_condSelect_of_mask {w : BitVec 32} (hw : (w &&& 0x3fe00800#32) = 0x1a800000#32) :
    Arm64.decode w = some (.condSelect (RegWidth.ofBool (w.getLsbD 31))
      (CondSelectOp.ofBits (w.getLsbD 30) (w.getLsbD 10))
      (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
      (Reg.fromZRBits (w.extractLsb' 16 5)) (CondCode.ofBits (w.extractLsb' 12 4))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc1_of_mask {w : BitVec 32} (hw : (w &&& 0x7fff0000#32) = 0x5ac00000#32) :
    Arm64.decode w = match (w.extractLsb' 10 6).toNat with
      | 0 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .RBIT (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 1 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .REV16 (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 2 => if w.getLsbD 31 then some (.dataProc1 .W64 .REV32 (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
             else some (.dataProc1 .W32 .REV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 3 => if w.getLsbD 31 then some (.dataProc1 .W64 .REV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))) else none
      | 4 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .CLZ (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 5 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .CLS (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc2_of_mask {w : BitVec 32} (hw : (w &&& 0x7fe04000#32) = 0x1ac00000#32) :
    Arm64.decode w = match (w.extractLsb' 10 6).toNat with
      | 2  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .UDIV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 3  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .SDIV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 8  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .LSLV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 9  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .LSRV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 10 => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .ASRV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 11 => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .RORV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | _  => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc3_of_mask {w : BitVec 32} (hw : (w &&& 0x7f000000#32) = 0x1b000000#32) :
    Arm64.decode w =
      let raBits := w.extractLsb' 10 5
      match w.getLsbD 31, (w.extractLsb' 21 3).toNat, w.getLsbD 15 with
      | _, 0, false    => some (.dataProc3 (RegWidth.ofBool (w.getLsbD 31)) .MADD (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | _, 0, true     => some (.dataProc3 (RegWidth.ofBool (w.getLsbD 31)) .MSUB (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 1, false => some (.dataProc3 .W64 .SMADDL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 1, true  => some (.dataProc3 .W64 .SMSUBL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 2, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .SMULH (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) else none
      | true, 5, false => some (.dataProc3 .W64 .UMADDL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 5, true  => some (.dataProc3 .W64 .UMSUBL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 6, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .UMULH (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) else none
      | _, _, _        => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_pair_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3e000000#32) = 0x28000000#32)
    (hnotNp : ((w &&& 0x7f800000#32) == 0x28000000#32) = false) :
    Arm64.decode w =
      let opc := (w.extractLsb' 30 2).toNat
      let modeBits := (w.extractLsb' 23 2).toNat
      let isLoad := w.getLsbD 22
      let imm7 : BitVec 7 := w.extractLsb' 15 7
      let rt2Bits := w.extractLsb' 10 5
      let rnBits := w.extractLsb' 5 5
      let rt1Bits := w.extractLsb' 0 5
      let scale : Nat := if opc == 2 then 3 else 2
      let offset : BitVec 64 := (imm7.signExtend 64) <<< scale
      let rn := Reg.fromSPBits rnBits
      let rt1 := Reg.fromZRBits rt1Bits
      let rt2 := Reg.fromZRBits rt2Bits
      let addr? : Option AddrMode :=
        match modeBits with
        | 1 => some (.PostIndex rn offset)
        | 2 => some (.Offset rn offset)
        | 3 => some (.PreIndex rn offset)
        | _ => none
      let wbOverlap := (modeBits == 1 || modeBits == 3) && rnBits != 31#5 && (rt1Bits == rnBits || rt2Bits == rnBits)
      let loadPairOverlap := isLoad && rt1Bits == rt2Bits
      match addr? with
      | none => none
      | some addr =>
        if wbOverlap || loadPairOverlap then none
        else match opc, isLoad with
        | 0, true  => some (.ldp .W32 false rt1 rt2 addr)
        | 0, false => some (.stp .W32 rt1 rt2 addr)
        | 1, true  => some (.ldp .W64 true  rt1 rt2 addr)
        | 2, true  => some (.ldp .W64 false rt1 rt2 addr)
        | 2, false => some (.stp .W64 rt1 rt2 addr)
        | _, _     => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotNp,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsImm_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3f000000#32) = 0x39000000#32)
    (hnotPrfm : ((w &&& 0xffc00000#32) == 0xf9800000#32) = false) :
    Arm64.decode w =
      mkLoadStoreInst (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat
        (Reg.fromZRBits (w.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
          (((w.extractLsb' 10 12).zeroExtend 64) <<< (w.extractLsb' 30 2).toNat)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotPrfm,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsReg_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3f000000#32) = 0x38000000#32)
    (hnotPrfm1 : ((w &&& 0xffe00c00#32) == 0xf8800000#32) = false)
    (hnotPrfm2 : ((w &&& 0xffe00c00#32) == 0xf8a00800#32) = false)
    (hnotAtom : ((w &&& 0x3f200c00#32) == 0x38200000#32) = false) :
    Arm64.decode w =
      let sizeBits := (w.extractLsb' 30 2).toNat
      let opc := (w.extractLsb' 22 2).toNat
      let rnBits := w.extractLsb' 5 5
      let rtBits := w.extractLsb' 0 5
      let rn := Reg.fromSPBits rnBits
      let rt := Reg.fromZRBits rtBits
      if !(w.getLsbD 21) then
        let imm9 : BitVec 9 := w.extractLsb' 12 9
        let offset : BitVec 64 := imm9.signExtend 64
        let mode2 := (w.extractLsb' 10 2).toNat
        let wbOverlap := (mode2 == 1 || mode2 == 3) && rnBits != 31#5 && rtBits == rnBits
        if wbOverlap then none
        else match mode2 with
        | 0 => mkLoadStoreInst sizeBits opc rt (.UnscaledOffset rn offset)
        | 1 => mkLoadStoreInst sizeBits opc rt (.PostIndex rn offset)
        | 3 => mkLoadStoreInst sizeBits opc rt (.PreIndex rn offset)
        | _ => none
      else if (w.extractLsb' 10 2) == 2#2 then
        let rm := Reg.fromZRBits (w.extractLsb' 16 5)
        let extBits := w.extractLsb' 13 3
        let ext := ExtendType.ofBits extBits
        let sBit := w.getLsbD 12
        if !extBits.getLsbD 1 || (sizeBits == 0 && sBit) then none
        else mkLoadStoreInst sizeBits opc rt (.RegOffset rn rm ext (if sBit then sizeBits else 0))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    hnotPrfm1, hnotPrfm2, hnotAtom, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_pairSimd_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3e000000#32) = 0x2c000000#32)
    (hnotNp : ((w &&& 0x3f800000#32) == 0x2c000000#32) = false) :
    Arm64.decode w =
      let opc := (w.extractLsb' 30 2).toNat
      let modeBits := (w.extractLsb' 23 2).toNat
      let isLoad := w.getLsbD 22
      let sz? : Option (SimdMemSize × Nat) :=
        match opc with | 0 => some (.S32, 2) | 1 => some (.D64, 3) | 2 => some (.Q128, 4) | _ => none
      match sz? with
      | none => none
      | some (sz, scale) =>
        let offset : BitVec 64 := ((w.extractLsb' 15 7).signExtend 64) <<< scale
        let vt2 := w.extractLsb' 10 5
        let rn := Reg.fromSPBits (w.extractLsb' 5 5)
        let vt1 := w.extractLsb' 0 5
        let addr? : Option AddrMode :=
          match modeBits with
          | 1 => some (.PostIndex rn offset) | 2 => some (.Offset rn offset)
          | 3 => some (.PreIndex rn offset) | _ => none
        match addr? with
        | some addr => if isLoad then (if vt1 == vt2 then none else some (.ldpSimd sz vt1 vt2 addr))
                       else some (.stpSimd sz vt1 vt2 addr)
        | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotNp,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsSimdImm_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x3d000000#32) :
    Arm64.decode w =
      match decodeSimdLoadStoreType (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let addr := AddrMode.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) (((w.extractLsb' 10 12).zeroExtend 64) <<< scale)
        if isLoad then some (.ldrSimd sz (w.extractLsb' 0 5) addr)
        else some (.strSimd sz (w.extractLsb' 0 5) addr)
      | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsSimdReg_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x3c000000#32) :
    Arm64.decode w =
      match decodeSimdLoadStoreType (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let rn := Reg.fromSPBits (w.extractLsb' 5 5)
        let vt := w.extractLsb' 0 5
        let addr? : Option AddrMode :=
          if !(w.getLsbD 21) then
            let offset : BitVec 64 := (w.extractLsb' 12 9).signExtend 64
            match (w.extractLsb' 10 2).toNat with
            | 0 => some (.UnscaledOffset rn offset)
            | 1 => some (.PostIndex rn offset)
            | 3 => some (.PreIndex rn offset)
            | _ => none
          else if (w.extractLsb' 10 2) == 2#2 then
            let extBits := w.extractLsb' 13 3
            let sBit := w.getLsbD 12
            if !extBits.getLsbD 1 || (scale == 0 && sBit) then none
            else some (.RegOffset rn (Reg.fromZRBits (w.extractLsb' 16 5)) (ExtendType.ofBits extBits) (if sBit then scale else 0))
          else none
        match addr? with
        | some addr => if isLoad then some (.ldrSimd sz vt addr) else some (.strSimd sz vt addr)
        | none => none
      | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fmovGprVec_of_mask {w : BitVec 32} (hw : (w &&& 0x7f20fc00#32) = 0x1e200000#32) :
    Arm64.decode w = some (.fmovGprVec (w.getLsbD 31) (w.extractLsb' 22 2) (w.extractLsb' 19 2)
      (w.extractLsb' 16 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdImmShift_of_mask {w : BitVec 32} (hw : (w &&& 0x9f800400#32) = 0x0f000400#32) :
    Arm64.decode w = some (.simdImmShift (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 19 4)
      (w.extractLsb' 16 3) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdInsDup_of_mask {w : BitVec 32} (hw : (w &&& 0x9fe08400#32) = 0x0e000400#32) :
    Arm64.decode w = some (.simdInsDup (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 16 5)
      (w.extractLsb' 11 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdThreeSame_of_mask {w : BitVec 32} (hw : (w &&& 0x9f200400#32) = 0x0e200400#32) :
    Arm64.decode w = some (.simdThreeSame (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 16 5) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdTwoRegMisc_of_mask {w : BitVec 32} (hw : (w &&& 0x9f3e0c00#32) = 0x0e200800#32) :
    Arm64.decode w = some (.simdTwoRegMisc (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 12 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdPermute_of_mask {w : BitVec 32} (hw : (w &&& 0xbf208c00#32) = 0x0e000800#32) :
    Arm64.decode w = some (.simdPermute (w.getLsbD 30) (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdExt_of_mask {w : BitVec 32} (hw : (w &&& 0xbfe08400#32) = 0x2e000000#32) :
    Arm64.decode w = some (.simdExt (w.getLsbD 30) (w.extractLsb' 16 5) (w.extractLsb' 11 4)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl


private theorem bv32_extract_const_zero {c lo len : Nat}
    (h : (BitVec.ofNat 32 c).extractLsb' lo len = 0#len) :
    (BitVec.ofNat 32 c).extractLsb' lo len = 0#len := h

private theorem bv32_getLsbD_const_false {c k : Nat}
    (h : (BitVec.ofNat 32 c).getLsbD k = false) :
    (BitVec.ofNat 32 c).getLsbD k = false := h

private theorem bv32_getLsbD_const_true {c k : Nat}
    (h : (BitVec.ofNat 32 c).getLsbD k = true) :
    (BitVec.ofNat 32 c).getLsbD k = true := h

private theorem encodeLoadStoreImm9_sound {sz opc mode2 imm9 rnN rtN : Nat}
    {base rt : Reg} {off : BitVec 64} {addr : AddrMode} {inst : Instr}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hnotPrfm : !(sz == 3 && opc == 2) = true)
    (hm2 : mode2 = 0 ∨ mode2 = 1 ∨ mode2 = 3)
    (himm_lt : imm9 < 2 ^ 9) (himm_eq : (BitVec.ofNat 9 imm9).signExtend 64 = off)
    (hrn_lt : rnN < 2 ^ 5) (hrn_eq : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (hrt : rtN < 2 ^ 5) (hfrt : Reg.fromZRBits (BitVec.ofNat 5 rtN) = rt)
    (hwb : mode2 = 0 ∨ (Nat.beq rnN 31 || !Nat.beq rtN rnN) = true)
    (haddr : addr = match mode2 with | 0 => .UnscaledOffset base off | 1 => .PostIndex base off | _ => .PreIndex base off)
    (hmk : mkLoadStoreInst sz opc rt addr = some inst) :
    Arm64.decode (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)) = some inst := by
  have hm2_lt : mode2 < 2 ^ 2 := by omega
  have hw : (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200000#32) = 0x38000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
      bv32_and_shift_zero hm2_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
  have hw38 : (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x38000000#32 := by
    have := congrArg (· &&& 0x3f000000#32) hw; simpa [BitVec.and_assoc] using this
  have he30 : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
      BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hsz
  have he22 : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
      BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hopc
  have hnp1 := bv32_ne_of_extract 0xffe00c00#32 0xf8800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
  have hnp2 := bv32_ne_of_extract 0xffe00c00#32 0xf8a00800#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
  have hna : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) == 0x38200000#32) = false :=
    bv32_mask_ne hw (by decide)
  rw [decode_lsReg_of_mask hw38 hnp1 hnp2 hna]; dsimp only []; rw [he30, he22]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 hrt, bv32_extract_const_zero,
    bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
    bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
    bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm2_lt, bv32_getLsbD_shift_zero hrn_lt,
    bv32_getLsbD_zero' hrt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
    Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_lt,
    hfrt, hrn_eq, himm_eq]
  rcases hm2 with rfl | rfl | rfl
  · subst haddr; simpa using hmk
  · subst haddr
    rcases hwb with h0 | hwb; · omega
    have hwbF : (BitVec.ofNat 5 rnN != 31#5 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false := by
      have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn_lt (by decide)
      have h2 := bv5_beq_of_nat hrt hrn_lt
      change (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq rtN rnN <;> simp_all
    simpa [hwbF] using hmk
  · subst haddr
    rcases hwb with h0 | hwb; · omega
    have hwbF : (BitVec.ofNat 5 rnN != 31#5 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false := by
      have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn_lt (by decide)
      have h2 := bv5_beq_of_nat hrt hrn_lt
      change (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq rtN rnN <;> simp_all
    simpa [hwbF] using hmk

private theorem encodeLoadStoreAddr_sound {sz opc rtN : Nat} {rt : Reg} {addr : AddrMode} {n : Nat}
    {inst : Instr}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hnotPrfm : !(sz == 3 && opc == 2) = true)
    (hrt : rtN < 2 ^ 5) (hfrt : Reg.fromZRBits (BitVec.ofNat 5 rtN) = rt)
    (hmk : mkLoadStoreInst sz opc rt addr = some inst)
    (henc : encodeLoadStoreAddr sz opc rtN addr = some n) :
    Arm64.decode (BitVec.ofNat 32 n) = some inst := by
  cases addr with
  | Offset base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : unsignedImm12? sz off with | none => simp [hrn, himm] at henc | some imm12 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases unsignedImm12_sound (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x39000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc,
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
    have he30 : ((BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
        bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hsz
    have he22 : ((BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
        bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hopc
    have hnp := bv32_ne_of_extract 0xffc00000#32 0xf9800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
    rw [decode_lsImm_of_mask hw hnp, he30, he22]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_self0 hrt, bv32_extract_const_zero, bv32_extract_shift_zero hsz,
      bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, hfrt, hrn_eq, himm_eq, hmk]
  | UnscaledOffset base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inl rfl) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inl rfl) rfl hmk
  | PostIndex base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc
    cases hwb : (Nat.beq rnN 31 || !Nat.beq rtN rnN) with | false => simp [hwb] at henc | true =>
    simp only [hwb] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inr (Or.inl rfl)) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inr hwb) rfl hmk
  | PreIndex base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc
    cases hwb : (Nat.beq rnN 31 || !Nat.beq rtN rnN) with | false => simp [hwb] at henc | true =>
    simp only [hwb] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inr (Or.inr rfl)) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inr hwb) rfl hmk
  | RegOffset base index ext amount =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases hrm : regZR? index with | none => simp [hrn, hrm] at henc | some rmN =>
    simp only [hrn, hrm] at henc
    cases hext : Nat.beq (Nat.land (extendTypeNat ext) 2) 2 with
    | false => rw [hext] at henc; cases henc
    | true =>
    simp only [hext] at henc
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hext_bit : (BitVec.ofNat 3 (extendTypeNat ext)).getLsbD 1 = true := by
      cases ext <;> simp [extendTypeNat] at hext ⊢
    have hbody : ∀ (sBit : Nat), sBit < 2 ^ 1 → (sBit = 0 → amount = 0) →
        (sBit = 1 → sz ≠ 0 ∧ amount = sz) →
        Arm64.decode (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) |||
          (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)) = some inst := by
      intro sBit hs_lt hs0 hs1
      have hw : (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) = 0x38200800#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero (extendTypeNat_lt ext), bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
      have hw38 : (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x38000000#32 := by
        have := congrArg (· &&& 0x3f000000#32) hw; simpa [BitVec.and_assoc] using this
      have he30 : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
          bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
          bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
          bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hsz
      have he22 : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
          bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero hrm_lt,
          bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
          bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hopc
      have hnp1 := bv32_ne_of_extract 0xffe00c00#32 0xf8800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
      have hnp2 := bv32_ne_of_extract 0xffe00c00#32 0xf8a00800#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
      have hna : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) == 0x38200000#32) = false :=
        bv32_mask_ne hw (by decide)
      rw [decode_lsReg_of_mask hw38 hnp1 hnp2 hna]; dsimp only []; rw [he30, he22]
      have hc10 : (BitVec.ofNat 32 0x38200800).extractLsb' 10 2 = 2#2 := by decide
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt, bv32_extract_const_zero, hc10,
        bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
        bv32_getLsbD_const_false, bv32_getLsbD_const_true,
        bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero (extendTypeNat_lt ext), bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext_bit, extendType_ofBits_eq,
        hfrt, hrn_eq, hrm_eq]
      rcases (by omega : sBit = 0 ∨ sBit = 1) with rfl | rfl
      · have ha := hs0 rfl; subst ha
        have hb0 : (BitVec.ofNat 32 (0 <<< 12)).getLsbD 12 = false := by decide
        simpa [hb0] using hmk
      · rcases hs1 rfl with ⟨hsz_ne, ha⟩; subst amount
        have hb1 : (BitVec.ofNat 32 (1 <<< 12)).getLsbD 12 = true := by decide
        have hszb : (sz == 0) = false := beq_false_of_ne hsz_ne
        simpa [hb1, hszb] using hmk
    cases ha0 : Nat.beq amount 0 with
    | true =>
      simp only [ha0] at henc; injection henc with hn; subst hn
      exact hbody 0 (by decide) (fun _ => Nat.eq_of_beq_eq_true ha0) (fun h => by omega)
    | false =>
      simp only [ha0] at henc
      cases has : (!Nat.beq sz 0 && Nat.beq amount sz) with | false => simp [has] at henc | true =>
      simp only [has] at henc; injection henc with hn; subst hn
      refine hbody 1 (by decide) (fun h => by omega) (fun _ => ?_)
      constructor
      · cases h0 : Nat.beq sz 0 with | true => simp [h0] at has | false => exact Nat.ne_of_beq_eq_false h0
      · cases h1 : Nat.beq amount sz with | false => simp [h1] at has | true => exact Nat.eq_of_beq_eq_true h1

private theorem encodeSimdLoadStoreAddr_sound {sz opc scale : Nat} {isLoad : Bool}
    {msz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode} {n : Nat}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hscale : scale ≤ 4)
    (hdecTy : decodeSimdLoadStoreType sz opc = some (isLoad, msz, scale))
    (henc : encodeSimdLoadStoreAddr sz opc scale vt.toFin.val addr = some n) :
    Arm64.decode (BitVec.ofNat 32 n) =
      some (if isLoad then .ldrSimd msz vt addr else .strSimd msz vt addr) := by
  have hvt : vt.toFin.val < 2 ^ 5 := vt.isLt
  have hfvt : BitVec.ofNat 5 vt.toFin.val = vt := bv_ofNat_toFin vt
  cases addr with
  | Offset base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : unsignedImm12? scale off with | none => simp [hrn, himm] at henc | some imm12 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases unsignedImm12_sound hscale himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x3d000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3d000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc,
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_self0 hvt, bv32_extract_const_zero, bv32_extract_shift_zero hsz,
      bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hvt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc, hdecTy, hrn_eq, himm_eq, hfvt]
    cases isLoad <;> rfl
  | UnscaledOffset base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm0 : (0 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (0 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm0, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm0, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm0, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | PostIndex base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm1 : (1 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (1 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm1, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm1, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm1, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | PreIndex base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm3 : (3 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (3 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm3, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm3, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm3, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | RegOffset base index ext amount =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases hrm : regZR? index with | none => simp [hrn, hrm] at henc | some rmN =>
    simp only [hrn, hrm] at henc
    cases hext : Nat.beq (Nat.land (extendTypeNat ext) 2) 2 with
    | false => rw [hext] at henc; cases henc
    | true =>
    simp only [hext] at henc
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hext_bit : (BitVec.ofNat 3 (extendTypeNat ext)).getLsbD 1 = true := by
      cases ext <;> simp [extendTypeNat] at hext ⊢
    have hbody : ∀ (sBit : Nat), sBit < 2 ^ 1 → (sBit = 0 → amount = 0) →
        (sBit = 1 → scale ≠ 0 ∧ amount = scale) →
        Arm64.decode (BitVec.ofNat 32 (0x3c200800 ||| (sz <<< 30) ||| (opc <<< 22) |||
          (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| vt.toFin.val)) =
        some (if isLoad then .ldrSimd msz vt (.RegOffset base index ext amount)
              else .strSimd msz vt (.RegOffset base index ext amount)) := by
      intro sBit hs_lt hs0 hs1
      have hw : (BitVec.ofNat 32 (0x3c200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero (extendTypeNat_lt ext), bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
      rw [decode_lsSimdReg_of_mask hw]
      have hc10 : (BitVec.ofNat 32 0x3c200800).extractLsb' 10 2 = 2#2 := by decide
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero, hc10,
        bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
        bv32_getLsbD_const_false, bv32_getLsbD_const_true,
        bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero (extendTypeNat_lt ext), bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hvt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext_bit, extendType_ofBits_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc, hdecTy, hrn_eq, hrm_eq, hfvt]
      rcases (by omega : sBit = 0 ∨ sBit = 1) with rfl | rfl
      · have ha := hs0 rfl; subst ha
        have hb0 : (BitVec.ofNat 32 (0 <<< 12)).getLsbD 12 = false := by decide
        simp only [hb0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> rfl
      · rcases hs1 rfl with ⟨hsc_ne, ha⟩; subst amount
        have hb1 : (BitVec.ofNat 32 (1 <<< 12)).getLsbD 12 = true := by decide
        have hscb : (scale == 0) = false := beq_false_of_ne hsc_ne
        simp only [hb1, hscb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> rfl
    cases ha0 : Nat.beq amount 0 with
    | true =>
      simp only [ha0] at henc; injection henc with hn; subst hn
      exact hbody 0 (by decide) (fun _ => Nat.eq_of_beq_eq_true ha0) (fun h => by omega)
    | false =>
      simp only [ha0] at henc
      cases has : (!Nat.beq scale 0 && Nat.beq amount scale) with | false => simp [has] at henc | true =>
      simp only [has] at henc; injection henc with hn; subst hn
      refine hbody 1 (by decide) (fun h => by omega) (fun _ => ?_)
      constructor
      · cases h0 : Nat.beq scale 0 with | true => simp [h0] at has | false => exact Nat.ne_of_beq_eq_false h0
      · cases h1 : Nat.beq amount scale with | false => simp [h1] at has | true => exact Nat.eq_of_beq_eq_true h1

private theorem checkLogicalImmOpc_sound {wNat : Nat} {width : RegWidth} {opc : Nat} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64}
    (hopc : opc < 4) (hop_eq : LogicalOp.ofBits (BitVec.ofNat 2 opc) false = op)
    (hmatch : checkLogicalImmOpc wNat width opc rd rn mask = true) :
    Arm64.decode (BitVec.ofNat 32 wNat) = some (.logicalImm width op rd rn mask) := by
  dsimp only [checkLogicalImmOpc] at hmatch
  cases hrd : (match Nat.beq opc 3 with | true => regZR? rd | false => regSP? rd) with
  | none => simp [hrd] at hmatch
  | some rdN =>
  cases hrn : regZR? rn with
  | none => simp [hrd, hrn] at hmatch
  | some rnN =>
  simp only [hrd, hrn] at hmatch
  cases hfix : Nat.beq (Nat.land wNat 0xff8003ff)
      (0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN) with
  | false => rw [hfix] at hmatch; cases hmatch
  | true =>
  rw [hfix] at hmatch
  have hfixEq : (BitVec.ofNat 32 wNat &&& 0xff8003ff#32) =
      BitVec.ofNat 32 (0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN) := by
    have hn := Nat.eq_of_beq_eq_true hfix
    change (wNat &&& 0xff8003ff) = _ at hn
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, ← hn]
  rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
  have hrd_lt : rdN < 2 ^ 5 := by
    cases h3 : Nat.beq opc 3 <;> simp only [h3] at hrd
    · exact (regSP_sound hrd).1
    · exact (regZR_sound hrd).1
  have hw12 : (BitVec.ofNat 32 wNat &&& 0x1f800000#32) = 0x12000000#32 := by
    have hsub : (0x1f800000#32 : BitVec 32) = 0xff8003ff#32 &&& 0x1f800000#32 := by decide
    rw [hsub, ← BitVec.and_assoc, hfixEq]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (by omega : opc < 2 ^ 2),
      bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
  have hsf : (BitVec.ofNat 32 wNat).getLsbD 31 = width.toBool := by
    have := congrArg (fun v => v.getLsbD 31) hfixEq
    simp (discharger := decide) only [BitVec.getLsbD_and, bv32_ofNat_lor, BitVec.getLsbD_or,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (by omega : opc < 2 ^ 2), bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hrd_lt, Bool.and_true, Bool.or_false, Bool.false_or] at this
    exact this
  have hopcE : (BitVec.ofNat 32 wNat).extractLsb' 29 2 = BitVec.ofNat 2 opc := by
    have := congrArg (fun v => v.extractLsb' 29 2) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 29 2 = BitVec.allOnes 2 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hrd_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have hrnE : (BitVec.ofNat 32 wNat).extractLsb' 5 5 = BitVec.ofNat 5 rnN := by
    have := congrArg (fun v => v.extractLsb' 5 5) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 5 5 = BitVec.allOnes 5 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (by omega : opc < 2 ^ 2),
      bv32_extract_zero hrd_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have hrdE : (BitVec.ofNat 32 wNat).extractLsb' 0 5 = BitVec.ofNat 5 rdN := by
    have := congrArg (fun v => v.extractLsb' 0 5) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 0 5 = BitVec.allOnes 5 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (by omega : opc < 2 ^ 2),
      bv32_extract_shift_zero hrn_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have himmN : Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1 = (BitVec.ofNat 32 wNat).getLsbD 22 := by
    simp only [BitVec.getLsbD_ofNat, (by decide : 22 < 32), decide_true, Bool.true_and, Nat.testBit]
    change Nat.beq ((wNat >>> 22) &&& 1) 1 = ((1 &&& (wNat >>> 22)) != 0)
    rw [Nat.and_comm 1 (wNat >>> 22)]
    have hlt2 : (wNat >>> 22) &&& 1 < 2 := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rcases (by omega : ((wNat >>> 22) &&& 1) = 0 ∨ ((wNat >>> 22) &&& 1) = 1) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have himmr : BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63) = (BitVec.ofNat 32 wNat).extractLsb' 16 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      (by omega : 16 + i < 32)]
    change ((wNat >>> 16) &&& 63).testBit i = wNat.testBit (16 + i)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]; simp [hi]
  have himms : BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63) = (BitVec.ofNat 32 wNat).extractLsb' 10 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      (by omega : 10 + i < 32)]
    change ((wNat >>> 10) &&& 63).testBit i = wNat.testBit (10 + i)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]; simp [hi]
  rw [decode_logicalImm_of_mask hw12, hsf, hopcE, hrnE, hrdE, regWidth_ofBool_toBool, hop_eq, hrn_eq]
  rw [← himmN, ← himmr, ← himms]
  have hrd_eq : (if BitVec.ofNat 2 opc == 3#2 then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
    rcases (by omega : opc = 0 ∨ opc = 1 ∨ opc = 2 ∨ opc = 3) with rfl | rfl | rfl | rfl
    · exact (regSP_sound hrd).2
    · exact (regSP_sound hrd).2
    · exact (regSP_sound hrd).2
    · exact (regZR_sound hrd).2
  generalize hNval : Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1 = immN at hmatch ⊢
  generalize hdmVal : decodeBitMasks immN
      (BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63))
      (BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63)) = dm at hmatch ⊢
  cases width with
  | W64 =>
    dsimp only [] at hmatch ⊢
    cases dm with
    | none => cases hmatch
    | some m =>
      have hm_eq : m = mask := by apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true hmatch
      subst hm_eq; rw [hrd_eq]; rfl
  | W32 =>
    dsimp only [] at hmatch ⊢
    cases immN with
    | true => cases hmatch
    | false =>
      cases dm with
      | none => cases hmatch
      | some m =>
        have hm_eq : m = mask := by apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true hmatch
        subst hm_eq; rw [hrd_eq]; rfl

private theorem checkLogicalImmFast_sound {wNat : Nat} {width : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64}
    (h : checkLogicalImmFast wNat width op rd rn mask = true) :
    Arm64.decode (BitVec.ofNat 32 wNat) = some (.logicalImm width op rd rn mask) := by
  cases op with
  | AND  => exact checkLogicalImmOpc_sound (opc := 0) (by decide) rfl h
  | ORR  => exact checkLogicalImmOpc_sound (opc := 1) (by decide) rfl h
  | EOR  => exact checkLogicalImmOpc_sound (opc := 2) (by decide) rfl h
  | ANDS => exact checkLogicalImmOpc_sound (opc := 3) (by decide) rfl h
  | BIC | ORN | EON | BICS => simp [checkLogicalImmFast] at h

private theorem encodePairGpr_sound {opc isLoad scale t1 t2 modeBits imm7 rnN : Nat}
    {rt1 rt2 base : Reg} {off : BitVec 64} {addr : AddrMode} {inst : Instr}
    (hopc : opc = 0 ∨ opc = 1 ∨ opc = 2)
    (hload : isLoad = 0 ∨ isLoad = 1)
    (hscale : scale = if opc == 2 then 3 else 2)
    (hm : modeBits = 1 ∨ modeBits = 2 ∨ modeBits = 3)
    (ht1 : t1 < 2 ^ 5) (hft1 : Reg.fromZRBits (BitVec.ofNat 5 t1) = rt1)
    (ht2 : t2 < 2 ^ 5) (hft2 : Reg.fromZRBits (BitVec.ofNat 5 t2) = rt2)
    (hrn : rnN < 2 ^ 5) (hfrn : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (himm_lt : imm7 < 2 ^ 7) (himm_eq : ((BitVec.ofNat 7 imm7).signExtend 64) <<< scale = off)
    (hwb : modeBits = 2 ∨ (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) = true)
    (hlp : isLoad = 0 ∨ Nat.beq t1 t2 = false)
    (haddr : addr = match modeBits with | 1 => .PostIndex base off | 2 => .Offset base off | _ => .PreIndex base off)
    (hinst : (match opc, (isLoad == 1) with
      | 0, true  => some (.ldp .W32 false rt1 rt2 addr)
      | 0, false => some (.stp .W32 rt1 rt2 addr)
      | 1, true  => some (.ldp .W64 true  rt1 rt2 addr)
      | 2, true  => some (.ldp .W64 false rt1 rt2 addr)
      | 2, false => some (.stp .W64 rt1 rt2 addr)
      | _, _     => none) = some inst) :
    Arm64.decode (BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1)) = some inst := by
  have hopc_lt : opc < 2 ^ 2 := by omega
  have hm_lt : modeBits < 2 ^ 2 := by omega
  have hl_lt : isLoad < 2 ^ 1 := by omega
  have hw : (BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1) &&& 0x3e000000#32) = 0x28000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hm_lt, bv32_and_shift_zero hl_lt,
      bv32_and_shift_zero himm_lt, bv32_and_shift_zero ht2, bv32_and_shift_zero hrn,
      bv32_and_zero ht1, BitVec.or_zero]; rfl
  have hm_ext : ((BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1)).extractLsb' 23 2).toNat = modeBits := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hl_lt,
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
      bv32_extract_zero ht1, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hm_lt
  have hnotNp : ((BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1) &&& 0x7f800000#32) == 0x28000000#32) = false := by
    cases h : (_ == 0x28000000#32)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp h
      have hm23 : (0x7f800000#32 : BitVec 32).extractLsb' 23 2 = BitVec.allOnes 2 := by decide
      have hp23 : ((0x28000000#32 : BitVec 32).extractLsb' 23 2).toNat = 0 := by decide
      have := congrArg (fun v => (v.extractLsb' 23 2).toNat) heq
      rw [BitVec.extractLsb'_and, hm23, BitVec.and_allOnes, hm_ext, hp23] at this
      omega
  rw [decode_pair_of_mask hw hnotNp]; dsimp only []; rw [hm_ext]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 ht1, bv32_extract_const_zero,
    bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hm_lt, bv32_extract_shift_zero hl_lt,
    bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
    bv32_extract_zero ht1, bv32_getLsbD_const_false,
    bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hm_lt,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero ht2, bv32_getLsbD_shift_zero hrn,
    bv32_getLsbD_zero' ht1, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, ← hscale, himm_eq, hfrn, hft1, hft2]
  have hloadB : (BitVec.ofNat 32 (isLoad <<< 22)).getLsbD 22 = (isLoad == 1) := by
    rcases hload with rfl | rfl <;> decide
  rw [hloadB]
  have hlpF : ((isLoad == 1) && (BitVec.ofNat 5 t1 == BitVec.ofNat 5 t2)) = false := by
    rw [bv5_beq_of_nat ht1 ht2]
    rcases hlp with rfl | hne
    · rfl
    · simp [hne]
  have hwbF : ((modeBits == 1 || modeBits == 3) && BitVec.ofNat 5 rnN != 31#5 &&
      (BitVec.ofNat 5 t1 == BitVec.ofNat 5 rnN || BitVec.ofNat 5 t2 == BitVec.ofNat 5 rnN)) = false := by
    rcases hwb with rfl | hwb'
    · rfl
    · have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn (by decide)
      have h2 := bv5_beq_of_nat ht1 hrn
      have h3 := bv5_beq_of_nat ht2 hrn
      change ((modeBits == 1 || modeBits == 3) && (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31) &&
        (BitVec.ofNat 5 t1 == BitVec.ofNat 5 rnN || BitVec.ofNat 5 t2 == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2, h3]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq t1 rnN <;> cases hb3 : Nat.beq t2 rnN <;> simp_all
  rw [hwbF, hlpF]
  rcases hm with rfl | rfl | rfl <;> (subst haddr; simpa using hinst)

private theorem encodePairSimd_sound {opc isLoad scale modeBits imm7 rnN : Nat}
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {base : Reg} {off : BitVec 64} {addr : AddrMode}
    (hopc : (opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4))
    (hload : isLoad = 0 ∨ isLoad = 1)
    (hm : modeBits = 1 ∨ modeBits = 2 ∨ modeBits = 3)
    (hrn : rnN < 2 ^ 5) (hfrn : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (himm_lt : imm7 < 2 ^ 7) (himm_eq : ((BitVec.ofNat 7 imm7).signExtend 64) <<< scale = off)
    (hlp : isLoad = 0 ∨ Nat.beq vt1.toFin.val vt2.toFin.val = false)
    (haddr : addr = match modeBits with | 1 => .PostIndex base off | 2 => .Offset base off | _ => .PreIndex base off) :
    Arm64.decode (BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val)) =
    some (if isLoad == 1 then .ldpSimd sz vt1 vt2 addr else .stpSimd sz vt1 vt2 addr) := by
  have hopc_lt : opc < 2 ^ 2 := by rcases hopc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hm_lt : modeBits < 2 ^ 2 := by omega
  have hl_lt : isLoad < 2 ^ 1 := by omega
  have ht1 : vt1.toFin.val < 2 ^ 5 := vt1.isLt
  have ht2 : vt2.toFin.val < 2 ^ 5 := vt2.isLt
  have hw : (BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val) &&& 0x3e000000#32) = 0x2c000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hm_lt, bv32_and_shift_zero hl_lt,
      bv32_and_shift_zero himm_lt, bv32_and_shift_zero ht2, bv32_and_shift_zero hrn,
      bv32_and_zero ht1, BitVec.or_zero]; rfl
  have hm_ext : ((BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val)).extractLsb' 23 2).toNat = modeBits := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hl_lt,
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
      bv32_extract_zero ht1, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hm_lt
  have hnotNp : ((BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val) &&& 0x3f800000#32) == 0x2c000000#32) = false := by
    cases h : (_ == 0x2c000000#32)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp h
      have hm23 : (0x3f800000#32 : BitVec 32).extractLsb' 23 2 = BitVec.allOnes 2 := by decide
      have hp23 : ((0x2c000000#32 : BitVec 32).extractLsb' 23 2).toNat = 0 := by decide
      have := congrArg (fun v => (v.extractLsb' 23 2).toNat) heq
      rw [BitVec.extractLsb'_and, hm23, BitVec.and_allOnes, hm_ext, hp23] at this
      omega
  rw [decode_pairSimd_of_mask hw hnotNp]; dsimp only []; rw [hm_ext]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 ht1, bv32_extract_const_zero,
    bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hm_lt, bv32_extract_shift_zero hl_lt,
    bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
    bv32_extract_zero ht1, bv32_getLsbD_const_false,
    bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hm_lt,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero ht2, bv32_getLsbD_shift_zero hrn,
    bv32_getLsbD_zero' ht1, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, hfrn, bv_ofNat_toFin]
  have hloadB : (BitVec.ofNat 32 (isLoad <<< 22)).getLsbD 22 = (isLoad == 1) := by
    rcases hload with rfl | rfl <;> decide
  rw [hloadB]
  have hvEq : isLoad = 1 → (vt1 == vt2) = false := by
    intro h1
    rcases hlp with h0 | hne
    · omega
    · have := bv5_beq_of_nat ht1 ht2
      rw [bv_ofNat_toFin, bv_ofNat_toFin] at this; rw [this, hne]
  rcases hopc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hm with rfl | rfl | rfl <;>
  rcases hload with rfl | rfl
  all_goals (subst haddr; first | (simp only [himm_eq]; rfl) | (simp only [himm_eq, hvEq rfl, Bool.false_eq_true, ↓reduceIte]; rfl))

private theorem encodeFastNat_sound_1 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .nop => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .adr _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubImm _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .moveWide _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .bitfield _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .extr _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .b _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | nop => dsimp only [encodeFastNat] at h; injection h with h; subst h; dsimp only []; decide
  | adr page rd offset =>
    cases page with
    | false =>
      dsimp only [encodeFastNat] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases himm : signedImm? 21 0 offset with | none => rw [hrd, himm] at h; cases h | some imm21 =>
      rw [hrd, himm] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hlo_lt : Nat.land imm21 3 < 2 ^ 2 := by
        change (imm21 &&& (2 ^ 2 - 1)) < 4; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hhi_lt : Nat.shiftRight imm21 2 < 2 ^ 19 := by
        change imm21 >>> 2 < 2 ^ 19; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw : (BitVec.ofNat 32 (0x10000000 ||| (boolNat false <<< 31) |||
          (Nat.land imm21 3 <<< 29) ||| (Nat.shiftRight imm21 2 <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x10000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt false), bv32_and_shift_zero hlo_lt,
          bv32_and_shift_zero hhi_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_adr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt false), bv32_extract_shift_zero hlo_lt,
        bv32_extract_shift_zero hhi_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false,
        bv32_getLsbD_shift_zero hlo_lt, bv32_getLsbD_shift_zero hhi_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, hrd_eq, adr_imm21_concat]
      simpa using himm_eq
    | true =>
      dsimp only [encodeFastNat] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases himm : signedImm? 21 12 offset with | none => rw [hrd, himm] at h; cases h | some imm21 =>
      rw [hrd, himm] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hlo_lt : Nat.land imm21 3 < 2 ^ 2 := by
        change (imm21 &&& (2 ^ 2 - 1)) < 4; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hhi_lt : Nat.shiftRight imm21 2 < 2 ^ 19 := by
        change imm21 >>> 2 < 2 ^ 19; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw : (BitVec.ofNat 32 (0x10000000 ||| (boolNat true <<< 31) |||
          (Nat.land imm21 3 <<< 29) ||| (Nat.shiftRight imm21 2 <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x10000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt true), bv32_and_shift_zero hlo_lt,
          bv32_and_shift_zero hhi_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_adr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt true), bv32_extract_shift_zero hlo_lt,
        bv32_extract_shift_zero hhi_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero hlo_lt, bv32_getLsbD_shift_zero hhi_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, hrd_eq, adr_imm21_concat]
      simpa using himm_eq
  | addSubImm width op rd rn imm12 sh =>
    dsimp only [encodeFastNat] at h
    cases hrd : (match op.setsFlags with | true => regZR? rd | false => regSP? rd) with
    | none => simp [hrd] at h
    | some rdN =>
    cases hrn : regSP? rn with | none => simp [hrd, hrn] at h | some rnN =>
    simp only [hrd, hrn] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hrd_lt : rdN < 2 ^ 5 := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd
      · exact (regSP_sound hrd).1
      · exact (regZR_sound hrd).1
    have hrd_eq : (if op.setsFlags then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd ⊢
      · exact (regSP_sound hrd).2
      · exact (regZR_sound hrd).2
    have hw : (BitVec.ofNat 32 (0x11000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (boolNat sh <<< 22) ||| (imm12.toFin.val <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x11000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero (boolNat_lt sh), bv32_and_shift_zero imm12.toFin.isLt,
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero (boolNat_lt sh), bv32_extract_shift_zero imm12.toFin.isLt,
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero (boolNat_lt sh), bv32_getLsbD_shift_zero imm12.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, hrd_eq, hrn_eq, bv_ofNat_toFin]
  | moveWide width op rd imm16 hwAmt =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hmod : Nat.beq (hwAmt % 16) 0 with | false => simp [hrd, hmod] at h | true =>
    simp only [hrd, hmod] at h
    cases hok : (match width with | .W64 => Nat.blt (hwAmt / 16) 4 | .W32 => Nat.blt (hwAmt / 16) 2) with
    | false => simp [hok] at h
    | true =>
      simp only [hok] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      dsimp only []
      generalize hhwDef : hwAmt / 16 = hwBits at hok ⊢
      have hhw_lt : hwBits < 2 ^ 2 := by
        cases width <;> (have := Nat.blt_eq.mp hok; omega)
      have hhw_mul : hwBits * 16 = hwAmt := by
        have hm := Nat.eq_of_beq_eq_true hmod; omega
      have hmw : ∀ (opc : Nat), opc < 2 ^ 2 →
          (match opc with
           | 0 => some (Instr.moveWide width .MOVN rd imm16 hwAmt)
           | 2 => some (Instr.moveWide width .MOVZ rd imm16 hwAmt)
           | 3 => some (Instr.moveWide width .MOVK rd imm16 hwAmt)
           | _ => none) = some (Instr.moveWide width op rd imm16 hwAmt) →
          Arm64.decode (BitVec.ofNat 32 (0x12800000 ||| (sfBit width <<< 31) |||
            (opc <<< 29) ||| (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN)) =
          some (Instr.moveWide width op rd imm16 hwAmt) := by
        intro opc hopc_lt hres
        have hw : (BitVec.ofNat 32 (0x12800000 ||| (sfBit width <<< 31) |||
            (opc <<< 29) ||| (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x12800000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hopc_lt,
            bv32_and_shift_zero hhw_lt, bv32_and_shift_zero imm16.toFin.isLt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
        rw [decode_moveWide_of_mask hw]
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
          bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
          bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hopc_lt,
          bv32_extract_shift_zero hhw_lt, bv32_extract_shift_zero imm16.toFin.isLt, bv32_extract_zero hrd_lt,
          bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
          bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hhw_lt,
          bv32_getLsbD_shift_zero imm16.toFin.isLt, bv32_getLsbD_zero' hrd_lt,
          BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhw_lt, Nat.mod_eq_of_lt hopc_lt,
          regWidth_ofBool_toBool, hrd_eq, bv_ofNat_toFin, hhw_mul]
        have hbad : (!width.toBool && decide (hwBits ≥ 2)) = false := by
          cases width with | W64 => rfl | W32 => have := Nat.blt_eq.mp hok; simp [show ¬(hwBits ≥ 2) by omega]
        rw [hbad]; exact hres
      cases op <;> exact hmw _ (by decide) rfl
  | bitfield width op rd rn immr imms =>
    have hbf : ∀ (w : RegWidth) (opc : Nat), opc < 2 ^ 2 →
        (match opc with | 0 => some (Instr.bitfield w .SBFM rd rn immr imms)
                        | 1 => some (Instr.bitfield w .BFM rd rn immr imms)
                        | 2 => some (Instr.bitfield w .UBFM rd rn immr imms) | _ => none) =
          some (Instr.bitfield w op rd rn immr imms) →
        immr < (match w with | .W64 => 64 | .W32 => 32) →
        imms < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN, regZR? rd = some rdN → regZR? rn = some rnN →
        Arm64.decode (BitVec.ofNat 32 (0x13000000 ||| (sfBit w <<< 31) |||
          (opc <<< 29) ||| (sfBit w <<< 22) ||| (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)) =
        some (Instr.bitfield w op rd rn immr imms) := by
      intro w opc hopc_lt hres hr_lim hs_lim rdN rnN hrd hrn
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      have hr_lt : immr < 2 ^ 6 := by cases w <;> (dsimp only [] at hr_lim; omega)
      have hs_lt : imms < 2 ^ 6 := by cases w <;> (dsimp only [] at hs_lim; omega)
      have hw : (BitVec.ofNat 32 (0x13000000 ||| (sfBit w <<< 31) ||| (opc <<< 29) |||
          (sfBit w <<< 22) ||| (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x13000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero hopc_lt,
          bv32_and_shift_zero hr_lt, bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_bitfield_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero hopc_lt,
        bv32_extract_shift_zero hr_lt, bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_sfBit22_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero hopc_lt,
        bv32_getLsbD_shift_zero hr_lt, bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hopc_lt,
        regWidth_ofBool_toBool, hrd_eq, hrn_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hbad : (!w.toBool && (decide (immr ≥ 32) || decide (imms ≥ 32))) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at hr_lim hs_lim; simp [show ¬(immr ≥ 32) by omega, show ¬(imms ≥ 32) by omega]
      rw [hbad]; exact hres
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.blt immr 32 && Nat.blt imms 32) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      simp only [hrd, hrn] at h; injection h with h; subst h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok
      cases op <;> exact hbf .W32 _ (by decide) rfl hok.1 hok.2 rdN rnN hrd hrn
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.blt immr 64 && Nat.blt imms 64) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      simp only [hrd, hrn] at h; injection h with h; subst h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok
      cases op <;> exact hbf .W64 _ (by decide) rfl hok.1 hok.2 rdN rnN hrd hrn
  | extr width rd rn rm imms =>
    have hextr : ∀ (w : RegWidth), imms < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x13800000 ||| (sfBit w <<< 31) ||| (sfBit w <<< 22) |||
          (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)) = some (Instr.extr w rd rn rm imms) := by
      intro w hs_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have hs_lt : imms < 2 ^ 6 := by cases w <;> (dsimp only [] at hs_lim; omega)
      have hw : (BitVec.ofNat 32 (0x13800000 ||| (sfBit w <<< 31) ||| (sfBit w <<< 22) |||
          (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7f800000#32) = 0x13800000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_extr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero hs_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_sfBit22_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero hs_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt, regWidth_ofBool_toBool,
        hrd_eq, hrn_eq, hrm_eq, bne_self_eq_false]
      have hbad : (!w.toBool && decide (imms ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at hs_lim; simp [show ¬(imms ≥ 32) by omega]
      rw [hbad]; rfl
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imms 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hextr .W32 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imms 64 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hextr .W64 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | b offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 26 2 offset with | none => simp [himm] at h | some imm26 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x14000000 ||| imm26) &&& 0x7c000000#32) = 0x14000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero himm_lt, BitVec.or_zero]; rfl
    rw [decode_branchImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_self0 himm_lt, bv32_extract_const_zero, bv32_getLsbD_const_false,
      bv32_getLsbD_zero' himm_lt, BitVec.zero_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, himm_eq]
  | _ => trivial

private theorem encodeFastNat_sound_2 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .bl _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cbz _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .tbz _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .bCond _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .br _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .blr _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ret _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | bl offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 26 2 offset with | none => simp [himm] at h | some imm26 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x94000000 ||| imm26) &&& 0x7c000000#32) = 0x14000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero himm_lt, BitVec.or_zero]; rfl
    rw [decode_branchImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_self0 himm_lt, bv32_extract_const_zero, bv32_getLsbD_const_true,
      bv32_getLsbD_zero' himm_lt, BitVec.zero_or, Bool.or_false, ↓reduceIte, himm_eq]
  | cbz width isNonZero rt offset =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    cases himm : signedImm? 19 2 offset with | none => simp [hrt, himm] at h | some imm19 =>
    simp only [hrt, himm] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x34000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
        (imm19 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x34000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isNonZero),
        bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_cbz_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isNonZero),
      bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, hrt_eq, himm_eq]
  | tbz width isNonZero rt bitPos offset =>
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt bitPos 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrt : regZR? rt with | none => rw [hrt] at h; cases h | some rtN =>
      cases himm : signedImm? 14 2 offset with | none => rw [hrt, himm] at h; cases h | some imm14 =>
      simp only [hrt, himm] at h; injection h with h; subst h
      rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hb40_lt : Nat.land bitPos 31 < 2 ^ 5 := by
        change (bitPos &&& (2 ^ 5 - 1)) < 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hw : (BitVec.ofNat 32 (0x36000000 ||| (sfBit .W32 <<< 31) ||| (boolNat isNonZero <<< 24) |||
          (Nat.land bitPos 31 <<< 19) ||| (imm14 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x36000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt .W32), bv32_and_shift_zero (boolNat_lt isNonZero),
          bv32_and_shift_zero hb40_lt, bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
      rw [decode_tbz_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt .W32), bv32_extract_shift_zero (boolNat_lt isNonZero),
        bv32_extract_shift_zero hb40_lt, bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero (sfBit_lt .W32), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
        bv32_getLsbD_shift_zero hb40_lt, bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb40_lt, hrt_eq, himm_eq]
      have hbp : 0 + Nat.land bitPos 31 = bitPos := by
        change 0 + (bitPos &&& (2 ^ 5 - 1)) = bitPos
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.blt_eq.mp hok)
      simpa using congrArg (fun bp => some (Instr.tbz .W32 isNonZero rt bp offset)) hbp
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.ble 32 bitPos && Nat.blt bitPos 64) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrt : regZR? rt with | none => rw [hrt] at h; cases h | some rtN =>
      cases himm : signedImm? 14 2 offset with | none => rw [hrt, himm] at h; cases h | some imm14 =>
      simp only [hrt, himm] at h; injection h with h; subst h
      rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hb40_lt : Nat.land bitPos 31 < 2 ^ 5 := by
        change (bitPos &&& (2 ^ 5 - 1)) < 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hw : (BitVec.ofNat 32 (0x36000000 ||| (sfBit .W64 <<< 31) ||| (boolNat isNonZero <<< 24) |||
          (Nat.land bitPos 31 <<< 19) ||| (imm14 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x36000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt .W64), bv32_and_shift_zero (boolNat_lt isNonZero),
          bv32_and_shift_zero hb40_lt, bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
      rw [decode_tbz_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt .W64), bv32_extract_shift_zero (boolNat_lt isNonZero),
        bv32_extract_shift_zero hb40_lt, bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero (sfBit_lt .W64), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
        bv32_getLsbD_shift_zero hb40_lt, bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb40_lt, hrt_eq, himm_eq]
      have hbp : 32 + Nat.land bitPos 31 = bitPos := by
        change 32 + (bitPos &&& (2 ^ 5 - 1)) = bitPos
        rw [Nat.and_two_pow_sub_one_eq_mod]
        cases h1 : Nat.ble 32 bitPos <;> cases h2 : Nat.blt bitPos 64 <;> simp_all <;> omega
      simp only [RegWidth.toBool, ↓reduceIte]; exact congrArg (fun bp => some (Instr.tbz .W64 isNonZero rt bp offset)) hbp
  | bCond cond offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 19 2 offset with | none => simp [himm] at h | some imm19 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x54000000 ||| (imm19 <<< 5) ||| condCodeNat cond) &&& 0xff000010#32) = 0x54000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero himm_lt, bv32_and_zero (condCodeNat_lt cond), BitVec.or_zero]; rfl
    rw [decode_bCond_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 (condCodeNat_lt cond), bv32_extract_const_zero,
      bv32_extract_shift_zero himm_lt, bv32_extract_zero (condCodeNat_lt cond),
      BitVec.or_zero, BitVec.zero_or, condCode_ofBits_eq, himm_eq]
  | br rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd61f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | blr rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd63f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    have hc21 : (BitVec.ofNat 32 0xd63f0000).extractLsb' 21 2 = 1#2 := by decide
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, hc21, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | ret rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd65f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    have hc21 : (BitVec.ofNat 32 0xd65f0000).extractLsb' 21 2 = 2#2 := by decide
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, hc21, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | _ => trivial

private theorem encodeFastNat_sound_3 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .logicalShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubExt _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubCarry _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condCompareReg _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condCompareImm _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condSelect _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | logicalShift width op rd rn rm shift imm6 =>
    have hls : ∀ (w : RegWidth), imm6 < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x0a000000 ||| (sfBit w <<< 31) ||| (logicalOpOpc op <<< 29) |||
          (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
          (rnN <<< 5) ||| rdN)) = some (Instr.logicalShift w op rd rn rm shift imm6) := by
      intro w himm_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have himm_lt : imm6 < 2 ^ 6 := by cases w <;> (dsimp only [] at himm_lim; omega)
      have hw : (BitVec.ofNat 32 (0x0a000000 ||| (sfBit w <<< 31) ||| (logicalOpOpc op <<< 29) |||
          (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
          (rnN <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x0a000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero (logicalOpOpc_lt op),
          bv32_and_shift_zero (shiftTypeNat_lt shift), bv32_and_shift_zero (logicalOpN_lt op),
          bv32_and_shift_zero hrm_lt, bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_logicalShift_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero (logicalOpOpc_lt op),
        bv32_extract_shift_zero (shiftTypeNat_lt shift), bv32_extract_shift_zero (logicalOpN_lt op),
        bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero (logicalOpOpc_lt op),
        bv32_getLsbD_shift_zero (shiftTypeNat_lt shift), bv32_getLsbD_shift_zero (logicalOpN_lt op),
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero himm_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, regWidth_ofBool_toBool,
        logicalOp_ofBits_eq, shiftType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
      have hbad : (!w.toBool && decide (imm6 ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at himm_lim; simp [show ¬(imm6 ≥ 32) by omega]
      rw [hbad]; rfl
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imm6 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hls .W32 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imm6 64 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hls .W64 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | addSubShift width op rd rn rm shift imm6 =>
    have has : ∀ (w : RegWidth) (sh : ShiftType), sh ≠ .ROR → imm6 < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x0b000000 ||| (sfBit w <<< 31) ||| (addSubOpBits op <<< 29) |||
          (shiftTypeNat sh <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN)) =
        some (Instr.addSubShift w op rd rn rm sh imm6) := by
      intro w sh hne himm_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have himm_lt : imm6 < 2 ^ 6 := by cases w <;> (dsimp only [] at himm_lim; omega)
      have hw : (BitVec.ofNat 32 (0x0b000000 ||| (sfBit w <<< 31) ||| (addSubOpBits op <<< 29) |||
          (shiftTypeNat sh <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f200000#32) = 0x0b000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero (addSubOpBits_lt op),
          bv32_and_shift_zero (shiftTypeNat_lt sh), bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_addSubShift_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero (addSubOpBits_lt op),
        bv32_extract_shift_zero (shiftTypeNat_lt sh), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
        bv32_getLsbD_shift_zero (shiftTypeNat_lt sh), bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, regWidth_ofBool_toBool,
        addSubOp_ofBits_eq, shiftType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
      have hsh : (BitVec.ofNat 2 (shiftTypeNat sh) == 3#2) = false := by
        cases sh <;> simp_all [shiftTypeNat]
      have hbad : (!w.toBool && decide (imm6 ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at himm_lim; simp [show ¬(imm6 ≥ 32) by omega]
      rw [hsh, hbad]; rfl
    cases shift with
    | ROR => cases h
    | LSL | LSR | ASR =>
      cases width with
      | W32 =>
        dsimp only [encodeFastNat] at h
        cases hok : Nat.blt imm6 32 with | false => rw [hok] at h; cases h | true =>
        rw [hok] at h
        cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
        cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
        cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
        simp only [hrd, hrn, hrm] at h; injection h with h; subst h
        exact has .W32 _ (by decide) (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
      | W64 =>
        dsimp only [encodeFastNat] at h
        cases hok : Nat.blt imm6 64 with | false => rw [hok] at h; cases h | true =>
        rw [hok] at h
        cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
        cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
        cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
        simp only [hrd, hrn, hrm] at h; injection h with h; subst h
        exact has .W64 _ (by decide) (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | addSubExt width op rd rn rm ext imm3 =>
    dsimp only [encodeFastNat] at h
    cases hok : Nat.ble imm3 4 with | false => simp [hok] at h | true =>
    cases hrd : (match op.setsFlags with | true => regZR? rd | false => regSP? rd) with
    | none => simp [hok, hrd] at h | some rdN =>
    cases hrn : regSP? rn with | none => simp [hok, hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hok, hrd, hrn, hrm] at h | some rmN =>
    simp only [hok, hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have himm_le : imm3 ≤ 4 := Nat.ble_eq.mp hok
    have himm_lt : imm3 < 2 ^ 3 := by omega
    have hrd_lt : rdN < 2 ^ 5 := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd
      · exact (regSP_sound hrd).1
      · exact (regZR_sound hrd).1
    have hrd_eq : (if op.setsFlags then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd ⊢
      · exact (regSP_sound hrd).2
      · exact (regZR_sound hrd).2
    have hw : (BitVec.ofNat 32 (0x0b200000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (imm3 <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1fe00000#32) = 0x0b200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (extendTypeNat_lt ext),
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubExt_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (extendTypeNat_lt ext),
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (extendTypeNat_lt ext),
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, show ¬(imm3 > 4) by omega, ↓reduceIte,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, extendType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | addSubCarry width op rd rn rm =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x1a000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (rmN <<< 16) ||| (rnN <<< 5) ||| rdN) &&& 0x1fe0fc00#32) = 0x1a000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubCarry_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | condCompareReg width isSub rn rm nzcv cond =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrn, hrm] at h | some rmN =>
    simp only [hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x3a400000 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
        (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val) &&& 0x3fe00410#32) = 0x3a400000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isSub),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero hrn_lt, bv32_and_zero nzcv.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_condCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 nzcv.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isSub),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero nzcv.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isSub),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' nzcv.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      regWidth_ofBool_toBool, condCode_ofBits_eq, hrn_eq, hrm_eq, bv_ofNat_toFin]
  | condCompareImm width isSub rn imm5 nzcv cond =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0x3a400800 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
        (imm5.toFin.val <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val) &&& 0x3fe00410#32) = 0x3a400000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isSub),
        bv32_and_shift_zero imm5.toFin.isLt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero hrn_lt, bv32_and_zero nzcv.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_condCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 nzcv.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isSub),
      bv32_extract_shift_zero imm5.toFin.isLt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero nzcv.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isSub),
      bv32_getLsbD_shift_zero imm5.toFin.isLt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' nzcv.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, ↓reduceIte,
      regWidth_ofBool_toBool, condCode_ofBits_eq, hrn_eq, bv_ofNat_toFin]
  | condSelect width op rd rn rm cond =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x1a800000 ||| (sfBit width <<< 31) ||| (condSelectOpBit op <<< 30) |||
        (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (condSelectO2Bit op <<< 10) |||
        (rnN <<< 5) ||| rdN) &&& 0x3fe00800#32) = 0x1a800000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (condSelectOpBit_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero (condSelectO2Bit_lt op), bv32_and_shift_zero hrn_lt,
        bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_condSelect_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (condSelectOpBit_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero (condSelectO2Bit_lt op), bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (condSelectOpBit_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero (condSelectO2Bit_lt op), bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, condSelectOp_ofBits_eq, condCode_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | _ => trivial

private theorem encodeFastNat_sound_4 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .dataProc1 _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dataProc2 _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dataProc3 _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldp _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .stp _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldr _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .str _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | dataProc1 width op rd rn =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    simp only [hrd, hrn] at h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hbody : ∀ opc : Nat, opc < 2 ^ 6 →
        (match opc with
         | 0 => some (Instr.dataProc1 width .RBIT rd rn)
         | 1 => some (Instr.dataProc1 width .REV16 rd rn)
         | 2 => if width.toBool then some (Instr.dataProc1 .W64 .REV32 rd rn) else some (Instr.dataProc1 .W32 .REV rd rn)
         | 3 => if width.toBool then some (Instr.dataProc1 .W64 .REV rd rn) else none
         | 4 => some (Instr.dataProc1 width .CLZ rd rn)
         | 5 => some (Instr.dataProc1 width .CLS rd rn)
         | _ => none) = some (Instr.dataProc1 width op rd rn) →
        Arm64.decode (BitVec.ofNat 32 (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)) =
          some (Instr.dataProc1 width op rd rn) := by
      intro opc hopc hres
      have hw : (BitVec.ofNat 32 (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7fff0000#32) = 0x5ac00000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hopc,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_dataProc1_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hopc,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc, regWidth_ofBool_toBool, hrd_eq, hrn_eq]
      exact hres
    cases width <;> cases op <;> (try cases h) <;>
    exact hbody _ (by decide) rfl
  | dataProc2 width op rd rn rm =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hdp2 : ∀ (opc : Nat), opc < 2 ^ 4 →
        (match opc with
         | 2  => some (Instr.dataProc2 width .UDIV rd rn rm)
         | 3  => some (Instr.dataProc2 width .SDIV rd rn rm)
         | 8  => some (Instr.dataProc2 width .LSLV rd rn rm)
         | 9  => some (Instr.dataProc2 width .LSRV rd rn rm)
         | 10 => some (Instr.dataProc2 width .ASRV rd rn rm)
         | 11 => some (Instr.dataProc2 width .RORV rd rn rm)
         | _  => none) = some (Instr.dataProc2 width op rd rn rm) →
        Arm64.decode (BitVec.ofNat 32 (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) |||
          (opc <<< 10) ||| (rnN <<< 5) ||| rdN)) = some (Instr.dataProc2 width op rd rn rm) := by
      intro opc hopc_lt hres
      have hopc_lt6 : opc < 2 ^ 6 := by omega
      have hw : (BitVec.ofNat 32 (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) |||
          (opc <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7fe04000#32) = 0x1ac00000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_dataProc2_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero hopc_lt6, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hopc_lt6,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt6, regWidth_ofBool_toBool, hrd_eq, hrn_eq, hrm_eq]
      exact hres
    cases op <;> exact hdp2 _ (by decide) rfl
  | dataProc3 width op rd rn rm ra =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    cases hra : regZR? ra with | none => simp [hrd, hrn, hrm, hra] at h | some raN =>
    simp only [hrd, hrn, hrm, hra] at h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    rcases regZR_sound hra with ⟨hra_lt, hra_eq⟩
    have hstep : ∀ (base : Nat) (sfVal : Bool) (op31 : Nat) (o0Val : Bool),
        (BitVec.ofNat 32 base &&& 0x7f000000#32) = 0x1b000000#32 →
        (BitVec.ofNat 32 base).getLsbD 31 = sfVal →
        ((BitVec.ofNat 32 base).extractLsb' 21 3).toNat = op31 →
        (BitVec.ofNat 32 base).getLsbD 15 = o0Val →
        (BitVec.ofNat 32 base).extractLsb' 16 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 10 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 5 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 0 5 = 0#5 →
        Arm64.decode (BitVec.ofNat 32 (base ||| ((rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN))) =
          match sfVal, op31, o0Val with
          | _, 0, false    => some (.dataProc3 (RegWidth.ofBool sfVal) .MADD rd rn rm ra)
          | _, 0, true     => some (.dataProc3 (RegWidth.ofBool sfVal) .MSUB rd rn rm ra)
          | true, 1, false => some (.dataProc3 .W64 .SMADDL rd rn rm ra)
          | true, 1, true  => some (.dataProc3 .W64 .SMSUBL rd rn rm ra)
          | true, 2, false => if BitVec.ofNat 5 raN == 0b11111#5 then some (.dataProc3 .W64 .SMULH rd rn rm .xzr) else none
          | true, 5, false => some (.dataProc3 .W64 .UMADDL rd rn rm ra)
          | true, 5, true  => some (.dataProc3 .W64 .UMSUBL rd rn rm ra)
          | true, 6, false => if BitVec.ofNat 5 raN == 0b11111#5 then some (.dataProc3 .W64 .UMULH rd rn rm .xzr) else none
          | _, _, _        => none := by
      intro base sfVal op31 o0Val hbm hsf hop31 ho0 hb16 hb10 hb5 hb0
      have hw : (BitVec.ofNat 32 (base ||| ((rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN)) &&& 0x7f000000#32) = 0x1b000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hra_lt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero hrd_lt, BitVec.or_zero, hbm]
      rw [decode_dataProc3_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, hb16, hb10, hb5, hb0,
        bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero hra_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hra_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, hsf, hop31, ho0, hrd_eq, hrn_eq, hrm_eq, hra_eq]
    cases width <;> cases op <;> (try cases h)
    · exact hstep _ false 0 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ false 0 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  0 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  0 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  1 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  1 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  5 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  5 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [] at h
      cases h31 : Nat.beq raN 31 with | false => simp [h31] at h | true =>
      simp only [h31] at h; injection h with h; subst h
      have h31' : raN = 31 := Nat.eq_of_beq_eq_true h31; subst h31'
      have hra_xzr : ra = .xzr := by rw [← hra_eq]; rfl
      subst hra_xzr
      exact hstep _ true 2 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [] at h
      cases h31 : Nat.beq raN 31 with | false => simp [h31] at h | true =>
      simp only [h31] at h; injection h with h; subst h
      have h31' : raN = 31 := Nat.eq_of_beq_eq_true h31; subst h31'
      have hra_xzr : ra = .xzr := by rw [← hra_eq]; rfl
      subst hra_xzr
      exact hstep _ true 6 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | ldp width signed rt1 rt2 addr =>
    dsimp only [encodeFastNat] at h
    cases ht1 : regZR? rt1 with | none => simp [ht1] at h | some t1 =>
    cases ht2 : regZR? rt2 with | none => simp [ht1, ht2] at h | some t2 =>
    simp only [ht1, ht2] at h
    cases hne : Nat.beq t1 t2 with | true => simp [hne] at h | false =>
    simp only [hne] at h
    rcases regZR_sound ht1 with ⟨ht1_lt, ht1_eq⟩
    rcases regZR_sound ht2 with ⟨ht2_lt, ht2_eq⟩
    have hgo : ∀ opc scale, (opc = 0 ∨ opc = 1 ∨ opc = 2) → scale = (if opc == 2 then 3 else 2) →
        (match opc, (1 == 1) with
         | 0, true  => some (Instr.ldp .W32 false rt1 rt2 addr)
         | 0, false => some (Instr.stp .W32 rt1 rt2 addr)
         | 1, true  => some (Instr.ldp .W64 true  rt1 rt2 addr)
         | 2, true  => some (Instr.ldp .W64 false rt1 rt2 addr)
         | 2, false => some (Instr.stp .W64 rt1 rt2 addr)
         | _, _     => none) = some (Instr.ldp width signed rt1 rt2 addr) →
        (match addr with
         | .PostIndex base _ | .PreIndex base _ =>
             match regSP? base with
             | some rn =>
                 match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                 | true => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                 | false => none
             | none => none
         | .Offset _ _ => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
         | _ => none) = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.ldp width signed rt1 rt2 addr) := by
      intro opc scale hopc hsc hres he
      have hfit7 : 7 + scale ≤ 40 := by rcases hopc with rfl | rfl | rfl <;> rw [hsc] <;> decide
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inr (Or.inl rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) (Or.inr hne) rfl hres
      | PostIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inl rfl)
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inr hne) rfl hres
      | PreIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inr (Or.inr rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inr hne) rfl hres
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases width <;> cases signed
    · exact hgo 0 2 (Or.inl rfl) rfl rfl h
    · cases h
    · exact hgo 2 3 (Or.inr (Or.inr rfl)) rfl rfl h
    · exact hgo 1 2 (Or.inr (Or.inl rfl)) rfl rfl h
  | stp width rt1 rt2 addr =>
    dsimp only [encodeFastNat] at h
    cases ht1 : regZR? rt1 with | none => simp [ht1] at h | some t1 =>
    cases ht2 : regZR? rt2 with | none => simp [ht1, ht2] at h | some t2 =>
    simp only [ht1, ht2] at h
    rcases regZR_sound ht1 with ⟨ht1_lt, ht1_eq⟩
    rcases regZR_sound ht2 with ⟨ht2_lt, ht2_eq⟩
    have hgo : ∀ opc scale, (opc = 0 ∨ opc = 1 ∨ opc = 2) → scale = (if opc == 2 then 3 else 2) →
        (match opc, (0 == 1) with
         | 0, true  => some (Instr.ldp .W32 false rt1 rt2 addr)
         | 0, false => some (Instr.stp .W32 rt1 rt2 addr)
         | 1, true  => some (Instr.ldp .W64 true  rt1 rt2 addr)
         | 2, true  => some (Instr.ldp .W64 false rt1 rt2 addr)
         | 2, false => some (Instr.stp .W64 rt1 rt2 addr)
         | _, _     => none) = some (Instr.stp width rt1 rt2 addr) →
        (match addr with
         | .PostIndex base _ | .PreIndex base _ =>
             match regSP? base with
             | some rn =>
                 match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                 | true => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
                 | false => none
             | none => none
         | .Offset _ _ => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
         | _ => none) = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.stp width rt1 rt2 addr) := by
      intro opc scale hopc hsc hres he
      have hfit7 : 7 + scale ≤ 40 := by rcases hopc with rfl | rfl | rfl <;> rw [hsc] <;> decide
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inr (Or.inl rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) (Or.inl rfl) rfl hres
      | PostIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inl rfl)
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inl rfl) rfl hres
      | PreIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inr (Or.inr rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inl rfl) rfl hres
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases width
    · exact hgo 0 2 (Or.inl rfl) rfl rfl h
    · exact hgo 2 3 (Or.inr (Or.inr rfl)) rfl rfl h
  | ldr width memWidth signed rt addr =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    cases width <;> cases memWidth <;> cases signed <;> (try cases h) <;>
    exact encodeLoadStoreAddr_sound (by decide) (by decide) (by decide) hrt_lt hrt_eq rfl h
  | str memWidth rt addr =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    cases memWidth <;> (dsimp only [] at h; exact encodeLoadStoreAddr_sound (by decide) (by decide) (by decide) hrt_lt hrt_eq rfl h)
  | _ => trivial

private theorem encodeFastNat_sound_5 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .ldpSimd _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .stpSimd _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldrSimd _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .strSimd _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fmovGprVec _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdImmShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdInsDup _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [encodeFastNat] at h
    cases hne : Nat.beq vt1.toFin.val vt2.toFin.val with | true => rw [hne] at h; cases h | false =>
    rw [hne] at h
    have hgo : ∀ opc scale,
        ((opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4)) →
        encodePairAddr 0x2c000000 opc 1 scale vt1.toFin.val vt2.toFin.val addr = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.ldpSimd sz vt1 vt2 addr) := by
      intro opc scale hopc he
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inr (Or.inl rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | PostIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inl rfl) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | PreIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inr (Or.inr rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases sz with
    | B8 | H16 => cases h
    | S32  => exact hgo 0 2 (Or.inl ⟨rfl, rfl, rfl⟩) h
    | D64  => exact hgo 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
    | Q128 => exact hgo 2 4 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [encodeFastNat] at h
    have hgo : ∀ opc scale,
        ((opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4)) →
        encodePairAddr 0x2c000000 opc 0 scale vt1.toFin.val vt2.toFin.val addr = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.stpSimd sz vt1 vt2 addr) := by
      intro opc scale hopc he
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inr (Or.inl rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | PostIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inl rfl) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | PreIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inr (Or.inr rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases sz with
    | B8 | H16 => cases h
    | S32  => exact hgo 0 2 (Or.inl ⟨rfl, rfl, rfl⟩) h
    | D64  => exact hgo 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
    | Q128 => exact hgo 2 4 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
  | ldrSimd sz vt addr =>
    dsimp only [encodeFastNat] at h
    cases sz <;> exact encodeSimdLoadStoreAddr_sound (by decide) (by decide) (by decide) rfl h
  | strSimd sz vt addr =>
    dsimp only [encodeFastNat] at h
    cases sz <;> exact encodeSimdLoadStoreAddr_sound (by decide) (by decide) (by decide) rfl h
  | fmovGprVec sfBit ftype rmode opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e200000 ||| (boolNat sfBit <<< 31) ||| (ftype.toFin.val <<< 22) |||
        (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x7f20fc00#32) = 0x1e200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt sfBit), bv32_and_shift_zero ftype.toFin.isLt,
        bv32_and_shift_zero rmode.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fmovGprVec_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt sfBit), bv32_extract_shift_zero ftype.toFin.isLt,
      bv32_extract_shift_zero rmode.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero ftype.toFin.isLt, bv32_getLsbD_shift_zero rmode.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdImmShift q op immh immb opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0f000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
        (immh.toFin.val <<< 19) ||| (immb.toFin.val <<< 16) ||| (opcode.toFin.val <<< 11) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f800400#32) = 0x0f000400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt op),
        bv32_and_shift_zero immh.toFin.isLt, bv32_and_shift_zero immb.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdImmShift_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt op),
      bv32_extract_shift_zero immh.toFin.isLt, bv32_extract_shift_zero immb.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt op),
      bv32_getLsbD_shift_zero immh.toFin.isLt, bv32_getLsbD_shift_zero immb.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
        (imm5.toFin.val <<< 16) ||| (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9fe08400#32) = 0x0e000400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt op),
        bv32_and_shift_zero imm5.toFin.isLt, bv32_and_shift_zero imm4.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdInsDup_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt op),
      bv32_extract_shift_zero imm5.toFin.isLt, bv32_extract_shift_zero imm4.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt op),
      bv32_getLsbD_shift_zero imm5.toFin.isLt, bv32_getLsbD_shift_zero imm4.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

private theorem encodeFastNat_sound_6 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .simdThreeSame _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdTwoRegMisc _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdPermute _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdExt _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e200400 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 11) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f200400#32) = 0x0e200400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdThreeSame_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdTwoRegMisc q u size opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e200800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f3e0c00#32) = 0x0e200800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdTwoRegMisc_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero opcode.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdPermute q size rm opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e000800 ||| (boolNat q <<< 30) ||| (size.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbf208c00#32) = 0x0e000800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero size.toFin.isLt,
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdPermute_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero size.toFin.isLt,
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdExt q rm imm4 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x2e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbfe08400#32) = 0x2e000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero imm4.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdExt_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero imm4.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero imm4.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

private theorem memWidth_ofBits_eq (sz : MemWidth) :
    MemWidth.ofBits (BitVec.ofNat 2 (memWidthNat sz)) = sz := by cases sz <;> decide

private theorem memWidthNat_lt (sz : MemWidth) : memWidthNat sz < 2 ^ 2 := by cases sz <;> decide

private theorem atomicOpBits_lt (op : AtomicOp) : atomicOpBits op < 2 ^ 3 := by cases op <;> decide

private theorem atomicOpIsSwp_lt (op : AtomicOp) : atomicOpIsSwp op < 2 ^ 1 := by cases op <;> decide

private theorem aesOpNat_lt (op : AesOp) : aesOpNat op < 2 ^ 2 := by cases op <;> decide

private theorem aesOp_ofBits_eq (op : AesOp) :
    AesOp.ofBits (BitVec.ofNat 2 (aesOpNat op)) = op := by cases op <;> decide

private theorem decode_ldarStlr_of_mask {w : BitVec 32} (hw : (w &&& 0x3fbffc00#32) = 0x089ffc00#32) :
    Arm64.decode w = some (.ldarStlr (MemWidth.ofBits (w.extractLsb' 30 2)) (w.getLsbD 22)
      (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_ldxr_of_mask {w : BitVec 32} (hw : (w &&& 0x3fff7c00#32) = 0x085f7c00#32) :
    Arm64.decode w = some (.ldxr (MemWidth.ofBits (w.extractLsb' 30 2)) (w.getLsbD 15)
      (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_stxr_of_mask {w : BitVec 32} (hw : (w &&& 0x3fe07c00#32) = 0x08007c00#32) :
    Arm64.decode w =
      let rsBits := w.extractLsb' 16 5
      let rnBits := w.extractLsb' 5 5
      let rtBits := w.extractLsb' 0 5
      if rsBits == rtBits || (rsBits == rnBits && rnBits != 31#5) then none
      else some (.stxr (MemWidth.ofBits (w.extractLsb' 30 2)) (w.getLsbD 15)
        (Reg.fromZRBits rsBits) (Reg.fromSPBits rnBits) (Reg.fromZRBits rtBits)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cas_of_mask {w : BitVec 32} (hw : (w &&& 0x3fa07c00#32) = 0x08a07c00#32) :
    Arm64.decode w = some (.cas (MemWidth.ofBits (w.extractLsb' 30 2)) (w.getLsbD 22) (w.getLsbD 15)
      (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromSPBits (w.extractLsb' 5 5))
      (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lse_of_mask {w : BitVec 32} (hw : (w &&& 0x3f200c00#32) = 0x38200000#32) :
    Arm64.decode w =
      let sz := MemWidth.ofBits (w.extractLsb' 30 2)
      let acq := w.getLsbD 23
      let rel := w.getLsbD 22
      let rsBits := w.extractLsb' 16 5
      let o3 := w.getLsbD 15
      let opc := w.extractLsb' 12 3
      let rn := Reg.fromSPBits (w.extractLsb' 5 5)
      let rt := Reg.fromZRBits (w.extractLsb' 0 5)
      if !o3 then some (.atomicRmw (AtomicOp.ofBits opc) sz acq rel (Reg.fromZRBits rsBits) rn rt)
      else if opc == 0#3 then some (.atomicRmw .SWP sz acq rel (Reg.fromZRBits rsBits) rn rt)
      else if opc == 4#3 && acq && !rel && rsBits == 31#5 then some (.ldapr sz rn rt)
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_sysReg_of_mask {w : BitVec 32} (hw : (w &&& 0xffd00000#32) = 0xd5100000#32) :
    Arm64.decode w = some (.sysReg (w.getLsbD 21) (w.extractLsb' 5 15)
      (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_barrier_of_mask {w : BitVec 32} (hw : (w &&& 0xfffff01f#32) = 0xd503301f#32) :
    Arm64.decode w =
      let crm : BitVec 4 := w.extractLsb' 8 4
      let op2 : BitVec 3 := w.extractLsb' 5 3
      if op2 == 2#3 || op2 == 4#3 || op2 == 5#3 || op2 == 6#3 then some (.barrier crm op2)
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_hint_of_mask {w : BitVec 32} (hw : (w &&& 0xfffff01f#32) = 0xd503201f#32)
    (hne : (w == 0xd503201f#32) = false) :
    Arm64.decode w = some (.hint (w.extractLsb' 5 7)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_mask_ne hw, bv32_mask_eq hw, hne,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_msrDitImm_of_mask {w : BitVec 32} (hw : (w &&& 0xfffff0ff#32) = 0xd503405f#32) :
    Arm64.decode w = some (.msrDitImm (w.extractLsb' 8 4)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dcZva_of_mask {w : BitVec 32} (hw : (w &&& 0xffffffe0#32) = 0xd50b7420#32) :
    Arm64.decode w = some (.dcZva (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dcCvau_of_mask {w : BitVec 32} (hw : (w &&& 0xffffffe0#32) = 0xd50b7b20#32) :
    Arm64.decode w = some (.dcCvau (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_icIvau_of_mask {w : BitVec 32} (hw : (w &&& 0xffffffe0#32) = 0xd50b7520#32) :
    Arm64.decode w = some (.icIvau (Reg.fromZRBits (w.extractLsb' 0 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_ldrLit_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x18000000#32) :
    Arm64.decode w =
      let opc := (w.extractLsb' 30 2).toNat
      let offset : BitVec 64 := ((w.extractLsb' 5 19).signExtend 64) <<< 2
      let rt := Reg.fromZRBits (w.extractLsb' 0 5)
      match opc with
      | 0 => some (.ldrLit .W32 false rt offset)
      | 1 => some (.ldrLit .W64 false rt offset)
      | 2 => some (.ldrLit .W64 true  rt offset)
      | _ => some (.prfmLit (w.extractLsb' 0 5) offset) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_ldrSimdLit_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x1c000000#32) :
    Arm64.decode w =
      let offset : BitVec 64 := ((w.extractLsb' 5 19).signExtend 64) <<< 2
      let vt := w.extractLsb' 0 5
      match (w.extractLsb' 30 2).toNat with
      | 0 => some (.ldrSimdLit .S32 vt offset)
      | 1 => some (.ldrSimdLit .D64 vt offset)
      | 2 => some (.ldrSimdLit .Q128 vt offset)
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdAcrossLanes_of_mask {w : BitVec 32} (hw : (w &&& 0x9f3e0c00#32) = 0x0e300800#32) :
    Arm64.decode w = some (.simdAcrossLanes (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 12 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdTbl_of_mask {w : BitVec 32} (hw : (w &&& 0xbfe08c00#32) = 0x0e000000#32) :
    Arm64.decode w = some (.simdTbl (w.getLsbD 30) (w.extractLsb' 16 5) (w.extractLsb' 13 2)
      (w.getLsbD 12) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdDupScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xffe0fc00#32) = 0x5e000400#32) :
    Arm64.decode w =
      let imm5 := w.extractLsb' 16 5
      if imm5.extractLsb' 0 4 != 0#4 then
        some (.simdDupScalar imm5 (w.extractLsb' 5 5) (w.extractLsb' 0 5))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdPmull_of_mask {w : BitVec 32} (hw : (w &&& 0xbf20fc00#32) = 0x0e20e000#32) :
    Arm64.decode w =
      let size := w.extractLsb' 22 2
      if size == 0#2 || size == 3#2 then
        some (.simdPmull (w.getLsbD 30) (size == 3#2) (w.extractLsb' 16 5)
          (w.extractLsb' 5 5) (w.extractLsb' 0 5))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdThreeDiff_of_mask {w : BitVec 32} (hw : (w &&& 0x9f200c00#32) = 0x0e200000#32)
    (hnoPmull : ((w &&& 0xbf20fc00#32) == 0x0e20e000#32) = false) :
    Arm64.decode w =
      let size := w.extractLsb' 22 2
      let opcode := w.extractLsb' 12 4
      if validSimdThreeDiff size opcode then
        some (.simdThreeDiff (w.getLsbD 30) (w.getLsbD 29) size (w.extractLsb' 16 5)
          opcode (w.extractLsb' 5 5) (w.extractLsb' 0 5))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnoPmull,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdLdrStruct_of_mask {w : BitVec 32}
    (hw : (w &&& 0xbf40d000#32) = 0x0d40c000#32)
    (hok : ((w &&& 0xbfdfd000#32) == 0x0d40c000#32 || (w &&& 0xbfc0d000#32) == 0x0dc0c000#32) = true) :
    Arm64.decode w =
      let q := w.getLsbD 30
      let postIdx := w.getLsbD 23
      let rBit := w.getLsbD 21
      let rm := w.extractLsb' 16 5
      let sBit := w.getLsbD 13
      let size := w.extractLsb' 10 2
      let rn := Reg.fromSPBits (w.extractLsb' 5 5)
      let vt := w.extractLsb' 0 5
      match sBit, rBit with
      | false, false => some (.simdLd1r q size rn postIdx rm vt)
      | false, true  => some (.simdLd2r q size rn postIdx rm vt)
      | true,  false => some (.simdLd3r q size rn postIdx rm vt)
      | true,  true  => some (.simdLd4r q size rn postIdx rm vt) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, hok,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdLdStMulti_of_mask {w : BitVec 32}
    (hw : (w &&& 0xbf200000#32) = 0x0c000000#32)
    (hok : ((w &&& 0xbfbf0000#32) == 0x0c000000#32 || (w &&& 0xbfa00000#32) == 0x0c800000#32) = true) :
    Arm64.decode w =
      let q := w.getLsbD 30
      let postIdx := w.getLsbD 23
      let isLoad := w.getLsbD 22
      let rm := w.extractLsb' 16 5
      let opcode := (w.extractLsb' 12 4).toNat
      let size := w.extractLsb' 10 2
      let rn := Reg.fromSPBits (w.extractLsb' 5 5)
      let vt := w.extractLsb' 0 5
      match opcode with
      | 7  => some (.simdLdSt1Multi isLoad q size 1 rn postIdx rm vt)
      | 10 => some (.simdLdSt1Multi isLoad q size 2 rn postIdx rm vt)
      | 6  => some (.simdLdSt1Multi isLoad q size 3 rn postIdx rm vt)
      | 2  => some (.simdLdSt1Multi isLoad q size 4 rn postIdx rm vt)
      | 8  => if size == 3#2 && !q then none else some (.simdLdStMulti isLoad q size 2 rn postIdx rm vt)
      | 4  => if size == 3#2 && !q then none else some (.simdLdStMulti isLoad q size 3 rn postIdx rm vt)
      | 0  => if size == 3#2 && !q then none else some (.simdLdStMulti isLoad q size 4 rn postIdx rm vt)
      | _  => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, hok,
    Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdLdStSingle_of_mask {w : BitVec 32}
    (hw : (w &&& 0xbf000000#32) = 0x0d000000#32)
    (hnoLdr1 : ((w &&& 0xbfdfd000#32) == 0x0d40c000#32) = false)
    (hnoLdr2 : ((w &&& 0xbfc0d000#32) == 0x0dc0c000#32) = false)
    (hok : ((w &&& 0xbf9f0000#32) == 0x0d000000#32 || (w &&& 0xbf800000#32) == 0x0d800000#32) = true) :
    Arm64.decode w =
      let q := w.getLsbD 30
      let postIdx := w.getLsbD 23
      let isLoad := w.getLsbD 22
      let rBit := w.getLsbD 21
      let rm := w.extractLsb' 16 5
      let opcode := w.extractLsb' 13 3
      let sBit := w.getLsbD 12
      let size := w.extractLsb' 10 2
      let rn := Reg.fromSPBits (w.extractLsb' 5 5)
      let vt := w.extractLsb' 0 5
      let scale := opcode.extractLsb' 1 2
      if validSimdLdStSingle scale sBit size then
        let selem : Nat := (if opcode.getLsbD 0 then 2 else 0) + (if rBit then 1 else 0) + 1
        if selem == 1 then
          if !isLoad && postIdx then some (.st1SinglePost q rm opcode sBit size rn vt)
          else some (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)
        else some (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw,
    hnoLdr1, hnoLdr2, hok, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_aes_of_mask {w : BitVec 32} (hw : (w &&& 0xffffcc00#32) = 0x4e284800#32) :
    Arm64.decode w = some (.aes (AesOp.ofBits (w.extractLsb' 12 2)) (w.extractLsb' 0 5)
      (w.extractLsb' 5 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoSha2Reg_of_mask {w : BitVec 32} (hw : (w &&& 0xfffe0c00#32) = 0x5e280800#32) :
    Arm64.decode w =
      let opcode := w.extractLsb' 12 5
      if opcode == 0#5 || opcode == 1#5 || opcode == 2#5 then
        some (.cryptoSha2Reg opcode (w.extractLsb' 5 5) (w.extractLsb' 0 5))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoSha3Reg_of_mask {w : BitVec 32} (hw : (w &&& 0xffe08c00#32) = 0x5e000000#32) :
    Arm64.decode w =
      let opcode := w.extractLsb' 12 3
      if opcode != 7#3 then
        some (.cryptoSha3Reg opcode (w.extractLsb' 16 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoSha512Reg2_of_mask {w : BitVec 32} (hw : (w &&& 0xfffffc00#32) = 0xcec08000#32) :
    Arm64.decode w = some (.cryptoSha512Reg2 (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoSha512Reg3_of_mask {w : BitVec 32} (hw : (w &&& 0xffe0f000#32) = 0xce608000#32) :
    Arm64.decode w = some (.cryptoSha512Reg3 (w.extractLsb' 10 2) (w.extractLsb' 16 5)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoSha3FourReg_of_mask {w : BitVec 32} (hw : (w &&& 0xffc08000#32) = 0xce000000#32) :
    Arm64.decode w = some (.cryptoSha3FourReg (w.getLsbD 21) (w.extractLsb' 16 5)
      (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cryptoXar_of_mask {w : BitVec 32} (hw : (w &&& 0xffe00000#32) = 0xce800000#32) :
    Arm64.decode w = some (.cryptoXar (w.extractLsb' 16 5) (w.extractLsb' 10 6)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdAddpScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xfffffc00#32) = 0x5ef1b800#32) :
    Arm64.decode w = some (.simdAddpScalar (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdShlScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xffc0fc00#32) = 0x5f405400#32) :
    Arm64.decode w = some (.simdShlScalar (w.extractLsb' 16 6) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdFabdScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xffa0fc00#32) = 0x7ea0d400#32) :
    Arm64.decode w = some (.simdFabdScalar (w.getLsbD 22) (w.extractLsb' 16 5)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdIntToFpScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xdfbffc00#32) = 0x5e21d800#32) :
    Arm64.decode w = some (.simdIntToFpScalar (w.getLsbD 29) (w.getLsbD 22)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdFpToIntScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xdfbffc00#32) = 0x5ea1b800#32) :
    Arm64.decode w = some (.simdFpToIntScalar (w.getLsbD 29) (w.getLsbD 22)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdFaddpScalar_of_mask {w : BitVec 32} (hw : (w &&& 0xffbffc00#32) = 0x7e30d800#32) :
    Arm64.decode w = some (.simdFaddpScalar (w.getLsbD 22) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpDataProc1_of_mask {w : BitVec 32} (hw : (w &&& 0xff207c00#32) = 0x1e204000#32) :
    Arm64.decode w = some (.fpDataProc1 (w.extractLsb' 22 2) (w.extractLsb' 15 6)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpDataProc2_of_mask {w : BitVec 32} (hw : (w &&& 0xff200c00#32) = 0x1e200800#32) :
    Arm64.decode w = some (.fpDataProc2 (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpCompare_of_mask {w : BitVec 32} (hw : (w &&& 0xff203c00#32) = 0x1e202000#32) :
    Arm64.decode w = some (.fpCompare (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 14 2) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpImm_of_mask {w : BitVec 32} (hw : (w &&& 0xff201fe0#32) = 0x1e201000#32) :
    Arm64.decode w = some (.fpImm (w.extractLsb' 22 2) (w.extractLsb' 13 8)
      (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpCondCompare_of_mask {w : BitVec 32} (hw : (w &&& 0xff200c00#32) = 0x1e200400#32) :
    Arm64.decode w = some (.fpCondCompare (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 4) (w.extractLsb' 5 5) (w.getLsbD 4) (w.extractLsb' 0 4)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpCondSelect_of_mask {w : BitVec 32} (hw : (w &&& 0xff200c00#32) = 0x1e200c00#32) :
    Arm64.decode w = some (.fpCondSelect (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpDataProc3_of_mask {w : BitVec 32} (hw : (w &&& 0xff000000#32) = 0x1f000000#32) :
    Arm64.decode w = some (.fpDataProc3 (w.extractLsb' 22 2) (w.getLsbD 21) (w.extractLsb' 16 5)
      (w.getLsbD 15) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fpFixedConv_of_mask {w : BitVec 32} (hw : (w &&& 0x7f200000#32) = 0x1e000000#32) :
    Arm64.decode w = some (.fpFixedConv (w.getLsbD 31) (w.extractLsb' 22 2) (w.extractLsb' 19 2)
      (w.extractLsb' 16 3) (w.extractLsb' 10 6) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

set_option linter.unusedSimpArgs false in
private theorem encodeFastNat_sound_7 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .ldarStlr _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldxr _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .stxr _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cas _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .atomicRmw _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldapr _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .sysReg _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .barrier _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .hint _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .msrDitImm _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dcZva _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dcCvau _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .icIvau _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldrLit _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldrSimdLit _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | ldarStlr sz isLoad rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => simp [hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrn, hrt] at h | some rtN =>
    simp only [hrn, hrt] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x089ffc00 ||| (memWidthNat sz <<< 30) ||| (boolNat isLoad <<< 22) |||
        (rnN <<< 5) ||| rtN) &&& 0x3fbffc00#32) = 0x089ffc00#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero (boolNat_lt isLoad),
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_ldarStlr_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero (boolNat_lt isLoad),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, memWidth_ofBits_eq, hrn_eq, hrt_eq]
  | ldxr sz acq rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => simp [hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrn, hrt] at h | some rtN =>
    simp only [hrn, hrt] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x085f7c00 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 15) |||
        (rnN <<< 5) ||| rtN) &&& 0x3fff7c00#32) = 0x085f7c00#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero (boolNat_lt acq),
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_ldxr_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero (boolNat_lt acq),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, memWidth_ofBits_eq, hrn_eq, hrt_eq]
  | stxr sz rel rs rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrs : regZR? rs with | none => simp [hrs] at h | some rsN =>
    cases hrn : regSP? rn with | none => simp [hrs, hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrs, hrn, hrt] at h | some rtN =>
    simp only [hrs, hrn, hrt] at h
    cases hok : (!Nat.beq rsN rtN && (Nat.beq rnN 31 || !Nat.beq rsN rnN)) with
    | false => rw [hok] at h; cases h
    | true =>
    simp only [hok] at h; injection h with h; subst h
    rcases regZR_sound hrs with ⟨hrs_lt, hrs_eq⟩
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x08007c00 ||| (memWidthNat sz <<< 30) ||| (rsN <<< 16) |||
        (boolNat rel <<< 15) ||| (rnN <<< 5) ||| rtN) &&& 0x3fe07c00#32) = 0x08007c00#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero hrs_lt,
        bv32_and_shift_zero (boolNat_lt rel), bv32_and_shift_zero hrn_lt,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_stxr_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero hrs_lt,
      bv32_extract_shift_zero (boolNat_lt rel), bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero hrs_lt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, memWidth_ofBits_eq,
      hrs_eq, hrn_eq, hrt_eq]
    have hnoOv : (BitVec.ofNat 5 rsN == BitVec.ofNat 5 rtN ||
        (BitVec.ofNat 5 rsN == BitVec.ofNat 5 rnN && BitVec.ofNat 5 rnN != 31#5)) = false := by
      rw [bv5_beq_of_nat hrs_lt hrt_lt, bv5_beq_of_nat hrs_lt hrn_lt,
        show (31#5 : BitVec 5) = BitVec.ofNat 5 31 from rfl, bv5_bne_of_nat hrn_lt (by decide)]
      cases h1 : Nat.beq rsN rtN <;> cases h2 : Nat.beq rnN 31 <;> cases h3 : Nat.beq rsN rnN <;>
        simp [h1, h2, h3] at hok ⊢
    simp [hnoOv]
  | cas sz acq rel rs rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrs : regZR? rs with | none => simp [hrs] at h | some rsN =>
    cases hrn : regSP? rn with | none => simp [hrs, hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrs, hrn, hrt] at h | some rtN =>
    simp only [hrs, hrn, hrt] at h; injection h with h; subst h
    rcases regZR_sound hrs with ⟨hrs_lt, hrs_eq⟩
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x08a07c00 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 22) |||
        (rsN <<< 16) ||| (boolNat rel <<< 15) ||| (rnN <<< 5) ||| rtN) &&& 0x3fa07c00#32) = 0x08a07c00#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero (boolNat_lt acq),
        bv32_and_shift_zero hrs_lt, bv32_and_shift_zero (boolNat_lt rel),
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_cas_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero (boolNat_lt acq),
      bv32_extract_shift_zero hrs_lt, bv32_extract_shift_zero (boolNat_lt rel),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero (boolNat_lt acq),
      bv32_getLsbD_shift_zero hrs_lt, bv32_getLsbD_shift_zero (boolNat_lt rel),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, memWidth_ofBits_eq,
      hrs_eq, hrn_eq, hrt_eq]
  | atomicRmw op sz acq rel rs rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrs : regZR? rs with | none => simp [hrs] at h | some rsN =>
    cases hrn : regSP? rn with | none => simp [hrs, hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrs, hrn, hrt] at h | some rtN =>
    simp only [hrs, hrn, hrt] at h; injection h with h; subst h
    rcases regZR_sound hrs with ⟨hrs_lt, hrs_eq⟩
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x38200000 ||| (memWidthNat sz <<< 30) ||| (boolNat acq <<< 23) |||
        (boolNat rel <<< 22) ||| (rsN <<< 16) ||| (atomicOpIsSwp op <<< 15) |||
        (atomicOpBits op <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) = 0x38200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero (boolNat_lt acq),
        bv32_and_shift_zero (boolNat_lt rel), bv32_and_shift_zero hrs_lt,
        bv32_and_shift_zero (atomicOpIsSwp_lt op), bv32_and_shift_zero (atomicOpBits_lt op),
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_lse_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero (boolNat_lt acq),
      bv32_extract_shift_zero (boolNat_lt rel), bv32_extract_shift_zero hrs_lt,
      bv32_extract_shift_zero (atomicOpIsSwp_lt op), bv32_extract_shift_zero (atomicOpBits_lt op),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero (boolNat_lt acq),
      bv32_getLsbD_shift_zero (boolNat_lt rel), bv32_getLsbD_shift_zero hrs_lt,
      bv32_getLsbD_shift_zero (atomicOpIsSwp_lt op), bv32_getLsbD_shift_zero (atomicOpBits_lt op),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, memWidth_ofBits_eq,
      hrs_eq, hrn_eq, hrt_eq]
    cases op <;> rfl
  | ldapr sz rn rt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => simp [hrn] at h | some rnN =>
    cases hrt : regZR? rt with | none => simp [hrn, hrt] at h | some rtN =>
    simp only [hrn, hrt] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0x38bfc000 ||| (memWidthNat sz <<< 30) |||
        (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) = 0x38200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (memWidthNat_lt sz), bv32_and_shift_zero hrn_lt,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_lse_of_mask hw]
    have hc16 : (BitVec.ofNat 32 0x38bfc000).extractLsb' 16 5 = 31#5 := by decide
    have hc12 : (BitVec.ofNat 32 0x38bfc000).extractLsb' 12 3 = 4#3 := by decide
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero, hc16, hc12,
      bv32_extract_shift_zero (memWidthNat_lt sz), bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true,
      bv32_getLsbD_shift_zero (memWidthNat_lt sz), bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
      memWidth_ofBits_eq, hrn_eq, hrt_eq]; rfl
  | sysReg isRead sysreg rt =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0xd5100000 ||| (boolNat isRead <<< 21) |||
        (sysreg.toFin.val <<< 5) ||| rtN) &&& 0xffd00000#32) = 0xd5100000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt isRead), bv32_and_shift_zero sysreg.toFin.isLt,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_sysReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt isRead), bv32_extract_shift_zero sysreg.toFin.isLt,
      bv32_extract_zero hrt_lt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero sysreg.toFin.isLt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin, hrt_eq]
  | barrier crm op2 =>
    dsimp only [encodeFastNat] at h
    cases hok : (Nat.beq op2.toFin.val 2 || Nat.beq op2.toFin.val 4 ||
        Nat.beq op2.toFin.val 5 || Nat.beq op2.toFin.val 6) with
    | false => rw [hok] at h; cases h
    | true =>
    simp only [hok] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xd503301f ||| (crm.toFin.val <<< 8) |||
        (op2.toFin.val <<< 5)) &&& 0xfffff01f#32) = 0xd503301f#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero crm.toFin.isLt, bv32_and_shift_zero op2.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_barrier_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero,
      bv32_extract_shift_zero crm.toFin.isLt, bv32_extract_shift_zero op2.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hop2 : (op2 == 2#3 || op2 == 4#3 || op2 == 5#3 || op2 == 6#3) = true := by
      simp only [Bool.or_eq_true] at hok
      rcases hok with ((h2 | h4) | h5) | h6
      · have : op2 = 2#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h2)); subst this; decide
      · have : op2 = 4#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h4)); subst this; decide
      · have : op2 = 5#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h5)); subst this; decide
      · have : op2 = 6#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h6)); subst this; decide
    simp [hop2]
  | hint imm =>
    dsimp only [encodeFastNat] at h
    cases hz : Nat.beq imm.toFin.val 0 with
    | true => rw [hz] at h; cases h
    | false =>
    simp only [hz] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xd503201f ||| (imm.toFin.val <<< 5)) &&& 0xfffff01f#32) = 0xd503201f#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero imm.toFin.isLt, BitVec.or_zero]; rfl
    have hext : (BitVec.ofNat 32 (0xd503201f ||| (imm.toFin.val <<< 5))).extractLsb' 5 7 = imm := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
        bv32_extract_shift_self, bv32_extract_const_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hne : (BitVec.ofNat 32 (0xd503201f ||| (imm.toFin.val <<< 5)) == 0xd503201f#32) = false := by
      apply beq_false_of_ne; intro heq
      have h1 := congrArg (fun v => v.extractLsb' 5 7) heq
      rw [hext] at h1
      have h2 : (0xd503201f#32 : BitVec 32).extractLsb' 5 7 = 0#7 := by decide
      rw [h2] at h1
      have h3 : imm.toFin.val = 0 := congrArg (fun v : BitVec 7 => v.toFin.val) h1
      exact Nat.ne_of_beq_eq_false hz h3
    rw [decode_hint_of_mask hw hne, hext]
  | msrDitImm imm4 =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xd503405f ||| (imm4.toFin.val <<< 8)) &&& 0xfffff0ff#32) = 0xd503405f#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero imm4.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_msrDitImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, BitVec.zero_or, bv_ofNat_toFin]
  | dcZva rt =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0xd50b7420 ||| rtN) &&& 0xffffffe0#32) = 0xd50b7420#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_dcZva_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_self0 hrt_lt, bv32_extract_const_zero, BitVec.zero_or, hrt_eq]
  | dcCvau rt =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0xd50b7b20 ||| rtN) &&& 0xffffffe0#32) = 0xd50b7b20#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_dcCvau_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_self0 hrt_lt, bv32_extract_const_zero, BitVec.zero_or, hrt_eq]
  | icIvau rt =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    have hw : (BitVec.ofNat 32 (0xd50b7520 ||| rtN) &&& 0xffffffe0#32) = 0xd50b7520#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_icIvau_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_self0 hrt_lt, bv32_extract_const_zero, BitVec.zero_or, hrt_eq]
  | ldrLit width signed rt offset =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => cases width <;> cases signed <;> simp [hrt] at h | some rtN =>
    cases himm : signedImm? 19 2 offset with | none => cases width <;> cases signed <;> simp [hrt, himm] at h | some imm19 =>
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hbody : ∀ (opc : Nat), opc < 2 ^ 2 →
        Arm64.decode (BitVec.ofNat 32 (0x18000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| rtN)) =
        match opc with
        | 0 => some (.ldrLit .W32 false rt offset)
        | 1 => some (.ldrLit .W64 false rt offset)
        | 2 => some (.ldrLit .W64 true rt offset)
        | _ => some (.prfmLit (BitVec.ofNat 5 rtN) offset) := by
      intro opc hopc
      have hw : (BitVec.ofNat 32 (0x18000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x18000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
      rw [decode_ldrLit_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
        BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc, hrt_eq, himm_eq]
    cases width <;> cases signed <;> simp [hrt, himm] at h
    · subst h; exact hbody 0 (by decide)
    · subst h; exact hbody 1 (by decide)
    · subst h; exact hbody 2 (by decide)
  | ldrSimdLit sz vt offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 19 2 offset with | none => cases sz <;> simp [himm] at h | some imm19 =>
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hbody : ∀ (opc : Nat), opc < 2 ^ 2 →
        Arm64.decode (BitVec.ofNat 32 (0x1c000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| vt.toFin.val)) =
        match opc with
        | 0 => some (.ldrSimdLit .S32 vt offset)
        | 1 => some (.ldrSimdLit .D64 vt offset)
        | 2 => some (.ldrSimdLit .Q128 vt offset)
        | _ => none := by
      intro opc hopc
      have hw : (BitVec.ofNat 32 (0x1c000000 ||| (opc <<< 30) ||| (imm19 <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x1c000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
      rw [decode_ldrSimdLit_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
        bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
        bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_zero vt.toFin.isLt,
        BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc, bv_ofNat_toFin, himm_eq]
    cases sz <;> simp [himm] at h
    · subst h; exact hbody 0 (by decide)
    · subst h; exact hbody 1 (by decide)
    · subst h; exact hbody 2 (by decide)
  | _ => trivial

set_option linter.unusedSimpArgs false in
private theorem encodeFastNat_sound_8a {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .simdAcrossLanes _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdTbl _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdDupScalar _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdThreeDiff _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdPmull _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .aes _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoSha2Reg _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoSha3Reg _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoSha512Reg2 _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoSha512Reg3 _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoSha3FourReg _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cryptoXar _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdAddpScalar _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdShlScalar _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdFabdScalar _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdIntToFpScalar _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdFpToIntScalar _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdFaddpScalar _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | simdAcrossLanes q u size opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e300800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f3e0c00#32) = 0x0e300800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdAcrossLanes_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero opcode.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdTbl q rm len isTbx rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (len.toFin.val <<< 13) ||| (boolNat isTbx <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbfe08c00#32) = 0x0e000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero len.toFin.isLt, bv32_and_shift_zero (boolNat_lt isTbx),
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdTbl_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero len.toFin.isLt, bv32_extract_shift_zero (boolNat_lt isTbx),
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero len.toFin.isLt, bv32_getLsbD_shift_zero (boolNat_lt isTbx),
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdDupScalar imm5 rn rd =>
    dsimp only [encodeFastNat] at h
    cases hz : Nat.beq (Nat.land imm5.toFin.val 15) 0 with
    | true => rw [hz] at h; cases h
    | false =>
    simp only [hz] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5e000400 ||| (imm5.toFin.val <<< 16) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffe0fc00#32) = 0x5e000400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero imm5.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdDupScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero imm5.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hne4 : (imm5.extractLsb' 0 4 != 0#4) = true := by
      apply bne_iff_ne.mpr; intro heq
      have h1 := congrArg BitVec.toNat heq
      have h2 : (imm5.extractLsb' 0 4).toNat = Nat.land imm5.toFin.val 15 := by
        change imm5.toFin.val % 16 = imm5.toFin.val &&& 15
        rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [h2] at h1
      exact Nat.ne_of_beq_eq_false hz (by simpa using h1)
    simp [hne4]
  | simdThreeDiff q u size rm opcode rn rd =>
    dsimp only [encodeFastNat] at h
    cases hok : (!Nat.beq size.toFin.val 3 && (Nat.ble opcode.toFin.val 8 || Nat.beq opcode.toFin.val 10 || Nat.beq opcode.toFin.val 12)) with
    | false => rw [hok] at h; cases h
    | true =>
    simp only [hok] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e200000 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f200c00#32) = 0x0e200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    have hopcE : (BitVec.ofNat 32 (0x0e200000 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val)).extractLsb' 12 4 = opcode := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
        bv32_extract_shift_self, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
        bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
        bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
        BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hnoPmull : ((BitVec.ofNat 32 (0x0e200000 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbf20fc00#32) == 0x0e20e000#32) = false := by
      apply beq_false_of_ne; intro heq
      have h1 := congrArg (fun v => v.extractLsb' 12 4) heq
      have hm : (0xbf20fc00#32 : BitVec 32).extractLsb' 12 4 = BitVec.allOnes 4 := by decide
      have hp : (0x0e20e000#32 : BitVec 32).extractLsb' 12 4 = 14#4 := by decide
      rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes, hopcE, hp] at h1
      have : opcode.toFin.val = 14 := congrArg (fun v : BitVec 4 => v.toFin.val) h1
      rw [this] at hok; simp at hok
    rw [decode_simdThreeDiff_of_mask hw hnoPmull]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt,
      bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
    have hv : validSimdThreeDiff size opcode = true := by
      unfold validSimdThreeDiff
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hok
      rcases hok with ⟨hsz, hop⟩
      have hsz' : (size != 3#2) = true := by
        apply bne_iff_ne.mpr; intro heq
        exact Nat.ne_of_beq_eq_false hsz (congrArg (fun v : BitVec 2 => v.toFin.val) heq)
      have hop' : (opcode <= 8#4 || opcode == 10#4 || opcode == 12#4) = true := by
        rcases hop with (hle | h10) | h12
        · have : opcode.toFin.val ≤ 8 := Nat.ble_eq.mp hle
          have : opcode ≤ 8#4 := BitVec.le_def.mpr (by simpa using this)
          simp [this]
        · have : opcode = 10#4 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h10))
          subst this; decide
        · have : opcode = 12#4 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h12))
          subst this; decide
      simp [hsz', hop']
    simp [hv]
  | simdPmull q is64 rm rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    cases is64
    · dsimp only []
      have hw : (BitVec.ofNat 32 (0x0e20e000 ||| (boolNat q <<< 30) |||
          (0 <<< 22) ||| (rm.toFin.val <<< 16) |||
          (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbf20fc00#32) = 0x0e20e000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
          bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
      rw [decode_simdPmull_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero rm.toFin.isLt,
        bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
        bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt,
        bv32_getLsbD_zero' rd.toFin.isLt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]; rfl
    · dsimp only []
      have hs3 : (3 : Nat) < 2 ^ 2 := by decide
      have hw : (BitVec.ofNat 32 (0x0e20e000 ||| (boolNat q <<< 30) |||
          (3 <<< 22) ||| (rm.toFin.val <<< 16) |||
          (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbf20fc00#32) = 0x0e20e000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero hs3,
          bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
          bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
      rw [decode_simdPmull_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero hs3,
        bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
        bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero hs3, bv32_getLsbD_shift_zero rm.toFin.isLt,
        bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]; rfl
  | aes op rd rn =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x4e284800 ||| (aesOpNat op <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffffcc00#32) = 0x4e284800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (aesOpNat_lt op), bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_aes_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (aesOpNat_lt op), bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin, aesOp_ofBits_eq]
  | cryptoSha2Reg opcode rn rd =>
    dsimp only [encodeFastNat] at h
    cases hok : (Nat.beq opcode.toFin.val 0 || Nat.beq opcode.toFin.val 1 || Nat.beq opcode.toFin.val 2) with
    | false => rw [hok] at h; cases h
    | true =>
    simp only [hok] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5e280800 ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xfffe0c00#32) = 0x5e280800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoSha2Reg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hv : (opcode == 0#5 || opcode == 1#5 || opcode == 2#5) = true := by
      simp only [Bool.or_eq_true] at hok
      rcases hok with (h0 | h1) | h2
      · have : opcode = 0#5 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h0)); subst this; decide
      · have : opcode = 1#5 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h1)); subst this; decide
      · have : opcode = 2#5 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h2)); subst this; decide
    simp [hv]
  | cryptoSha3Reg opcode rm rn rd =>
    dsimp only [encodeFastNat] at h
    cases hok : (!Nat.beq opcode.toFin.val 7) with
    | false => rw [hok] at h; cases h
    | true =>
    simp only [hok] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5e000000 ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffe08c00#32) = 0x5e000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoSha3Reg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hv : (opcode != 7#3) = true := by
      apply bne_iff_ne.mpr; intro heq
      subst heq; cases hok
    simp [hv]
  | cryptoSha512Reg2 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xcec08000 ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xfffffc00#32) = 0xcec08000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoSha512Reg2_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | cryptoSha512Reg3 opcode rm rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xce608000 ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffe0f000#32) = 0xce608000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoSha512Reg3_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xce000000 ||| (boolNat isBcax <<< 21) |||
        (rm.toFin.val <<< 16) ||| (ra.toFin.val <<< 10) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffc08000#32) = 0xce000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt isBcax), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero ra.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoSha3FourReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt isBcax), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero ra.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero ra.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | cryptoXar rm imm6 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0xce800000 ||| (rm.toFin.val <<< 16) |||
        (imm6.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffe00000#32) = 0xce800000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero imm6.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_cryptoXar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero imm6.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | simdAddpScalar rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5ef1b800 ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xfffffc00#32) = 0x5ef1b800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdAddpScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | simdShlScalar shift rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5f405400 ||| (shift.toFin.val <<< 16) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffc0fc00#32) = 0x5f405400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero shift.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdShlScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero shift.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | simdFabdScalar is64 rm rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x7ea0d400 ||| (boolNat is64 <<< 22) |||
        (rm.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffa0fc00#32) = 0x7ea0d400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt is64), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdFabdScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt is64), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt,
      bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdIntToFpScalar unsigned is64 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5e21d800 ||| (boolNat unsigned <<< 29) |||
        (boolNat is64 <<< 22) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xdfbffc00#32) = 0x5e21d800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt unsigned), bv32_and_shift_zero (boolNat_lt is64),
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdIntToFpScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt unsigned), bv32_extract_shift_zero (boolNat_lt is64),
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt unsigned), bv32_getLsbD_shift_zero (boolNat_lt is64),
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdFpToIntScalar unsigned is64 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x5ea1b800 ||| (boolNat unsigned <<< 29) |||
        (boolNat is64 <<< 22) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xdfbffc00#32) = 0x5ea1b800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt unsigned), bv32_and_shift_zero (boolNat_lt is64),
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdFpToIntScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt unsigned), bv32_extract_shift_zero (boolNat_lt is64),
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt unsigned), bv32_getLsbD_shift_zero (boolNat_lt is64),
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdFaddpScalar is64 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x7e30d800 ||| (boolNat is64 <<< 22) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffbffc00#32) = 0x7e30d800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt is64), bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdFaddpScalar_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt is64), bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

set_option linter.unusedSimpArgs false in
private theorem encodeSimdLdr_sound {baseW : Nat} {sB rB : Bool}
    {q postIdx : Bool} {size : BitVec 2} {rn : Reg} {rm vt : VReg} {rnN : Nat}
    (hbase : baseW = 0x0d40c000 ∧ sB = false ∧ rB = false ∨
             baseW = 0x0d60c000 ∧ sB = false ∧ rB = true ∨
             baseW = 0x0d40e000 ∧ sB = true ∧ rB = false ∨
             baseW = 0x0d60e000 ∧ sB = true ∧ rB = true)
    (hrn : regSP? rn = some rnN)
    (hrm : (postIdx || Nat.beq rm.toFin.val 0) = true) :
    Arm64.decode (BitVec.ofNat 32 (baseW ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
      (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)) =
    match sB, rB with
    | false, false => some (.simdLd1r q size rn postIdx rm vt)
    | false, true  => some (.simdLd2r q size rn postIdx rm vt)
    | true,  false => some (.simdLd3r q size rn postIdx rm vt)
    | true,  true  => some (.simdLd4r q size rn postIdx rm vt) := by
  rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
  have hb0 : boolNat false = 0 := rfl
  have hb1 : boolNat true = 1 := rfl
  have h1 : ∀ (c : Nat), (BitVec.ofNat 32 c &&& 0xbf40d000#32) = 0x0d40c000#32 →
      (BitVec.ofNat 32 (c ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf40d000#32) = 0x0d40c000#32 := by
    intro c hc
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt postIdx),
      bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero size.toFin.isLt,
      bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero, hc]
  have hok_fn : ∀ (c : Nat),
      (BitVec.ofNat 32 c &&& 0xbfdfd000#32) = 0x0d40c000#32 →
      (BitVec.ofNat 32 (c ||| (1 <<< 23)) &&& 0xbfc0d000#32) = 0x0dc0c000#32 →
      ((BitVec.ofNat 32 (c ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfdfd000#32) == 0x0d40c000#32 ||
       (BitVec.ofNat 32 (c ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfc0d000#32) == 0x0dc0c000#32) = true := by
    intro c hc0 hc1
    cases postIdx
    · have hrm0 : rm.toFin.val = 0 := Nat.eq_of_beq_eq_true (by simpa using hrm)
      rw [hrm0, hb0]
      have ha : (BitVec.ofNat 32 (c ||| (boolNat q <<< 30) ||| (0 <<< 23) ||| (0 <<< 16) |||
          (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfdfd000#32) = 0x0d40c000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero size.toFin.isLt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero, hc0]; rfl
      rw [ha, beq_self_eq_true, Bool.true_or]
    · rw [hb1]
      have ha : (BitVec.ofNat 32 (c ||| (boolNat q <<< 30) ||| (1 <<< 23) |||
          (rm.toFin.val <<< 16) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfc0d000#32) = 0x0dc0c000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
          bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero vt.toFin.isLt, BitVec.or_zero]
        simpa [bv32_ofNat_lor, BitVec.and_or_distrib_right, BitVec.or_zero] using hc1
      rw [ha, beq_self_eq_true, Bool.or_true]
  rcases hbase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
    rw [decode_simdLdrStruct_of_mask (h1 _ (by decide)) (hok_fn _ (by decide) (by decide))]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt postIdx),
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero size.toFin.isLt,
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero vt.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt postIdx),
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero size.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' vt.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
      bv_ofNat_toFin, hrn_eq])

set_option linter.unusedSimpArgs false in
private theorem encodeFastNat_sound_8b {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .simdLd1r _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLd2r _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLd3r _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLd4r _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLdSt1Multi _ _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLdStMulti _ _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdLdSt1Single _ _ _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .st1SinglePost _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  have hb0 : boolNat false = 0 := rfl
  have hb1 : boolNat true = 1 := rfl
  cases inst with
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hrm : (postIdx || Nat.beq rm.toFin.val 0) with | false => rw [hrn, hrm] at h; cases h | true =>
    rw [hrn, hrm] at h; injection h with h; subst h
    exact encodeSimdLdr_sound (Or.inl ⟨rfl, rfl, rfl⟩) hrn hrm
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hrm : (postIdx || Nat.beq rm.toFin.val 0) with | false => rw [hrn, hrm] at h; cases h | true =>
    rw [hrn, hrm] at h; injection h with h; subst h
    exact encodeSimdLdr_sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hrn hrm
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hrm : (postIdx || Nat.beq rm.toFin.val 0) with | false => rw [hrn, hrm] at h; cases h | true =>
    rw [hrn, hrm] at h; injection h with h; subst h
    exact encodeSimdLdr_sound (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hrn hrm
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hrm : (postIdx || Nat.beq rm.toFin.val 0) with | false => rw [hrn, hrm] at h; cases h | true =>
    rw [hrn, hrm] at h; injection h with h; subst h
    exact encodeSimdLdr_sound (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hrn hrm
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hopc : ld1MultiOpcode? nregs with | none => rw [hopc] at h; cases h | some opc =>
    cases hrn : regSP? rn with | none => rw [hopc, hrn] at h; cases h | some rnN =>
    cases hrm : (postIdx || Nat.beq rm.toFin.val 0) with | false => rw [hopc, hrn, hrm] at h; cases h | true =>
    rw [hopc, hrn, hrm] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hopc_cases : (nregs = 1 ∧ opc = 7) ∨ (nregs = 2 ∧ opc = 10) ∨ (nregs = 3 ∧ opc = 6) ∨ (nregs = 4 ∧ opc = 2) := by
      unfold ld1MultiOpcode? at hopc; split at hopc <;> simp at hopc <;> omega
    have hopc_lt : opc < 2 ^ 4 := by rcases hopc_cases with ⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩ <;> decide
    have hw : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf200000#32) = 0x0c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt postIdx),
        bv32_and_shift_zero (boolNat_lt isLoad), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero hopc_lt, bv32_and_shift_zero size.toFin.isLt,
        bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
    have hok : ((BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfbf0000#32) == 0x0c000000#32 ||
        (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfa00000#32) == 0x0c800000#32) = true := by
      cases postIdx
      · have hrm0 : rm.toFin.val = 0 := Nat.eq_of_beq_eq_true (by simpa using hrm)
        rw [hrm0, hb0]
        have h1 : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (0 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (0 <<< 16) ||| (opc <<< 12) |||
            (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfbf0000#32) = 0x0c000000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero hopc_lt, bv32_and_shift_zero size.toFin.isLt,
            bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h1, beq_self_eq_true, Bool.true_or]
      · rw [hb1]
        have h2 : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (1 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
            (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfa00000#32) = 0x0c800000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero hopc_lt,
            bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
            bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h2, beq_self_eq_true, Bool.or_true]
    rw [decode_simdLdStMulti_of_mask hw hok]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt postIdx),
      bv32_extract_shift_zero (boolNat_lt isLoad), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero size.toFin.isLt,
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero vt.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt postIdx),
      bv32_getLsbD_shift_zero (boolNat_lt isLoad), bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero size.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' vt.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, bv_ofNat_toFin, hrn_eq]
    rcases hopc_cases with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> rfl
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [encodeFastNat] at h
    cases hopc : ldMultiOpcode? selem with | none => rw [hopc] at h; cases h | some opc =>
    cases hrn : regSP? rn with | none => rw [hopc, hrn] at h; cases h | some rnN =>
    cases hokC : ((postIdx || Nat.beq rm.toFin.val 0) && (!Nat.beq size.toFin.val 3 || q)) with
    | false => rw [hopc, hrn, hokC] at h; cases h | true =>
    rw [hopc, hrn, hokC] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    simp only [Bool.and_eq_true] at hokC
    rcases hokC with ⟨hrm, hszq⟩
    have hopc_cases : (selem = 2 ∧ opc = 8) ∨ (selem = 3 ∧ opc = 4) ∨ (selem = 4 ∧ opc = 0) := by
      unfold ldMultiOpcode? at hopc; split at hopc <;> simp at hopc <;> omega
    have hopc_lt : opc < 2 ^ 4 := by rcases hopc_cases with ⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩ <;> decide
    have hw : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf200000#32) = 0x0c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt postIdx),
        bv32_and_shift_zero (boolNat_lt isLoad), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero hopc_lt, bv32_and_shift_zero size.toFin.isLt,
        bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
    have hok : ((BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfbf0000#32) == 0x0c000000#32 ||
        (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
        (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfa00000#32) == 0x0c800000#32) = true := by
      cases postIdx
      · have hrm0 : rm.toFin.val = 0 := Nat.eq_of_beq_eq_true (by simpa using hrm)
        rw [hrm0, hb0]
        have h1 : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (0 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (0 <<< 16) ||| (opc <<< 12) |||
            (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfbf0000#32) = 0x0c000000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero hopc_lt, bv32_and_shift_zero size.toFin.isLt,
            bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h1, beq_self_eq_true, Bool.true_or]
      · rw [hb1]
        have h2 : (BitVec.ofNat 32 (0x0c000000 ||| (boolNat q <<< 30) ||| (1 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opc <<< 12) |||
            (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfa00000#32) = 0x0c800000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero hopc_lt,
            bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
            bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h2, beq_self_eq_true, Bool.or_true]
    rw [decode_simdLdStMulti_of_mask hw hok]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt postIdx),
      bv32_extract_shift_zero (boolNat_lt isLoad), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero size.toFin.isLt,
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero vt.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt postIdx),
      bv32_getLsbD_shift_zero (boolNat_lt isLoad), bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero size.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' vt.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, bv_ofNat_toFin, hrn_eq]
    have hnoBad : (size == 3#2 && !q) = false := by
      cases q
      · have hne3 : size ≠ 3#2 := fun heq => by rw [heq] at hszq; cases hszq
        simp [beq_false_of_ne hne3]
      · simp
    rcases hopc_cases with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [hnoBad]
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hokC : ((postIdx || Nat.beq rm.toFin.val 0) && (isLoad || !postIdx) &&
        (Nat.beq opcode.toFin.val 0 || (Nat.beq opcode.toFin.val 2 && Nat.beq (Nat.land size.toFin.val 1) 0) ||
         (Nat.beq opcode.toFin.val 4 && (Nat.beq size.toFin.val 0 || (Nat.beq size.toFin.val 1 && !sBit))))) with
    | false => rw [hrn, hokC] at h; cases h | true =>
    rw [hrn, hokC] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    simp only [Bool.and_eq_true] at hokC
    rcases hokC with ⟨⟨hrm, hnotPostSt⟩, hokOpc⟩
    have hw : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf000000#32) = 0x0d000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt postIdx),
        bv32_and_shift_zero (boolNat_lt isLoad), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
        bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
    have hopcE : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)).extractLsb' 13 3 = opcode := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
        bv32_extract_shift_self, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt postIdx),
        bv32_extract_shift_zero (boolNat_lt isLoad), bv32_extract_shift_zero rm.toFin.isLt,
        bv32_extract_shift_zero (boolNat_lt sBit), bv32_extract_shift_zero size.toFin.isLt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero vt.toFin.isLt,
        BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    have hopc_ne67 : opcode.toFin.val ≠ 6 ∧ opcode.toFin.val ≠ 7 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hokOpc
      rcases hokOpc with (h0 | ⟨h2, _⟩) | ⟨h4, _⟩
      · have := Nat.eq_of_beq_eq_true h0; omega
      · have := Nat.eq_of_beq_eq_true h2; omega
      · have := Nat.eq_of_beq_eq_true h4; omega
    have hnoLdr1 : ((BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfdfd000#32) == 0x0d40c000#32) = false := by
      apply beq_false_of_ne; intro heq
      have h1 := congrArg (fun v => v.extractLsb' 14 2) heq
      have hm : (0xbfdfd000#32 : BitVec 32).extractLsb' 14 2 = BitVec.allOnes 2 := by decide
      have hp : (0x0d40c000#32 : BitVec 32).extractLsb' 14 2 = 3#2 := by decide
      rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes, hp] at h1
      have h14 : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
          (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
          (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)).extractLsb' 14 2 =
          opcode.extractLsb' 1 2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hstep := congrArg (fun v : BitVec 3 => v.getLsbD (1 + i)) hopcE
        have hi3 : 1 + i < 3 := by omega
        have hi32 : 13 + (1 + i) = 14 + i := by omega
        simp only [BitVec.getLsbD_extractLsb', hi, hi3, hi32, decide_true, Bool.true_and] at hstep ⊢
        exact hstep
      rw [h14] at h1
      have hnat := congrArg BitVec.toNat h1
      change (opcode.toFin.val >>> 1) % 4 = 3 at hnat
      rw [Nat.shiftRight_eq_div_pow] at hnat
      have : opcode.toFin.val < 8 := opcode.toFin.isLt
      omega
    have hnoLdr2 : ((BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfc0d000#32) == 0x0dc0c000#32) = false := by
      apply beq_false_of_ne; intro heq
      have h1 := congrArg (fun v => v.extractLsb' 14 2) heq
      have hm : (0xbfc0d000#32 : BitVec 32).extractLsb' 14 2 = BitVec.allOnes 2 := by decide
      have hp : (0x0dc0c000#32 : BitVec 32).extractLsb' 14 2 = 3#2 := by decide
      rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes, hp] at h1
      have h14 : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
          (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
          (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val)).extractLsb' 14 2 =
          opcode.extractLsb' 1 2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hstep := congrArg (fun v : BitVec 3 => v.getLsbD (1 + i)) hopcE
        have hi3 : 1 + i < 3 := by omega
        have hi32 : 13 + (1 + i) = 14 + i := by omega
        simp only [BitVec.getLsbD_extractLsb', hi, hi3, hi32, decide_true, Bool.true_and] at hstep ⊢
        exact hstep
      rw [h14] at h1
      have hnat := congrArg BitVec.toNat h1
      change (opcode.toFin.val >>> 1) % 4 = 3 at hnat
      rw [Nat.shiftRight_eq_div_pow] at hnat
      have : opcode.toFin.val < 8 := opcode.toFin.isLt
      omega
    have hok : ((BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf9f0000#32) == 0x0d000000#32 ||
        (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (boolNat postIdx <<< 23) |||
        (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
        (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf800000#32) == 0x0d800000#32) = true := by
      cases postIdx
      · have hrm0 : rm.toFin.val = 0 := Nat.eq_of_beq_eq_true (by simpa using hrm)
        rw [hrm0, hb0]
        have h1 : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (0 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (0 <<< 16) ||| (opcode.toFin.val <<< 13) |||
            (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf9f0000#32) = 0x0d000000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
            bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
            bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h1, beq_self_eq_true, Bool.true_or]
      · rw [hb1]
        have h2 : (BitVec.ofNat 32 (0x0d000000 ||| (boolNat q <<< 30) ||| (1 <<< 23) |||
            (boolNat isLoad <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 13) |||
            (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf800000#32) = 0x0d800000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt isLoad),
            bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
            bv32_and_shift_zero (boolNat_lt sBit), bv32_and_shift_zero size.toFin.isLt,
            bv32_and_shift_zero hrn_lt, bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
        rw [h2, beq_self_eq_true, Bool.or_true]
    rw [decode_simdLdStSingle_of_mask hw hnoLdr1 hnoLdr2 hok]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt postIdx),
      bv32_extract_shift_zero (boolNat_lt isLoad), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero (boolNat_lt sBit),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero vt.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt postIdx),
      bv32_getLsbD_shift_zero (boolNat_lt isLoad), bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero (boolNat_lt sBit),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' vt.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin, hrn_eq]
    have hnotSt : (!isLoad && postIdx) = false := by cases isLoad <;> cases postIdx <;> simp at hnotPostSt ⊢
    have hv : validSimdLdStSingle (opcode.extractLsb' 1 2) sBit size = true ∧ opcode.getLsbD 0 = false := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hokOpc
      rcases hokOpc with (h0 | ⟨h2, hsz0⟩) | ⟨h4, hsz⟩
      · have : opcode = 0#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h0)); subst this; simp [validSimdLdStSingle]
      · have : opcode = 2#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h2)); subst this
        have hsz0' : size.extractLsb' 0 1 = 0#1 := by
          apply BitVec.eq_of_toNat_eq; change size.toFin.val % 2 = 0
          have := Nat.eq_of_beq_eq_true hsz0; change size.toFin.val &&& 1 = 0 at this
          rwa [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
        simp [validSimdLdStSingle, hsz0']
      · have : opcode = 4#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h4)); subst this
        rcases hsz with h0 | ⟨h1, hs⟩
        · have : size = 0#2 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h0)); subst this; simp [validSimdLdStSingle]
        · have : size = 1#2 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h1)); subst this; simp [validSimdLdStSingle, hs]
    rw [hv.1, hv.2]; simp [hnotSt]
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [encodeFastNat] at h
    cases hrn : regSP? rn with | none => rw [hrn] at h; cases h | some rnN =>
    cases hokOpc : (Nat.beq opcode.toFin.val 0 || (Nat.beq opcode.toFin.val 2 && Nat.beq (Nat.land size.toFin.val 1) 0) ||
        (Nat.beq opcode.toFin.val 4 && (Nat.beq size.toFin.val 0 || (Nat.beq size.toFin.val 1 && !sBit)))) with
    | false => rw [hrn, hokOpc] at h; cases h | true =>
    rw [hrn, hokOpc] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
        (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf000000#32) = 0x0d000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
        bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
    have hnoLdr1 : ((BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
        (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfdfd000#32) == 0x0d40c000#32) = false := by
      have h2 : (BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
          (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
          (rnN <<< 5) ||| vt.toFin.val) &&& 0x00c00000#32) = 0x00800000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
          bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
          bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
      exact bv32_mask_ne h2 (by decide)
    have hnoLdr2 : ((BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
        (rnN <<< 5) ||| vt.toFin.val) &&& 0xbfc0d000#32) == 0x0dc0c000#32) = false := by
      have h2 : (BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
          (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
          (rnN <<< 5) ||| vt.toFin.val) &&& 0x00c00000#32) = 0x00800000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
          bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
          bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
      exact bv32_mask_ne h2 (by decide)
    have hok : ((BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
        (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf9f0000#32) == 0x0d000000#32 ||
        (BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
        (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf800000#32) == 0x0d800000#32) = true := by
      have h2 : (BitVec.ofNat 32 (0x0d800000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
          (opcode.toFin.val <<< 13) ||| (boolNat sBit <<< 12) ||| (size.toFin.val <<< 10) |||
          (rnN <<< 5) ||| vt.toFin.val) &&& 0xbf800000#32) = 0x0d800000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
          bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero (boolNat_lt sBit),
          bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero vt.toFin.isLt, BitVec.or_zero]; rfl
      rw [h2, beq_self_eq_true, Bool.or_true]
    rw [decode_simdLdStSingle_of_mask hw hnoLdr1 hnoLdr2 hok]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 vt.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero (boolNat_lt sBit),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero vt.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_const_true,
      bv32_getLsbD_boolNat_self, bv32_getLsbD_shift_zero (boolNat_lt q),
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero opcode.toFin.isLt,
      bv32_getLsbD_shift_zero (boolNat_lt sBit), bv32_getLsbD_shift_zero size.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' vt.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
      bv_ofNat_toFin, hrn_eq]
    have hv : validSimdLdStSingle (opcode.extractLsb' 1 2) sBit size = true ∧ opcode.getLsbD 0 = false := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hokOpc
      rcases hokOpc with (h0 | ⟨h2, hsz0⟩) | ⟨h4, hsz⟩
      · have : opcode = 0#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h0)); subst this; simp [validSimdLdStSingle]
      · have : opcode = 2#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h2)); subst this
        have hsz0' : size.extractLsb' 0 1 = 0#1 := by
          apply BitVec.eq_of_toNat_eq; change size.toFin.val % 2 = 0
          have := Nat.eq_of_beq_eq_true hsz0; change size.toFin.val &&& 1 = 0 at this
          rwa [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
        simp [validSimdLdStSingle, hsz0']
      · have : opcode = 4#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h4)); subst this
        rcases hsz with h0 | ⟨h1, hs⟩
        · have : size = 0#2 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h0)); subst this; simp [validSimdLdStSingle]
        · have : size = 1#2 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h1)); subst this; simp [validSimdLdStSingle, hs]
    rw [hv.1, hv.2]; rfl
  | _ => trivial

set_option linter.unusedSimpArgs false in
private theorem encodeFastNat_sound_9 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .fpDataProc1 _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpDataProc2 _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpCompare _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpImm _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpCondCompare _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpCondSelect _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpDataProc3 _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fpFixedConv _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | fpDataProc1 ftype opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e204000 ||| (ftype.toFin.val <<< 22) |||
        (opcode.toFin.val <<< 15) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xff207c00#32) = 0x1e204000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpDataProc1_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | fpDataProc2 ftype rm opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e200800 ||| (ftype.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xff200c00#32) = 0x1e200800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpDataProc2_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | fpCompare ftype rm op rn opcode2 =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e202000 ||| (ftype.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (op.toFin.val <<< 14) |||
        (rn.toFin.val <<< 5) ||| opcode2.toFin.val) &&& 0xff203c00#32) = 0x1e202000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero op.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero opcode2.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 opcode2.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero op.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero opcode2.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | fpImm ftype imm8 rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e201000 ||| (ftype.toFin.val <<< 22) |||
        (imm8.toFin.val <<< 13) ||| rd.toFin.val) &&& 0xff201fe0#32) = 0x1e201000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero imm8.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero imm8.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | fpCondCompare ftype rm cond rn op nzcv =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e200400 ||| (ftype.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (cond.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) |||
        (boolNat op <<< 4) ||| nzcv.toFin.val) &&& 0xff200c00#32) = 0x1e200400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero cond.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_shift_zero (boolNat_lt op), bv32_and_zero nzcv.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpCondCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 nzcv.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero cond.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_shift_zero (boolNat_lt op), bv32_extract_zero nzcv.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero ftype.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero cond.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt,
      bv32_getLsbD_zero' nzcv.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | fpCondSelect ftype rm cond rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e200c00 ||| (ftype.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (cond.toFin.val <<< 12) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xff200c00#32) = 0x1e200c00#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero cond.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpCondSelect_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero cond.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
  | fpDataProc3 ftype o1 rm o0 ra rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1f000000 ||| (ftype.toFin.val <<< 22) |||
        (boolNat o1 <<< 21) ||| (rm.toFin.val <<< 16) ||| (boolNat o0 <<< 15) |||
        (ra.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xff000000#32) = 0x1f000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero ftype.toFin.isLt, bv32_and_shift_zero (boolNat_lt o1),
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero (boolNat_lt o0),
        bv32_and_shift_zero ra.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpDataProc3_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero ftype.toFin.isLt, bv32_extract_shift_zero (boolNat_lt o1),
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero (boolNat_lt o0),
      bv32_extract_shift_zero ra.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero ftype.toFin.isLt, bv32_getLsbD_shift_zero (boolNat_lt o1),
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero (boolNat_lt o0),
      bv32_getLsbD_shift_zero ra.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt,
      bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | fpFixedConv sfBit ftype rmode opcode scale rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e000000 ||| (boolNat sfBit <<< 31) |||
        (ftype.toFin.val <<< 22) ||| (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) |||
        (scale.toFin.val <<< 10) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x7f200000#32) = 0x1e000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt sfBit), bv32_and_shift_zero ftype.toFin.isLt,
        bv32_and_shift_zero rmode.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero scale.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fpFixedConv_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt sfBit), bv32_extract_shift_zero ftype.toFin.isLt,
      bv32_extract_shift_zero rmode.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero scale.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero ftype.toFin.isLt, bv32_getLsbD_shift_zero rmode.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero scale.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

private theorem decode_simdFmulElem2s_of_mask {w : BitVec 32} (hw : (w &&& 0xffc0f400#32) = 0x0f809000#32) :
    Arm64.decode w = some (.simdFmulElem2s (w.extractLsb' 11 1 ++ w.extractLsb' 21 1)
      (w.extractLsb' 16 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdElem_of_mask {w : BitVec 32} {op : SimdElemInstr}
    (h1 : (w &&& 0x9f000400#32) = 0x0f000000#32 ∨ (w &&& 0xdf000400#32) = 0x5f000000#32)
    (hnoFmul2s : ((w &&& 0xffc0f400#32) == 0x0f809000#32) = false)
    (hdec : decodeSimdElem w = some op) :
    Arm64.decode w = some (.simdElem op) := by
  unfold Arm64.decode
  rcases h1 with hw | hw
  · simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, hnoFmul2s, hdec,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, hdec,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
private theorem encodeFastNat_sound_10 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .simdFmulElem2s _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdElem _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | simdFmulElem2s idx rm rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hi0 : Nat.land idx.toFin.val 1 < 2 ^ 1 := by
      change idx.toFin.val &&& 1 < 2
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hi1 : Nat.shiftRight idx.toFin.val 1 < 2 ^ 1 := by
      change idx.toFin.val >>> 1 < 2
      rw [Nat.shiftRight_eq_div_pow]; have := idx.toFin.isLt; omega
    have hw : (BitVec.ofNat 32 (0x0f809000 ||| (Nat.land idx.toFin.val 1 <<< 21) |||
        (rm.toFin.val <<< 16) ||| (Nat.shiftRight idx.toFin.val 1 <<< 11) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffc0f400#32) = 0x0f809000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hi0, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero hi1, bv32_and_shift_zero rn.toFin.isLt,
        bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdFmulElem2s_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero hi0, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero hi1, bv32_extract_shift_zero rn.toFin.isLt,
      bv32_extract_zero rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, bv_ofNat_toFin]
    congr 2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : idx.toFin.val < 4 := idx.toFin.isLt
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [BitVec.getLsbD_append, (by decide : 0 < 1), ↓reduceIte, BitVec.getLsbD_ofNat,
        decide_true, Bool.true_and]
      change (idx.toFin.val &&& 1).testBit 0 = idx.toFin.val.testBit 0
      simp [Nat.testBit_and]
    · simp only [BitVec.getLsbD_append, (by decide : ¬(1 < 1)), ↓reduceIte, BitVec.getLsbD_ofNat,
        (by decide : 1 - 1 < 1), decide_true, Bool.true_and]
      change (idx.toFin.val >>> 1).testBit 0 = idx.toFin.val.testBit 1
      rw [Nat.testBit_shiftRight]
  | simdElem op =>
    cases op with
    | int scalar q iop is32 index rm rn rd =>
      dsimp only [encodeFastNat] at h
      have hu_lt : simdElemIntU iop < 2 ^ 1 := by
        cases iop with | mlal b | mlsl b | mull b => cases b <;> decide | _ => decide
      have hopc_lt : simdElemIntOpc iop < 2 ^ 4 := by
        cases iop with | mlal b | mlsl b | mull b => cases b <;> decide | _ => decide
      have hrm4_lt : Nat.land rm.toFin.val 15 < 2 ^ 4 := by
        change rm.toFin.val &&& 15 < 16
        rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hstep : ∀ (baseW sz l m hbit : Nat),
          (!scalar || (q && iop.supportsScalar)) = true →
          (baseW = 0x5f000000 ∧ scalar = true ∨ baseW = (0x0f000000 ||| (boolNat q <<< 30)) ∧ scalar = false) →
          sz < 2 ^ 2 → l < 2 ^ 1 → m < 2 ^ 1 → hbit < 2 ^ 1 →
          decodeSimdElemIntIndex (BitVec.ofNat 2 sz) (hbit == 1) (l == 1) (m == 1) (BitVec.ofNat 4 (Nat.land rm.toFin.val 15)) =
            some (is32, index, rm) →
          Arm64.decode (BitVec.ofNat 32 (baseW ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
            (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
            (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)) =
          some (.simdElem (.int scalar q iop is32 index rm rn rd)) := by
        intro baseW sz l m hbit hokSc hbase hsz hl hm hh hdecIdx
        have hbit_eq : ∀ (x k : Nat), x < 2 → k < 32 →
            (BitVec.ofNat 32 (x <<< k)).getLsbD k = (x == 1) := by
          intro x k hx hk
          rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
          · simp [BitVec.getLsbD_ofNat, hk]
          · simp [BitVec.getLsbD_ofNat, hk, Nat.testBit_shiftLeft]
        have hnoFmul2s : ((BitVec.ofNat 32 (baseW ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
            (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
            (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xffc0f400#32) == 0x0f809000#32) = false := by
          apply beq_false_of_ne; intro heq
          have he := congrArg (fun v => v.extractLsb' 12 4) heq
          have hm1 : (0xffc0f400#32 : BitVec 32).extractLsb' 12 4 = BitVec.allOnes 4 := by decide
          have hp1 : (0x0f809000#32 : BitVec 32).extractLsb' 12 4 = 9#4 := by decide
          rw [BitVec.extractLsb'_and, hm1, BitVec.and_allOnes, hp1] at he
          rcases hbase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
            simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
              bv32_extract_shift_self, bv32_extract_const_zero,
              bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero hu_lt,
              bv32_extract_shift_zero hsz, bv32_extract_shift_zero hl, bv32_extract_shift_zero hm,
              bv32_extract_shift_zero hrm4_lt, bv32_extract_shift_zero hh,
              bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
              BitVec.or_zero, BitVec.zero_or] at he
            cases iop with
            | mlal b | mlsl b | mull b => cases b <;> simp [simdElemIntOpc] at he
            | _ => simp [simdElemIntOpc] at he)
        rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hq : q = true := by simp at hokSc; exact hokSc.1
          have hsupp : iop.supportsScalar = true := by simp at hokSc; exact hokSc.2
          subst hq
          have hw : (BitVec.ofNat 32 (0x5f000000 ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
              (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
              (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xdf000400#32) = 0x5f000000#32 := by
            simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
              bv32_and_shift_zero hu_lt, bv32_and_shift_zero hsz, bv32_and_shift_zero hl,
              bv32_and_shift_zero hm, bv32_and_shift_zero hrm4_lt, bv32_and_shift_zero hopc_lt,
              bv32_and_shift_zero hh, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt,
              BitVec.or_zero]; rfl
          have hdecElem : decodeSimdElem (BitVec.ofNat 32 (0x5f000000 ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
              (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
              (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)) =
              some (.int true true iop is32 index rm rn rd) := by
            unfold decodeSimdElem
            dsimp only []
            rw [hw, beq_self_eq_true, Bool.or_true, Bool.not_true]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
              bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
              bv32_extract_shift_zero hu_lt, bv32_extract_shift_zero hsz, bv32_extract_shift_zero hl,
              bv32_extract_shift_zero hm, bv32_extract_shift_zero hrm4_lt, bv32_extract_shift_zero hopc_lt,
              bv32_extract_shift_zero hh, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
              bv32_getLsbD_const_false, bv32_getLsbD_const_true,
              bv32_getLsbD_shift_zero hu_lt, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hl,
              bv32_getLsbD_shift_zero hm, bv32_getLsbD_shift_zero hrm4_lt, bv32_getLsbD_shift_zero hopc_lt,
              bv32_getLsbD_shift_zero hh, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
              BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
              bv_ofNat_toFin, hbit_eq (simdElemIntU iop) 29 hu_lt (by decide),
              hbit_eq l 21 hl (by decide), hbit_eq m 20 hm (by decide),
              hbit_eq hbit 11 hh (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt]
            cases iop with
            | mlal b | mlsl b | mull b => cases b <;> simp [SimdElemIntOp.supportsScalar] at hsupp
            | mul | mla | mls => simp [SimdElemIntOp.supportsScalar] at hsupp
            | sqdmlal | sqdmlsl | sqdmull | sqdmulh | sqrdmulh | sqrdmlah | sqrdmlsh =>
              dsimp only [simdElemIntU, simdElemIntOpc]; rw [hdecIdx]; rfl
          exact decode_simdElem_of_mask (Or.inr hw) hnoFmul2s hdecElem
        · have hw : (BitVec.ofNat 32 ((0x0f000000 ||| (boolNat q <<< 30)) ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
              (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
              (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f000400#32) = 0x0f000000#32 := by
            simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
              bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero hu_lt, bv32_and_shift_zero hsz,
              bv32_and_shift_zero hl, bv32_and_shift_zero hm, bv32_and_shift_zero hrm4_lt,
              bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hh, bv32_and_shift_zero rn.toFin.isLt,
              bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
          have hnotSc : ((BitVec.ofNat 32 ((0x0f000000 ||| (boolNat q <<< 30)) ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
              (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
              (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xdf000400#32) == 0x5f000000#32) = false :=
            bv32_mask_ne hw (by decide)
          have hdecElem : decodeSimdElem (BitVec.ofNat 32 ((0x0f000000 ||| (boolNat q <<< 30)) ||| (simdElemIntU iop <<< 29) ||| (sz <<< 22) |||
              (l <<< 21) ||| (m <<< 20) ||| (Nat.land rm.toFin.val 15 <<< 16) |||
              (simdElemIntOpc iop <<< 12) ||| (hbit <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)) =
              some (.int false q iop is32 index rm rn rd) := by
            unfold decodeSimdElem
            dsimp only []
            rw [hw, hnotSc, beq_self_eq_true, Bool.true_or, Bool.not_true]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
              bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
              bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero hu_lt, bv32_extract_shift_zero hsz,
              bv32_extract_shift_zero hl, bv32_extract_shift_zero hm, bv32_extract_shift_zero hrm4_lt,
              bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hh, bv32_extract_shift_zero rn.toFin.isLt,
              bv32_extract_zero rd.toFin.isLt, bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
              bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero hu_lt, bv32_getLsbD_shift_zero hsz,
              bv32_getLsbD_shift_zero hl, bv32_getLsbD_shift_zero hm, bv32_getLsbD_shift_zero hrm4_lt,
              bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hh, bv32_getLsbD_shift_zero rn.toFin.isLt,
              bv32_getLsbD_zero' rd.toFin.isLt, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
              bv_ofNat_toFin, hbit_eq (simdElemIntU iop) 29 hu_lt (by decide),
              hbit_eq l 21 hl (by decide), hbit_eq m 20 hm (by decide),
              hbit_eq hbit 11 hh (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt]
            cases iop with
            | mlal b | mlsl b | mull b => cases b <;> (dsimp only [simdElemIntU, simdElemIntOpc]; rw [hdecIdx]; rfl)
            | _ => dsimp only [simdElemIntU, simdElemIntOpc]; rw [hdecIdx]; rfl
          exact decode_simdElem_of_mask (Or.inl hw) hnoFmul2s hdecElem
      cases is32
      · dsimp only [] at h
        cases hok : ((!scalar || (q && iop.supportsScalar)) && Nat.blt rm.toFin.val 16) with
        | false => rw [hok] at h; cases h
        | true =>
        rw [hok] at h; injection h with h; subst h
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hokSc, hokIdx⟩
        have hrm_lt : rm.toFin.val < 16 := Nat.blt_eq.mp hokIdx
        have hl : Nat.land (Nat.shiftRight index.toFin.val 1) 1 < 2 := by
          change (index.toFin.val >>> 1) &&& 1 < 2
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have hm : Nat.land index.toFin.val 1 < 2 := by
          change index.toFin.val &&& 1 < 2
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have hh : Nat.shiftRight index.toFin.val 2 < 2 := by
          change index.toFin.val >>> 2 < 2
          rw [Nat.shiftRight_eq_div_pow]; have := index.toFin.isLt; omega
        have hdec : decodeSimdElemIntIndex (BitVec.ofNat 2 1)
            (Nat.shiftRight index.toFin.val 2 == 1) (Nat.land (Nat.shiftRight index.toFin.val 1) 1 == 1)
            (Nat.land index.toFin.val 1 == 1) (BitVec.ofNat 4 (Nat.land rm.toFin.val 15)) =
            some (false, index, rm) := by
          unfold decodeSimdElemIntIndex; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          constructor
          · exact (by decide : ∀ idx : BitVec 3,
              BitVec.ofBool (Nat.shiftRight idx.toFin.val 2 == 1) ++
              BitVec.ofBool (Nat.land (Nat.shiftRight idx.toFin.val 1) 1 == 1) ++
              BitVec.ofBool (Nat.land idx.toFin.val 1 == 1) = idx) index
          · apply BitVec.eq_of_toNat_eq
            have hrm_lt' : rm.toNat < 16 := hrm_lt
            change (0#1 ++ BitVec.ofNat 4 (rm.toNat &&& 15)).toNat = rm.toNat
            rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hrm_lt']
            simp [BitVec.toNat_append, Nat.mod_eq_of_lt hrm_lt']
        cases scalar <;> dsimp only []
        · exact hstep _ 1 _ _ _ hokSc (Or.inr ⟨rfl, rfl⟩) (by decide) hl hm hh hdec
        · exact hstep _ 1 _ _ _ hokSc (Or.inl ⟨rfl, rfl⟩) (by decide) hl hm hh hdec
      · dsimp only [] at h
        cases hok : ((!scalar || (q && iop.supportsScalar)) && Nat.blt index.toFin.val 4) with
        | false => rw [hok] at h; cases h
        | true =>
        rw [hok] at h; injection h with h; subst h
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hokSc, hokIdx⟩
        have hidx_lt : index.toFin.val < 4 := Nat.blt_eq.mp hokIdx
        have hl : Nat.land index.toFin.val 1 < 2 := by
          change index.toFin.val &&& 1 < 2
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have hm : Nat.shiftRight rm.toFin.val 4 < 2 := by
          change rm.toFin.val >>> 4 < 2
          rw [Nat.shiftRight_eq_div_pow]; have := rm.toFin.isLt; omega
        have hh : Nat.land (Nat.shiftRight index.toFin.val 1) 1 < 2 := by
          change (index.toFin.val >>> 1) &&& 1 < 2
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have hdec : decodeSimdElemIntIndex (BitVec.ofNat 2 2)
            (Nat.land (Nat.shiftRight index.toFin.val 1) 1 == 1) (Nat.land index.toFin.val 1 == 1)
            (Nat.shiftRight rm.toFin.val 4 == 1) (BitVec.ofNat 4 (Nat.land rm.toFin.val 15)) =
            some (true, index, rm) := by
          unfold decodeSimdElemIntIndex
          simp only [(by decide : (BitVec.ofNat 2 2 == 1#2) = false), Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
          constructor
          · exact (by decide : ∀ idx : BitVec 3, idx.toFin.val < 4 →
              0#1 ++ BitVec.ofBool (Nat.land (Nat.shiftRight idx.toFin.val 1) 1 == 1) ++
              BitVec.ofBool (Nat.land idx.toFin.val 1 == 1) = idx) index hidx_lt
          · apply BitVec.eq_of_toNat_eq
            have hrm32 : rm.toNat < 32 := rm.toFin.isLt
            have hsr : Nat.shiftRight rm.toFin.val 4 = rm.toNat / 16 := by
              change rm.toNat >>> 4 = rm.toNat / 16; simp [Nat.shiftRight_eq_div_pow]
            have hmd : Nat.land rm.toFin.val 15 = rm.toNat % 16 := by
              change rm.toNat &&& 15 = rm.toNat % 16
              rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            rw [hsr, hmd]
            have h16 : ∀ k : Fin 16, (16 ||| k.val) = 16 + k.val := by decide
            rcases (by omega : rm.toNat / 16 = 0 ∨ rm.toNat / 16 = 1) with hq0 | hq1
            · rw [hq0]; simp [BitVec.toNat_append, Nat.mod_eq_of_lt (by omega : rm.toNat % 16 < 16)]; omega
            · rw [hq1]; simp [BitVec.toNat_append, Nat.mod_eq_of_lt (by omega : rm.toNat % 16 < 16)]
              have h16' := h16 ⟨rm.toNat % 16, by omega⟩
              dsimp only [] at h16'
              rw [h16']; omega
        cases scalar <;> dsimp only []
        · exact hstep _ 2 _ _ _ hokSc (Or.inr ⟨rfl, rfl⟩) (by decide) hl hm hh hdec
        · exact hstep _ 2 _ _ _ hokSc (Or.inl ⟨rfl, rfl⟩) (by decide) hl hm hh hdec
    | _ => cases h
  | _ => trivial

private theorem encodeFastNat_sound {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    Arm64.decode (BitVec.ofNat 32 n) = some inst := by
  cases inst with
  | nop => exact encodeFastNat_sound_1 h
  | adr _ _ _ => exact encodeFastNat_sound_1 h
  | addSubImm _ _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | moveWide _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | bitfield _ _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | extr _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | b _ => exact encodeFastNat_sound_1 h
  | bl _ => exact encodeFastNat_sound_2 h
  | cbz _ _ _ _ => exact encodeFastNat_sound_2 h
  | tbz _ _ _ _ _ => exact encodeFastNat_sound_2 h
  | bCond _ _ => exact encodeFastNat_sound_2 h
  | br _ => exact encodeFastNat_sound_2 h
  | blr _ => exact encodeFastNat_sound_2 h
  | ret _ => exact encodeFastNat_sound_2 h
  | logicalShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubExt _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubCarry _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condCompareReg _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condCompareImm _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condSelect _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | dataProc1 _ _ _ _ => exact encodeFastNat_sound_4 h
  | dataProc2 _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | dataProc3 _ _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | ldp _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | stp _ _ _ _ => exact encodeFastNat_sound_4 h
  | ldr _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | str _ _ _ => exact encodeFastNat_sound_4 h
  | ldpSimd _ _ _ _ => exact encodeFastNat_sound_5 h
  | stpSimd _ _ _ _ => exact encodeFastNat_sound_5 h
  | ldrSimd _ _ _ => exact encodeFastNat_sound_5 h
  | strSimd _ _ _ => exact encodeFastNat_sound_5 h
  | fmovGprVec _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdImmShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdInsDup _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdThreeSame _ _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdTwoRegMisc _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdPermute _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdExt _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | ldarStlr _ _ _ _ => exact encodeFastNat_sound_7 h
  | ldxr _ _ _ _ => exact encodeFastNat_sound_7 h
  | stxr _ _ _ _ _ => exact encodeFastNat_sound_7 h
  | cas _ _ _ _ _ _ => exact encodeFastNat_sound_7 h
  | atomicRmw _ _ _ _ _ _ _ => exact encodeFastNat_sound_7 h
  | ldapr _ _ _ => exact encodeFastNat_sound_7 h
  | sysReg _ _ _ => exact encodeFastNat_sound_7 h
  | barrier _ _ => exact encodeFastNat_sound_7 h
  | hint _ => exact encodeFastNat_sound_7 h
  | msrDitImm _ => exact encodeFastNat_sound_7 h
  | dcZva _ => exact encodeFastNat_sound_7 h
  | dcCvau _ => exact encodeFastNat_sound_7 h
  | icIvau _ => exact encodeFastNat_sound_7 h
  | ldrLit _ _ _ _ => exact encodeFastNat_sound_7 h
  | ldrSimdLit _ _ _ => exact encodeFastNat_sound_7 h
  | simdAcrossLanes _ _ _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdTbl _ _ _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdDupScalar _ _ _ => exact encodeFastNat_sound_8a h
  | simdThreeDiff _ _ _ _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdPmull _ _ _ _ _ => exact encodeFastNat_sound_8a h
  | aes _ _ _ => exact encodeFastNat_sound_8a h
  | cryptoSha2Reg _ _ _ => exact encodeFastNat_sound_8a h
  | cryptoSha3Reg _ _ _ _ => exact encodeFastNat_sound_8a h
  | cryptoSha512Reg2 _ _ => exact encodeFastNat_sound_8a h
  | cryptoSha512Reg3 _ _ _ _ => exact encodeFastNat_sound_8a h
  | cryptoSha3FourReg _ _ _ _ _ => exact encodeFastNat_sound_8a h
  | cryptoXar _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdAddpScalar _ _ => exact encodeFastNat_sound_8a h
  | simdShlScalar _ _ _ => exact encodeFastNat_sound_8a h
  | simdFabdScalar _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdIntToFpScalar _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdFpToIntScalar _ _ _ _ => exact encodeFastNat_sound_8a h
  | simdFaddpScalar _ _ _ => exact encodeFastNat_sound_8a h
  | simdLd1r _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLd2r _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLd3r _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLd4r _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLdSt1Multi _ _ _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLdStMulti _ _ _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | simdLdSt1Single _ _ _ _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | st1SinglePost _ _ _ _ _ _ _ => exact encodeFastNat_sound_8b h
  | fpDataProc1 _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpDataProc2 _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpCompare _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpImm _ _ _ => exact encodeFastNat_sound_9 h
  | fpCondCompare _ _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpCondSelect _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpDataProc3 _ _ _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | fpFixedConv _ _ _ _ _ _ _ => exact encodeFastNat_sound_9 h
  | simdFmulElem2s _ _ _ _ => exact encodeFastNat_sound_10 h
  | simdElem _ => exact encodeFastNat_sound_10 h
  | _ => cases h


public theorem decode_of_encodeFastNat (inst : Instr) (n : Nat)
    (h : encodeFastNat inst = some n) :
    Arm64.decode (BitVec.ofNat 32 n) = some inst :=
  encodeFastNat_sound h

public theorem decode_of_checkLogicalImmFast (n : Nat) (width : RegWidth) (op : LogicalOp)
    (rd rn : Reg) (mask : BitVec 64)
    (h : checkLogicalImmFast n width op rd rn mask = true) :
    Arm64.decode (BitVec.ofNat 32 n) = some (.logicalImm width op rd rn mask) :=
  checkLogicalImmFast_sound h

end AtomSep.FastDecode
