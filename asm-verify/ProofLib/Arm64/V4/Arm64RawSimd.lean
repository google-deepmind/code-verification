/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.ISA.Eval
public import Arm64.Trusted.Linux.State
public import Arm64.Trusted.Linux.Effects
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.BV.EvalPure
public import ProofLib.Arm64.Effects.Theory

/-!
# Parameterized Pure AArch64 SIMD & `FMOV` Raw Islands (`ProofLib.Arm64.V4.Arm64RawSimd`)

- **Layer / Role**: `ProofLib` untrusted V4 AArch64 backend (`0 TCB`).
- **Purpose**: Extends `ProofLib.Arm64.V4.Arm64Raw` with parameterized pure AArch64 SIMD and
  bitwise `FMOV` island families at disjoint `RawId ≥ 0x100` matching
  `tools/vdec/vdec-arm64/src/raw_islands.rs` bit-for-bit:
  1. `0x100..0x107`: scalar integer ↔ `v128` bitcasts (table/rel only, used by SIMD memory rules);
  2. `0x110..0x115`, `0x127..0x128`: bitwise `FMOV` GPR ↔ vector (GPR `< 31`) and zero-GPR
     transfers (`.leakInputs`); `0x116..0x117`: Vec ↔ Vec `FMOV s, s` / `FMOV d, d` (`.varTime`);
     `0x118`: AAPCS64 low-64-bit `d8..d15` call-preservation relation (table/rel only,
     `.pureUndef`, `.ditSafe`);
  3. `0x200..0x3ff`: `SimdThreeSame` (bitwise, `UQSUB`, compares, shifts, min/max, add/sub, mul/pmul, `ADDP`);
  4. `0x400..0x5ff`: `SimdTwoRegMisc` (`REV64`/`REV32`/`REV16`, `CNT.8B`, `NOT`/`MVN`, zero-compares, `ABS`/`NEG`);
  5. `0x600..0x7ff`: `SimdAcrossLanes` (`SADDLV`/`UADDLV`, `SMAXV`/`UMAXV`, `SMINV`/`UMINV`, `ADDV`);
  6. `0x800..0x83f`: `SimdPermute` (`UZP1`/`TRN1`/`ZIP1`/`UZP2`/`TRN2`/`ZIP2`);
  7. `0x840..0x85f`: `SimdExt` (`EXT`);
  8. `0x860`: `SimdAddpScalar` (`ADDP Dd, Vn.2D`);
  9. `0x880..0x88f`: `SimdTbl` (`TBL`/`TBX`);
  10. `0x1000..0x17ff`: `SimdInsDup` (`DUP`, `INS`, `UMOV`, `SMOV`, GPR `< 31`);
  11. `0x4000..0x7fff`: `SimdImmShift` (`immh ≠ 0` non-saturating `.ditSafe` integer shifts).
-/

set_option autoImplicit false

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

/-! ## 1. Structured Key & Bijective `RawId ≥ 0x100` Encoding -/

/-- Boolean to `0`/`1` `Nat` conversion for bit-packed `RawId` arithmetic. -/
@[expose, reducible] public def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Compact `0..3` index for scalar integer width `W` in bit-packed `RawId` arithmetic. -/
@[expose, reducible] public def wToNat : W → Nat
  | .w8  => 0
  | .w16 => 1
  | .w32 => 2
  | .w64 => 3

/-- Inverse of `wToNat` on `0..3`. -/
@[expose, reducible] public def wOfNat : Nat → W
  | 0 => .w8
  | 1 => .w16
  | 2 => .w32
  | _ => .w64

/-- Map AArch64 2-bit element size (`0=B8, 1=H16, 2=S32, 3=D64`) to core scalar width `W`. -/
@[expose, reducible] public def simdSizeToW (size : BitVec 2) : W :=
  wOfNat size.toNat

/-- Structured identifier for parameterized AArch64 SIMD & `FMOV` raw islands (`RawId ≥ 0x100`). -/
public inductive SimdRawKey where
  | scalarToV128 (w : W)
  | v128ToScalar (w : W)
  | simdReplicate (q : Bool) (size : BitVec 2)
  | fmovWFromS
  | fmovXFromD
  | fmovXFromVD1
  | fmovSFromW
  | fmovDFromX
  | fmovVD1FromX
  | fmovSFromS
  | fmovDFromD
  | preserveLow64
  | fnegF64
  | fmovF32
  | fmovF64
  | ucvtfF32U32
  | ucvtfF32U64
  | ucvtfF64U32
  | ucvtfF64U64
  | fmulF32
  | fmulF64
  | fnegF32
  | faddF64
  | fsubF64
  | scvtfF64S32
  | scvtfF64S64
  | fmovZero
  | fmovVD1Zero
  | fabsF32
  | fabsF64
  | fsqrtF32
  | fcvt32To64
  | fcvt64To32
  | scvtfF32S32
  | scvtfF32S64
  | fcvtIntF64 (sf unsigned : Bool) (rmode : BitVec 2)
  | frintF64 (opc3 : BitVec 3)
  | fcmpF64 (withZero signalNaN : Bool)
  | fp2Op (isF64 : Bool) (opcode : BitVec 4)
  | fp3Op (isF64 o1 o0 : Bool)
  | fcvta (isF64 sf unsigned : Bool)
  | fcvtIntF32 (sf unsigned : Bool) (rmode : BitVec 2)
  | frintF32 (opc3 : BitVec 3)
  | fcmpF32 (withZero signalNaN : Bool)
  | fabdF32
  | fabdF64
  | simdIntToFpScalar (unsigned is64 : Bool)
  | simdFpToIntScalar (unsigned is64 : Bool)
  | fpFixedToF64 (sf unsigned : Bool) (scale : BitVec 6)
  | fcvtzFixedF64 (sf unsigned : Bool) (scale : BitVec 6)
  | fmovImm (isF64 : Bool) (imm8 : BitVec 8)
  | fpFixedToF32 (sf unsigned : Bool) (scale : BitVec 6)
  | fcvtzFixedF32 (sf unsigned : Bool) (scale : BitVec 6)
  | fccmp (isF64 : Bool) (cond : BitVec 4) (signalNaN : Bool) (nzcv : BitVec 4)
  | threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
  | ext (q : Bool) (imm4 : BitVec 4)
  | addpScalar
  | tbl (q : Bool) (len : BitVec 2) (isTbx : Bool)
  | dupScalar (imm5 : BitVec 5)
  | cryptoSha2Reg (opcode : BitVec 5)
  | cryptoSha3Reg (opcode : BitVec 3)
  | cryptoSha512Reg2
  | cryptoSha512Reg3 (opcode : BitVec 2)
  | threeDiff (q u : Bool) (size : BitVec 2) (opcode : BitVec 4)
  | simdLaneInsert (w : W) (idx : BitVec 4)
  | simdLaneExtract (w : W) (idx : BitVec 4)
  | simdDeinterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (regIdx : BitVec 2)
  | simdInterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (chunkIdx : BitVec 2)
  | insDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
  | immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5)
  | modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
  deriving Repr

@[expose] public section
deriving instance DecidableEq for SimdRawKey
end

private theorem ite_true_of {α : Type _} {c : Prop} [Decidable c] {t e : α} (h : c) :
    (if c then t else e) = t := by
  split
  · rfl
  · contradiction

private theorem ite_false_of {α : Type _} {c : Prop} [Decidable c] {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by
  split
  · contradiction
  · rfl

private theorem ite_false_bool {α : Type _} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by
  rw [h]; rfl

private theorem none_eq_some_elim {α : Type _} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P := by
  cases h

namespace SimdRawKey

/-- Encode a `SimdRawKey` to its frozen numeric `RawId ≥ 0x100`. -/
@[expose] public def toRawId : SimdRawKey → RawId
  | .scalarToV128 .w8  => 0x100
  | .scalarToV128 .w16 => 0x101
  | .scalarToV128 .w32 => 0x102
  | .scalarToV128 .w64 => 0x103
  | .v128ToScalar .w8  => 0x104
  | .v128ToScalar .w16 => 0x105
  | .v128ToScalar .w32 => 0x106
  | .v128ToScalar .w64 => 0x107
  | .simdReplicate q size =>
      0x130 + boolToNat q * 4 + size.toNat
  | .fmovWFromS        => 0x110
  | .fmovXFromD        => 0x111
  | .fmovXFromVD1      => 0x112
  | .fmovSFromW        => 0x113
  | .fmovDFromX        => 0x114
  | .fmovVD1FromX      => 0x115
  | .fmovSFromS        => 0x116
  | .fmovDFromD        => 0x117
  | .preserveLow64     => 0x118
  | .fnegF64           => 0x119
  | .fmovF32           => 0x11a
  | .fmovF64           => 0x11b
  | .ucvtfF32U32       => 0x11c
  | .ucvtfF32U64       => 0x11d
  | .ucvtfF64U32       => 0x11e
  | .ucvtfF64U64       => 0x11f
  | .fmulF32           => 0x120
  | .fmulF64           => 0x121
  | .fnegF32           => 0x122
  | .faddF64           => 0x123
  | .fsubF64           => 0x124
  | .scvtfF64S32       => 0x125
  | .scvtfF64S64       => 0x126
  | .fmovZero          => 0x127
  | .fmovVD1Zero       => 0x128
  | .fabsF32           => 0x129
  | .fabsF64           => 0x12a
  | .fsqrtF32          => 0x12b
  | .fcvt32To64        => 0x12c
  | .fcvt64To32        => 0x12d
  | .scvtfF32S32       => 0x12e
  | .scvtfF32S64       => 0x12f
  | .fcvtIntF64 sf unsigned rmode =>
      0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat
  | .frintF64 opc3 =>
      0x150 + opc3.toNat
  | .fcmpF64 withZero signalNaN =>
      0x158 + boolToNat withZero * 2 + boolToNat signalNaN
  | .fp2Op isF64 opcode =>
      0x160 + boolToNat isF64 * 16 + opcode.toNat
  | .fp3Op isF64 o1 o0 =>
      0x180 + boolToNat isF64 * 4 + boolToNat o1 * 2 + boolToNat o0
  | .fcvta isF64 sf unsigned =>
      0x188 + boolToNat isF64 * 4 + boolToNat sf * 2 + boolToNat unsigned
  | .fcvtIntF32 sf unsigned rmode =>
      0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat
  | .frintF32 opc3 =>
      0x1a0 + opc3.toNat
  | .fcmpF32 withZero signalNaN =>
      0x1a8 + boolToNat withZero * 2 + boolToNat signalNaN
  | .fabdF32 => 0x1ac
  | .fabdF64 => 0x1ad
  | .simdIntToFpScalar unsigned is64 =>
      0x1b0 + boolToNat unsigned * 2 + boolToNat is64
  | .simdFpToIntScalar unsigned is64 =>
      0x1b4 + boolToNat unsigned * 2 + boolToNat is64
  | .fpFixedToF64 sf unsigned scale =>
      0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fcvtzFixedF64 sf unsigned scale =>
      0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fmovImm isF64 imm8 =>
      0xe00 + boolToNat isF64 * 256 + imm8.toNat
  | .fpFixedToF32 sf unsigned scale =>
      0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fcvtzFixedF32 sf unsigned scale =>
      0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fccmp isF64 cond signalNaN nzcv =>
      0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 + boolToNat signalNaN * 16 + nzcv.toNat
  | .threeSame q u size opcode =>
      0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .twoRegMisc q u size opcode =>
      0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .acrossLanes q u size opcode =>
      0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .permute q size opcode =>
      0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat
  | .ext q imm4 =>
      0x840 + boolToNat q * 16 + imm4.toNat
  | .addpScalar =>
      0x860
  | .tbl q len isTbx =>
      0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx
  | .dupScalar imm5 =>
      0x8a0 + imm5.toNat
  | .cryptoSha2Reg opcode =>
      0x8c0 + opcode.toNat
  | .cryptoSha3Reg opcode =>
      0x8e0 + opcode.toNat
  | .cryptoSha512Reg2 =>
      0x8e8
  | .cryptoSha512Reg3 opcode =>
      0x8ec + opcode.toNat
  | .threeDiff q u size opcode =>
      0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat
  | .simdLaneInsert w idx =>
      0xa00 + wToNat w * 16 + idx.toNat
  | .simdLaneExtract w idx =>
      0xa40 + wToNat w * 16 + idx.toNat
  | .simdDeinterleave q size selemSub2 regIdx =>
      0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat
  | .simdInterleave q size selemSub2 chunkIdx =>
      0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat
  | .insDup q op imm5 imm4 =>
      0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat
  | .immShift q op immh immb opcode =>
      0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
        immh.toNat * 256 + immb.toNat * 32 + opcode.toNat
  | .modImmRmw q op cmode imm8 =>
      0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
        cmode.toNat * 256 + imm8.toNat

/-- Decode a numeric `RawId` back into a `SimdRawKey`, returning `none` for legacy IDs `< 0x100`
    and unallocated gaps. -/
@[expose] public def ofRawId? (r : RawId) : Option SimdRawKey :=
  if r < 0x100 then none
  else if r < 0x200 then
    if r < 0x140 then
      match r with
      | 0x100 => some (.scalarToV128 .w8)
      | 0x101 => some (.scalarToV128 .w16)
      | 0x102 => some (.scalarToV128 .w32)
      | 0x103 => some (.scalarToV128 .w64)
      | 0x104 => some (.v128ToScalar .w8)
      | 0x105 => some (.v128ToScalar .w16)
      | 0x106 => some (.v128ToScalar .w32)
      | 0x107 => some (.v128ToScalar .w64)
      | 0x110 => some .fmovWFromS
      | 0x111 => some .fmovXFromD
      | 0x112 => some .fmovXFromVD1
      | 0x113 => some .fmovSFromW
      | 0x114 => some .fmovDFromX
      | 0x115 => some .fmovVD1FromX
      | 0x116 => some .fmovSFromS
      | 0x117 => some .fmovDFromD
      | 0x118 => some .preserveLow64
      | 0x119 => some .fnegF64
      | 0x11a => some .fmovF32
      | 0x11b => some .fmovF64
      | 0x11c => some .ucvtfF32U32
      | 0x11d => some .ucvtfF32U64
      | 0x11e => some .ucvtfF64U32
      | 0x11f => some .ucvtfF64U64
      | 0x120 => some .fmulF32
      | 0x121 => some .fmulF64
      | 0x122 => some .fnegF32
      | 0x123 => some .faddF64
      | 0x124 => some .fsubF64
      | 0x125 => some .scvtfF64S32
      | 0x126 => some .scvtfF64S64
      | 0x127 => some .fmovZero
      | 0x128 => some .fmovVD1Zero
      | 0x129 => some .fabsF32
      | 0x12a => some .fabsF64
      | 0x12b => some .fsqrtF32
      | 0x12c => some .fcvt32To64
      | 0x12d => some .fcvt64To32
      | 0x12e => some .scvtfF32S32
      | 0x12f => some .scvtfF32S64
      | 0x130 => some (.simdReplicate false 0#2)
      | 0x131 => some (.simdReplicate false 1#2)
      | 0x132 => some (.simdReplicate false 2#2)
      | 0x133 => some (.simdReplicate false 3#2)
      | 0x134 => some (.simdReplicate true 0#2)
      | 0x135 => some (.simdReplicate true 1#2)
      | 0x136 => some (.simdReplicate true 2#2)
      | 0x137 => some (.simdReplicate true 3#2)
      | _ => none
    else if r < 0x150 then
      let off := r - 0x140
      some (.fcvtIntF64 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
    else if r < 0x158 then
      some (.frintF64 (BitVec.ofNat 3 (r - 0x150)))
    else if r < 0x15c then
      let off := r - 0x158
      some (.fcmpF64 (off / 2 == 1) (off % 2 == 1))
    else if r < 0x160 then none
    else if r < 0x180 then
      let off := r - 0x160
      some (.fp2Op (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
    else if r < 0x188 then
      let off := r - 0x180
      some (.fp3Op (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
    else if r < 0x190 then
      let off := r - 0x188
      some (.fcvta (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
    else if r < 0x1a0 then
      let off := r - 0x190
      some (.fcvtIntF32 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
    else if r < 0x1a8 then
      some (.frintF32 (BitVec.ofNat 3 (r - 0x1a0)))
    else if r < 0x1ac then
      let off := r - 0x1a8
      some (.fcmpF32 (off / 2 == 1) (off % 2 == 1))
    else if r == 0x1ac then
      some .fabdF32
    else if r == 0x1ad then
      some .fabdF64
    else if r < 0x1b0 then none
    else if r < 0x1b4 then
      let off := r - 0x1b0
      some (.simdIntToFpScalar (off / 2 == 1) (off % 2 == 1))
    else if r < 0x1b8 then
      let off := r - 0x1b4
      some (.simdFpToIntScalar (off / 2 == 1) (off % 2 == 1))
    else none
  else if r < 0x400 then
    let off := r - 0x200
    some (.threeSame (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x600 then
    let off := r - 0x400
    some (.twoRegMisc (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x800 then
    let off := r - 0x600
    some (.acrossLanes (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x840 then
    let off := r - 0x800
    some (.permute (off / 32 == 1) (BitVec.ofNat 2 ((off / 8) % 4)) (BitVec.ofNat 3 (off % 8)))
  else if r < 0x860 then
    let off := r - 0x840
    some (.ext (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
  else if r == 0x860 then
    some .addpScalar
  else if r < 0x880 then none
  else if r < 0x890 then
    let off := r - 0x880
    some (.tbl (off / 8 == 1) (BitVec.ofNat 2 ((off / 2) % 4)) (off % 2 == 1))
  else if r < 0x8a0 then none
  else if r < 0x8c0 then
    some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
  else if r < 0x8e0 then
    some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
  else if r < 0x8e8 then
    some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
  else if r == 0x8e8 then
    some .cryptoSha512Reg2
  else if r < 0x8ec then none
  else if r < 0x8f0 then
    some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
  else if r < 0x900 then none
  else if r < 0xa00 then
    let off := r - 0x900
    some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
      (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xa40 then
    let off := r - 0xa00
    some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xa80 then
    let off := r - 0xa40
    some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xb00 then none
  else if r < 0xb80 then
    let off := r - 0xb00
    some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
      (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
  else if r < 0xc00 then
    let off := r - 0xb80
    some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
      (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
  else if r < 0xd00 then
    let off := r - 0xc00
    some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0xe00 then
    let off := r - 0xd00
    some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x1000 then
    let off := r - 0xe00
    some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
  else if r < 0x1800 then
    let off := r - 0x1000
    some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
      (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0x1900 then
    let off := r - 0x1800
    some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x1a00 then
    let off := r - 0x1900
    some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x2000 then none
  else if r < 0x2400 then
    let off := r - 0x2000
    some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
      ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
  else if r < 0x4000 then none
  else if r < 0x8000 then
    let off := r - 0x4000
    some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
      (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
      (BitVec.ofNat 5 (off % 32)))
  else if r < 0xc000 then
    let off := r - 0x8000
    some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
      (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
  else none

private theorem bv_ofNat_eq {n : Nat} (x : BitVec n) (k : Nat) (h : k = x.toNat) :
    BitVec.ofNat n k = x :=
  BitVec.eq_of_toNat_eq (by simp [h])

private theorem if_beq_neg {α : Type _} {a b : Nat} {t e : α} (h : a ≠ b) :
    (if (a == b) = true then t else e) = e := by
  have hb : (a == b) = false := beq_false_of_ne h
  rw [hb]; rfl

private theorem boolToNat_lt (b : Bool) : boolToNat b < 2 := by
  cases b <;> decide

private theorem wToNat_lt (w : W) : wToNat w < 4 := by
  cases w <;> decide

private theorem unpack_hi_bool (b : Bool) (M r : Nat) (h : r < M) :
    ((boolToNat b * M + r) / M == 1) = b := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  cases b
  · change ((0 * M + r) / M == 1) = false
    rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt h]; rfl
  · change ((1 * M + r) / M == 1) = true
    rw [Nat.one_mul, Nat.add_div_left r hM, Nat.div_eq_of_lt h]; rfl

private theorem unpack_mid_bool (a : Nat) (b : Bool) (M r : Nat) (h : r < M) :
    (((a * (2 * M) + boolToNat b * M + r) / M) % 2 == 1) = b := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hEq : a * (2 * M) + boolToNat b * M + r = r + (a * 2 + boolToNat b) * M := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm]
  rw [hEq, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.mul_add_mod_self_right]
  cases b <;> rfl

private theorem unpack_lo_bool (a : Nat) (b : Bool) :
    ((a * 2 + boolToNat b) % 2 == 1) = b := by
  rw [Nat.mul_add_mod_self_right]
  cases b <;> rfl

private theorem unpack_mid_bv (a : Nat) {n : Nat} (x : BitVec n) (M r : Nat) (h : r < M) :
    BitVec.ofNat n (((a * (2 ^ n * M) + x.toNat * M + r) / M) % 2 ^ n) = x := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hEq : a * (2 ^ n * M) + x.toNat * M + r = r + (a * 2 ^ n + x.toNat) * M := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm]
  apply bv_ofNat_eq
  rw [hEq, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem unpack_lo_bv (a : Nat) {n : Nat} (x : BitVec n) :
    BitVec.ofNat n ((a * 2 ^ n + x.toNat) % 2 ^ n) = x := by
  apply bv_ofNat_eq
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem unpack_w (w : W) (r : Nat) (h : r < 16) :
    wOfNat ((wToNat w * 16 + r) / 16) = w := by
  have hEq : wToNat w * 16 + r = r + wToNat w * 16 := Nat.add_comm _ _
  rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 16), Nat.div_eq_of_lt h, Nat.zero_add]
  cases w <;> rfl

private theorem le_add_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem ofRawId?_ge_0x200 (r : Nat) (hlo : 0x200 ≤ r) :
    ofRawId? r =
      if r < 0x400 then
        let off := r - 0x200
        some (.threeSame (off / 256 == 1) ((off / 128) % 2 == 1)
          (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
      else if r < 0x600 then
        let off := r - 0x400
        some (.twoRegMisc (off / 256 == 1) ((off / 128) % 2 == 1)
          (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
      else if r < 0x800 then
        let off := r - 0x600
        some (.acrossLanes (off / 256 == 1) ((off / 128) % 2 == 1)
          (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
      else if r < 0x840 then
        let off := r - 0x800
        some (.permute (off / 32 == 1) (BitVec.ofNat 2 ((off / 8) % 4)) (BitVec.ofNat 3 (off % 8)))
      else if r < 0x860 then
        let off := r - 0x840
        some (.ext (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r == 0x860 then
        some .addpScalar
      else if r < 0x880 then none
      else if r < 0x890 then
        let off := r - 0x880
        some (.tbl (off / 8 == 1) (BitVec.ofNat 2 ((off / 2) % 4)) (off % 2 == 1))
      else if r < 0x8a0 then none
      else if r < 0x8c0 then
        some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
      else if r < 0x8e0 then
        some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
      else if r < 0x8e8 then
        some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
      else if r == 0x8e8 then
        some .cryptoSha512Reg2
      else if r < 0x8ec then none
      else if r < 0x8f0 then
        some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
      else if r < 0x900 then none
      else if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ite_false_of (c := r < 0x100) (by omega)).trans (ite_false_of (c := r < 0x200) (by omega))

private theorem ofRawId?_0x140_0x200 (r : Nat) (hlo : 0x140 ≤ r) (hhi : r < 0x200) :
    ofRawId? r =
      if r < 0x150 then
        let off := r - 0x140
        some (.fcvtIntF64 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
      else if r < 0x158 then
        some (.frintF64 (BitVec.ofNat 3 (r - 0x150)))
      else if r < 0x15c then
        let off := r - 0x158
        some (.fcmpF64 (off / 2 == 1) (off % 2 == 1))
      else if r < 0x160 then none
      else if r < 0x180 then
        let off := r - 0x160
        some (.fp2Op (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x188 then
        let off := r - 0x180
        some (.fp3Op (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
      else if r < 0x190 then
        let off := r - 0x188
        some (.fcvta (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
      else if r < 0x1a0 then
        let off := r - 0x190
        some (.fcvtIntF32 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
      else if r < 0x1a8 then
        some (.frintF32 (BitVec.ofNat 3 (r - 0x1a0)))
      else if r < 0x1ac then
        let off := r - 0x1a8
        some (.fcmpF32 (off / 2 == 1) (off % 2 == 1))
      else if r == 0x1ac then
        some .fabdF32
      else if r == 0x1ad then
        some .fabdF64
      else if r < 0x1b0 then none
      else if r < 0x1b4 then
        let off := r - 0x1b0
        some (.simdIntToFpScalar (off / 2 == 1) (off % 2 == 1))
      else if r < 0x1b8 then
        let off := r - 0x1b4
        some (.simdFpToIntScalar (off / 2 == 1) (off % 2 == 1))
      else none :=
  (ite_false_of (c := r < 0x100) (by omega)).trans
    ((ite_true_of (c := r < 0x200) hhi).trans (ite_false_of (c := r < 0x140) (by omega)))

private theorem ofRawId?_three (r : Nat) (hlo : 0x200 ≤ r) (hhi : r < 0x400) :
    ofRawId? r = some (.threeSame ((r - 0x200) / 256 == 1) (((r - 0x200) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x200) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x200) % 32))) :=
  (ofRawId?_ge_0x200 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_two (r : Nat) (hlo : 0x400 ≤ r) (hhi : r < 0x600) :
    ofRawId? r = some (.twoRegMisc ((r - 0x400) / 256 == 1) (((r - 0x400) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x400) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x400) % 32))) :=
  (ofRawId?_ge_0x200 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_across (r : Nat) (hlo : 0x600 ≤ r) (hhi : r < 0x800) :
    ofRawId? r = some (.acrossLanes ((r - 0x600) / 256 == 1) (((r - 0x600) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x600) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x600) % 32))) :=
  (ofRawId?_ge_0x200 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))

private theorem ofRawId?_perm (r : Nat) (hlo : 0x800 ≤ r) (hhi : r < 0x840) :
    ofRawId? r = some (.permute ((r - 0x800) / 32 == 1)
      (BitVec.ofNat 2 (((r - 0x800) / 8) % 4)) (BitVec.ofNat 3 ((r - 0x800) % 8))) :=
  (ofRawId?_ge_0x200 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))))

private theorem ofRawId?_ext (r : Nat) (hlo : 0x840 ≤ r) (hhi : r < 0x860) :
    ofRawId? r = some (.ext ((r - 0x840) / 16 == 1) (BitVec.ofNat 4 ((r - 0x840) % 16))) :=
  (ofRawId?_ge_0x200 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))

private theorem ofRawId?_ge_0x880 (r : Nat) (hlo : 0x880 ≤ r) :
    ofRawId? r =
      if r < 0x890 then
        let off := r - 0x880
        some (.tbl (off / 8 == 1) (BitVec.ofNat 2 ((off / 2) % 4)) (off % 2 == 1))
      else if r < 0x8a0 then none
      else if r < 0x8c0 then
        some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
      else if r < 0x8e0 then
        some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
      else if r < 0x8e8 then
        some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
      else if r == 0x8e8 then
        some .cryptoSha512Reg2
      else if r < 0x8ec then none
      else if r < 0x8f0 then
        some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
      else if r < 0x900 then none
      else if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ofRawId?_ge_0x200 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans ((if_beq_neg (by omega)).trans (ite_false_of (by omega))))))))

private theorem ofRawId?_tbl (r : Nat) (hlo : 0x880 ≤ r) (hhi : r < 0x890) :
    ofRawId? r = some (.tbl ((r - 0x880) / 8 == 1)
      (BitVec.ofNat 2 (((r - 0x880) / 2) % 4)) ((r - 0x880) % 2 == 1)) :=
  (ofRawId?_ge_0x880 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_ge_0x8a0 (r : Nat) (hlo : 0x8a0 ≤ r) :
    ofRawId? r =
      if r < 0x8c0 then some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
      else if r < 0x8e0 then some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
      else if r < 0x8e8 then some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
      else if r == 0x8e8 then some .cryptoSha512Reg2
      else if r < 0x8ec then none
      else if r < 0x8f0 then some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
      else if r < 0x900 then none
      else if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ofRawId?_ge_0x880 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_false_of (by omega)))

private theorem ofRawId?_ge_0x900 (r : Nat) (hlo : 0x900 ≤ r) :
    ofRawId? r =
      if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ofRawId?_ge_0x8a0 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((if_beq_neg (by omega)).trans
        ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_false_of (by omega))))))))

private theorem ofRawId?_ge_0xc00 (r : Nat) (hlo : 0xc00 ≤ r) :
    ofRawId? r =
      if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ofRawId?_ge_0x900 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans (ite_false_of (by omega)))))))

private theorem ofRawId?_ge_0x1000 (r : Nat) (hlo : 0x1000 ≤ r) :
    ofRawId? r =
      if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none :=
  (ofRawId?_ge_0xc00 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_false_of (by omega))))

private theorem ofRawId?_dupScalar (r : Nat) (hlo : 0x8a0 ≤ r) (hhi : r < 0x8c0) :
    ofRawId? r = some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0))) :=
  (ofRawId?_ge_0x8a0 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_cryptoSha2Reg (r : Nat) (hlo : 0x8c0 ≤ r) (hhi : r < 0x8e0) :
    ofRawId? r = some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0))) :=
  (ofRawId?_ge_0x8a0 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_cryptoSha3Reg (r : Nat) (hlo : 0x8e0 ≤ r) (hhi : r < 0x8e8) :
    ofRawId? r = some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0))) :=
  (ofRawId?_ge_0x8a0 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))

private theorem ofRawId?_cryptoSha512Reg3 (r : Nat) (hlo : 0x8ec ≤ r) (hhi : r < 0x8f0) :
    ofRawId? r = some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec))) :=
  (ofRawId?_ge_0x8a0 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((if_beq_neg (by omega)).trans
        ((ite_false_of (by omega)).trans (ite_true_of hhi))))))

private theorem ofRawId?_threeDiff (r : Nat) (hlo : 0x900 ≤ r) (hhi : r < 0xa00) :
    ofRawId? r = some (.threeDiff ((r - 0x900) / 128 == 1) (((r - 0x900) / 64) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x900) / 16) % 4)) (BitVec.ofNat 4 ((r - 0x900) % 16))) :=
  (ofRawId?_ge_0x900 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_simdLaneInsert (r : Nat) (hlo : 0xa00 ≤ r) (hhi : r < 0xa40) :
    ofRawId? r = some (.simdLaneInsert (wOfNat ((r - 0xa00) / 16))
      (BitVec.ofNat 4 ((r - 0xa00) % 16))) :=
  (ofRawId?_ge_0x900 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_simdLaneExtract (r : Nat) (hlo : 0xa40 ≤ r) (hhi : r < 0xa80) :
    ofRawId? r = some (.simdLaneExtract (wOfNat ((r - 0xa40) / 16))
      (BitVec.ofNat 4 ((r - 0xa40) % 16))) :=
  (ofRawId?_ge_0x900 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))

private theorem ofRawId?_simdDeinterleave (r : Nat) (hlo : 0xb00 ≤ r) (hhi : r < 0xb80) :
    ofRawId? r = some (.simdDeinterleave ((r - 0xb00) / 64 == 1)
      (BitVec.ofNat 2 (((r - 0xb00) / 16) % 4)) (BitVec.ofNat 2 (((r - 0xb00) / 4) % 4))
      (BitVec.ofNat 2 ((r - 0xb00) % 4))) :=
  (ofRawId?_ge_0x900 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))

private theorem ofRawId?_simdInterleave (r : Nat) (hlo : 0xb80 ≤ r) (hhi : r < 0xc00) :
    ofRawId? r = some (.simdInterleave ((r - 0xb80) / 64 == 1)
      (BitVec.ofNat 2 (((r - 0xb80) / 16) % 4)) (BitVec.ofNat 2 (((r - 0xb80) / 4) % 4))
      (BitVec.ofNat 2 ((r - 0xb80) % 4))) :=
  (ofRawId?_ge_0x900 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans (ite_true_of hhi))))))

private theorem ofRawId?_insDup (r : Nat) (hlo : 0x1000 ≤ r) (hhi : r < 0x1800) :
    ofRawId? r = some (.insDup ((r - 0x1000) / 1024 == 1) (((r - 0x1000) / 512) % 2 == 1)
      (BitVec.ofNat 5 (((r - 0x1000) / 16) % 32)) (BitVec.ofNat 4 ((r - 0x1000) % 16))) :=
  (ofRawId?_ge_0x1000 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_immShift (r : Nat) (hlo : 0x4000 ≤ r) (hhi : r < 0x8000) :
    ofRawId? r = some (.immShift ((r - 0x4000) / 8192 == 1) (((r - 0x4000) / 4096) % 2 == 1)
      (BitVec.ofNat 4 (((r - 0x4000) / 256) % 16)) (BitVec.ofNat 3 (((r - 0x4000) / 32) % 8))
      (BitVec.ofNat 5 ((r - 0x4000) % 32))) :=
  (ofRawId?_ge_0x1000 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))))

private theorem ofRawId?_modImmRmw (r : Nat) (hlo : 0x8000 ≤ r) (hhi : r < 0xc000) :
    ofRawId? r = some (.modImmRmw ((r - 0x8000) / 8192 == 1) (((r - 0x8000) / 4096) % 2 == 1)
      (BitVec.ofNat 4 (((r - 0x8000) / 256) % 16)) (BitVec.ofNat 8 ((r - 0x8000) % 256))) :=
  (ofRawId?_ge_0x1000 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
          ((ite_false_of (by omega)).trans (ite_true_of hhi))))))))

private theorem ofRawId?_fcvtIntF64 (r : Nat) (hlo : 0x140 ≤ r) (hhi : r < 0x150) :
    ofRawId? r = some (.fcvtIntF64 ((r - 0x140) / 8 == 1) (((r - 0x140) / 4) % 2 == 1)
      (BitVec.ofNat 2 ((r - 0x140) % 4))) :=
  (ofRawId?_0x140_0x200 r hlo (by omega)).trans (ite_true_of hhi)

private theorem ofRawId?_frintF64 (r : Nat) (hlo : 0x150 ≤ r) (hhi : r < 0x158) :
    ofRawId? r = some (.frintF64 (BitVec.ofNat 3 (r - 0x150))) :=
  (ofRawId?_0x140_0x200 r (by omega) (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_fpFixedToF64 (r : Nat) (hlo : 0xc00 ≤ r) (hhi : r < 0xd00) :
    ofRawId? r = some (.fpFixedToF64 ((r - 0xc00) / 128 == 1) (((r - 0xc00) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0xc00) % 64))) :=
  (ofRawId?_ge_0xc00 r hlo).trans (ite_true_of hhi)

private theorem ofRawId?_fcvtzFixedF64 (r : Nat) (hlo : 0xd00 ≤ r) (hhi : r < 0xe00) :
    ofRawId? r = some (.fcvtzFixedF64 ((r - 0xd00) / 128 == 1) (((r - 0xd00) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0xd00) % 64))) :=
  (ofRawId?_ge_0xc00 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_fp2Op (r : Nat) (hlo : 0x160 ≤ r) (hhi : r < 0x180) :
    ofRawId? r = some (.fp2Op ((r - 0x160) / 16 == 1) (BitVec.ofNat 4 ((r - 0x160) % 16))) :=
  (ofRawId?_0x140_0x200 r (by omega) (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))

private theorem ofRawId?_fcvtIntF32 (r : Nat) (hlo : 0x190 ≤ r) (hhi : r < 0x1a0) :
    ofRawId? r = some (.fcvtIntF32 ((r - 0x190) / 8 == 1) (((r - 0x190) / 4) % 2 == 1)
      (BitVec.ofNat 2 ((r - 0x190) % 4))) :=
  (ofRawId?_0x140_0x200 r (by omega) (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
          ((ite_false_of (by omega)).trans (ite_true_of hhi))))))))

private theorem ofRawId?_frintF32 (r : Nat) (hlo : 0x1a0 ≤ r) (hhi : r < 0x1a8) :
    ofRawId? r = some (.frintF32 (BitVec.ofNat 3 (r - 0x1a0))) :=
  (ofRawId?_0x140_0x200 r (by omega) (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
        ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
          ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))))))

private theorem ofRawId?_fmovImm (r : Nat) (hlo : 0xe00 ≤ r) (hhi : r < 0x1000) :
    ofRawId? r = some (.fmovImm ((r - 0xe00) / 256 == 1) (BitVec.ofNat 8 ((r - 0xe00) % 256))) :=
  (ofRawId?_ge_0xc00 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))

private theorem ofRawId?_fpFixedToF32 (r : Nat) (hlo : 0x1800 ≤ r) (hhi : r < 0x1900) :
    ofRawId? r = some (.fpFixedToF32 ((r - 0x1800) / 128 == 1) (((r - 0x1800) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0x1800) % 64))) :=
  (ofRawId?_ge_0x1000 r (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi))

private theorem ofRawId?_fcvtzFixedF32 (r : Nat) (hlo : 0x1900 ≤ r) (hhi : r < 0x1a00) :
    ofRawId? r = some (.fcvtzFixedF32 ((r - 0x1900) / 128 == 1) (((r - 0x1900) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0x1900) % 64))) :=
  (ofRawId?_ge_0x1000 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))

private theorem ofRawId?_fccmp (r : Nat) (hlo : 0x2000 ≤ r) (hhi : r < 0x2400) :
    ofRawId? r = some (.fccmp ((r - 0x2000) / 512 == 1)
      (BitVec.ofNat 4 (((r - 0x2000) / 32) % 16))
      (((r - 0x2000) / 16) % 2 == 1)
      (BitVec.ofNat 4 ((r - 0x2000) % 16))) :=
  (ofRawId?_ge_0x1000 r (by omega)).trans
    ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans
      ((ite_false_of (by omega)).trans ((ite_false_of (by omega)).trans (ite_true_of hhi)))))

@[simp] public theorem ofRawId?_toRawId (k : SimdRawKey) :
    ofRawId? k.toRawId = some k := by
  cases k with
  | scalarToV128 w => cases w <;> rfl
  | v128ToScalar w => cases w <;> rfl
  | simdReplicate q size =>
      have hs := size.isLt
      rcases (by omega : size.toNat = 0 ∨ size.toNat = 1 ∨ size.toNat = 2 ∨ size.toNat = 3) with
        h | h | h | h <;>
        (have hbv : size = BitVec.ofNat 2 _ := (bv_ofNat_eq size _ h.symm).symm;
         rw [hbv]; cases q <;> rfl)
  | fmovWFromS | fmovXFromD | fmovXFromVD1 | fmovSFromW | fmovDFromX | fmovVD1FromX
  | fmovSFromS | fmovDFromD | preserveLow64
  | fmulF32 | fmulF64 | fnegF32 | fnegF64 | fmovF32 | fmovF64
  | faddF64 | fsubF64 | scvtfF64S32 | scvtfF64S64
  | fmovZero | fmovVD1Zero | fabsF32 | fabsF64 | fsqrtF32 | fcvt32To64 | fcvt64To32
  | scvtfF32S32 | scvtfF32S64 | fabdF32 | fabdF64
  | ucvtfF32U32 | ucvtfF32U64 | ucvtfF64U32 | ucvtfF64U64 | addpScalar | cryptoSha512Reg2 =>
      rfl
  | fcmpF64 withZero signalNaN | fcmpF32 withZero signalNaN
  | simdIntToFpScalar withZero signalNaN | simdFpToIntScalar withZero signalNaN =>
      cases withZero <;> cases signalNaN <;> rfl
  | fp3Op isF64 o1 o0 =>
      cases isF64 <;> cases o1 <;> cases o0 <;> rfl
  | fcvta isF64 sf unsigned =>
      cases isF64 <;> cases sf <;> cases unsigned <;> rfl
  | fcvtIntF64 sf unsigned rmode =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := rmode.isLt
      change ofRawId? (0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat) = _
      rw [ofRawId?_fcvtIntF64 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fcvtIntF64.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x140 =
              boolToNat sf * 8 + (boolToNat unsigned * 4 + rmode.toNat) by omega]
        exact unpack_hi_bool sf 8 _ (by omega)
      · rw [show 0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x140 =
              boolToNat sf * (2 * 4) + boolToNat unsigned * 4 + rmode.toNat by omega]
        exact unpack_mid_bool _ unsigned 4 _ (by omega)
      · rw [show 0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x140 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 2 + rmode.toNat by omega]
        exact unpack_lo_bv _ rmode
  | frintF64 opc3 =>
      have ho := opc3.isLt
      change ofRawId? (0x150 + opc3.toNat) = _
      rw [ofRawId?_frintF64 _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.frintF64 x)) (bv_ofNat_eq opc3 _ (by omega))
  | fp2Op isF64 opcode =>
      have h1 := boolToNat_lt isF64; have h2 := opcode.isLt
      change ofRawId? (0x160 + boolToNat isF64 * 16 + opcode.toNat) = _
      rw [ofRawId?_fp2Op _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fp2Op.injEq]
      refine ⟨?_, ?_⟩
      · rw [show 0x160 + boolToNat isF64 * 16 + opcode.toNat - 0x160 =
              boolToNat isF64 * 16 + opcode.toNat by omega]
        exact unpack_hi_bool isF64 16 _ (by omega)
      · rw [show 0x160 + boolToNat isF64 * 16 + opcode.toNat - 0x160 =
              boolToNat isF64 * 2 ^ 4 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | fcvtIntF32 sf unsigned rmode =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := rmode.isLt
      change ofRawId? (0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat) = _
      rw [ofRawId?_fcvtIntF32 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fcvtIntF32.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x190 =
              boolToNat sf * 8 + (boolToNat unsigned * 4 + rmode.toNat) by omega]
        exact unpack_hi_bool sf 8 _ (by omega)
      · rw [show 0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x190 =
              boolToNat sf * (2 * 4) + boolToNat unsigned * 4 + rmode.toNat by omega]
        exact unpack_mid_bool _ unsigned 4 _ (by omega)
      · rw [show 0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat - 0x190 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 2 + rmode.toNat by omega]
        exact unpack_lo_bv _ rmode
  | frintF32 opc3 =>
      have ho := opc3.isLt
      change ofRawId? (0x1a0 + opc3.toNat) = _
      rw [ofRawId?_frintF32 _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.frintF32 x)) (bv_ofNat_eq opc3 _ (by omega))
  | fpFixedToF64 sf unsigned scale =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := scale.isLt
      change ofRawId? (0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat) = _
      rw [ofRawId?_fpFixedToF64 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fpFixedToF64.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xc00 =
              boolToNat sf * 128 + (boolToNat unsigned * 64 + scale.toNat) by omega]
        exact unpack_hi_bool sf 128 _ (by omega)
      · rw [show 0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xc00 =
              boolToNat sf * (2 * 64) + boolToNat unsigned * 64 + scale.toNat by omega]
        exact unpack_mid_bool _ unsigned 64 _ (by omega)
      · rw [show 0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xc00 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 6 + scale.toNat by omega]
        exact unpack_lo_bv _ scale
  | fcvtzFixedF64 sf unsigned scale =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := scale.isLt
      change ofRawId? (0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat) = _
      rw [ofRawId?_fcvtzFixedF64 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fcvtzFixedF64.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xd00 =
              boolToNat sf * 128 + (boolToNat unsigned * 64 + scale.toNat) by omega]
        exact unpack_hi_bool sf 128 _ (by omega)
      · rw [show 0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xd00 =
              boolToNat sf * (2 * 64) + boolToNat unsigned * 64 + scale.toNat by omega]
        exact unpack_mid_bool _ unsigned 64 _ (by omega)
      · rw [show 0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0xd00 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 6 + scale.toNat by omega]
        exact unpack_lo_bv _ scale
  | fmovImm isF64 imm8 =>
      have h1 := boolToNat_lt isF64; have h2 := imm8.isLt
      change ofRawId? (0xe00 + boolToNat isF64 * 256 + imm8.toNat) = _
      rw [ofRawId?_fmovImm _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fmovImm.injEq]
      refine ⟨?_, ?_⟩
      · rw [show 0xe00 + boolToNat isF64 * 256 + imm8.toNat - 0xe00 =
              boolToNat isF64 * 256 + imm8.toNat by omega]
        exact unpack_hi_bool isF64 256 _ (by omega)
      · rw [show 0xe00 + boolToNat isF64 * 256 + imm8.toNat - 0xe00 =
              boolToNat isF64 * 2 ^ 8 + imm8.toNat by omega]
        exact unpack_lo_bv _ imm8
  | fpFixedToF32 sf unsigned scale =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := scale.isLt
      change ofRawId? (0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat) = _
      rw [ofRawId?_fpFixedToF32 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fpFixedToF32.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1800 =
              boolToNat sf * 128 + (boolToNat unsigned * 64 + scale.toNat) by omega]
        exact unpack_hi_bool sf 128 _ (by omega)
      · rw [show 0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1800 =
              boolToNat sf * (2 * 64) + boolToNat unsigned * 64 + scale.toNat by omega]
        exact unpack_mid_bool _ unsigned 64 _ (by omega)
      · rw [show 0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1800 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 6 + scale.toNat by omega]
        exact unpack_lo_bv _ scale
  | fcvtzFixedF32 sf unsigned scale =>
      have h1 := boolToNat_lt sf; have h2 := boolToNat_lt unsigned; have h3 := scale.isLt
      change ofRawId? (0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat) = _
      rw [ofRawId?_fcvtzFixedF32 _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fcvtzFixedF32.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1900 =
              boolToNat sf * 128 + (boolToNat unsigned * 64 + scale.toNat) by omega]
        exact unpack_hi_bool sf 128 _ (by omega)
      · rw [show 0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1900 =
              boolToNat sf * (2 * 64) + boolToNat unsigned * 64 + scale.toNat by omega]
        exact unpack_mid_bool _ unsigned 64 _ (by omega)
      · rw [show 0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat - 0x1900 =
              (boolToNat sf * 2 + boolToNat unsigned) * 2 ^ 6 + scale.toNat by omega]
        exact unpack_lo_bv _ scale
  | fccmp isF64 cond signalNaN nzcv =>
      have h1 := boolToNat_lt isF64; have hc := cond.isLt
      have h3 := boolToNat_lt signalNaN; have hn := nzcv.isLt
      change ofRawId? (0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 +
        boolToNat signalNaN * 16 + nzcv.toNat) = _
      rw [ofRawId?_fccmp _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.fccmp.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 +
              boolToNat signalNaN * 16 + nzcv.toNat - 0x2000 =
              boolToNat isF64 * 512 + (cond.toNat * 32 + boolToNat signalNaN * 16 + nzcv.toNat) by omega]
        exact unpack_hi_bool isF64 512 _ (by omega)
      · rw [show 0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 +
              boolToNat signalNaN * 16 + nzcv.toNat - 0x2000 =
              boolToNat isF64 * (2 ^ 4 * 32) + cond.toNat * 32 +
                (boolToNat signalNaN * 16 + nzcv.toNat) by omega]
        exact unpack_mid_bv _ cond 32 _ (by omega)
      · rw [show 0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 +
              boolToNat signalNaN * 16 + nzcv.toNat - 0x2000 =
              (boolToNat isF64 * 16 + cond.toNat) * (2 * 16) +
                boolToNat signalNaN * 16 + nzcv.toNat by omega]
        exact unpack_mid_bool _ signalNaN 16 _ (by omega)
      · rw [show 0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 +
              boolToNat signalNaN * 16 + nzcv.toNat - 0x2000 =
              (boolToNat isF64 * 32 + cond.toNat * 2 + boolToNat signalNaN) * 2 ^ 4 + nzcv.toNat by omega]
        exact unpack_lo_bv _ nzcv
  | threeSame q u size opcode =>
      have hq := boolToNat_lt q; have hu := boolToNat_lt u
      have hs := size.isLt; have ho := opcode.isLt
      change ofRawId? (0x200 + boolToNat q * 256 + boolToNat u * 128 +
        size.toNat * 32 + opcode.toNat) = _
      rw [ofRawId?_three _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.threeSame.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x200 =
              boolToNat q * 256 + (boolToNat u * 128 + size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_hi_bool q 256 _ (by omega)
      · rw [show 0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x200 =
              boolToNat q * (2 * 128) + boolToNat u * 128 + (size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_mid_bool _ u 128 _ (by omega)
      · rw [show 0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x200 =
              (boolToNat q * 2 + boolToNat u) * (2 ^ 2 * 32) + size.toNat * 32 + opcode.toNat by omega]
        exact unpack_mid_bv _ size 32 _ (by omega)
      · rw [show 0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x200 =
              (boolToNat q * 8 + boolToNat u * 4 + size.toNat) * 2 ^ 5 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | twoRegMisc q u size opcode =>
      have hq := boolToNat_lt q; have hu := boolToNat_lt u
      have hs := size.isLt; have ho := opcode.isLt
      change ofRawId? (0x400 + boolToNat q * 256 + boolToNat u * 128 +
        size.toNat * 32 + opcode.toNat) = _
      rw [ofRawId?_two _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.twoRegMisc.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x400 =
              boolToNat q * 256 + (boolToNat u * 128 + size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_hi_bool q 256 _ (by omega)
      · rw [show 0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x400 =
              boolToNat q * (2 * 128) + boolToNat u * 128 + (size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_mid_bool _ u 128 _ (by omega)
      · rw [show 0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x400 =
              (boolToNat q * 2 + boolToNat u) * (2 ^ 2 * 32) + size.toNat * 32 + opcode.toNat by omega]
        exact unpack_mid_bv _ size 32 _ (by omega)
      · rw [show 0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x400 =
              (boolToNat q * 8 + boolToNat u * 4 + size.toNat) * 2 ^ 5 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | acrossLanes q u size opcode =>
      have hq := boolToNat_lt q; have hu := boolToNat_lt u
      have hs := size.isLt; have ho := opcode.isLt
      change ofRawId? (0x600 + boolToNat q * 256 + boolToNat u * 128 +
        size.toNat * 32 + opcode.toNat) = _
      rw [ofRawId?_across _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.acrossLanes.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x600 =
              boolToNat q * 256 + (boolToNat u * 128 + size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_hi_bool q 256 _ (by omega)
      · rw [show 0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x600 =
              boolToNat q * (2 * 128) + boolToNat u * 128 + (size.toNat * 32 + opcode.toNat) by omega]
        exact unpack_mid_bool _ u 128 _ (by omega)
      · rw [show 0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x600 =
              (boolToNat q * 2 + boolToNat u) * (2 ^ 2 * 32) + size.toNat * 32 + opcode.toNat by omega]
        exact unpack_mid_bv _ size 32 _ (by omega)
      · rw [show 0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat - 0x600 =
              (boolToNat q * 8 + boolToNat u * 4 + size.toNat) * 2 ^ 5 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | permute q size opcode =>
      have hq := boolToNat_lt q; have hs := size.isLt; have ho := opcode.isLt
      change ofRawId? (0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat) = _
      rw [ofRawId?_perm _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.permute.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat - 0x800 =
              boolToNat q * 32 + (size.toNat * 8 + opcode.toNat) by omega]
        exact unpack_hi_bool q 32 _ (by omega)
      · rw [show 0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat - 0x800 =
              boolToNat q * (2 ^ 2 * 8) + size.toNat * 8 + opcode.toNat by omega]
        exact unpack_mid_bv _ size 8 _ (by omega)
      · rw [show 0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat - 0x800 =
              (boolToNat q * 4 + size.toNat) * 2 ^ 3 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | ext q imm4 =>
      have hq := boolToNat_lt q; have hi := imm4.isLt
      change ofRawId? (0x840 + boolToNat q * 16 + imm4.toNat) = _
      rw [ofRawId?_ext _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.ext.injEq]
      refine ⟨?_, ?_⟩
      · rw [show 0x840 + boolToNat q * 16 + imm4.toNat - 0x840 =
              boolToNat q * 16 + imm4.toNat by omega]
        exact unpack_hi_bool q 16 _ (by omega)
      · rw [show 0x840 + boolToNat q * 16 + imm4.toNat - 0x840 =
              boolToNat q * 2 ^ 4 + imm4.toNat by omega]
        exact unpack_lo_bv _ imm4
  | tbl q len isTbx =>
      have hq := boolToNat_lt q; have hl := len.isLt; have ht := boolToNat_lt isTbx
      change ofRawId? (0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx) = _
      rw [ofRawId?_tbl _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.tbl.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx - 0x880 =
              boolToNat q * 8 + (len.toNat * 2 + boolToNat isTbx) by omega]
        exact unpack_hi_bool q 8 _ (by omega)
      · rw [show 0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx - 0x880 =
              boolToNat q * (2 ^ 2 * 2) + len.toNat * 2 + boolToNat isTbx by omega]
        exact unpack_mid_bv _ len 2 _ (by omega)
      · rw [show 0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx - 0x880 =
              (boolToNat q * 4 + len.toNat) * 2 + boolToNat isTbx by omega]
        exact unpack_lo_bool _ isTbx
  | dupScalar imm5 =>
      have hi := imm5.isLt
      change ofRawId? (0x8a0 + imm5.toNat) = _
      rw [ofRawId?_dupScalar _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.dupScalar x)) (bv_ofNat_eq imm5 _ (by omega))
  | cryptoSha2Reg opcode =>
      have ho := opcode.isLt
      change ofRawId? (0x8c0 + opcode.toNat) = _
      rw [ofRawId?_cryptoSha2Reg _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.cryptoSha2Reg x)) (bv_ofNat_eq opcode _ (by omega))
  | cryptoSha3Reg opcode =>
      have ho := opcode.isLt
      change ofRawId? (0x8e0 + opcode.toNat) = _
      rw [ofRawId?_cryptoSha3Reg _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.cryptoSha3Reg x)) (bv_ofNat_eq opcode _ (by omega))
  | cryptoSha512Reg3 opcode =>
      have ho := opcode.isLt
      change ofRawId? (0x8ec + opcode.toNat) = _
      rw [ofRawId?_cryptoSha512Reg3 _ (by omega) (by omega)]
      exact congrArg (fun x => some (SimdRawKey.cryptoSha512Reg3 x)) (bv_ofNat_eq opcode _ (by omega))
  | threeDiff q u size opcode =>
      have hq := boolToNat_lt q; have hu := boolToNat_lt u
      have hs := size.isLt; have ho := opcode.isLt
      change ofRawId? (0x900 + boolToNat q * 128 + boolToNat u * 64 +
        size.toNat * 16 + opcode.toNat) = _
      rw [ofRawId?_threeDiff _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.threeDiff.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat - 0x900 =
              boolToNat q * 128 + (boolToNat u * 64 + size.toNat * 16 + opcode.toNat) by omega]
        exact unpack_hi_bool q 128 _ (by omega)
      · rw [show 0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat - 0x900 =
              boolToNat q * (2 * 64) + boolToNat u * 64 + (size.toNat * 16 + opcode.toNat) by omega]
        exact unpack_mid_bool _ u 64 _ (by omega)
      · rw [show 0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat - 0x900 =
              (boolToNat q * 2 + boolToNat u) * (2 ^ 2 * 16) + size.toNat * 16 + opcode.toNat by omega]
        exact unpack_mid_bv _ size 16 _ (by omega)
      · rw [show 0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat - 0x900 =
              (boolToNat q * 8 + boolToNat u * 4 + size.toNat) * 2 ^ 4 + opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | simdLaneInsert w idx =>
      have hw := wToNat_lt w; have hi := idx.isLt
      change ofRawId? (0xa00 + wToNat w * 16 + idx.toNat) = _
      rw [ofRawId?_simdLaneInsert _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.simdLaneInsert.injEq]
      refine ⟨?_, ?_⟩
      · rw [show 0xa00 + wToNat w * 16 + idx.toNat - 0xa00 = wToNat w * 16 + idx.toNat by omega]
        exact unpack_w w _ hi
      · rw [show 0xa00 + wToNat w * 16 + idx.toNat - 0xa00 = wToNat w * 2 ^ 4 + idx.toNat by omega]
        exact unpack_lo_bv _ idx
  | simdLaneExtract w idx =>
      have hw := wToNat_lt w; have hi := idx.isLt
      change ofRawId? (0xa40 + wToNat w * 16 + idx.toNat) = _
      rw [ofRawId?_simdLaneExtract _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.simdLaneExtract.injEq]
      refine ⟨?_, ?_⟩
      · rw [show 0xa40 + wToNat w * 16 + idx.toNat - 0xa40 = wToNat w * 16 + idx.toNat by omega]
        exact unpack_w w _ hi
      · rw [show 0xa40 + wToNat w * 16 + idx.toNat - 0xa40 = wToNat w * 2 ^ 4 + idx.toNat by omega]
        exact unpack_lo_bv _ idx
  | simdDeinterleave q size selemSub2 regIdx =>
      have hq := boolToNat_lt q; have hs := size.isLt
      have he := selemSub2.isLt; have hr := regIdx.isLt
      change ofRawId? (0xb00 + boolToNat q * 64 + size.toNat * 16 +
        selemSub2.toNat * 4 + regIdx.toNat) = _
      rw [ofRawId?_simdDeinterleave _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.simdDeinterleave.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat - 0xb00 =
              boolToNat q * 64 + (size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat) by omega]
        exact unpack_hi_bool q 64 _ (by omega)
      · rw [show 0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat - 0xb00 =
              boolToNat q * (2 ^ 2 * 16) + size.toNat * 16 + (selemSub2.toNat * 4 + regIdx.toNat) by omega]
        exact unpack_mid_bv _ size 16 _ (by omega)
      · rw [show 0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat - 0xb00 =
              (boolToNat q * 4 + size.toNat) * (2 ^ 2 * 4) + selemSub2.toNat * 4 + regIdx.toNat by omega]
        exact unpack_mid_bv _ selemSub2 4 _ (by omega)
      · rw [show 0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat - 0xb00 =
              (boolToNat q * 16 + size.toNat * 4 + selemSub2.toNat) * 2 ^ 2 + regIdx.toNat by omega]
        exact unpack_lo_bv _ regIdx
  | simdInterleave q size selemSub2 chunkIdx =>
      have hq := boolToNat_lt q; have hs := size.isLt
      have he := selemSub2.isLt; have hc := chunkIdx.isLt
      change ofRawId? (0xb80 + boolToNat q * 64 + size.toNat * 16 +
        selemSub2.toNat * 4 + chunkIdx.toNat) = _
      rw [ofRawId?_simdInterleave _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.simdInterleave.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat - 0xb80 =
              boolToNat q * 64 + (size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat) by omega]
        exact unpack_hi_bool q 64 _ (by omega)
      · rw [show 0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat - 0xb80 =
              boolToNat q * (2 ^ 2 * 16) + size.toNat * 16 + (selemSub2.toNat * 4 + chunkIdx.toNat) by omega]
        exact unpack_mid_bv _ size 16 _ (by omega)
      · rw [show 0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat - 0xb80 =
              (boolToNat q * 4 + size.toNat) * (2 ^ 2 * 4) + selemSub2.toNat * 4 + chunkIdx.toNat by omega]
        exact unpack_mid_bv _ selemSub2 4 _ (by omega)
      · rw [show 0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat - 0xb80 =
              (boolToNat q * 16 + size.toNat * 4 + selemSub2.toNat) * 2 ^ 2 + chunkIdx.toNat by omega]
        exact unpack_lo_bv _ chunkIdx
  | insDup q op imm5 imm4 =>
      have hq := boolToNat_lt q; have ho := boolToNat_lt op
      have h5 := imm5.isLt; have h4 := imm4.isLt
      change ofRawId? (0x1000 + boolToNat q * 1024 + boolToNat op * 512 +
        imm5.toNat * 16 + imm4.toNat) = _
      rw [ofRawId?_insDup _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.insDup.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat - 0x1000 =
              boolToNat q * 1024 + (boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat) by omega]
        exact unpack_hi_bool q 1024 _ (by omega)
      · rw [show 0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat - 0x1000 =
              boolToNat q * (2 * 512) + boolToNat op * 512 + (imm5.toNat * 16 + imm4.toNat) by omega]
        exact unpack_mid_bool _ op 512 _ (by omega)
      · rw [show 0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat - 0x1000 =
              (boolToNat q * 2 + boolToNat op) * (2 ^ 5 * 16) + imm5.toNat * 16 + imm4.toNat by omega]
        exact unpack_mid_bv _ imm5 16 _ (by omega)
      · rw [show 0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat - 0x1000 =
              (boolToNat q * 64 + boolToNat op * 32 + imm5.toNat) * 2 ^ 4 + imm4.toNat by omega]
        exact unpack_lo_bv _ imm4
  | immShift q op immh immb opcode =>
      have hq := boolToNat_lt q; have hop := boolToNat_lt op
      have hh := immh.isLt; have hb := immb.isLt; have ho := opcode.isLt
      change ofRawId? (0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
        immh.toNat * 256 + immb.toNat * 32 + opcode.toNat) = _
      rw [ofRawId?_immShift _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.immShift.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show 0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
              immh.toNat * 256 + immb.toNat * 32 + opcode.toNat - 0x4000 =
              boolToNat q * 8192 + (boolToNat op * 4096 + immh.toNat * 256 +
                immb.toNat * 32 + opcode.toNat) by omega]
        exact unpack_hi_bool q 8192 _ (by omega)
      · rw [show 0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
              immh.toNat * 256 + immb.toNat * 32 + opcode.toNat - 0x4000 =
              boolToNat q * (2 * 4096) + boolToNat op * 4096 +
                (immh.toNat * 256 + immb.toNat * 32 + opcode.toNat) by omega]
        exact unpack_mid_bool _ op 4096 _ (by omega)
      · rw [show 0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
              immh.toNat * 256 + immb.toNat * 32 + opcode.toNat - 0x4000 =
              (boolToNat q * 2 + boolToNat op) * (2 ^ 4 * 256) + immh.toNat * 256 +
                (immb.toNat * 32 + opcode.toNat) by omega]
        exact unpack_mid_bv _ immh 256 _ (by omega)
      · rw [show 0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
              immh.toNat * 256 + immb.toNat * 32 + opcode.toNat - 0x4000 =
              (boolToNat q * 32 + boolToNat op * 16 + immh.toNat) * (2 ^ 3 * 32) +
                immb.toNat * 32 + opcode.toNat by omega]
        exact unpack_mid_bv _ immb 32 _ (by omega)
      · rw [show 0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
              immh.toNat * 256 + immb.toNat * 32 + opcode.toNat - 0x4000 =
              (boolToNat q * 256 + boolToNat op * 128 + immh.toNat * 8 + immb.toNat) * 2 ^ 5 +
                opcode.toNat by omega]
        exact unpack_lo_bv _ opcode
  | modImmRmw q op cmode imm8 =>
      have hq := boolToNat_lt q; have hop := boolToNat_lt op
      have hc := cmode.isLt; have hi := imm8.isLt
      change ofRawId? (0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
        cmode.toNat * 256 + imm8.toNat) = _
      rw [ofRawId?_modImmRmw _ (by omega) (by omega)]
      rw [Option.some.injEq, SimdRawKey.modImmRmw.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
              cmode.toNat * 256 + imm8.toNat - 0x8000 =
              boolToNat q * 8192 + (boolToNat op * 4096 + cmode.toNat * 256 + imm8.toNat) by omega]
        exact unpack_hi_bool q 8192 _ (by omega)
      · rw [show 0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
              cmode.toNat * 256 + imm8.toNat - 0x8000 =
              boolToNat q * (2 * 4096) + boolToNat op * 4096 +
                (cmode.toNat * 256 + imm8.toNat) by omega]
        exact unpack_mid_bool _ op 4096 _ (by omega)
      · rw [show 0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
              cmode.toNat * 256 + imm8.toNat - 0x8000 =
              (boolToNat q * 2 + boolToNat op) * (2 ^ 4 * 256) + cmode.toNat * 256 + imm8.toNat by omega]
        exact unpack_mid_bv _ cmode 256 _ (by omega)
      · rw [show 0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
              cmode.toNat * 256 + imm8.toNat - 0x8000 =
              (boolToNat q * 32 + boolToNat op * 16 + cmode.toNat) * 2 ^ 8 + imm8.toNat by omega]
        exact unpack_lo_bv _ imm8

public theorem toRawId_ge_0x100 (k : SimdRawKey) : 0x100 ≤ k.toRawId := by
  dsimp only [RawId]
  cases k <;> (try cases ‹W›) <;> (repeat' apply le_add_of_le) <;> decide

public theorem ofRawId?_lt_0x100 {r : RawId} (h : r < 0x100) : ofRawId? r = none :=
  ite_true_of h

end SimdRawKey

/-! ## 2. Per-Family Admission Predicates & Metadata -/

/-- Valid non-faulting `SimdThreeSame` encodings admitted by `Arm64RawSimd`.
    Excludes legacy ID `11` (`SQADD.16B`, `opcode = 1`). -/
@[expose] public def simdThreeSameValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  if opcode == 0b00011#5 then true
  else if opcode == 0b00101#5 then u && size != 0b11#2
  else if opcode == 0b00110#5 || opcode == 0b00111#5 ||
          opcode == 0b01000#5 || opcode == 0b10000#5 ||
          opcode == 0b10001#5 then
    !(size == 0b11#2 && !q)
  else if opcode == 0b01100#5 || opcode == 0b01101#5 then
    size != 0b11#2
  else if opcode == 0b10010#5 || opcode == 0b10100#5 || opcode == 0b10101#5 then
    size != 0b11#2
  else if opcode == 0b10011#5 then
    (!u && size != 0b11#2) || (u && size == 0b00#2)
  else if opcode == 0b10110#5 then
    size == 0b01#2 || size == 0b10#2
  else if opcode == 0b10111#5 then
    !u && !(size == 0b11#2 && !q)
  else false

/-- `FEAT_DIT` timing class for `SimdThreeSame`, matching `Arm64.isDitCovered` bit-for-bit. -/
@[expose] public def simdThreeSameTiming (size : BitVec 2) (opcode : BitVec 5) : RawTiming :=
  if opcode == 0b00001#5 || (opcode == 0b00010#5 && size != 0b11#2) ||
     opcode == 0b00101#5 || opcode == 0b01001#5 || opcode == 0b01011#5 then
    .leakInputs
  else .ditSafe

/-- Whether a `SimdThreeSame` encoding reads its destination `Vd` (`BSL`/`BIT`/`BIF`, `MLA`/`MLS`). -/
@[expose] public def simdThreeSameReadsRd (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  (opcode == 0b00011#5 && u && size != 0b00#2) || opcode == 0b10010#5

/-- Valid non-faulting `SimdTwoRegMisc` encodings admitted by `Arm64RawSimd`.
    Excludes legacy ID `6` (`CNT.16B`: `q = true, u = false, size = 0, opcode = 5`). -/
@[expose] public def simdTwoRegMiscValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  if opcode == 0b00000#5 then (!u && size != 0b11#2) || (u && size.toNat < 2)
  else if opcode == 0b00001#5 then !u && size == 0b00#2
  else if opcode == 0b00101#5 then size == 0b00#2 && (u || !q)
  else if opcode == 0b01000#5 || opcode == 0b01001#5 || opcode == 0b01011#5 then
    !(size == 0b11#2 && !q)
  else if opcode == 0b01010#5 then !u && !(size == 0b11#2 && !q)
  else if opcode == 0b01111#5 then size.getLsbD 1 && !(size == 0b11#2 && !q)
  else if opcode == 0b10010#5 then !u && size != 0b11#2
  else false

/-- `FEAT_DIT` timing class for `SimdTwoRegMisc`, matching `Arm64.simdTwoRegMiscIsFp` (`FABS`/`FNEG`). -/
@[expose] public def simdTwoRegMiscTiming (size : BitVec 2) (opcode : BitVec 5) : RawTiming :=
  if opcode == 0b01111#5 && size.getLsbD 1 then .varTime else .ditSafe

/-- Whether a valid `SimdTwoRegMisc` encoding reads its destination register `Vd` (`XTN2`). -/
@[expose] public def simdTwoRegMiscReadsRd (q : Bool) (opcode : BitVec 5) : Bool :=
  q && opcode == 0b10010#5

/-- Valid non-faulting `SimdDupScalar` encoding (`imm5[3:0] ≠ 0`). -/
@[expose] public def simdDupScalarValid (imm5 : BitVec 5) : Bool :=
  imm5.extractLsb' 0 4 != 0#4

/-- Valid `FEAT_SHA1`/`FEAT_SHA256` 2-register SHA encodings (`SHA1H`, `SHA1SU1`, `SHA256SU0`). -/
@[expose] public def cryptoSha2RegValid (opcode : BitVec 5) : Bool :=
  opcode == 0#5 || opcode == 1#5 || opcode == 2#5

/-- Whether a valid `cryptoSha2Reg` encoding reads its destination register `Vd` (`SHA1SU1`, `SHA256SU0`). -/
@[expose] public def cryptoSha2RegReadsRd (opcode : BitVec 5) : Bool :=
  opcode != 0#5

/-- Valid `FEAT_SHA1`/`FEAT_SHA256` 3-register SHA encodings in `Arm64RawSimd`
    (excludes legacy ID `5` `SHA256H`, `opcode = 4`, and undefined `opcode = 7`). -/
@[expose] public def cryptoSha3RegValid (opcode : BitVec 3) : Bool :=
  opcode != 4#3 && opcode != 7#3

/-- Whether a `cryptoSha512Reg3` encoding reads its destination register `Vd`
    (`SHA512H`, `SHA512H2`, `SHA512SU1`; `RAX1` (`opcode = 3`) does not). -/
@[expose] public def cryptoSha512Reg3ReadsRd (opcode : BitVec 2) : Bool :=
  opcode != 3#2

/-- Whether a valid `SimdThreeDiff` encoding reads its destination register `Vd`
    (`ADDHN2`/`RADDHN2`/`SUBHN2`/`RSUBHN2`, `SABAL`/`UABAL`, `SMLAL`/`UMLAL`, `SMLSL`/`UMLSL`). -/
@[expose] public def simdThreeDiffReadsRd (q : Bool) (opcode : BitVec 4) : Bool :=
  (q && (opcode == 4#4 || opcode == 6#4)) ||
    opcode == 5#4 || opcode == 8#4 || opcode == 10#4

/-- Valid parameter tuple for table/rel-only `simdDeinterleave` / `simdInterleave` helpers. -/
@[expose] public def simdMultiStructValid (q : Bool) (size : BitVec 2)
    (selemSub2 idx : BitVec 2) : Bool :=
  !(size == 3#2 && !q) && selemSub2.toNat < 3 && idx.toNat < selemSub2.toNat + 2

/-- True when a `.ditSafe` `Arm64RawSimd` island leaves `s.fpsr` unchanged under `execInstPure`
    (false for `SQDMULH`/`SQRDMULH`, `opcode = 22`, which is `FEAT_DIT` constant-time yet
    sets sticky `FPSR.QC` on saturation). -/
@[expose] public def arm64RawSimdPreservesFpsr (r : RawId) : Bool :=
  match SimdRawKey.ofRawId? r with
  | some (.threeSame _ _ _ opcode) => opcode != 0b10110#5
  | _ => true

/-- Valid `.ditSafe` non-faulting `SimdAcrossLanes` encodings admitted by `Arm64RawSimd`. -/
@[expose] public def simdAcrossLanesValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  size != 0b11#2 && !(size == 0b10#2 && !q) &&
  (opcode == 0b00011#5 || opcode == 0b01010#5 || opcode == 0b11010#5 ||
   (!u && opcode == 0b11011#5))

/-- Valid `.ditSafe` non-faulting `SimdPermute` encodings (`UZP1`/`TRN1`/`ZIP1`/`UZP2`/`TRN2`/`ZIP2`). -/
@[expose] public def simdPermuteValid (q : Bool) (size : BitVec 2) (opcode : BitVec 3) : Bool :=
  (opcode == 0b001#3 || opcode == 0b010#3 || opcode == 0b011#3 ||
   opcode == 0b101#3 || opcode == 0b110#3 || opcode == 0b111#3) &&
  !(size == 0b11#2 && !q)

/-- Valid `.ditSafe` non-faulting `SimdExt` encodings. -/
@[expose] public def simdExtValid (q : Bool) (imm4 : BitVec 4) : Bool :=
  q || !imm4.getLsbD 3

/-- Consecutive table-register locations `V[rn], ..., V[rn + len]` (mod 32) for `TBL`/`TBX`. -/
@[expose] public def simdTblRegs (rn : VReg) (len : BitVec 2) : List Arm64Loc :=
  match len with
  | 0#2 => [Arm64Loc.ofVReg rn]
  | 1#2 => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5)]
  | 2#2 => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5), Arm64Loc.ofVReg (rn + 2#5)]
  | _   => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5),
            Arm64Loc.ofVReg (rn + 2#5), Arm64Loc.ofVReg (rn + 3#5)]

/-- Non-faulting `SimdInsDup` sub-kinds matching `Arm64.execInstPure`. -/
public inductive SimdInsDupKind where
  | dupGpr
  | dupElem
  | insGpr
  | umov
  | smov
  | insElem
  deriving Repr

@[expose] public section
deriving instance DecidableEq for SimdInsDupKind
end

/-- Lane width (`8`, `16`, `32`, or `64`) extracted from `SimdInsDup`'s `imm5`. -/
@[expose] public def simdInsDupEsize (imm5 : BitVec 5) : Nat :=
  if (imm5.extractLsb' 0 1) == 1#1 then 8
  else if (imm5.extractLsb' 0 2) == 2#2 then 16
  else if (imm5.extractLsb' 0 3) == 4#3 then 32
  else 64

/-- Destination lane index extracted from `SimdInsDup`'s `imm5`. -/
@[expose] public def simdInsDupDstIdx (imm5 : BitVec 5) : Nat :=
  let esize := simdInsDupEsize imm5
  if esize == 8 then imm5.toNat >>> 1
  else if esize == 16 then imm5.toNat >>> 2
  else if esize == 32 then imm5.toNat >>> 3
  else imm5.toNat >>> 4

/-- Classify a non-faulting `SimdInsDup` encoding into its sub-kind, or `none` if `UNDEFINED`. -/
@[expose] public def simdInsDupKind? (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) :
    Option SimdInsDupKind :=
  if (imm5.extractLsb' 0 4) == 0#4 then none
  else
    let esize := simdInsDupEsize imm5
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then some .dupGpr
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then some .dupElem
    else if q && !op && imm4 == 0b0011#4 then some .insGpr
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then some .umov
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then some .smov
    else if q && op then some .insElem
    else none

/-- Valid `.ditSafe` non-faulting `SimdImmShift` (`immh ≠ 0`) integer shift encodings. -/
@[expose] public def simdImmShiftValid (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  if immh == 0#4 then false
  else if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then true
  else if opc == 0b10100#5 && !immh.getLsbD 3 then true
  else if (opc == 0b00000#5 || opc == 0b00010#5 ||
           opc == 0b00100#5 || opc == 0b00110#5) && !(immh.getLsbD 3 && !q) then true
  else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then true
  else if !op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then true
  else false

/-- Whether a valid `SimdImmShift` encoding reads its destination register `Vd`. -/
@[expose] public def simdImmShiftReadsRd (q op : Bool) (opc : BitVec 5) : Bool :=
  opc == 0b00010#5 || opc == 0b00110#5 ||
  (op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
  (q && !op && (opc == 0b10000#5 || opc == 0b10001#5))

/-- Valid `.ditSafe` AdvSIMD read-modify-write modified-immediate encodings (`ORR`/`BIC` vector
    immediate, 16-bit and 32-bit lanes, `cmode = 0xx1` or `10x1`). -/
@[expose] public def simdModImmRmwValid (cmode : BitVec 4) : Bool :=
  (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4

/-- Valid `FRINT*` 3-bit sub-opcode (`0..7` excluding `5` = `0b001101`, which is unmodeled/UNDEFINED). -/
@[expose] public def frintF64Valid (opc3 : BitVec 3) : Bool :=
  opc3 != 0b101#3

/-- Valid fixed-point conversion `scale` predicate (`sf = 1`, or `sf = 0 ∧ scale ≥ 32`). -/
@[expose] public def fpFixedConvScaleValid (sf : Bool) (scale : BitVec 6) : Bool :=
  sf || scale.getLsbD 5

/-- Valid 2-source scalar FP `opcode` (`0..8`: `FMUL`, `FDIV`, `FADD`, `FSUB`, `FMAX`, `FMIN`,
    `FMAXNM`, `FMINNM`, `FNMUL`). -/
@[expose] public def fp2OpValid (opcode : BitVec 4) : Bool :=
  decide (opcode ≤ 0b1000#4)

/-! ## 3. Metadata Table & Instruction Classifier -/

/-- Static metadata table mapping each `RawId ≥ 0x100` in `Arm64RawSimd` to
    `(RawEffect, RawTiming, retTys)`. Returns `none` for legacy IDs `< 0x100`. -/
@[expose] public def arm64RawSimdTable (r : RawId) :
    Option (RawEffect × RawTiming × List Ty) :=
  match SimdRawKey.ofRawId? r with
  | none => none
  | some k =>
    match k with
    | (.scalarToV128 _) => some (.pureDet, .ditSafe, [.v128])
    | (.v128ToScalar w) => some (.pureDet, .ditSafe, [.int w])
    | (.simdReplicate _ _) => some (.pureDet, .ditSafe, [.v128])
    | .fmovWFromS | .fmovXFromD | .fmovXFromVD1 =>
        some (.pureDet, .leakInputs, [.int .w64])
    | .fmovSFromW | .fmovDFromX | .fmovVD1FromX
    | .fmovZero | .fmovVD1Zero =>
        some (.pureDet, .leakInputs, [.v128])
    | .fmovSFromS | .fmovDFromD
    | .fmulF32 | .fmulF64 | .fnegF32 | .fnegF64
    | .fmovF32 | .fmovF64
    | .faddF64 | .fsubF64 | .scvtfF64S32 | .scvtfF64S64
    | .fabsF32 | .fabsF64
    | .fsqrtF32 | .fcvt32To64 | .fcvt64To32
    | .scvtfF32S32 | .scvtfF32S64 | .fabdF32 | .fabdF64
    | (.simdIntToFpScalar _ _) | (.simdFpToIntScalar _ _)
    | .ucvtfF32U32 | .ucvtfF32U64 | .ucvtfF64U32 | .ucvtfF64U64 =>
        some (.pureDet, .varTime, [.v128])
    | (.fcvtIntF64 _ _ _) | (.fcvtIntF32 _ _ _) | (.fcvta _ _ _) =>
        some (.pureDet, .varTime, [.int .w64])
    | (.frintF64 opc3) | (.frintF32 opc3) =>
        if frintF64Valid opc3 then some (.pureDet, .varTime, [.v128]) else none
    | (.fcmpF64 _ _) | (.fcmpF32 _ _) | (.fccmp _ _ _ _) =>
        some (.pureDet, .varTime, [.bool, .bool, .bool, .bool])
    | (.fp2Op _ opcode) =>
        if fp2OpValid opcode then some (.pureDet, .varTime, [.v128]) else none
    | (.fp3Op _ _ _) | (.fmovImm _ _) =>
        some (.pureDet, .varTime, [.v128])
    | (.fpFixedToF64 sf _ scale) | (.fpFixedToF32 sf _ scale) =>
        if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.v128]) else none
    | (.fcvtzFixedF64 sf _ scale) | (.fcvtzFixedF32 sf _ scale) =>
        if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.int .w64]) else none
    | .preserveLow64 =>
        some (.pureUndef, .ditSafe, [.v128])
    | (.threeSame q u size opcode) =>
        if simdThreeSameValid q u size opcode then
          some (.pureDet, simdThreeSameTiming size opcode, [.v128])
        else none
    | (.twoRegMisc q u size opcode) =>
        if simdTwoRegMiscValid q u size opcode then
          some (.pureDet, simdTwoRegMiscTiming size opcode, [.v128])
        else none
    | (.acrossLanes q u size opcode) =>
        if simdAcrossLanesValid q u size opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | (.permute q size opcode) =>
        if simdPermuteValid q size opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | (.ext q imm4) =>
        if simdExtValid q imm4 then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | .addpScalar =>
        some (.pureDet, .ditSafe, [.v128])
    | (.tbl _ _ _) =>
        some (.pureDet, .ditSafe, [.v128])
    | (.dupScalar imm5) =>
        if simdDupScalarValid imm5 then some (.pureDet, .ditSafe, [.v128]) else none
    | (.cryptoSha2Reg opcode) =>
        if cryptoSha2RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none
    | (.cryptoSha3Reg opcode) =>
        if cryptoSha3RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none
    | .cryptoSha512Reg2 =>
        some (.pureDet, .ditSafe, [.v128])
    | (.cryptoSha512Reg3 _) =>
        some (.pureDet, .ditSafe, [.v128])
    | (.threeDiff _ _ size opcode) =>
        if validSimdThreeDiff size opcode then some (.pureDet, .ditSafe, [.v128]) else none
    | (.simdLaneInsert _ _) =>
        some (.pureDet, .ditSafe, [.v128])
    | (.simdLaneExtract w _) =>
        some (.pureDet, .ditSafe, [.int w])
    | (.simdDeinterleave q size selemSub2 regIdx) =>
        if simdMultiStructValid q size selemSub2 regIdx then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | (.simdInterleave q size selemSub2 chunkIdx) =>
        if simdMultiStructValid q size selemSub2 chunkIdx then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | (.insDup q op imm5 imm4) =>
        match simdInsDupKind? q op imm5 imm4 with
        | some .umov | some .smov => some (.pureDet, .ditSafe, [.int .w64])
        | some _ => some (.pureDet, .ditSafe, [.v128])
        | none => none
    | .immShift q op immh _ opcode =>
        if simdImmShiftValid q op immh opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none
    | .modImmRmw _ _ cmode _ =>
        if simdModImmRmwValid cmode then
          some (.pureDet, .ditSafe, [.v128])
        else none

/-- Classify an AArch64 `Instr` as a parameterized pure SIMD / `FMOV` island `(rawId, inLocs, outLocs)`
    with `rawId ≥ 0x100`. Scalar↔`v128` bitcasts (`0x100..0x107`) are not returned here. -/
@[expose] public def arm64RawSimdClassify :
    Instr → Option (RawId × List Arm64Loc × List Arm64Loc)
  | .fmovGprVec sf ftype rmode opcode rn rd =>
      if opcode == 0b110#3 then
        if hRd : rd.toNat < 31 then
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovWFromS.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovXFromD.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovXFromVD1.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else if opcode == 0b111#3 then
        if hRn : rn.toNat < 31 then
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovSFromW.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovDFromX.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovVD1FromX.toRawId,
              [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovZero.toRawId, [], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovZero.toRawId, [], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovVD1Zero.toRawId, [Arm64Loc.ofVReg rd], [Arm64Loc.ofVReg rd])
          else none
      else if rmode == 0b00#2 && opcode == 0b011#3 then
        if hRn : rn.toNat < 31 then
          if !sf && ftype == 0b00#2 then
            some (SimdRawKey.ucvtfF32U32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b00#2 then
            some (SimdRawKey.ucvtfF32U64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if !sf && ftype == 0b01#2 then
            some (SimdRawKey.ucvtfF64U32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 then
            some (SimdRawKey.ucvtfF64U64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else none
      else if rmode == 0b00#2 && opcode == 0b010#3 && (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRn : rn.toNat < 31 then
          if ftype == 0b00#2 then
            if !sf then
              some (SimdRawKey.scvtfF32S32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
            else
              some (SimdRawKey.scvtfF32S64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else
            if !sf then
              some (SimdRawKey.scvtfF64S32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
            else
              some (SimdRawKey.scvtfF64S64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
        else none
      else if (opcode == 0b000#3 || opcode == 0b001#3) && (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRd : rd.toNat < 31 then
          if ftype == 0b00#2 then
            some ((SimdRawKey.fcvtIntF32 sf (opcode == 0b001#3) rmode).toRawId,
              [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else
            some ((SimdRawKey.fcvtIntF64 sf (opcode == 0b001#3) rmode).toRawId,
              [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
        else none
      else if rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3) &&
          (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRd : rd.toNat < 31 then
          some ((SimdRawKey.fcvta (ftype == 0b01#2) sf (opcode == 0b101#3)).toRawId,
            [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
        else none
      else none
  | .fpDataProc1 ftype opcode rn rd =>
      if opcode == 0b000000#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fmovSFromS.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fmovDFromD.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if opcode == 0b000001#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fabsF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fabsF64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if opcode == 0b000010#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fnegF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fnegF64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if ftype == 0b00#2 && opcode == 0b000011#6 then
        some (SimdRawKey.fsqrtF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if ftype == 0b00#2 && opcode == 0b000101#6 then
        some (SimdRawKey.fcvt32To64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if ftype == 0b01#2 && opcode == 0b000100#6 then
        some (SimdRawKey.fcvt64To32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if (ftype == 0b00#2 || ftype == 0b01#2) && opcode.extractLsb' 3 3 == 0b001#3 &&
          frintF64Valid (opcode.truncate 3) then
        if ftype == 0b00#2 then
          some ((SimdRawKey.frintF32 (opcode.truncate 3)).toRawId,
            [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else
          some ((SimdRawKey.frintF64 (opcode.truncate 3)).toRawId,
            [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc2 ftype rm opcode rn rd =>
      if opcode == 0b0000#4 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fmulF32.toRawId,
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fmulF64.toRawId,
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
        else none
      else if ftype == 0b01#2 && opcode == 0b0001#4 then
        none
      else if ftype == 0b01#2 && opcode == 0b0010#4 then
        some (SimdRawKey.faddF64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else if ftype == 0b01#2 && opcode == 0b0011#4 then
        some (SimdRawKey.fsubF64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else if (ftype == 0b00#2 || ftype == 0b01#2) && fp2OpValid opcode then
        some ((SimdRawKey.fp2Op (ftype == 0b01#2) opcode).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc3 ftype o1 rm o0 ra rn rd =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fp3Op (ftype == 0b01#2) o1 o0).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg ra], [Arm64Loc.ofVReg rd])
      else none
  | .fpImm ftype imm8 rd =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fmovImm (ftype == 0b01#2) imm8).toRawId, [], [Arm64Loc.ofVReg rd])
      else none
  | .fpCompare ftype rm op rn opcode2 =>
      if (ftype == 0b00#2 || ftype == 0b01#2) && op == 0b00#2 &&
          (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
           opcode2 == 0b10000#5 || opcode2 == 0b11000#5) then
        let withZero := opcode2.getLsbD 3
        let signalNaN := opcode2.getLsbD 4
        let ins := if withZero then [Arm64Loc.ofVReg rn] else [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        let key := if ftype == 0b00#2 then SimdRawKey.fcmpF32 withZero signalNaN
          else SimdRawKey.fcmpF64 withZero signalNaN
        some (key.toRawId, ins, Arm64Loc.allFlags)
      else none
  | .fpCondCompare ftype rm cond rn op nzcv =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fccmp (ftype == 0b01#2) cond op nzcv).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, .flagN, .flagZ, .flagC, .flagV],
          Arm64Loc.allFlags)
      else none
  | .fpFixedConv sf ftype rmode opcode scale rn rd =>
      if (ftype == 0b00#2 || ftype == 0b01#2) && fpFixedConvScaleValid sf scale then
        if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
          if hRn : rn.toNat < 31 then
            let key := if ftype == 0b00#2 then SimdRawKey.fpFixedToF32 sf (opcode == 0b011#3) scale
              else SimdRawKey.fpFixedToF64 sf (opcode == 0b011#3) scale
            some (key.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else if rmode == 0b11#2 && (opcode == 0b000#3 || opcode == 0b001#3) then
          if hRd : rd.toNat < 31 then
            let key := if ftype == 0b00#2 then SimdRawKey.fcvtzFixedF32 sf (opcode == 0b001#3) scale
              else SimdRawKey.fcvtzFixedF64 sf (opcode == 0b001#3) scale
            some (key.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else none
  | .simdFabdScalar is64 rm rn rd =>
      let key := if is64 then SimdRawKey.fabdF64 else SimdRawKey.fabdF32
      some (key.toRawId, [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
  | .simdIntToFpScalar unsigned is64 rn rd =>
      some ((SimdRawKey.simdIntToFpScalar unsigned is64).toRawId,
        [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdFpToIntScalar unsigned is64 rn rd =>
      some ((SimdRawKey.simdFpToIntScalar unsigned is64).toRawId,
        [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdThreeSame q u size rm opcode rn rd =>
      if simdThreeSameValid q u size opcode then
        let ins :=
          if simdThreeSameReadsRd u size opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
          else if opcode == 0b00101#5 then
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd]
          else
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        some ((SimdRawKey.threeSame q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdTwoRegMisc q u size opcode rn rd =>
      if simdTwoRegMiscValid q u size opcode then
        let ins :=
          if simdTwoRegMiscReadsRd q opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.twoRegMisc q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdAcrossLanes q u size opcode rn rd =>
      if simdAcrossLanesValid q u size opcode then
        some ((SimdRawKey.acrossLanes q u size opcode).toRawId,
          [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .simdPermute q size rm opcode rn rd =>
      if simdPermuteValid q size opcode then
        some ((SimdRawKey.permute q size opcode).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .simdExt q rm imm4 rn rd =>
      if simdExtValid q imm4 then
        some ((SimdRawKey.ext q imm4).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .simdAddpScalar rn rd =>
      some (SimdRawKey.addpScalar.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdTbl q rm len isTbx rn rd =>
      let ins :=
        (if isTbx then [Arm64Loc.ofVReg rd] else []) ++
          simdTblRegs rn len ++ [Arm64Loc.ofVReg rm]
      some ((SimdRawKey.tbl q len isTbx).toRawId, ins, [Arm64Loc.ofVReg rd])
  | .simdDupScalar imm5 rn rd =>
      if simdDupScalarValid imm5 then
        some ((SimdRawKey.dupScalar imm5).toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha2Reg opcode rn rd =>
      if cryptoSha2RegValid opcode then
        let ins :=
          if cryptoSha2RegReadsRd opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.cryptoSha2Reg opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha3Reg opcode rm rn rd =>
      if cryptoSha3RegValid opcode then
        some ((SimdRawKey.cryptoSha3Reg opcode).toRawId,
          [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm],
          [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha512Reg2 rn rd =>
      some (SimdRawKey.cryptoSha512Reg2.toRawId,
        [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .cryptoSha512Reg3 opcode rm rn rd =>
      let ins :=
        if cryptoSha512Reg3ReadsRd opcode then
          [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        else
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
      some ((SimdRawKey.cryptoSha512Reg3 opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
  | .simdThreeDiff q u size rm opcode rn rd =>
      if validSimdThreeDiff size opcode then
        let ins :=
          if simdThreeDiffReadsRd q opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
          else
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        some ((SimdRawKey.threeDiff q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdInsDup q op imm5 imm4 rn rd =>
      let rid := (SimdRawKey.insDup q op imm5 imm4).toRawId
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          if hRn : rn.toNat < 31 then
            some (rid, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .dupElem =>
          some (rid, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | some .insGpr =>
          if hRn : rn.toNat < 31 then
            some (rid, [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .umov | some .smov =>
          if hRd : rd.toNat < 31 then
            some (rid, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
      | some .insElem =>
          some (rid, [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | none => none
  | .simdImmShift q op immh immb opc rn rd =>
      if simdImmShiftValid q op immh opc then
        let ins :=
          if simdImmShiftReadsRd q op opc then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.immShift q op immh immb opc).toRawId, ins, [Arm64Loc.ofVReg rd])
      else if immh == 0#4 && !opc.getLsbD 0 && simdModImmRmwValid (opc.extractLsb' 1 4) then
        some ((SimdRawKey.modImmRmw q op (opc.extractLsb' 1 4) (immb ++ rn)).toRawId,
          [Arm64Loc.ofVReg rd], [Arm64Loc.ofVReg rd])
      else none
  | _ => none

/-! ## 4. Pure Functional Evaluators & `arm64RawSimdRel` -/

/-- Pure 128-bit value evaluator for `SimdThreeSame` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdThreeSameVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let truncQ (v : BitVec 128) : BitVec 128 := if q then v else (v.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 then
    match u, size with
    | false, 0b00#2 => some (truncQ (vn &&& vm))
    | false, 0b01#2 => some (truncQ (vn &&& ~~~vm))
    | false, 0b10#2 => some (truncQ (vn ||| vm))
    | false, 0b11#2 => some (truncQ (vn ||| ~~~vm))
    | true,  0b00#2 => some (truncQ (vn ^^^ vm))
    | true,  0b01#2 => some (truncQ (((vn ^^^ vm) &&& vd) ^^^ vm))
    | _, _ => (evalSimdThreeSameExt q u size opcode vd vn vm).toOption
  else if size == 0b11#2 && !q then
    (evalSimdThreeSameExt q u size opcode vd vn vm).toOption
  else if opcode == 0b10000#5 then
    some (zipSimdLanes q esize vn vm (fun a b => if u then a - b else a + b))
  else if opcode == 0b10001#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond := if u then a == b else (a &&& b) != 0#128
      if cond then laneMask else 0#128))
  else if opcode == 0b00111#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ule b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ule (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128))
  else if opcode == 0b00110#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ult b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ult (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128))
  else if opcode == 0b01000#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let shByte : BitVec 8 := b.truncate 8
      let shInt : Int := shByte.toInt
      if shInt >= 0 then
        let amt := shInt.toNat
        if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
      else
        let amt := (-shInt).toNat
        if u || !a.getLsbD (esize - 1) then
          if amt >= esize then 0#128 else a >>> amt
        else
          if amt >= esize then laneMask
          else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask))
  else if !u && opcode == 0b10111#5 then
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let pairLane (i : Nat) : BitVec 128 :=
      let src := if i < half then vn else vm
      let j := if i < half then i else i - half
      (getSimdLane src esize (2 * j) + getSimdLane src esize (2 * j + 1)) &&& laneMask
    let res : BitVec 128 := Id.run do
      let mut acc : BitVec 128 := 0#128
      for i in [0:elems] do
        acc := acc ||| (pairLane i <<< (i * esize))
      return acc
    some res
  else
    (evalSimdThreeSameExt q u size opcode vd vn vm).toOption

/-- Pure 128-bit value evaluator for `SimdTwoRegMisc` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdTwoRegMiscVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  if !u && opcode == 0b00000#5 && size != 0b11#2 then
    let subLanes := 64 / esize
    let revDword (d : BitVec 64) : BitVec 64 := Id.run do
      let mut acc : BitVec 64 := 0#64
      let m64 : BitVec 64 := (1#64 <<< esize) - 1#64
      for i in [0:subLanes] do
        let elem := (d >>> (i * esize)) &&& m64
        acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
      return acc
    let lo := revDword (vn.truncate 64)
    let hi := if q then revDword (vn.extractLsb' 64 64) else 0#64
    some (hi ++ lo)
  else if u && opcode == 0b00000#5 && size.toNat < 2 then
    let subLanes := 32 / esize
    let revWord (w : BitVec 32) : BitVec 32 := Id.run do
      let mut acc : BitVec 32 := 0#32
      let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
      for i in [0:subLanes] do
        let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
        acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
      return acc
    let w0 := revWord (vn.extractLsb' 0 32)
    let w1 := revWord (vn.extractLsb' 32 32)
    let w2 := if q then revWord (vn.extractLsb' 64 32) else 0#32
    let w3 := if q then revWord (vn.extractLsb' 96 32) else 0#32
    some (w3 ++ w2 ++ w1 ++ w0)
  else if !u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) && a != 0#128 then laneMask else 0#128))
  else if u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) then laneMask else 0#128))
  else if !u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a => if a == 0#128 then laneMask else 0#128))
  else if u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if a.getLsbD (esize - 1) || a == 0#128 then laneMask else 0#128))
  else if !u && opcode == 0b01010#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a => if a.getLsbD (esize - 1) then laneMask else 0#128))
  else if u && opcode == 0b00101#5 && size == 0b00#2 then
    let raw := ~~~vn
    some (if q then raw else (raw.truncate 64).zeroExtend 128)
  else if !u && opcode == 0b00101#5 && size == 0b00#2 then
    some (mapSimdLanes q 8 vn (fun a =>
      BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))
  else
    (evalSimdTwoRegMiscExt q u size opcode vd vn).toOption

/-- Pure 128-bit value evaluator for `SimdAcrossLanes` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdAcrossLanesVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vn : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let numLanes := (if q then 128 else 64) / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  if u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2 then
    let maxVal : BitVec 128 := Id.run do
      let mut cur : BitVec 128 := 0#128
      for i in [0:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        if BitVec.ult cur lane then
          cur := lane
      return cur
    some maxVal
  else if opcode == 0b01100#5 || opcode == 0b11100#5 ||
          opcode == 0b01111#5 || opcode == 0b11111#5 then
    none
  else if (size == 0b10#2 && !q) || size == 0b11#2 then
    none
  else if opcode == 0b00011#5 || (!u && opcode == 0b11011#5) then
    let long := opcode == 0b00011#5
    let outBits := if long then 2 * esize else esize
    let outMask : BitVec 128 := (1#128 <<< outBits) - 1#128
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let total : BitVec 128 := Id.run do
      let mut acc : BitVec 128 := 0#128
      for i in [0:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        let ext := if long && !u && (lane &&& signBit) != 0#128 then lane ||| ~~~mask else lane
        acc := acc + ext
      return acc
    some (total &&& outMask)
  else if opcode == 0b01010#5 || opcode == 0b11010#5 then
    let isMin := opcode == 0b11010#5
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ signBit
    let best : BitVec 128 := Id.run do
      let mut cur : BitVec 128 := vn &&& mask
      for i in [1:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        let better := if isMin then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)
        if better then
          cur := lane
      return cur
    some best
  else
    none

/-- Pure 128-bit value evaluator for `SimdExt` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdExtVal (q : Bool) (imm4 : BitVec 4) (vn vm : BitVec 128) : BitVec 128 :=
  let idx := imm4.toNat
  if q then
    let pair256 : BitVec 256 := vm ++ vn
    (pair256 >>> (idx * 8)).truncate 128
  else
    let pair128 : BitVec 128 := (vm.truncate 64) ++ (vn.truncate 64)
    ((pair128 >>> (idx * 8)).truncate 64).zeroExtend 128

/-- Pure 128-bit value evaluator for `SimdImmShift` (`immh ≠ 0`) matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdImmShiftVal (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (vd vn : BitVec 128) : Option (BitVec 128) :=
  if immh == 0#4 then none
  else
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let shiftLeftAmt := immhb - esize
    let shiftRightAmt := 2 * esize - immhb
    if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then
      some (mapSimdLanes q esize vn (fun lane => lane <<< shiftLeftAmt))
    else if op && opc == 0b10100#5 && !immh.getLsbD 3 then
      let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
      let dstEsize := 2 * esize
      let numLanes := 64 / esize
      let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
      let res : BitVec 128 := Id.run do
        let mut acc : BitVec 128 := 0#128
        for i in [0:numLanes] do
          let lane64 := (half >>> (i * esize)) &&& srcMask
          let wide128 := (lane64.zeroExtend 128) <<< shiftLeftAmt
          acc := acc ||| (wide128 <<< (i * dstEsize))
        return acc
      some res
    else if op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q) then
      some (mapSimdLanes q esize vn (fun lane => lane >>> shiftRightAmt))
    else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then
      let isSli := opc == 0b01010#5
      let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
      some (zipSimdLanes q esize vn vd (fun a d =>
        let m : BitVec 128 :=
          if isSli then (laneMask <<< shiftLeftAmt) &&& laneMask else laneMask >>> shiftRightAmt
        let sh := if isSli then (a <<< shiftLeftAmt) &&& laneMask else a >>> shiftRightAmt
        (d &&& ~~~m) ||| (sh &&& m)))
    else
      (evalSimdImmShiftNonZeroExt q op immh immb opc vd vn).toOption

/-- Pure 128-bit value evaluator for AdvSIMD read-modify-write modified-immediate encodings
    (`ORR`/`BIC` vector immediate, 16-bit and 32-bit lanes) matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdModImmRmwVal (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
    (vd : BitVec 128) : BitVec 128 :=
  let imm64 := AsmCore.advSimdExpandImm op cmode imm8
  let packQ (d64 : BitVec 64) : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
  let dst := if q then vd else (vd.truncate 64).zeroExtend 128
  if op then dst &&& packQ (~~~imm64) else dst ||| packQ imm64

/-- Pure operand-list evaluator for `SimdTbl` (`TBL`/`TBX`) given destination `vd` and
    table+index argument list `rest`. -/
@[expose] public def evalSimdTblArgs (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (vd : BitVec 128) (rest : List Val) : Option (List Val) :=
  if len == 0#2 then
    match rest with
    | [.v128 t0, .v128 idxV] =>
        some [.v128 (AtomSep.evalSimdTblVal q 0#2 isTbx t0 0#128 0#128 0#128 idxV vd)]
    | _ => none
  else if len == 1#2 then
    match rest with
    | [.v128 t0, .v128 t1, .v128 idxV] =>
        some [.v128 (AtomSep.evalSimdTblVal q 1#2 isTbx t0 t1 0#128 0#128 idxV vd)]
    | _ => none
  else if len == 2#2 then
    match rest with
    | [.v128 t0, .v128 t1, .v128 t2, .v128 idxV] =>
        some [.v128 (AtomSep.evalSimdTblVal q 2#2 isTbx t0 t1 t2 0#128 idxV vd)]
    | _ => none
  else
    match rest with
    | [.v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] =>
        some [.v128 (AtomSep.evalSimdTblVal q 3#2 isTbx t0 t1 t2 t3 idxV vd)]
    | _ => none

/-- Replicate a scalar element (`8`/`16`/`32`/`64` bits) across all lanes of a `64`/`128`-bit
    vector (`LD1R` value evaluator). -/
@[expose] public def simdReplicateVal (q : Bool) (size : BitVec 2) (elem : BitVec 128) : BitVec 128 :=
  mapSimdLanes q ((MemWidth.ofBits size).bytes * 8) 0#128 (fun _ => elem)

/-- Interleave `selem ∈ {2, 3, 4}` vector values into contiguous memory chunk `chunkIdx < selem`
    (`ST2`–`ST4` value evaluator). -/
@[expose] public def simdInterleaveChunkVals (q : Bool) (size : BitVec 2) (selem : Nat)
    (v0 v1 v2 v3 : BitVec 128) (chunkIdx : Nat) : BitVec 128 :=
  simdInterleaveChunk q size selem 0#5
    (fun r => if r == 0#5 then v0 else if r == 1#5 then v1 else if r == 2#5 then v2 else v3)
    (BitVec.ofNat 5 chunkIdx)

/-- Pure functional evaluator for `Arm64RawSimd` islands (`RawId ≥ 0x100`). -/
@[expose] public def arm64RawSimdEval (r : RawId) (ins : List Val) : Option (List Val) :=
  match SimdRawKey.ofRawId? r with
  | none => none
  | some k =>
    match k with
    | (.scalarToV128 .w8) =>
        match ins with | [.int .w8 v] => some [.v128 (v.zeroExtend 128)] | _ => none
    | (.scalarToV128 .w16) =>
        match ins with | [.int .w16 v] => some [.v128 (v.zeroExtend 128)] | _ => none
    | (.scalarToV128 .w32) =>
        match ins with | [.int .w32 v] => some [.v128 (v.zeroExtend 128)] | _ => none
    | (.scalarToV128 .w64) =>
        match ins with | [.int .w64 v] => some [.v128 (v.zeroExtend 128)] | _ => none
    | (.v128ToScalar .w8) =>
        match ins with | [.v128 v] => some [.int .w8 (v.truncate 8)] | _ => none
    | (.v128ToScalar .w16) =>
        match ins with | [.v128 v] => some [.int .w16 (v.truncate 16)] | _ => none
    | (.v128ToScalar .w32) =>
        match ins with | [.v128 v] => some [.int .w32 (v.truncate 32)] | _ => none
    | (.v128ToScalar .w64) =>
        match ins with | [.v128 v] => some [.int .w64 (v.truncate 64)] | _ => none
    | (.simdReplicate q size) =>
        match size, ins with
        | 0#2, [.int .w8 v]  => some [.v128 (simdReplicateVal q 0#2 (v.zeroExtend 128))]
        | 1#2, [.int .w16 v] => some [.v128 (simdReplicateVal q 1#2 (v.zeroExtend 128))]
        | 2#2, [.int .w32 v] => some [.v128 (simdReplicateVal q 2#2 (v.zeroExtend 128))]
        | 3#2, [.int .w64 v] => some [.v128 (simdReplicateVal q 3#2 (v.zeroExtend 128))]
        | _, _ => none
    | .fmovWFromS =>
        match ins with | [.v128 vn] => some [.int .w64 ((vn.truncate 32).zeroExtend 64)] | _ => none
    | .fmovXFromD =>
        match ins with | [.v128 vn] => some [.int .w64 (vn.truncate 64)] | _ => none
    | .fmovXFromVD1 =>
        match ins with | [.v128 vn] => some [.int .w64 (vn.extractLsb' 64 64)] | _ => none
    | .fmovSFromW =>
        match ins with
        | [.int .w64 xn] => some [.v128 ((xn.truncate 32).zeroExtend 128)]
        | _ => none
    | .fmovDFromX =>
        match ins with | [.int .w64 xn] => some [.v128 (xn.zeroExtend 128)] | _ => none
    | .fmovVD1FromX =>
        match ins with
        | [.v128 vd, .int .w64 xn] => some [.v128 (xn ++ vd.truncate 64)]
        | _ => none
    | .fmovSFromS =>
        match ins with
        | [.v128 vn] => some [.v128 ((vn.truncate 32).zeroExtend 128)]
        | _ => none
    | .fmovDFromD =>
        match ins with
        | [.v128 vn] => some [.v128 ((vn.truncate 64).zeroExtend 128)]
        | _ => none
    | .preserveLow64 => none
    | .fmulF32 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)]
        | _ => none
    | .fmulF64 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
        | _ => none
    | .fnegF32 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .fnegF64 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128)]
        | _ => none
    | .fmovF32 =>
        match ins with
        | [.v128 vn] => some [.v128 ((vn.truncate 32).zeroExtend 128)]
        | _ => none
    | .fmovF64 =>
        match ins with
        | [.v128 vn] => some [.v128 ((vn.truncate 64).zeroExtend 128)]
        | _ => none
    | .ucvtfF32U32 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .ucvtfF32U64 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp32_64 true xn).zeroExtend 128)]
        | _ => none
    | .ucvtfF64U32 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .ucvtfF64U64 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp64_64 true xn).zeroExtend 128)]
        | _ => none
    | .faddF64 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
        | _ => none
    | .fsubF64 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
        | _ => none
    | .scvtfF64S32 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .scvtfF64S64 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp64_64 false xn).zeroExtend 128)]
        | _ => none
    | .fmovZero =>
        match ins with
        | [] => some [.v128 0#128]
        | _ => none
    | .fmovVD1Zero =>
        match ins with
        | [.v128 vd] => some [.v128 (0#64 ++ vd.truncate 64)]
        | _ => none
    | .fabsF32 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .fabsF64 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128)]
        | _ => none
    | .fsqrtF32 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .fcvt32To64 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .fcvt64To32 =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128)]
        | _ => none
    | .scvtfF32S32 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp32_32 false (xn.truncate 32)).zeroExtend 128)]
        | _ => none
    | .scvtfF32S64 =>
        match ins with
        | [.int .w64 xn] =>
            some [.v128 ((evalIntToFp32_64 false xn).zeroExtend 128)]
        | _ => none
    | (.fcvtIntF64 sf unsigned rmode) =>
        match ins with
        | [.v128 vn] =>
            let x := vn.truncate 64
            let res64 : BitVec 64 :=
              if sf then evalFpToInt64_64 unsigned rmode x
              else (evalFpToInt32_64 unsigned rmode x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none
    | (.frintF64 opc3) =>
        if frintF64Valid opc3 then
          match ins with
          | [.v128 vn] =>
              let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
              some [.v128 ((evalFp1Op64 opcode (vn.truncate 64)).zeroExtend 128)]
          | _ => none
        else none
    | (.fcmpF64 withZero signalNaN) =>
        if withZero then
          match ins with
          | [.v128 vn] =>
              let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
    | (.fp2Op isF64 opcode) =>
        if fp2OpValid opcode then
          match ins with
          | [.v128 vn, .v128 vm] =>
              if isF64 then
                some [.v128 ((evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
              else
                some [.v128 ((evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)]
          | _ => none
        else none
    | (.fp3Op isF64 o1 o0) =>
        match ins with
        | [.v128 vn, .v128 vm, .v128 va] =>
            if isF64 then
              some [.v128 ((evalFp3Op64 o1 o0 (vn.truncate 64) (vm.truncate 64) (va.truncate 64)).zeroExtend 128)]
            else
              some [.v128 ((evalFp3Op32 o1 o0 (vn.truncate 32) (vm.truncate 32) (va.truncate 32)).zeroExtend 128)]
        | _ => none
    | (.fcvta isF64 sf unsigned) =>
        match ins with
        | [.v128 vn] =>
            let res64 : BitVec 64 :=
              if isF64 then
                let x := vn.truncate 64
                if sf then evalFpToIntRound64_64 unsigned .RNA 0 x
                else (evalFpToIntRound32_64 unsigned .RNA 0 x).zeroExtend 64
              else
                let x := vn.truncate 32
                if sf then evalFpToIntRound64_32 unsigned .RNA 0 x
                else (evalFpToIntRound32_32 unsigned .RNA 0 x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none
    | (.fcvtIntF32 sf unsigned rmode) =>
        match ins with
        | [.v128 vn] =>
            let x := vn.truncate 32
            let res64 : BitVec 64 :=
              if sf then evalFpToInt64_32 unsigned rmode x
              else (evalFpToInt32_32 unsigned rmode x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none
    | (.frintF32 opc3) =>
        if frintF64Valid opc3 then
          match ins with
          | [.v128 vn] =>
              let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
              some [.v128 ((evalFp1Op32 opcode (vn.truncate 32)).zeroExtend 128)]
          | _ => none
        else none
    | (.fcmpF32 withZero signalNaN) =>
        if withZero then
          match ins with
          | [.v128 vn] =>
              let ps := evalFpCmp32 signalNaN (vn.truncate 32) 0#32
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              let ps := evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
    | .fabdF32 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128)]
        | _ => none
    | .fabdF64 =>
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128)]
        | _ => none
    | (.simdIntToFpScalar unsigned is64) =>
        match ins with
        | [.v128 vn] =>
            let res : BitVec 128 :=
              if is64 then (evalIntToFp64_64 unsigned (vn.truncate 64)).zeroExtend 128
              else (evalIntToFp32_32 unsigned (vn.truncate 32)).zeroExtend 128
            some [.v128 res]
        | _ => none
    | (.simdFpToIntScalar unsigned is64) =>
        match ins with
        | [.v128 vn] =>
            let res : BitVec 128 :=
              if is64 then (evalFpToInt64_64 unsigned 0b11#2 (vn.truncate 64)).zeroExtend 128
              else (evalFpToInt32_32 unsigned 0b11#2 (vn.truncate 32)).zeroExtend 128
            some [.v128 res]
        | _ => none
    | (.fpFixedToF64 sf unsigned scale) =>
        if fpFixedConvScaleValid sf scale then
          match ins with
          | [.int .w64 xn] =>
              let fbits := 64 - scale.toNat
              let res64 : BitVec 64 :=
                if sf then evalFixedToFp64_64 unsigned fbits xn
                else evalFixedToFp64_32 unsigned fbits (xn.truncate 32)
              some [.v128 (res64.zeroExtend 128)]
          | _ => none
        else none
    | (.fcvtzFixedF64 sf unsigned scale) =>
        if fpFixedConvScaleValid sf scale then
          match ins with
          | [.v128 vn] =>
              let fbits := 64 - scale.toNat
              let x := vn.truncate 64
              let res64 : BitVec 64 :=
                if sf then evalFpToIntRound64_64 unsigned .RTZ fbits x
                else (evalFpToIntRound32_64 unsigned .RTZ fbits x).zeroExtend 64
              some [.int .w64 res64]
          | _ => none
        else none
    | (.fmovImm isF64 imm8) =>
        match ins with
        | [] =>
            if isF64 then some [.v128 ((vfpExpandImm64 imm8).zeroExtend 128)]
            else some [.v128 ((vfpExpandImm32 imm8).zeroExtend 128)]
        | _ => none
    | (.fpFixedToF32 sf unsigned scale) =>
        if fpFixedConvScaleValid sf scale then
          match ins with
          | [.int .w64 xn] =>
              let fbits := 64 - scale.toNat
              let res32 : BitVec 32 :=
                if sf then evalFixedToFp32_64 unsigned fbits xn
                else evalFixedToFp32_32 unsigned fbits (xn.truncate 32)
              some [.v128 (res32.zeroExtend 128)]
          | _ => none
        else none
    | (.fcvtzFixedF32 sf unsigned scale) =>
        if fpFixedConvScaleValid sf scale then
          match ins with
          | [.v128 vn] =>
              let fbits := 64 - scale.toNat
              let x := vn.truncate 32
              let res64 : BitVec 64 :=
                if sf then evalFpToIntRound64_32 unsigned .RTZ fbits x
                else (evalFpToIntRound32_32 unsigned .RTZ fbits x).zeroExtend 64
              some [.int .w64 res64]
          | _ => none
        else none
    | (.fccmp isF64 cond signalNaN nzcv) =>
        match ins with
        | [.v128 vn, .v128 vm, .bool fn, .bool fz, .bool fc, .bool fv] =>
            let curPs : PState := { n := fn, z := fz, c := fc, v := fv }
            let ps :=
              if ConditionHolds (CondCode.ofBits cond) curPs then
                if isF64 then evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
                else evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
              else PState.ofBits4 nzcv
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none
    | (.threeSame q u size opcode) =>
        if simdThreeSameValid q u size opcode then
          if simdThreeSameReadsRd u size opcode then
            match ins with
            | [.v128 vd, .v128 vn, .v128 vm] =>
                (evalSimdThreeSameVal q u size opcode vd vn vm).map fun v => [.v128 v]
            | _ => none
          else if opcode == 0b00101#5 then
            match ins with
            | [.v128 vn, .v128 vm, .v128 _vd] =>
                (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn, .v128 vm] =>
                (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
            | _ => none
        else none
    | (.twoRegMisc q u size opcode) =>
        if simdTwoRegMiscValid q u size opcode then
          if simdTwoRegMiscReadsRd q opcode then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalSimdTwoRegMiscVal q u size opcode vd vn).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalSimdTwoRegMiscVal q u size opcode 0#128 vn).map fun v => [.v128 v]
            | _ => none
        else none
    | (.acrossLanes q u size opcode) =>
        if simdAcrossLanesValid q u size opcode then
          match ins with
          | [.v128 vn] =>
              (evalSimdAcrossLanesVal q u size opcode vn).map fun v => [.v128 v]
          | _ => none
        else none
    | (.permute q size opcode) =>
        if simdPermuteValid q size opcode then
          match ins with
          | [.v128 vn, .v128 vm] =>
              some [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)]
          | _ => none
        else none
    | (.ext q imm4) =>
        if simdExtValid q imm4 then
          match ins with
          | [.v128 vn, .v128 vm] => some [.v128 (evalSimdExtVal q imm4 vn vm)]
          | _ => none
        else none
    | .addpScalar =>
        match ins with
        | [.v128 vn] =>
            some [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)]
        | _ => none
    | (.tbl q len isTbx) =>
        if isTbx then
          match ins with
          | .v128 vd :: rest => evalSimdTblArgs q len true vd rest
          | _ => none
        else
          evalSimdTblArgs q len false 0#128 ins
    | (.dupScalar imm5) =>
        if simdDupScalarValid imm5 then
          match ins with
          | [.v128 vn] => some [.v128 (evalSimdDupScalar imm5 vn)]
          | _ => none
        else none
    | (.cryptoSha2Reg opcode) =>
        if cryptoSha2RegValid opcode then
          if cryptoSha2RegReadsRd opcode then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalCryptoSha2Reg opcode vd vn).toOption.map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalCryptoSha2Reg opcode 0#128 vn).toOption.map fun v => [.v128 v]
            | _ => none
        else none
    | (.cryptoSha3Reg opcode) =>
        if cryptoSha3RegValid opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              (evalCryptoSha3Reg opcode vd vn vm).toOption.map fun v => [.v128 v]
          | _ => none
        else none
    | .cryptoSha512Reg2 =>
        match ins with
        | [.v128 vd, .v128 vn] => some [.v128 (evalCryptoSha512Reg2 vd vn)]
        | _ => none
    | (.cryptoSha512Reg3 opcode) =>
        if cryptoSha512Reg3ReadsRd opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              some [.v128 (evalCryptoSha512Reg3 opcode vd vn vm)]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              some [.v128 (evalCryptoSha512Reg3 opcode 0#128 vn vm)]
          | _ => none
    | (.threeDiff q u size opcode) =>
        if validSimdThreeDiff size opcode then
          if simdThreeDiffReadsRd q opcode then
            match ins with
            | [.v128 vd, .v128 vn, .v128 vm] =>
                some [.v128 (evalSimdThreeDiff q u size opcode vd vn vm)]
            | _ => none
          else
            match ins with
            | [.v128 vn, .v128 vm] =>
                some [.v128 (evalSimdThreeDiff q u size opcode 0#128 vn vm)]
            | _ => none
        else none
    | (.simdLaneInsert .w8 idx) =>
        match ins with
        | [.v128 vt, .int .w8 v] => some [.v128 (setSimdLane vt 8 idx.toNat (v.zeroExtend 128))]
        | _ => none
    | (.simdLaneInsert .w16 idx) =>
        match ins with
        | [.v128 vt, .int .w16 v] => some [.v128 (setSimdLane vt 16 idx.toNat (v.zeroExtend 128))]
        | _ => none
    | (.simdLaneInsert .w32 idx) =>
        match ins with
        | [.v128 vt, .int .w32 v] => some [.v128 (setSimdLane vt 32 idx.toNat (v.zeroExtend 128))]
        | _ => none
    | (.simdLaneInsert .w64 idx) =>
        match ins with
        | [.v128 vt, .int .w64 v] => some [.v128 (setSimdLane vt 64 idx.toNat (v.zeroExtend 128))]
        | _ => none
    | (.simdLaneExtract .w8 idx) =>
        match ins with
        | [.v128 vt] => some [.int .w8 ((getSimdLane vt 8 idx.toNat).truncate 8)]
        | _ => none
    | (.simdLaneExtract .w16 idx) =>
        match ins with
        | [.v128 vt] => some [.int .w16 ((getSimdLane vt 16 idx.toNat).truncate 16)]
        | _ => none
    | (.simdLaneExtract .w32 idx) =>
        match ins with
        | [.v128 vt] => some [.int .w32 ((getSimdLane vt 32 idx.toNat).truncate 32)]
        | _ => none
    | (.simdLaneExtract .w64 idx) =>
        match ins with
        | [.v128 vt] => some [.int .w64 ((getSimdLane vt 64 idx.toNat).truncate 64)]
        | _ => none
    | (.simdDeinterleave q size selemSub2 regIdx) =>
        if simdMultiStructValid q size selemSub2 regIdx then
          match selemSub2, ins with
          | 0#2, [.v128 c0, .v128 c1] =>
              some [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)]
          | 1#2, [.v128 c0, .v128 c1, .v128 c2] =>
              some [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)]
          | 2#2, [.v128 c0, .v128 c1, .v128 c2, .v128 c3] =>
              some [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)]
          | _, _ => none
        else none
    | (.simdInterleave q size selemSub2 chunkIdx) =>
        if simdMultiStructValid q size selemSub2 chunkIdx then
          match selemSub2, ins with
          | 0#2, [.v128 v0, .v128 v1] =>
              some [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)]
          | 1#2, [.v128 v0, .v128 v1, .v128 v2] =>
              some [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)]
          | 2#2, [.v128 v0, .v128 v1, .v128 v2, .v128 v3] =>
              some [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)]
          | _, _ => none
        else none
    | (.insDup q op imm5 imm4) =>
        let esize := simdInsDupEsize imm5
        let dstIdx := simdInsDupDstIdx imm5
        let mask : BitVec 128 := (1#128 <<< esize) - 1#128
        match simdInsDupKind? q op imm5 imm4 with
        | some .dupGpr =>
            match ins with
            | [.int .w64 xn] =>
                let elem := (xn.zeroExtend 128) &&& mask
                some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
            | _ => none
        | some .dupElem =>
            match ins with
            | [.v128 vn] =>
                let elem := getSimdLane vn esize dstIdx
                some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
            | _ => none
        | some .insGpr =>
            match ins with
            | [.v128 vd, .int .w64 xn] =>
                let elem := (xn.zeroExtend 128) &&& mask
                let clearMask := ~~~(mask <<< (dstIdx * esize))
                some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
            | _ => none
        | some .umov =>
            match ins with
            | [.v128 vn] =>
                let elem := (getSimdLane vn esize dstIdx).truncate 64
                let out := if q then elem else (elem.truncate 32).zeroExtend 64
                some [.int .w64 out]
            | _ => none
        | some .smov =>
            match ins with
            | [.v128 vn] =>
                let elem := (getSimdLane vn esize dstIdx).truncate 64
                let signExt :=
                  if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
                let out := if q then signExt else (signExt.truncate 32).zeroExtend 64
                some [.int .w64 out]
            | _ => none
        | some .insElem =>
            match ins with
            | [.v128 vd, .v128 vn] =>
                let srcIdx : Nat :=
                  if esize == 8 then imm4.toNat
                  else if esize == 16 then imm4.toNat >>> 1
                  else if esize == 32 then imm4.toNat >>> 2
                  else imm4.toNat >>> 3
                let elem := getSimdLane vn esize srcIdx
                let clearMask := ~~~(mask <<< (dstIdx * esize))
                some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
            | _ => none
        | none => none
    | .immShift q op immh immb opc =>
        if simdImmShiftValid q op immh opc then
          if simdImmShiftReadsRd q op opc then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalSimdImmShiftVal q op immh immb opc vd vn).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalSimdImmShiftVal q op immh immb opc 0#128 vn).map fun v => [.v128 v]
            | _ => none
        else none
    | .modImmRmw q op cmode imm8 =>
        if simdModImmRmwValid cmode then
          match ins with
          | [.v128 vd] => some [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)]
          | _ => none
        else none

/-- Pure input-output relation for parameterized AArch64 SIMD & `FMOV` islands (`RawId ≥ 0x100`). -/
public def arm64RawSimdRel (r : RawId) (ins outs : List Val) : Prop :=
  match SimdRawKey.ofRawId? r with
  | some .preserveLow64 =>
      ∃ vIn vOut : BitVec 128,
        ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64
  | _ => arm64RawSimdEval r ins = some outs

local macro "rw_opt_key" h:term : tactic =>
  `(tactic| (first | rfl | (change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _; rw [$h:term])))

private theorem arm64RawSimdRel_of_key_ne {r : RawId} {k : SimdRawKey}
    (h : SimdRawKey.ofRawId? r = some k) (hne : k ≠ .preserveLow64)
    (ins outs : List Val) :
    arm64RawSimdRel r ins outs ↔ arm64RawSimdEval r ins = some outs := by
  change (match SimdRawKey.ofRawId? r with
    | some .preserveLow64 =>
        ∃ vIn vOut : BitVec 128,
          ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64
    | _ => arm64RawSimdEval r ins = some outs) ↔ _
  rw [h]
  cases k with
  | preserveLow64 => exact absurd rfl hne
  | _ => rfl

private theorem arm64RawSimdRel_toRawId_ne {k : SimdRawKey} (hne : k ≠ .preserveLow64)
    (ins outs : List Val) :
    arm64RawSimdRel k.toRawId ins outs ↔ arm64RawSimdEval k.toRawId ins = some outs :=
  arm64RawSimdRel_of_key_ne (SimdRawKey.ofRawId?_toRawId k) hne ins outs

private theorem table_frintF64 (opc3 : BitVec 3) :
    arm64RawSimdTable (SimdRawKey.frintF64 opc3).toRawId =
      if frintF64Valid opc3 then some (.pureDet, .varTime, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_fp2Op (isF64 : Bool) (opcode : BitVec 4) :
    arm64RawSimdTable (SimdRawKey.fp2Op isF64 opcode).toRawId =
      if fp2OpValid opcode then some (.pureDet, .varTime, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_frintF32 (opc3 : BitVec 3) :
    arm64RawSimdTable (SimdRawKey.frintF32 opc3).toRawId =
      if frintF64Valid opc3 then some (.pureDet, .varTime, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_fpFixedToF64 (sf unsigned : Bool) (scale : BitVec 6) :
    arm64RawSimdTable (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId =
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_fcvtzFixedF64 (sf unsigned : Bool) (scale : BitVec 6) :
    arm64RawSimdTable (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId =
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.int .w64]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_fpFixedToF32 (sf unsigned : Bool) (scale : BitVec 6) :
    arm64RawSimdTable (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId =
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_fcvtzFixedF32 (sf unsigned : Bool) (scale : BitVec 6) :
    arm64RawSimdTable (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId =
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.int .w64]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.threeSame q u size opcode).toRawId =
      if simdThreeSameValid q u size opcode then
          some (.pureDet, simdThreeSameTiming size opcode, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.twoRegMisc q u size opcode).toRawId =
      if simdTwoRegMiscValid q u size opcode then
          some (.pureDet, simdTwoRegMiscTiming size opcode, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.acrossLanes q u size opcode).toRawId =
      if simdAcrossLanesValid q u size opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3) :
    arm64RawSimdTable (SimdRawKey.permute q size opcode).toRawId =
      if simdPermuteValid q size opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_ext (q : Bool) (imm4 : BitVec 4) :
    arm64RawSimdTable (SimdRawKey.ext q imm4).toRawId =
      if simdExtValid q imm4 then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_dupScalar (imm5 : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.dupScalar imm5).toRawId =
      if simdDupScalarValid imm5 then some (.pureDet, .ditSafe, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_cryptoSha2Reg (opcode : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.cryptoSha2Reg opcode).toRawId =
      if cryptoSha2RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_cryptoSha3Reg (opcode : BitVec 3) :
    arm64RawSimdTable (SimdRawKey.cryptoSha3Reg opcode).toRawId =
      if cryptoSha3RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_threeDiff (q u : Bool) (size : BitVec 2) (opcode : BitVec 4) :
    arm64RawSimdTable (SimdRawKey.threeDiff q u size opcode).toRawId =
      if validSimdThreeDiff size opcode then some (.pureDet, .ditSafe, [.v128]) else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5) :
    arm64RawSimdTable (SimdRawKey.immShift q op immh immb opcode).toRawId =
      if simdImmShiftValid q op immh opcode then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) :
    arm64RawSimdTable (SimdRawKey.modImmRmw q op cmode imm8).toRawId =
      if simdModImmRmwValid cmode then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_simdDeinterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (regIdx : BitVec 2) :
    arm64RawSimdTable (SimdRawKey.simdDeinterleave q size selemSub2 regIdx).toRawId =
      if simdMultiStructValid q size selemSub2 regIdx then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

private theorem table_simdInterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (chunkIdx : BitVec 2) :
    arm64RawSimdTable (SimdRawKey.simdInterleave q size selemSub2 chunkIdx).toRawId =
      if simdMultiStructValid q size selemSub2 chunkIdx then
          some (.pureDet, .ditSafe, [.v128])
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

@[elab_as_elim]
private theorem bv2_elim_eval {P : BitVec 2 → Prop}
    (h0 : P 0#2) (h1 : P 1#2) (h2 : P 2#2) (h3 : P 3#2) (x : BitVec 2) : P x := by
  rcases x with ⟨⟨n, hn⟩⟩
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | _ + 4 => omega

local macro "close_eval_ins" ins:ident : tactic =>
  `(tactic| (
    first | rfl |
    (rcases $ins:ident with _ | ⟨v0, $ins:ident⟩ <;> try rfl
     rcases v0 with ⟨w0, _⟩ | _ | _ <;> try cases w0 <;> try rfl
     rcases $ins:ident with _ | ⟨v1, $ins:ident⟩ <;> try rfl
     rcases v1 with ⟨w1, _⟩ | _ | _ <;> try cases w1 <;> try rfl
     rcases $ins:ident with _ | ⟨v2, $ins:ident⟩ <;> try rfl
     rcases v2 with ⟨w2, _⟩ | _ | _ <;> try cases w2 <;> try rfl
     rcases $ins:ident with _ | ⟨v3, $ins:ident⟩ <;> try rfl
     rcases v3 with ⟨w3, _⟩ | _ | _ <;> try cases w3 <;> try rfl)))

private theorem eval_simdReplicate (q : Bool) (size : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdReplicate q size).toRawId ins =
      match size, ins with
        | 0#2, [.int .w8 v]  => some [.v128 (simdReplicateVal q 0#2 (v.zeroExtend 128))]
        | 1#2, [.int .w16 v] => some [.v128 (simdReplicateVal q 1#2 (v.zeroExtend 128))]
        | 2#2, [.int .w32 v] => some [.v128 (simdReplicateVal q 2#2 (v.zeroExtend 128))]
        | 3#2, [.int .w64 v] => some [.v128 (simdReplicateVal q 3#2 (v.zeroExtend 128))]
        | _, _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  induction size using bv2_elim_eval <;> close_eval_ins ins

private theorem eval_fcvtIntF64 (sf unsigned : Bool) (rmode : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId ins =
      match ins with
        | [.v128 vn] =>
            let x := vn.truncate 64
            let res64 : BitVec 64 :=
              if sf then evalFpToInt64_64 unsigned rmode x
              else (evalFpToInt32_64 unsigned rmode x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_frintF64 (opc3 : BitVec 3) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.frintF64 opc3).toRawId ins =
      if frintF64Valid opc3 then
          match ins with
          | [.v128 vn] =>
              let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
              some [.v128 ((evalFp1Op64 opcode (vn.truncate 64)).zeroExtend 128)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcmpF64 (withZero signalNaN : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcmpF64 withZero signalNaN).toRawId ins =
      if withZero then
          match ins with
          | [.v128 vn] =>
              let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  cases withZero <;> close_eval_ins ins

private theorem eval_fp2Op (isF64 : Bool) (opcode : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fp2Op isF64 opcode).toRawId ins =
      if fp2OpValid opcode then
          match ins with
          | [.v128 vn, .v128 vm] =>
              if isF64 then
                some [.v128 ((evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
              else
                some [.v128 ((evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fp3Op (isF64 o1 o0 : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fp3Op isF64 o1 o0).toRawId ins =
      match ins with
        | [.v128 vn, .v128 vm, .v128 va] =>
            if isF64 then
              some [.v128 ((evalFp3Op64 o1 o0 (vn.truncate 64) (vm.truncate 64) (va.truncate 64)).zeroExtend 128)]
            else
              some [.v128 ((evalFp3Op32 o1 o0 (vn.truncate 32) (vm.truncate 32) (va.truncate 32)).zeroExtend 128)]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcvta (isF64 sf unsigned : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcvta isF64 sf unsigned).toRawId ins =
      match ins with
        | [.v128 vn] =>
            let res64 : BitVec 64 :=
              if isF64 then
                let x := vn.truncate 64
                if sf then evalFpToIntRound64_64 unsigned .RNA 0 x
                else (evalFpToIntRound32_64 unsigned .RNA 0 x).zeroExtend 64
              else
                let x := vn.truncate 32
                if sf then evalFpToIntRound64_32 unsigned .RNA 0 x
                else (evalFpToIntRound32_32 unsigned .RNA 0 x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcvtIntF32 (sf unsigned : Bool) (rmode : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcvtIntF32 sf unsigned rmode).toRawId ins =
      match ins with
        | [.v128 vn] =>
            let x := vn.truncate 32
            let res64 : BitVec 64 :=
              if sf then evalFpToInt64_32 unsigned rmode x
              else (evalFpToInt32_32 unsigned rmode x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_frintF32 (opc3 : BitVec 3) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.frintF32 opc3).toRawId ins =
      if frintF64Valid opc3 then
          match ins with
          | [.v128 vn] =>
              let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
              some [.v128 ((evalFp1Op32 opcode (vn.truncate 32)).zeroExtend 128)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcmpF32 (withZero signalNaN : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcmpF32 withZero signalNaN).toRawId ins =
      if withZero then
          match ins with
          | [.v128 vn] =>
              let ps := evalFpCmp32 signalNaN (vn.truncate 32) 0#32
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              let ps := evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
              some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
          | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  cases withZero <;> close_eval_ins ins

private theorem eval_simdIntToFpScalar (unsigned is64 : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdIntToFpScalar unsigned is64).toRawId ins =
      match ins with
        | [.v128 vn] =>
            let res : BitVec 128 :=
              if is64 then (evalIntToFp64_64 unsigned (vn.truncate 64)).zeroExtend 128
              else (evalIntToFp32_32 unsigned (vn.truncate 32)).zeroExtend 128
            some [.v128 res]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_simdFpToIntScalar (unsigned is64 : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdFpToIntScalar unsigned is64).toRawId ins =
      match ins with
        | [.v128 vn] =>
            let res : BitVec 128 :=
              if is64 then (evalFpToInt64_64 unsigned 0b11#2 (vn.truncate 64)).zeroExtend 128
              else (evalFpToInt32_32 unsigned 0b11#2 (vn.truncate 32)).zeroExtend 128
            some [.v128 res]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fpFixedToF64 (sf unsigned : Bool) (scale : BitVec 6) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId ins =
      if fpFixedConvScaleValid sf scale then
          match ins with
          | [.int .w64 xn] =>
              let fbits := 64 - scale.toNat
              let res64 : BitVec 64 :=
                if sf then evalFixedToFp64_64 unsigned fbits xn
                else evalFixedToFp64_32 unsigned fbits (xn.truncate 32)
              some [.v128 (res64.zeroExtend 128)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcvtzFixedF64 (sf unsigned : Bool) (scale : BitVec 6) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId ins =
      if fpFixedConvScaleValid sf scale then
          match ins with
          | [.v128 vn] =>
              let fbits := 64 - scale.toNat
              let x := vn.truncate 64
              let res64 : BitVec 64 :=
                if sf then evalFpToIntRound64_64 unsigned .RTZ fbits x
                else (evalFpToIntRound32_64 unsigned .RTZ fbits x).zeroExtend 64
              some [.int .w64 res64]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fmovImm (isF64 : Bool) (imm8 : BitVec 8) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fmovImm isF64 imm8).toRawId ins =
      match ins with
        | [] =>
            if isF64 then some [.v128 ((vfpExpandImm64 imm8).zeroExtend 128)]
            else some [.v128 ((vfpExpandImm32 imm8).zeroExtend 128)]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fpFixedToF32 (sf unsigned : Bool) (scale : BitVec 6) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId ins =
      if fpFixedConvScaleValid sf scale then
          match ins with
          | [.int .w64 xn] =>
              let fbits := 64 - scale.toNat
              let res32 : BitVec 32 :=
                if sf then evalFixedToFp32_64 unsigned fbits xn
                else evalFixedToFp32_32 unsigned fbits (xn.truncate 32)
              some [.v128 (res32.zeroExtend 128)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fcvtzFixedF32 (sf unsigned : Bool) (scale : BitVec 6) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId ins =
      if fpFixedConvScaleValid sf scale then
          match ins with
          | [.v128 vn] =>
              let fbits := 64 - scale.toNat
              let x := vn.truncate 32
              let res64 : BitVec 64 :=
                if sf then evalFpToIntRound64_32 unsigned .RTZ fbits x
                else (evalFpToIntRound32_32 unsigned .RTZ fbits x).zeroExtend 64
              some [.int .w64 res64]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_fccmp (isF64 : Bool) (cond : BitVec 4) (signalNaN : Bool) (nzcv : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.fccmp isF64 cond signalNaN nzcv).toRawId ins =
      match ins with
        | [.v128 vn, .v128 vm, .bool fn, .bool fz, .bool fc, .bool fv] =>
            let curPs : PState := { n := fn, z := fz, c := fc, v := fv }
            let ps :=
              if ConditionHolds (CondCode.ofBits cond) curPs then
                if isF64 then evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
                else evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
              else PState.ofBits4 nzcv
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.threeSame q u size opcode).toRawId ins =
      if simdThreeSameValid q u size opcode then
          if simdThreeSameReadsRd u size opcode then
            match ins with
            | [.v128 vd, .v128 vn, .v128 vm] =>
                (evalSimdThreeSameVal q u size opcode vd vn vm).map fun v => [.v128 v]
            | _ => none
          else if opcode == 0b00101#5 then
            match ins with
            | [.v128 vn, .v128 vm, .v128 _vd] =>
                (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn, .v128 vm] =>
                (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
            | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.twoRegMisc q u size opcode).toRawId ins =
      if simdTwoRegMiscValid q u size opcode then
          if simdTwoRegMiscReadsRd q opcode then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalSimdTwoRegMiscVal q u size opcode vd vn).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalSimdTwoRegMiscVal q u size opcode 0#128 vn).map fun v => [.v128 v]
            | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.acrossLanes q u size opcode).toRawId ins =
      if simdAcrossLanesValid q u size opcode then
          match ins with
          | [.v128 vn] =>
              (evalSimdAcrossLanesVal q u size opcode vn).map fun v => [.v128 v]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.permute q size opcode).toRawId ins =
      if simdPermuteValid q size opcode then
          match ins with
          | [.v128 vn, .v128 vm] =>
              some [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_ext (q : Bool) (imm4 : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.ext q imm4).toRawId ins =
      if simdExtValid q imm4 then
          match ins with
          | [.v128 vn, .v128 vm] => some [.v128 (evalSimdExtVal q imm4 vn vm)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_addpScalar  (ins : List Val) :
    arm64RawSimdEval SimdRawKey.addpScalar.toRawId ins =
      match ins with
        | [.v128 vn] =>
            some [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)]
        | _ => none := by
  close_eval_ins ins

private theorem eval_tbl (q : Bool) (len : BitVec 2) (isTbx : Bool) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.tbl q len isTbx).toRawId ins =
      if isTbx then
          match ins with
          | .v128 vd :: rest => evalSimdTblArgs q len true vd rest
          | _ => none
        else
          evalSimdTblArgs q len false 0#128 ins := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  cases isTbx <;> close_eval_ins ins

private theorem eval_dupScalar (imm5 : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.dupScalar imm5).toRawId ins =
      if simdDupScalarValid imm5 then
          match ins with
          | [.v128 vn] => some [.v128 (evalSimdDupScalar imm5 vn)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_cryptoSha2Reg (opcode : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.cryptoSha2Reg opcode).toRawId ins =
      if cryptoSha2RegValid opcode then
          if cryptoSha2RegReadsRd opcode then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalCryptoSha2Reg opcode vd vn).toOption.map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalCryptoSha2Reg opcode 0#128 vn).toOption.map fun v => [.v128 v]
            | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_cryptoSha3Reg (opcode : BitVec 3) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.cryptoSha3Reg opcode).toRawId ins =
      if cryptoSha3RegValid opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              (evalCryptoSha3Reg opcode vd vn vm).toOption.map fun v => [.v128 v]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_cryptoSha512Reg3 (opcode : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.cryptoSha512Reg3 opcode).toRawId ins =
      if cryptoSha512Reg3ReadsRd opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              some [.v128 (evalCryptoSha512Reg3 opcode vd vn vm)]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              some [.v128 (evalCryptoSha512Reg3 opcode 0#128 vn vm)]
          | _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_threeDiff (q u : Bool) (size : BitVec 2) (opcode : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.threeDiff q u size opcode).toRawId ins =
      if validSimdThreeDiff size opcode then
          if simdThreeDiffReadsRd q opcode then
            match ins with
            | [.v128 vd, .v128 vn, .v128 vm] =>
                some [.v128 (evalSimdThreeDiff q u size opcode vd vn vm)]
            | _ => none
          else
            match ins with
            | [.v128 vn, .v128 vm] =>
                some [.v128 (evalSimdThreeDiff q u size opcode 0#128 vn vm)]
            | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_simdLaneInsert (w : W) (idx : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdLaneInsert w idx).toRawId ins =
      match w, ins with
        | .w8,  [.v128 vt, .int .w8  v] => some [.v128 (setSimdLane vt 8  idx.toNat (v.zeroExtend 128))]
        | .w16, [.v128 vt, .int .w16 v] => some [.v128 (setSimdLane vt 16 idx.toNat (v.zeroExtend 128))]
        | .w32, [.v128 vt, .int .w32 v] => some [.v128 (setSimdLane vt 32 idx.toNat (v.zeroExtend 128))]
        | .w64, [.v128 vt, .int .w64 v] => some [.v128 (setSimdLane vt 64 idx.toNat (v.zeroExtend 128))]
        | _, _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  cases w <;> (
    rcases ins with _ | ⟨a, ins⟩ <;> try rfl
    cases a <;> try rfl
    rcases ins with _ | ⟨b, ins⟩ <;> try rfl
    rcases b with ⟨w', _⟩ | _ | _ <;> try rfl
    cases w' <;> rcases ins with _ | _ <;> rfl)

private theorem eval_simdLaneExtract (w : W) (idx : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdLaneExtract w idx).toRawId ins =
      match w, ins with
        | .w8,  [.v128 vt] => some [.int .w8  ((getSimdLane vt 8  idx.toNat).truncate 8)]
        | .w16, [.v128 vt] => some [.int .w16 ((getSimdLane vt 16 idx.toNat).truncate 16)]
        | .w32, [.v128 vt] => some [.int .w32 ((getSimdLane vt 32 idx.toNat).truncate 32)]
        | .w64, [.v128 vt] => some [.int .w64 ((getSimdLane vt 64 idx.toNat).truncate 64)]
        | _, _ => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  cases w <;> (
    rcases ins with _ | ⟨a, ins⟩ <;> try rfl
    cases a <;> rcases ins with _ | _ <;> rfl)

private theorem eval_simdDeinterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (regIdx : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdDeinterleave q size selemSub2 regIdx).toRawId ins =
      if simdMultiStructValid q size selemSub2 regIdx then
          match selemSub2, ins with
          | 0#2, [.v128 c0, .v128 c1] =>
              some [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)]
          | 1#2, [.v128 c0, .v128 c1, .v128 c2] =>
              some [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)]
          | 2#2, [.v128 c0, .v128 c1, .v128 c2, .v128 c3] =>
              some [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)]
          | _, _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  induction selemSub2 using bv2_elim_eval <;> close_eval_ins ins

private theorem eval_simdInterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (chunkIdx : BitVec 2) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.simdInterleave q size selemSub2 chunkIdx).toRawId ins =
      if simdMultiStructValid q size selemSub2 chunkIdx then
          match selemSub2, ins with
          | 0#2, [.v128 v0, .v128 v1] =>
              some [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)]
          | 1#2, [.v128 v0, .v128 v1, .v128 v2] =>
              some [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)]
          | 2#2, [.v128 v0, .v128 v1, .v128 v2, .v128 v3] =>
              some [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)]
          | _, _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  induction selemSub2 using bv2_elim_eval <;> close_eval_ins ins

private theorem eval_insDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.insDup q op imm5 imm4).toRawId ins =
      let esize := simdInsDupEsize imm5
        let dstIdx := simdInsDupDstIdx imm5
        let mask : BitVec 128 := (1#128 <<< esize) - 1#128
        match simdInsDupKind? q op imm5 imm4 with
        | some .dupGpr =>
            match ins with
            | [.int .w64 xn] =>
                let elem := (xn.zeroExtend 128) &&& mask
                some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
            | _ => none
        | some .dupElem =>
            match ins with
            | [.v128 vn] =>
                let elem := getSimdLane vn esize dstIdx
                some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
            | _ => none
        | some .insGpr =>
            match ins with
            | [.v128 vd, .int .w64 xn] =>
                let elem := (xn.zeroExtend 128) &&& mask
                let clearMask := ~~~(mask <<< (dstIdx * esize))
                some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
            | _ => none
        | some .umov =>
            match ins with
            | [.v128 vn] =>
                let elem := (getSimdLane vn esize dstIdx).truncate 64
                let out := if q then elem else (elem.truncate 32).zeroExtend 64
                some [.int .w64 out]
            | _ => none
        | some .smov =>
            match ins with
            | [.v128 vn] =>
                let elem := (getSimdLane vn esize dstIdx).truncate 64
                let signExt :=
                  if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
                let out := if q then signExt else (signExt.truncate 32).zeroExtend 64
                some [.int .w64 out]
            | _ => none
        | some .insElem =>
            match ins with
            | [.v128 vd, .v128 vn] =>
                let srcIdx : Nat :=
                  if esize == 8 then imm4.toNat
                  else if esize == 16 then imm4.toNat >>> 1
                  else if esize == 32 then imm4.toNat >>> 2
                  else imm4.toNat >>> 3
                let elem := getSimdLane vn esize srcIdx
                let clearMask := ~~~(mask <<< (dstIdx * esize))
                some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
            | _ => none
        | none => none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  have hAux : ∀ opt : Option SimdInsDupKind, simdInsDupKind? q op imm5 imm4 = opt →
      (match simdInsDupKind? q op imm5 imm4 with
        | some .dupGpr => match ins with | [.int .w64 xn] => some [Val.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128 (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] | _ => none
        | some .dupElem => match ins with | [.v128 vn] => some [Val.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128 (fun _ => getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)))] | _ => none
        | some .insGpr => match ins with | [.v128 vd, .int .w64 xn] => let esize := simdInsDupEsize imm5; let dstIdx := simdInsDupDstIdx imm5; let mask : BitVec 128 := (1#128 <<< esize) - 1#128; let elem := (xn.zeroExtend 128) &&& mask; let clearMask := ~~~(mask <<< (dstIdx * esize)); some [Val.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] | _ => none
        | some .umov => match ins with | [.v128 vn] => let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64; some [Val.int W.w64 (if q then elem else (elem.truncate 32).zeroExtend 64)] | _ => none
        | some .smov => match ins with | [.v128 vn] => let esize := simdInsDupEsize imm5; let elem := (getSimdLane vn esize (simdInsDupDstIdx imm5)).truncate 64; let signExt := if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem; some [Val.int W.w64 (if q then signExt else (signExt.truncate 32).zeroExtend 64)] | _ => none
        | some .insElem => match ins with | [.v128 vd, .v128 vn] => let esize := simdInsDupEsize imm5; let dstIdx := simdInsDupDstIdx imm5; let mask : BitVec 128 := (1#128 <<< esize) - 1#128; let srcIdx : Nat := if esize == 8 then imm4.toNat else if esize == 16 then imm4.toNat >>> 1 else if esize == 32 then imm4.toNat >>> 2 else imm4.toNat >>> 3; let elem := getSimdLane vn esize srcIdx; let clearMask := ~~~(mask <<< (dstIdx * esize)); some [Val.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] | _ => none
        | none => none) =
      (match opt with
        | some .dupGpr => match ins with | [.int .w64 xn] => some [Val.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128 (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] | _ => none
        | some .dupElem => match ins with | [.v128 vn] => some [Val.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128 (fun _ => getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)))] | _ => none
        | some .insGpr => match ins with | [.v128 vd, .int .w64 xn] => let esize := simdInsDupEsize imm5; let dstIdx := simdInsDupDstIdx imm5; let mask : BitVec 128 := (1#128 <<< esize) - 1#128; let elem := (xn.zeroExtend 128) &&& mask; let clearMask := ~~~(mask <<< (dstIdx * esize)); some [Val.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] | _ => none
        | some .umov => match ins with | [.v128 vn] => let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64; some [Val.int W.w64 (if q then elem else (elem.truncate 32).zeroExtend 64)] | _ => none
        | some .smov => match ins with | [.v128 vn] => let esize := simdInsDupEsize imm5; let elem := (getSimdLane vn esize (simdInsDupDstIdx imm5)).truncate 64; let signExt := if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem; some [Val.int W.w64 (if q then signExt else (signExt.truncate 32).zeroExtend 64)] | _ => none
        | some .insElem => match ins with | [.v128 vd, .v128 vn] => let esize := simdInsDupEsize imm5; let dstIdx := simdInsDupDstIdx imm5; let mask : BitVec 128 := (1#128 <<< esize) - 1#128; let srcIdx : Nat := if esize == 8 then imm4.toNat else if esize == 16 then imm4.toNat >>> 1 else if esize == 32 then imm4.toNat >>> 2 else imm4.toNat >>> 3; let elem := getSimdLane vn esize srcIdx; let clearMask := ~~~(mask <<< (dstIdx * esize)); some [Val.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] | _ => none
        | none => none) := by
    rintro (_ | kd) hOpt <;> rw [hOpt]
  exact hAux _ rfl

private theorem eval_immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.immShift q op immh immb opcode).toRawId ins =
      if simdImmShiftValid q op immh opcode then
          if simdImmShiftReadsRd q op opcode then
            match ins with
            | [.v128 vd, .v128 vn] =>
                (evalSimdImmShiftVal q op immh immb opcode vd vn).map fun v => [.v128 v]
            | _ => none
          else
            match ins with
            | [.v128 vn] =>
                (evalSimdImmShiftVal q op immh immb opcode 0#128 vn).map fun v => [.v128 v]
            | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

private theorem eval_modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) (ins : List Val) :
    arm64RawSimdEval (SimdRawKey.modImmRmw q op cmode imm8).toRawId ins =
      if simdModImmRmwValid cmode then
          match ins with
          | [.v128 vd] => some [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)]
          | _ => none
        else none := by
  change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]
  close_eval_ins ins

local macro "rw_eval_key" : tactic =>
  `(tactic| (first | rw [eval_simdReplicate] | rw [eval_fcvtIntF64] | rw [eval_frintF64] | rw [eval_fcmpF64] | rw [eval_fp2Op] | rw [eval_fp3Op] | rw [eval_fcvta] | rw [eval_fcvtIntF32] | rw [eval_frintF32] | rw [eval_fcmpF32] | rw [eval_simdIntToFpScalar] | rw [eval_simdFpToIntScalar] | rw [eval_fpFixedToF64] | rw [eval_fcvtzFixedF64] | rw [eval_fmovImm] | rw [eval_fpFixedToF32] | rw [eval_fcvtzFixedF32] | rw [eval_fccmp] | rw [eval_threeSame] | rw [eval_twoRegMisc] | rw [eval_acrossLanes] | rw [eval_permute] | rw [eval_ext] | rw [eval_addpScalar] | rw [eval_tbl] | rw [eval_dupScalar] | rw [eval_cryptoSha2Reg] | rw [eval_cryptoSha3Reg] | rw [eval_cryptoSha512Reg3] | rw [eval_threeDiff] | rw [eval_simdLaneInsert] | rw [eval_simdLaneExtract] | rw [eval_simdDeinterleave] | rw [eval_simdInterleave] | rw [eval_insDup] | rw [eval_immShift] | rw [eval_modImmRmw] | skip))

local macro "rw_eval_key_at" h:ident : tactic =>
  `(tactic| (first | rw [eval_simdReplicate] at $h:ident | rw [eval_fcvtIntF64] at $h:ident | rw [eval_frintF64] at $h:ident | rw [eval_fcmpF64] at $h:ident | rw [eval_fp2Op] at $h:ident | rw [eval_fp3Op] at $h:ident | rw [eval_fcvta] at $h:ident | rw [eval_fcvtIntF32] at $h:ident | rw [eval_frintF32] at $h:ident | rw [eval_fcmpF32] at $h:ident | rw [eval_simdIntToFpScalar] at $h:ident | rw [eval_simdFpToIntScalar] at $h:ident | rw [eval_fpFixedToF64] at $h:ident | rw [eval_fcvtzFixedF64] at $h:ident | rw [eval_fmovImm] at $h:ident | rw [eval_fpFixedToF32] at $h:ident | rw [eval_fcvtzFixedF32] at $h:ident | rw [eval_fccmp] at $h:ident | rw [eval_threeSame] at $h:ident | rw [eval_twoRegMisc] at $h:ident | rw [eval_acrossLanes] at $h:ident | rw [eval_permute] at $h:ident | rw [eval_ext] at $h:ident | rw [eval_addpScalar] at $h:ident | rw [eval_tbl] at $h:ident | rw [eval_dupScalar] at $h:ident | rw [eval_cryptoSha2Reg] at $h:ident | rw [eval_cryptoSha3Reg] at $h:ident | rw [eval_cryptoSha512Reg3] at $h:ident | rw [eval_threeDiff] at $h:ident | rw [eval_simdLaneInsert] at $h:ident | rw [eval_simdLaneExtract] at $h:ident | rw [eval_simdDeinterleave] at $h:ident | rw [eval_simdInterleave] at $h:ident | rw [eval_insDup] at $h:ident | rw [eval_immShift] at $h:ident | rw [eval_modImmRmw] at $h:ident | skip))

local macro "rw_table_key_at" h:ident : tactic =>
  `(tactic| (
    first
    | rw [table_threeSame] at $h:ident | rw [table_twoRegMisc] at $h:ident
    | rw [table_acrossLanes] at $h:ident | rw [table_permute] at $h:ident
    | rw [table_ext] at $h:ident | rw [table_dupScalar] at $h:ident
    | rw [table_cryptoSha2Reg] at $h:ident | rw [table_cryptoSha3Reg] at $h:ident
    | rw [table_threeDiff] at $h:ident | rw [table_immShift] at $h:ident
    | rw [table_modImmRmw] at $h:ident | rw [table_frintF64] at $h:ident
    | rw [table_frintF32] at $h:ident | rw [table_fp2Op] at $h:ident
    | rw [table_fpFixedToF64] at $h:ident | rw [table_fcvtzFixedF64] at $h:ident
    | rw [table_fpFixedToF32] at $h:ident | rw [table_fcvtzFixedF32] at $h:ident
    | rw [table_simdDeinterleave] at $h:ident | rw [table_simdInterleave] at $h:ident))

local macro "unfold_raw_rel_toRawId" : tactic =>
  `(tactic| (
    rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h)]
    rw_eval_key))

local macro "unfold_raw_rel_toRawId_at" h:ident : tactic =>
  `(tactic| (
    rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h)] at $h:ident
    rw_eval_key_at $h:ident))

local macro "unfold_raw_rel_toRawId_eq" : tactic =>
  `(tactic| (
    rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h)]
    rw_eval_key))

private theorem bv2_eq_cases (x : BitVec 2) :
    x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide

local macro "peel_val" ins:ident h:ident : tactic =>
  `(tactic| (
    rcases $ins:ident with _ | ⟨v, $ins:ident⟩
    · exact none_eq_some_elim $h:ident
    cases v <;> try exact none_eq_some_elim $h:ident))

local macro "peel_int" ins:ident h:ident : tactic =>
  `(tactic| (
    rcases $ins:ident with _ | ⟨v, $ins:ident⟩
    · exact none_eq_some_elim $h:ident
    rcases v with ⟨w', _⟩ | _ | _ <;> try exact none_eq_some_elim $h:ident
    cases w' <;> try exact none_eq_some_elim $h:ident))

local macro "peel_nil" ins:ident h:ident : tactic =>
  `(tactic| (
    rcases $ins:ident with _ | ⟨_, _⟩
    rotate_left
    exact none_eq_some_elim $h:ident))

private theorem evalSimdTblArgs_tys {q : Bool} {len : BitVec 2} {isTbx : Bool}
    {vd : BitVec 128} {rest outs : List Val}
    (h : evalSimdTblArgs q len isTbx vd rest = some outs) :
    outs.map Val.ty = [.v128] := by
  rcases bv2_eq_cases len with rfl | rfl | rfl | rfl
  · peel_val rest h; peel_val rest h; peel_nil rest h; cases h; rfl
  · peel_val rest h; peel_val rest h; peel_val rest h; peel_nil rest h; cases h; rfl
  · peel_val rest h; peel_val rest h; peel_val rest h; peel_val rest h; peel_nil rest h; cases h; rfl
  · peel_val rest h; peel_val rest h; peel_val rest h; peel_val rest h; peel_val rest h; peel_nil rest h; cases h; rfl

/-! ## 5. Private State & Evaluator Bridge Helpers -/

@[elab_as_elim]
private theorem bv2_elim {P : BitVec 2 → Prop}
    (h0 : P 0#2) (h1 : P 1#2) (h2 : P 2#2) (h3 : P 3#2) (x : BitVec 2) : P x := by
  rcases x with ⟨⟨n, hn⟩⟩
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | _ + 4 => omega

private theorem bv5_ne_31 {r : BitVec 5} (hr : r.toNat < 31) : (r == 31#5) = false := by
  cases h : (r == 31#5) with
  | false => rfl
  | true =>
      have heq : r = 31#5 := eq_of_beq h
      subst heq; simp at hr

private theorem bv5_eq_31_of_not_lt {r : BitVec 5} (hr : ¬ r.toNat < 31) : r = 31#5 := by
  have := r.isLt; exact BitVec.eq_of_toNat_eq (by show r.toNat = 31; omega)

private theorem readLoc_ofVReg (s : State) (r : VReg) :
    Arm64Loc.readLoc s (Arm64Loc.ofVReg r) = .v128 (s.readVReg128 r) := by
  simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128]

private theorem writeLocs_ofVReg (s : State) (rd : VReg) (val : BitVec 128) :
    Arm64Loc.writeLocs s [(Arm64Loc.ofVReg rd, .v128 val)] = s.writeVReg128 rd val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, Arm64Loc.ofVReg, CpuState.writeVReg128]

private theorem readLoc_gpr (s : State) (r : BitVec 5) (hr : r.toNat < 31) :
    Arm64Loc.readLoc s (.x ⟨r.toNat, hr⟩) = .int .w64 (s.readReg64 (Reg.fromZRBits r)) := by
  simp [Arm64Loc.readLoc, CpuState.readReg64, Reg.fromZRBits, bv5_ne_31 hr]

private theorem writeLocs_gpr (s : State) (r : BitVec 5) (hr : r.toNat < 31) (val : BitVec 64) :
    Arm64Loc.writeLocs s [(.x ⟨r.toNat, hr⟩, .int .w64 val)] =
      s.writeReg64 (Reg.fromZRBits r) val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, CpuState.writeReg64, Reg.fromZRBits,
    bv5_ne_31 hr]

private theorem proj_advancePC_writeVReg128 (s : State) (rd : VReg) (val : BitVec 128) :
    { (s.writeVReg128 rd val).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeVReg128 rd val := by
  cases s; rfl

private theorem proj_advancePC_orFpsr_writeVReg128 (s : State) (rd : VReg) (val : BitVec 128)
    (flags : BitVec 32) :
    { ((s.writeVReg128 rd val).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeVReg128 rd val := by
  cases s; rfl

private theorem proj_advancePC_writeReg64 (s : State) (r : Reg) (val : BitVec 64) :
    { (s.writeReg64 r val).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeReg64 r val := by
  cases s; rfl

private theorem proj_advancePC_orFpsr_writeReg64 (s : State) (r : Reg) (val : BitVec 64)
    (flags : BitVec 32) :
    { ((s.writeReg64 r val).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeReg64 r val := by
  cases s; rfl

private theorem writeLocs_allFlags (s : State) (ps : PState) :
    Arm64Loc.writeLocs s
      (Arm64Loc.allFlags.zip [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) =
      s.setPState ps := by
  cases s; cases ps; rfl

private theorem proj_advancePC_orFpsr_setPState (s : State) (ps : PState) (flags : BitVec 32) :
    { ((s.setPState ps).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.setPState ps := by
  cases s; rfl

private theorem frint_opcode_eq {opcode : BitVec 6}
    (hHi : opcode.extractLsb' 3 3 = 0b001#3) :
    0b001000#6 ||| (opcode.truncate 3).zeroExtend 6 = opcode := by
  revert opcode hHi; decide

private theorem frint_opcode_cases {opcode : BitVec 6}
    (hHi : opcode.extractLsb' 3 3 = 0b001#3)
    (hVal : frintF64Valid (opcode.truncate 3) = true) :
    opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨
    opcode = 0b001011#6 ∨ opcode = 0b001100#6 ∨ opcode = 0b001110#6 ∨
    opcode = 0b001111#6 := by
  revert opcode hHi hVal; decide

private theorem fpFixedConv_not_undef {sf : Bool} {scale : BitVec 6}
    (hVal : fpFixedConvScaleValid sf scale = true) :
    sf = false → ¬(scale.toNat < 32) := by
  revert sf scale hVal; decide

private theorem fpFixedConv_pure_ok {sf : Bool} {scale : BitVec 6}
    (hVal : fpFixedConvScaleValid sf scale = true) :
    (!sf && !scale.getLsbD 5) = false := by
  cases sf with
  | true => rfl
  | false =>
      have hBit : scale.getLsbD 5 = true := by simpa [fpFixedConvScaleValid] using hVal
      simp [hBit]

private theorem applyToState_writeVReg128_advancePC (s : State) (rd : VReg) (val : BitVec 128) :
    ((((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState s).setSve
      (s.sve.clearZHigh rd)).setPC (s.pc + 4#64) =
      (s.writeVReg128 rd val).advancePC := by
  have h1 : (((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState s).setSve
      (s.sve.clearZHigh rd) = s.writeVReg128 rd val := by
    change ((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState
      (s.writeVReg128 rd val) = s.writeVReg128 rd val
    rw [← AtomSep.MachineRegs.ofState_writeVReg128]
    exact AtomSep.MachineRegs.applyToState_ofState (s.writeVReg128 rd val)
  rw [h1]
  cases s; rfl

private theorem readVReg128_ofState (s : State) (r : VReg) :
    (AtomSep.MachineRegs.ofState s).readVReg128 r = s.readVReg128 r := by
  rcases r with ⟨⟨n, hn⟩⟩
  repeat (cases n with | zero => rfl | succ n => ?_)
  omega

private theorem narrowSimdLanes_false_ignore_vd (esize : Nat) (vd vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    narrowSimdLanes false esize vd vn f = narrowSimdLanes false esize 0#128 vn f := rfl

private theorem zipSimdLanes_ignore_snd (q : Bool) (esize : Nat) (vn vd : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    zipSimdLanes q esize vn vd (fun a _ => f a) =
      zipSimdLanes q esize vn 0#128 (fun a _ => f a) := rfl

private theorem step_sound_vreg {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : VReg} {timing : RawTiming} {s : State} {res : BitVec 128}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.v128 res])
    (hExec : execInstPure insn s = (s.writeVReg128 rd res).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs)).advancePC) :=
  ⟨[.v128 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]
       exact proj_advancePC_writeVReg128 _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    fun _ _ => by rw [hExec]; rfl,
    fun _ _ => by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]⟩

private theorem step_sound_vreg_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : VReg} {s : State} {res : BitVec 128} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.v128 res])
    (hExec : execInstPure insn s = ((s.writeVReg128 rd res).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs)).advancePC) :=
  ⟨[.v128 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]
       exact proj_advancePC_orFpsr_writeVReg128 _ _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem step_sound_gpr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : BitVec 5} {hRd : rd.toNat < 31} {timing : RawTiming} {s : State} {res : BitVec 64}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.int .w64 res])
    (hExec : execInstPure insn s = (s.writeReg64 (Reg.fromZRBits rd) res).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs)).advancePC) :=
  ⟨[.int .w64 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]
       exact proj_advancePC_writeReg64 _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    fun _ _ => by rw [hExec]; rfl,
    fun _ _ => by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]⟩

private theorem step_sound_gpr_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : BitVec 5} {hRd : rd.toNat < 31} {s : State} {res : BitVec 64} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.int .w64 res])
    (hExec : execInstPure insn s = ((s.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs)).advancePC) :=
  ⟨[.int .w64 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]
       exact proj_advancePC_orFpsr_writeReg64 _ _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem step_sound_flags_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {s : State} {ps : PState} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s))
      [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])
    (hExec : execInstPure insn s = ((s.setPState ps).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s (Arm64Loc.allFlags.zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s (Arm64Loc.allFlags.zip outs)).advancePC) :=
  ⟨[.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v], hRel,
    by rw [hExec, writeLocs_allFlags]
       exact proj_advancePC_orFpsr_setPState _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem threeSame_ditSafe_pack {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} {s : State} {res : BitVec 128}
    (hEval : evalSimdThreeSameVal q u size opcode
      (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
      (s.readVReg128 rn) (s.readVReg128 rm) = some res)
    (hExec : execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
      (s.writeVReg128 rd res).advancePC) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit :=
  ⟨res, hEval, fun _ _ => hExec, by rw [hExec]; exact proj_advancePC_writeVReg128 _ _ _,
    by rw [hExec]; rfl, by rw [hExec]; rfl, by rw [hExec]; rfl⟩

private theorem threeSame_sat_pack {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} {s : State} {res : BitVec 128}
    (hEval : evalSimdThreeSameVal q u size opcode
      (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
      (s.readVReg128 rn) (s.readVReg128 rm) = some res)
    (hNoPres : simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true → False)
    (hExec : ∃ sat : Option (BitVec 32),
      execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
        match sat with
        | some f => ((s.writeVReg128 rd res).orFpsr f).advancePC
        | none => (s.writeVReg128 rd res).advancePC) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit := by
  rcases hExec with ⟨sat, hExec⟩
  cases sat with
  | none =>
      exact ⟨res, hEval, fun h1 h2 => False.elim (hNoPres h1 h2),
        by rw [hExec]; exact proj_advancePC_writeVReg128 _ _ _,
        by rw [hExec]; rfl, by rw [hExec]; rfl, by rw [hExec]; rfl⟩
  | some f =>
      exact ⟨res, hEval, fun h1 h2 => False.elim (hNoPres h1 h2),
        by rw [hExec]; exact proj_advancePC_orFpsr_writeVReg128 _ _ _ _,
        by rw [hExec]; rfl, by rw [hExec]; rfl, by rw [hExec]; rfl⟩

private theorem applySimdSatResult_ok_none (s : State) (rd : VReg) (v : BitVec 128) :
    applySimdSatResult s rd (.ok v) none = (s.writeVReg128 rd v).advancePC := rfl

private theorem applySimdSatResult_ok_sat (s : State) (rd : VReg) (v : BitVec 128)
    (sat : Option (BitVec 32)) :
    applySimdSatResult s rd (.ok v) sat =
      match sat with
      | some f => ((s.writeVReg128 rd v).orFpsr f).advancePC
      | none => (s.writeVReg128 rd v).advancePC := by
  cases sat <;> rfl

private theorem simdThreeSameValid_opcodes (q u : Bool) (size : BitVec 2) (op : BitVec 5)
    (h : simdThreeSameValid q u size op = true) :
    op = 3#5 ∨ op = 5#5 ∨ op = 6#5 ∨ op = 7#5 ∨ op = 8#5 ∨ op = 12#5 ∨ op = 13#5 ∨
    op = 16#5 ∨ op = 17#5 ∨ op = 18#5 ∨ op = 19#5 ∨ op = 20#5 ∨ op = 21#5 ∨
    op = 22#5 ∨ op = 23#5 := by
  revert q u size op h; decide

private theorem simdTwoRegMiscValid_opcodes (q u : Bool) (size : BitVec 2) (op : BitVec 5)
    (h : simdTwoRegMiscValid q u size op = true) :
    op = 0#5 ∨ op = 1#5 ∨ op = 5#5 ∨ op = 8#5 ∨ op = 9#5 ∨ op = 10#5 ∨
    op = 11#5 ∨ op = 15#5 ∨ op = 18#5 := by
  revert q u size op h; decide

private theorem simdAcrossLanesValid_opcodes (q u : Bool) (size : BitVec 2) (op : BitVec 5)
    (h : simdAcrossLanesValid q u size op = true) :
    op = 10#5 ∨ op = 26#5 ∨ op = 27#5 ∨ op = 3#5 := by
  revert q u size op h; decide

private theorem threeSame_sat_pack_rfl {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} {s : State} {res : BitVec 128}
    (hEval : evalSimdThreeSameVal q u size opcode
      (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
      (s.readVReg128 rn) (s.readVReg128 rm) = some res)
    (hNoPres : simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true → False)
    (hExec : execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
      applySimdSatResult s rd (.ok res)
        (evalSimdThreeSameExtSatFlags q u size opcode (s.readVReg128 rn) (s.readVReg128 rm))) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit :=
  threeSame_sat_pack hEval hNoPres ⟨_, hExec.trans (applySimdSatResult_ok_sat s rd res _)⟩

private theorem simdThreeSame_step_aux {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdThreeSameValid q u size opcode = true) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit := by
  rcases simdThreeSameValid_opcodes q u size opcode hValid with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases q <;> cases u <;> induction size using bv2_elim <;> exact threeSame_ditSafe_pack rfl rfl
  · cases u
    · cases hValid
    · cases q <;> induction size using bv2_elim
      all_goals first
        | exact threeSame_sat_pack_rfl rfl (fun h _ => by cases h) rfl
        | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases u <;> cases q <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
  · cases q <;> cases u <;> induction size using bv2_elim
    all_goals first
      | exact threeSame_sat_pack_rfl rfl (fun _ h => by cases h) rfl
      | cases hValid
  · cases u
    · cases q <;> induction size using bv2_elim <;> first | exact threeSame_ditSafe_pack rfl rfl | cases hValid
    · cases hValid

private theorem simdTwoRegMisc_step_aux {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdTwoRegMiscValid q u size opcode = true) :
    ∃ res,
      evalSimdTwoRegMiscVal q u size opcode
        (if simdTwoRegMiscReadsRd q opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) = some res ∧
      execInstPure (.simdTwoRegMisc q u size opcode rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdTwoRegMiscValid at hValid
  by_cases h0 : opcode == 0b00000#5
  · have hEq : opcode = 0b00000#5 := eq_of_beq h0; subst hEq
    cases u with
    | false =>
        have hne3 : (size != 0b11#2) = true := by simpa using hValid
        exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hne3, ↓reduceIte, beq_self_eq_true,
            Bool.not_false, Bool.and_true]; rfl,
          by change (if _ then (_ : State) else _) = _
             simp only [hne3, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]⟩
    | true =>
        have hlt2 : size.toNat < 2 := by simpa using hValid
        exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hlt2, ↓reduceIte, beq_self_eq_true,
            Bool.not_true, Bool.false_and, Bool.false_eq_true, decide_true,
            Bool.and_true]; rfl,
          by change (if _ then (_ : State) else _) = _
             simp only [hlt2, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]; rfl⟩
  · by_cases h1 : opcode == 0b00001#5
    · have hEq : opcode = 0b00001#5 := eq_of_beq h1; subst hEq
      have hValid' : u = false ∧ size = 0b00#2 := by simpa using hValid
      rcases hValid' with ⟨rfl, rfl⟩
      exact ⟨_, by simp [evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, Except.toOption]; rfl,
        by change applySimdSatResult s rd
              (evalSimdTwoRegMiscExt q false 0#2 1#5 (s.readVReg128 rd) (s.readVReg128 rn))
              (evalSimdTwoRegMiscExtSatFlags q false 0#2 1#5 (s.readVReg128 rd) (s.readVReg128 rn)) = _
           simp only [evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl⟩
    · by_cases h5 : opcode == 0b00101#5
      · have hEq : opcode = 0b00101#5 := eq_of_beq h5; subst hEq
        have hsz0 : size = 0b00#2 := (by simpa using hValid : size = 0b00#2 ∧ _).1
        subst hsz0
        cases u <;>
          exact ⟨_, by simp only [evalSimdTwoRegMiscVal, ↓reduceIte, beq_self_eq_true,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true]; rfl, rfl⟩
      · by_cases h89b : opcode == 0b01000#5 || opcode == 0b01001#5 || opcode == 0b01011#5
        · have hnot3q : (size == 0b11#2 && !q) = false := by
            simp only [h0, h1, h5, h89b, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hValid
            exact hValid
          rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using h89b :
              (opcode = 8#5 ∨ opcode = 9#5) ∨ opcode = 11#5) with (rfl | rfl) | rfl
          · cases u <;>
              exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q, ↓reduceIte, beq_self_eq_true,
                  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
                  Bool.and_true]; rfl,
                by change (if _ then (_ : State) else _) = _
                   simp only [hnot3q, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]; rfl⟩
          · cases u <;>
              exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q, ↓reduceIte, beq_self_eq_true,
                  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
                  Bool.and_true]; rfl,
                by change (if _ then (_ : State) else _) = _
                   simp only [hnot3q, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]; rfl⟩
          · exact ⟨_, by
                simp only [evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, hnot3q]
                simp [Except.toOption]; rfl,
              by change (if _ then (_ : State) else _) = _
                 simp [evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                   applySimdSatResult, hnot3q]⟩
        · by_cases h10 : opcode == 0b01010#5
          · have hEq : opcode = 0b01010#5 := eq_of_beq h10; subst hEq
            have hValid' : u = false ∧ (size == 0b11#2 && !q) = false := by
              simp only [h0, h1, h5, h89b, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                Bool.and_eq_true, Bool.not_eq_true'] at hValid
              exact hValid
            rcases hValid' with ⟨rfl, hnot3q⟩
            exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q]; simp; rfl,
              by change (if _ then (_ : State) else _) = _
                 simp only [hnot3q, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]; rfl⟩
          · by_cases h15 : opcode == 0b01111#5
            · have hEq : opcode = 0b01111#5 := eq_of_beq h15; subst hEq
              have hValid' : size.getLsbD 1 = true ∧ (size == 0b11#2 && !q) = false := by
                simp only [h0, h1, h5, h89b, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                  Bool.and_eq_true, Bool.not_eq_true'] at hValid
                exact hValid
              rcases hValid' with ⟨hs1, hnot3q⟩
              exact ⟨_, by
                  simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                    hs1, hnot3q]
                  simp [Except.toOption]; rfl,
                by change (if _ then (_ : State) else _) = _
                   simp [evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                     applySimdSatResult, hs1, hnot3q]⟩
            · by_cases h18 : opcode == 0b10010#5
              · have hEq : opcode = 0b10010#5 := eq_of_beq h18; subst hEq
                have hValid' : u = false ∧ size ≠ 0b11#2 := by
                  simp only [h0, h1, h5, h89b, h10, h15, Bool.false_eq_true, beq_self_eq_true,
                    ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hValid
                  exact hValid
                rcases hValid' with ⟨rfl, hsz⟩
                have hne3 : (size != 0b11#2) = true := bne_iff_ne.mpr hsz
                cases q with
                | true =>
                    exact ⟨_, by
                        simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                          hne3]
                        simp [Except.toOption]; rfl,
                      by change applySimdSatResult s rd
                           (evalSimdTwoRegMiscExt true false size 18#5 (s.readVReg128 rd) (s.readVReg128 rn))
                           (evalSimdTwoRegMiscExtSatFlags true false size 18#5 (s.readVReg128 rd) (s.readVReg128 rn)) = _
                         simp only [evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                           applySimdSatResult, hne3]; simp⟩
                | false =>
                    exact ⟨_, by
                        simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                          hne3]
                        simp [Except.toOption]; rfl,
                      by change applySimdSatResult s rd
                           (evalSimdTwoRegMiscExt false false size 18#5 (s.readVReg128 rd) (s.readVReg128 rn))
                           (evalSimdTwoRegMiscExtSatFlags false false size 18#5 (s.readVReg128 rd) (s.readVReg128 rn)) = _
                         simp only [evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                           applySimdSatResult, hne3]; simp [narrowSimdLanes_false_ignore_vd]⟩
              · simp [h0, h1, h5, h89b, h10, h15, h18] at hValid

private theorem simdAcrossLanes_step_aux {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdAcrossLanesValid q u size opcode = true) :
    ∃ res,
      evalSimdAcrossLanesVal q u size opcode (s.readVReg128 rn) = some res ∧
      execInstPure (.simdAcrossLanes q u size opcode rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdAcrossLanesValid at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at hValid
  rcases hValid with ⟨⟨hsz3, hnot2q⟩, hop⟩
  have hsz3f : (size == 0b11#2) = false := by simp [hsz3]
  have hsz3ne : (size != 0b11#2) = true := bne_iff_ne.mpr hsz3
  rcases hop with ((rfl | rfl) | rfl) | ⟨hu, rfl⟩
  · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by change (if _ then (_ : State) else _) = _
         simp only [hnot2q, hsz3f]; simp⟩
  · cases u
    · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
        by change (if _ then (_ : State) else _) = _
           simp only [hnot2q, hsz3f]; simp⟩
    · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3ne]; simp; rfl,
        by change (if _ then (_ : State) else _) = _
           simp only [hnot2q, hsz3ne]; simp⟩
  · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by change (if _ then (_ : State) else _) = _
         simp only [hnot2q, hsz3f]; simp⟩
  · subst hu
    exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by change (if _ then (_ : State) else _) = _
         simp only [hnot2q, hsz3f]; simp⟩

private theorem simdImmShift_step_ext_pack {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5} {rn rd : VReg} {s : State} {res : BitVec 128}
    (h0f : (immh == 0#4) = false)
    (hB1 : (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) = false)
    (hB2 : (op && opc == 0b10100#5 && !immh.getLsbD 3) = false)
    (hB3 : (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) = false)
    (hB4 : (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = false)
    (hOk : evalSimdImmShiftNonZeroExt q op immh immb opc (s.readVReg128 rd) (s.readVReg128 rn) = .ok res)
    (hVd : evalSimdImmShiftNonZeroExt q op immh immb opc
      (if simdImmShiftReadsRd q op opc then s.readVReg128 rd else 0#128) (s.readVReg128 rn) = .ok res)
    (hSat : evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc (s.readVReg128 rn) = none) :
    ∃ res',
      evalSimdImmShiftVal q op immh immb opc
        (if simdImmShiftReadsRd q op opc then s.readVReg128 rd else 0#128) (s.readVReg128 rn) = some res' ∧
      execInstPure (.simdImmShift q op immh immb opc rn rd) s = (s.writeVReg128 rd res').advancePC := by
  refine ⟨res, ?_, ?_⟩
  · change (if (immh == 0#4) = true then none else _) = some res
    rw [ite_false_bool h0f]
    change (if (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _
      else if (op && opc == 0b10100#5 && !immh.getLsbD 3) = true then _
      else if (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true then _
      else if (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true then _
      else (evalSimdImmShiftNonZeroExt q op immh immb opc _ _).toOption) = some res
    rw [ite_false_bool hB1, ite_false_bool hB2, ite_false_bool hB3, ite_false_bool hB4, hVd]; rfl
  · change (if (immh == 0#4) = true then (_ : State) else _) = _
    rw [ite_false_bool h0f]
    change (if (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then (_ : State)
      else if (op && opc == 0b10100#5 && !immh.getLsbD 3) = true then (_ : State)
      else if (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true then (_ : State)
      else if (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true then (_ : State)
      else applySimdSatResult s rd
        (evalSimdImmShiftNonZeroExt q op immh immb opc (s.readVReg128 rd) (s.readVReg128 rn))
        (evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc (s.readVReg128 rn))) = _
    rw [ite_false_bool hB1, ite_false_bool hB2, ite_false_bool hB3, ite_false_bool hB4, hOk, hSat]; rfl

private theorem bv4_getElem3_false {x : BitVec 4} (h : x.getLsbD 3 = false) : x[3] = false := by
  revert x h; decide

private theorem bv4_getElem3_or_q {x : BitVec 4} {q : Bool} (h : (x.getLsbD 3 && !q) = false) :
    x[3] = false ∨ q = true := by
  revert x q h; decide

private theorem simdImmShift_step_aux {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdImmShiftValid q op immh opc = true) :
    ∃ res,
      evalSimdImmShiftVal q op immh immb opc
        (if simdImmShiftReadsRd q op opc then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) = some res ∧
      execInstPure (.simdImmShift q op immh immb opc rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdImmShiftValid at hValid
  by_cases h0 : immh == 0#4
  · simp [h0] at hValid
  · have h0f : (immh == 0#4) = false := by cases h : (immh == 0#4) <;> simp_all
    by_cases hShl : !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)
    · have hCond := hShl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
      rcases hCond with ⟨⟨rfl, rfl⟩, hq⟩
      exact ⟨_,
        by change (if (immh == 0#4) = true then none else _) = some _
           rw [ite_false_bool h0f]
           change (if (!false && 0b01010#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else _) = _
           rw [ite_true_of (by rw [hq]; rfl)],
        by change (if (immh == 0#4) = true then (_ : State) else _) = _
           rw [ite_false_bool h0f]
           change (if (!false && 0b01010#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then (_ : State) else _) = _
           rw [ite_true_of (by rw [hq]; rfl)]⟩
    · by_cases hShll : opc == 0b10100#5 && !immh.getLsbD 3
      · have hCond := hShll
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
        rcases hCond with ⟨rfl, hb3⟩
        have hb3' := bv4_getElem3_false hb3
        cases op with
        | true =>
            exact ⟨_,
              by change (if (immh == 0#4) = true then none else _) = some _
                 rw [ite_false_bool h0f]
                 change (if false = true then _ else if (true && 0b10100#5 == 0b10100#5 && !immh.getLsbD 3) = true then _ else _) = _
                 rw [ite_false_bool rfl, ite_true_of (by rw [hb3]; rfl)],
              by change (if (immh == 0#4) = true then (_ : State) else _) = _
                 rw [ite_false_bool h0f]
                 change (if false = true then (_ : State) else if (true && 0b10100#5 == 0b10100#5 && !immh.getLsbD 3) = true then (_ : State) else _) = _
                 rw [ite_false_bool rfl, ite_true_of (by rw [hb3]; rfl)]⟩
        | false =>
            exact simdImmShift_step_ext_pack h0f rfl rfl rfl rfl
              (by simp [evalSimdImmShiftNonZeroExt, hb3']; rfl)
              (by simp [evalSimdImmShiftNonZeroExt, hb3'])
              (by simp [evalSimdImmShiftNonZeroExtSatFlags])
      · by_cases hShr : (opc == 0b00000#5 || opc == 0b00010#5 ||
            opc == 0b00100#5 || opc == 0b00110#5) && !(immh.getLsbD 3 && !q)
        · have hCond := hShr
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨hopc, hq⟩
          have hq' := bv4_getElem3_or_q hq
          rcases hopc with ((rfl | rfl) | rfl) | rfl
          · cases op with
            | true =>
                exact ⟨_,
                  by change (if (immh == 0#4) = true then none else _) = some _
                     rw [ite_false_bool h0f]
                     change (if false = true then _ else if false = true then _ else
                       if (true && 0b00000#5 == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true then _ else _) = _
                     rw [ite_false_bool rfl, ite_false_bool rfl, ite_true_of (by rw [hq]; rfl)],
                  by change (if (immh == 0#4) = true then (_ : State) else _) = _
                     rw [ite_false_bool h0f]
                     change (if false = true then (_ : State) else if false = true then (_ : State) else
                       if (true && 0b00000#5 == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true then (_ : State) else _) = _
                     rw [ite_false_bool rfl, ite_false_bool rfl, ite_true_of (by rw [hq]; rfl)]⟩
            | false =>
                exact simdImmShift_step_ext_pack h0f rfl rfl rfl rfl
                  (by simp [evalSimdImmShiftNonZeroExt, hq', zipSimdLanes_ignore_snd]; rfl)
                  (by simp [evalSimdImmShiftNonZeroExt, hq', zipSimdLanes_ignore_snd])
                  (by simp [evalSimdImmShiftNonZeroExtSatFlags])
          · exact simdImmShift_step_ext_pack h0f
              (by simp) (by simp) (by simp) (by simp)
              (by simp [evalSimdImmShiftNonZeroExt, hq']; rfl)
              (by simp [simdImmShiftReadsRd, evalSimdImmShiftNonZeroExt, hq'])
              (by simp [evalSimdImmShiftNonZeroExtSatFlags])
          · exact simdImmShift_step_ext_pack h0f
              (by simp) (by simp) (by simp) (by simp)
              (by simp [evalSimdImmShiftNonZeroExt, hq', zipSimdLanes_ignore_snd]; rfl)
              (by simp [simdImmShiftReadsRd, evalSimdImmShiftNonZeroExt, hq'])
              (by simp [evalSimdImmShiftNonZeroExtSatFlags])
          · exact simdImmShift_step_ext_pack h0f
              (by simp) (by simp) (by simp) (by simp)
              (by simp [evalSimdImmShiftNonZeroExt, hq']; rfl)
              (by simp [simdImmShiftReadsRd, evalSimdImmShiftNonZeroExt, hq'])
              (by simp [evalSimdImmShiftNonZeroExtSatFlags])
        · by_cases hSli : op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)
          · have hCond := hSli
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨rfl, hopc⟩, hq⟩
            rcases hopc with rfl | rfl <;>
              exact ⟨_,
                by change (if (immh == 0#4) = true then none else _) = some _
                   rw [ite_false_bool h0f]
                   change (if false = true then _ else if false = true then _ else if false = true then _ else
                     if (true && true && !(immh.getLsbD 3 && !q)) = true then _ else _) = _
                   rw [ite_false_bool rfl, ite_false_bool rfl, ite_false_bool rfl, ite_true_of (by rw [hq]; rfl)],
                by change (if (immh == 0#4) = true then (_ : State) else _) = _
                   rw [ite_false_bool h0f]
                   change (if false = true then (_ : State) else if false = true then (_ : State) else
                     if false = true then (_ : State) else
                     if (true && true && !(immh.getLsbD 3 && !q)) = true then (_ : State) else _) = _
                   rw [ite_false_bool rfl, ite_false_bool rfl, ite_false_bool rfl, ite_true_of (by rw [hq]; rfl)]; rfl⟩
          · by_cases hShrn : !op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3
            · have hCond := hShrn
              simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
              rcases hCond with ⟨⟨rfl, hopc⟩, hb3⟩
              have hb3' := bv4_getElem3_false hb3
              rcases hopc with rfl | rfl <;> cases q with
              | false =>
                exact simdImmShift_step_ext_pack h0f rfl rfl rfl rfl
                  (by simp [evalSimdImmShiftNonZeroExt, hb3', narrowSimdLanes_false_ignore_vd]; rfl)
                  (by simp [simdImmShiftReadsRd, evalSimdImmShiftNonZeroExt, hb3'])
                  (by simp [evalSimdImmShiftNonZeroExtSatFlags])
              | true =>
                exact simdImmShift_step_ext_pack h0f rfl rfl rfl rfl
                  (by simp [evalSimdImmShiftNonZeroExt, hb3']; rfl)
                  (by simp [simdImmShiftReadsRd, evalSimdImmShiftNonZeroExt, hb3'])
                  (by simp [evalSimdImmShiftNonZeroExtSatFlags])
            · simp only [h0f, hShl, hShll, hShr, hSli, hShrn, Bool.false_eq_true, ↓reduceIte] at hValid

private theorem simdModImmRmw_cmode_props {cmode : BitVec 4} (h : simdModImmRmwValid cmode = true) :
    (cmode == 0b1110#4) = false ∧
    (cmode == 0b1111#4) = false ∧
    ((cmode &&& 0b1001#4) == 0b0000#4) = false ∧
    ((cmode &&& 0b1101#4) == 0b1000#4) = false ∧
    ((cmode &&& 0b1110#4) == 0b1100#4) = false := by
  revert cmode h; decide

private theorem simdModImmRmw_eval_eq {q op : Bool} {immb : BitVec 3} {opc : BitVec 5} {rn : VReg}
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true)
    (vd : BitVec 128) :
    evalSimdModImmExt q op immb opc rn vd =
      .ok (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn) vd) := by
  have ⟨h14, h15, h0, h8, h12⟩ := simdModImmRmw_cmode_props hValid
  unfold evalSimdModImmExt evalSimdModImmRmwVal
  unfold simdModImmRmwValid at hValid
  simp only [ho2, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp [h14, h15, h0, h8, h12, hValid]

private theorem simdModImmRmw_step_aux {q op : Bool} {immb : BitVec 3} {opc : BitVec 5}
    {rn rd : VReg} (s : State)
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true) :
    execInstPure (.simdImmShift q op 0#4 immb opc rn rd) s =
      (s.writeVReg128 rd (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn)
        (s.readVReg128 rd))).advancePC := by
  have ⟨h14, _, h0, h8, _⟩ := simdModImmRmw_cmode_props hValid
  change (if opc.getLsbD 0 = true then _
    else if (!op && (opc.extractLsb' 1 4 == 14#4)) = true then _
    else if (op && (opc.extractLsb' 1 4 == 14#4)) = true then _
    else if (!op && ((opc.extractLsb' 1 4 &&& 9#4) == 0#4)) = true then _
    else if (!op && ((opc.extractLsb' 1 4 &&& 13#4) == 8#4)) = true then _
    else applySimdResult s rd (evalSimdModImmExt q op immb opc rn (s.readVReg128 rd))) = _
  rw [ho2, h14, h0, h8]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, simdModImmRmw_eval_eq ho2 hValid]
  rfl

private theorem simdModImmRmw_evalPure {pc : BitVec 64} {q op : Bool} {immb : BitVec 3}
    {opc : BitVec 5} {rn rd : VReg} (rb : AtomSep.MachineRegs)
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true) :
    AtomSep.evalSimdImmShiftPure? pc q op 0#4 immb opc rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn) (rb.readVReg128 rd))) := by
  have ⟨h14, _, h0, h8, _⟩ := simdModImmRmw_cmode_props hValid
  change (if opc.getLsbD 0 = true then _
    else if (!op && (opc.extractLsb' 1 4 == 0b1110#4)) = true then _
    else if (op && (opc.extractLsb' 1 4 == 0b1110#4)) = true then _
    else if (!op && ((opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0000#4)) = true then _
    else if (!op && ((opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1000#4)) = true then _
    else AtomSep.liftSimdResult? pc rb rd (evalSimdModImmExt q op immb opc rn (rb.readVReg128 rd))) = _
  rw [ho2, h14, h0, h8]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, simdModImmRmw_eval_eq ho2 hValid]
  rfl

private theorem simdInsDupKind?_cases {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {kd : SimdInsDupKind} (hkd : simdInsDupKind? q op imm5 imm4 = some kd) :
    (imm5.extractLsb' 0 4 == 0#4) = false ∧
    match kd with
    | .dupGpr  => op = false ∧ imm4 = 0b0001#4 ∧ (simdInsDupEsize imm5 == 64 && !q) = false
    | .dupElem => op = false ∧ imm4 = 0b0000#4 ∧ (simdInsDupEsize imm5 == 64 && !q) = false
    | .insGpr  => q = true ∧ op = false ∧ imm4 = 0b0011#4
    | .umov    => op = false ∧ imm4 = 0b0111#4 ∧
        ((q && simdInsDupEsize imm5 == 64) || (!q && simdInsDupEsize imm5 < 64)) = true
    | .smov    => op = false ∧ imm4 = 0b0101#4 ∧
        ((q && simdInsDupEsize imm5 < 64) || (!q && simdInsDupEsize imm5 < 32)) = true
    | .insElem => q = true ∧ op = true := by
  unfold simdInsDupKind? at hkd
  by_cases h0 : imm5.extractLsb' 0 4 == 0#4
  · simp [h0] at hkd
  · have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := by cases h : (imm5.extractLsb' 0 4 == 0#4) <;> simp_all
    refine ⟨h0f, ?_⟩
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hkd
    repeat' (first | (simp only [reduceCtorEq] at hkd) | (split at hkd))
    all_goals
      simp only [Option.some.injEq] at hkd; subst hkd
      rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      first
      | exact ⟨hc.1.1, hc.1.2, hc.2⟩
      | exact ⟨hc.1, hc.2⟩

private theorem evalPureInstr?_simdThreeSame (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (rm : VReg) (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame q u size rm opcode rn rd) rb =
      AtomSep.evalSimdThreeSamePure? pc q u size rm opcode rn rd rb := rfl

private theorem evalPureInstr?_simdTwoRegMisc (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc q u size opcode rn rd) rb =
      AtomSep.evalSimdTwoRegMiscPure? pc q u size opcode rn rd rb := rfl

private theorem evalPureInstr?_simdAcrossLanes (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes q u size opcode rn rd) rb =
      AtomSep.evalSimdAcrossLanesPure? pc q u size opcode rn rd rb := rfl

private theorem evalPureInstr?_simdPermute (pc : BitVec 64) (q : Bool) (size : BitVec 2)
    (rm : VReg) (opcode : BitVec 3) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute q size rm opcode rn rd) rb =
      AtomSep.evalSimdPermutePure? pc q size rm opcode rn rd rb := rfl

private theorem evalPureInstr?_simdExt (pc : BitVec 64) (q : Bool) (rm : VReg) (imm4 : BitVec 4)
    (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdExt q rm imm4 rn rd) rb =
      AtomSep.evalSimdExtPure? pc q rm imm4 rn rd rb := rfl

private theorem evalPureInstr?_simdInsDup (pc : BitVec 64) (q op : Bool) (imm5 : BitVec 5)
    (imm4 : BitVec 4) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup q op imm5 imm4 rn rd) rb =
      AtomSep.evalSimdInsDupPure? pc q op imm5 imm4 rn rd rb := rfl

private theorem evalPureInstr?_simdImmShift (pc : BitVec 64) (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift q op immh immb opc rn rd) rb =
      AtomSep.evalSimdImmShiftPure? pc q op immh immb opc rn rd rb := rfl

private theorem evalPureInstr?_fmovGprVec (pc : BitVec 64) (sf : Bool) (ftype rmode : BitVec 2)
    (opcode : BitVec 3) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec sf ftype rmode opcode rn rd) rb =
      AtomSep.evalFmovGprVecPure? pc sf ftype rmode opcode rn rd rb := rfl

private theorem evalPureInstr?_fpDataProc1 (pc : BitVec 64) (ftype : BitVec 2) (opcode : BitVec 6)
    (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpDataProc1 ftype opcode rn rd) rb =
      AtomSep.evalFpDataProc1Pure? pc ftype opcode rn rd rb := rfl

private theorem evalPureInstr?_fpDataProc2 (pc : BitVec 64) (ftype : BitVec 2) (rm : VReg)
    (opcode : BitVec 4) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpDataProc2 ftype rm opcode rn rd) rb =
      AtomSep.evalFpDataProc2Pure? pc ftype rm opcode rn rd rb := rfl

private theorem evalPureInstr?_fpDataProc3 (pc : BitVec 64) (ftype : BitVec 2) (o1 : Bool)
    (rm : VReg) (o0 : Bool) (ra rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpDataProc3 ftype o1 rm o0 ra rn rd) rb =
      AtomSep.evalFpDataProc3Pure? pc ftype o1 rm o0 ra rn rd rb := rfl

private theorem evalPureInstr?_fpImm (pc : BitVec 64) (ftype : BitVec 2) (imm8 : BitVec 8)
    (rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpImm ftype imm8 rd) rb =
      AtomSep.evalFpImmPure? pc ftype imm8 rd rb := rfl

private theorem evalPureInstr?_fpCompare (pc : BitVec 64) (ftype : BitVec 2) (rm : VReg)
    (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpCompare ftype rm op rn opcode2) rb =
      AtomSep.evalFpComparePure? pc ftype rm op rn opcode2 rb := rfl

private theorem evalPureInstr?_fpCondCompare (pc : BitVec 64) (ftype : BitVec 2) (rm : VReg)
    (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpCondCompare ftype rm cond rn op nzcv) rb =
      AtomSep.evalFpCondComparePure? pc ftype rm cond rn op nzcv rb := rfl

private theorem evalPureInstr?_fpFixedConv (pc : BitVec 64) (sf : Bool) (ftype rmode : BitVec 2)
    (opcode : BitVec 3) (scale : BitVec 6) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.fpFixedConv sf ftype rmode opcode scale rn rd) rb =
      AtomSep.evalFpFixedConvPure? pc sf ftype rmode opcode scale rn rd rb := rfl

private theorem evalPureInstr?_simdFabdScalar (pc : BitVec 64) (is64 : Bool) (rm rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdFabdScalar is64 rm rn rd) rb =
      AtomSep.evalSimdFabdScalarPure? pc is64 rm rn rd rb := rfl

private theorem evalPureInstr?_simdIntToFpScalar (pc : BitVec 64) (unsigned is64 : Bool)
    (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdIntToFpScalar unsigned is64 rn rd) rb =
      AtomSep.evalSimdIntToFpScalarPure? pc unsigned is64 rn rd rb := rfl

private theorem evalPureInstr?_simdFpToIntScalar (pc : BitVec 64) (unsigned is64 : Bool)
    (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdFpToIntScalar unsigned is64 rn rd) rb =
      AtomSep.evalSimdFpToIntScalarPure? pc unsigned is64 rn rd rb := rfl

private theorem evalPureInstr?_simdDupScalar (pc : BitVec 64) (imm5 : BitVec 5) (rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar imm5 rn rd) rb =
      AtomSep.evalSimdDupScalarPure? pc imm5 rn rd rb := rfl

private theorem evalPureInstr?_simdAddpScalar (pc : BitVec 64) (rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAddpScalar rn rd) rb =
      some (AtomSep.evalSimdAddpScalarPure pc rn rd rb) := rfl

private theorem evalPureInstr?_simdTbl (pc : BitVec 64) (q : Bool) (rm : VReg) (len : BitVec 2)
    (isTbx : Bool) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTbl q rm len isTbx rn rd) rb =
      AtomSep.evalSimdTblPure? pc q rm len isTbx rn rd rb := rfl

private theorem evalPureInstr?_cryptoSha2Reg (pc : BitVec 64) (opcode : BitVec 5) (rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.cryptoSha2Reg opcode rn rd) rb =
      AtomSep.evalCryptoSha2RegPure? pc opcode rn rd rb := rfl

private theorem evalPureInstr?_cryptoSha3Reg (pc : BitVec 64) (opcode : BitVec 3) (rm rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.cryptoSha3Reg opcode rm rn rd) rb =
      AtomSep.evalCryptoSha3RegPure? pc opcode rm rn rd rb := rfl

private theorem evalPureInstr?_cryptoSha512Reg2 (pc : BitVec 64) (rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.cryptoSha512Reg2 rn rd) rb =
      AtomSep.evalCryptoSha512Reg2Pure? pc rn rd rb := rfl

private theorem evalPureInstr?_cryptoSha512Reg3 (pc : BitVec 64) (opcode : BitVec 2) (rm rn rd : VReg)
    (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.cryptoSha512Reg3 opcode rm rn rd) rb =
      AtomSep.evalCryptoSha512Reg3Pure? pc opcode rm rn rd rb := rfl

private theorem evalPureInstr?_simdThreeDiff (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (rm : VReg) (opcode : BitVec 4) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff q u size rm opcode rn rd) rb =
      AtomSep.evalSimdThreeDiffPure? pc q u size rm opcode rn rd rb := rfl

private theorem isCtPureNoEff_simdThreeSame (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdThreeSame q u size rm opcode rn rd) =
      isDitCovered (.simdThreeSame q u size rm opcode rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdTwoRegMisc (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdTwoRegMisc q u size opcode rn rd) =
      isDitCovered (.simdTwoRegMisc q u size opcode rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdImmShift (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdImmShift q op immh immb opc rn rd) =
      isDitCovered (.simdImmShift q op immh immb opc rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdThreeDiff (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 4) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdThreeDiff q u size rm opcode rn rd) =
      isDitCovered (.simdThreeDiff q u size rm opcode rn rd) :=
  Bool.and_true _

private theorem validSimdThreeDiff_ditCovered {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 4} {rn rd : VReg}
    (hv : validSimdThreeDiff size opcode = true) :
    isDitCovered (.simdThreeDiff q u size rm opcode rn rd) = true := by
  change (simdThreeDiffOpTiming size opcode == .ditSafe) = true
  revert size opcode hv; decide

private theorem evalSimdThreeDiff_ignore_vd {q u : Bool} {size : BitVec 2} {opcode : BitVec 4}
    (hNoRd : simdThreeDiffReadsRd q opcode = false) (vd vn vm : BitVec 128) :
    evalSimdThreeDiff q u size opcode vd vn vm = evalSimdThreeDiff q u size opcode 0#128 vn vm := by
  have hCases : ∀ (q' : Bool) (o : BitVec 4), simdThreeDiffReadsRd q' o = false →
      o = 0#4 ∨ o = 1#4 ∨ o = 2#4 ∨ o = 3#4 ∨ (q' = false ∧ o = 4#4) ∨
      (q' = false ∧ o = 6#4) ∨ o = 7#4 ∨ o = 9#4 ∨ o = 11#4 ∨ o = 12#4 ∨
      o = 13#4 ∨ o = 14#4 ∨ o = 15#4 := by decide
  rcases hCases q opcode hNoRd with
    rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem cryptoSha2Reg_step_aux {opcode : BitVec 5} (hv : cryptoSha2RegValid opcode = true)
    (vd vn : BitVec 128) :
    ∃ res,
      evalCryptoSha2Reg opcode (if cryptoSha2RegReadsRd opcode then vd else 0#128) vn = .ok res ∧
      evalCryptoSha2Reg opcode vd vn = .ok res := by
  have h : opcode = 0#5 ∨ opcode = 1#5 ∨ opcode = 2#5 := by
    simpa [cryptoSha2RegValid, Bool.or_eq_true, beq_iff_eq, or_assoc] using hv
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

private theorem cryptoSha3Reg_step_aux {opcode : BitVec 3} (hv : cryptoSha3RegValid opcode = true)
    (vd vn vm : BitVec 128) :
    ∃ res, evalCryptoSha3Reg opcode vd vn vm = .ok res := by
  have hCases : ∀ o : BitVec 3, cryptoSha3RegValid o = true →
      o = 0#3 ∨ o = 1#3 ∨ o = 2#3 ∨ o = 3#3 ∨ o = 5#3 ∨ o = 6#3 := by decide
  rcases hCases opcode hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem dit_ite_aux {p : Prop} [Decidable p] {a b : State} {d : Bool}
    (ha : a.dit = d) (hb : b.dit = d) : (if p then a else b).dit = d := by
  split <;> assumption

private theorem execInstPure_simdInsDup_dit (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : VReg) (st : State) :
    (execInstPure (.simdInsDup q op imm5 imm4 rn rd) st).dit = st.dit := by
  change (if (imm5.extractLsb' 0 4 == 0#4) = true then (_ : State) else (_ : State)).dit = st.dit
  refine dit_ite_aux rfl (dit_ite_aux rfl (dit_ite_aux rfl (dit_ite_aux rfl
    (dit_ite_aux (by cases q <;> rfl) (dit_ite_aux (by cases q <;> rfl) (dit_ite_aux rfl rfl))))))

private theorem simdInsDup_evalPure_aux {q op : Bool}
    {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : VReg} {kd : SimdInsDupKind}
    (rb : AtomSep.MachineRegs) (hkd : simdInsDupKind? q op imm5 imm4 = some kd) :
    (∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc (.simdInsDup q op imm5 imm4 rn rd) rb =
      some (pc + 4#64, rb')) ∧
    (∀ st : State, (execInstPure (.simdInsDup q op imm5 imm4 rn rd) st).dit = st.dit) := by
  refine ⟨?_, execInstPure_simdInsDup_dit q op imm5 imm4 rn rd⟩
  rcases simdInsDupKind?_cases hkd with ⟨h0f, hspec⟩
  cases kd with
  | dupGpr =>
      rcases hspec with ⟨rfl, rfl, hq64⟩
      simp only [simdInsDupEsize] at hq64
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f, hq64]; simp; rfl⟩
  | dupElem =>
      rcases hspec with ⟨rfl, rfl, hq64⟩
      simp only [simdInsDupEsize] at hq64
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f, hq64]; simp; rfl⟩
  | insGpr =>
      rcases hspec with ⟨rfl, rfl, rfl⟩
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f]; simp; rfl⟩
  | umov =>
      rcases hspec with ⟨rfl, rfl, hcond⟩
      simp only [simdInsDupEsize, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_true_eq] at hcond
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f]; simp [hcond]; rfl⟩
  | smov =>
      rcases hspec with ⟨rfl, rfl, hcond⟩
      simp only [simdInsDupEsize, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_true_eq] at hcond
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f]; simp [hcond]; rfl⟩
  | insElem =>
      rcases hspec with ⟨rfl, rfl⟩
      exact ⟨_, fun pc => by
        rw [evalPureInstr?_simdInsDup]
        simp only [AtomSep.evalSimdInsDupPure?, h0f]; simp; rfl⟩

private theorem ite_none_eq_some {α : Type _} {c : Prop} [d : Decidable c] {a : Option α} {x : α}
    (h : (if c then a else none) = some x) : c ∧ a = some x := by
  cases d with
  | isTrue hc => exact ⟨hc, h⟩
  | isFalse _ => exact none_eq_some_elim h

private theorem ite_some_or {α : Type _} {c : Prop} [d : Decidable c] {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) : (c ∧ a = some x) ∨ b = some x := by
  cases d with
  | isTrue hc => exact Or.inl ⟨hc, h⟩
  | isFalse _ => exact Or.inr h

private theorem dite_some_or {α : Type _} {c : Prop} [d : Decidable c]
    {a : c → Option α} {b : ¬c → Option α} {x : α}
    (h : (if hc : c then a hc else b hc) = some x) :
    (∃ hc : c, a hc = some x) ∨ (∃ hnc : ¬c, b hnc = some x) := by
  cases d with
  | isTrue hc => exact Or.inl ⟨hc, h⟩
  | isFalse hnc => exact Or.inr ⟨hnc, h⟩

private theorem dite_none_eq_some {α : Type _} {c : Prop} [d : Decidable c]
    {a : c → Option α} {x : α}
    (h : (if hc : c then a hc else none) = some x) : ∃ hc : c, a hc = some x := by
  cases d with
  | isTrue hc => exact ⟨hc, h⟩
  | isFalse _ => exact none_eq_some_elim h

private theorem ite_some_eq_some {α : Type _} {c : Prop} [d : Decidable c]
    {y : α} {b : Option α} {x : α}
    (h : (if c then some y else b) = some x) : (c ∧ y = x) ∨ b = some x := by
  cases d with
  | isTrue hc => exact Or.inl ⟨hc, Option.some.inj h⟩
  | isFalse _ => exact Or.inr h

private theorem ite_some_none_eq_some {α : Type _} {c : Prop} [d : Decidable c] {y x : α}
    (h : (if c then some y else none) = some x) : c ∧ y = x := by
  cases d with
  | isTrue hc => exact ⟨hc, Option.some.inj h⟩
  | isFalse _ => exact none_eq_some_elim h

private theorem fpFixedConv_undef_false {sf : Bool} {scale : BitVec 6}
    (hVal : fpFixedConvScaleValid sf scale = true) :
    (!sf && decide (scale.toNat < 32)) = false := by
  revert sf scale hVal; decide

private theorem frint_eval_conds {opcode : BitVec 6}
    (hHi : opcode.extractLsb' 3 3 = 0b001#3)
    (hVal : frintF64Valid (opcode.truncate 3) = true) :
    (opcode == 0b000000#6) = false ∧ (opcode == 0b000001#6) = false ∧
    (opcode == 0b000010#6) = false ∧ (opcode == 0b000101#6) = false ∧
    (opcode == 0b000100#6) = false ∧ (opcode == 0b000111#6) = false ∧
    (opcode == 0b000011#6 ||
      (opcode >= 0b001000#6 && opcode <= 0b001111#6 && opcode != 0b001101#6)) = true ∧
    (opcode == 0b000011#6 ||
      opcode == 0b001000#6 || opcode == 0b001001#6 || opcode == 0b001010#6 ||
      opcode == 0b001011#6 || opcode == 0b001100#6 || opcode == 0b001110#6 ||
      opcode == 0b001111#6) = true := by
  revert opcode hHi hVal; decide

private theorem arm64RawSimdRel_of_toRawId {k : SimdRawKey} (hne : k ≠ .preserveLow64)
    {ins outs : List Val} (h : arm64RawSimdEval k.toRawId ins = some outs) :
    arm64RawSimdRel k.toRawId ins outs :=
  (arm64RawSimdRel_toRawId_ne hne ins outs).mpr h

private theorem liftSimdSatResult?_ok (rb : AtomSep.MachineRegs) (rd : VReg)
    (v : BitVec 128) (sat : Option (BitVec 32)) :
    ∃ rb', ∀ pc : BitVec 64,
      AtomSep.liftSimdSatResult? pc rb rd (.ok v) sat = some (pc + 4#64, rb') := by
  cases sat with
  | none => exact ⟨rb.writeVReg128 rd v, fun _ => rfl⟩
  | some f => exact ⟨(rb.writeVReg128 rd v).orFpsr f, fun _ => rfl⟩

local macro "prove_raw_rel_const" : tactic =>
  `(tactic| (
    apply arm64RawSimdRel_of_toRawId (by intro h; cases h)
    try simp only [List.map, List.nil_append, List.cons_append, readLoc_ofVReg, readLoc_gpr]
    rfl))

local macro "prove_raw_rel" : tactic =>
  `(tactic| (
    apply arm64RawSimdRel_of_toRawId (by intro h; cases h)
    try simp only [List.map, List.nil_append, List.cons_append, readLoc_ofVReg, readLoc_gpr]
    rw_eval_key
    try rfl))

local macro "extract_tbl_timing" hTbl:ident : tactic =>
  `(tactic| (
    try (change (match SimdRawKey.ofRawId? _ with | none => none | some k => _) = some (_, _, _) at $hTbl:ident
         rw [SimdRawKey.ofRawId?_toRawId] at $hTbl:ident)))

local macro "extract_tbl_ite" hTbl:ident hv:term : tactic =>
  `(tactic| (
    rw_table_key_at $hTbl:ident
    rw [ite_true_of $hv] at $hTbl:ident
    cases $hTbl:ident))

private theorem fpcr_zero_mask : (0#32 &&& ~~~fpcrRModeMask != 0#32) = false := by decide

local macro "unfold_vreg_rw" : tactic =>
  `(tactic| (
    try simp only [fpcrRMode_zero]
    try simp only [CpuState.writeVReg32]
    try simp only [CpuState.writeVReg64]
    try simp only [CpuState.readVReg32]
    try simp only [CpuState.readVReg64]
    try simp only [CpuState.readReg32]
    try simp only [CpuState.writeReg32]))

local macro "close_fpcr0_exec" : tactic =>
  `(tactic| (
    change (if (0#32 &&& ~~~fpcrRModeMask != 0#32) = true then (_ : State) else _) = _
    rw [ite_false_bool fpcr_zero_mask]
    unfold_vreg_rw
    rfl))

private theorem simdThreeSame_valid_dit_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdThreeSameValid q u size opcode = true) :
    (simdThreeSameOpTiming q u size opcode == .ditSafe) =
      (simdThreeSameTiming size opcode == .ditSafe) := by
  revert q u size opcode; decide +kernel

private theorem simdTwoRegMisc_valid_dit_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdTwoRegMiscValid q u size opcode = true) :
    (simdTwoRegMiscOpTiming q u size opcode == .ditSafe) =
      (simdTwoRegMiscTiming size opcode == .ditSafe) := by
  revert q u size opcode; decide +kernel

private theorem simdAcrossLanes_valid_dit (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdAcrossLanesValid q u size opcode = true) :
    (simdAcrossLanesOpTiming q u size opcode == .ditSafe) = true := by
  revert q u size opcode; decide +kernel

private theorem simdPermute_valid_dit (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
    (hv : simdPermuteValid q size opcode = true) :
    simdPermuteIsValid q size opcode = true := by
  revert q size opcode; decide +kernel

private theorem simdExt_valid_dit (q : Bool) (imm4 : BitVec 4)
    (hv : simdExtValid q imm4 = true) :
    simdExtIsValid q imm4 = true := by
  revert q imm4; decide +kernel

private theorem simdInsDup_valid_dit (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (hv : (simdInsDupKind? q op imm5 imm4).isSome = true) :
    simdInsDupIsValid q op imm5 imm4 = true := by
  revert q op imm5 imm4; decide +kernel

private theorem simdImmShift_valid_dit (q op : Bool) (immh : BitVec 4) (opc : BitVec 5)
    (hv : simdImmShiftValid q op immh opc = true) :
    (simdImmShiftOpTiming q op immh opc == .ditSafe) = true := by
  revert q op immh opc; decide +kernel

private theorem fpsr_ite_aux {p : Prop} [Decidable p] {a b : State} {f : BitVec 32}
    (ha : a.fpsr = f) (hb : b.fpsr = f) : (if p then a else b).fpsr = f := by
  split <;> assumption

private theorem applySimdResult_dit (st : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult st rd res).dit = st.dit := by
  cases res <;> rfl

private theorem applySimdResult_fpsr (st : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult st rd res).fpsr = st.fpsr := by
  cases res <;> rfl

private theorem execInstPure_fmovGprVec_dit (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : VReg) (st : State) :
    (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpDataProc1_dit (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (st : State) :
    (execInstPure (.fpDataProc1 ftype opcode rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpDataProc2_dit (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4)
    (rn rd : VReg) (st : State) :
    (execInstPure (.fpDataProc2 ftype rm opcode rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpDataProc3_dit (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool)
    (ra rn rd : VReg) (st : State) :
    (execInstPure (.fpDataProc3 ftype o1 rm o0 ra rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpImm_dit (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (st : State) :
    (execInstPure (.fpImm ftype imm8 rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpCompare_dit (ftype : BitVec 2) (rm : VReg) (op : BitVec 2)
    (rn : VReg) (opcode2 : BitVec 5) (st : State) :
    (execInstPure (.fpCompare ftype rm op rn opcode2) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpCondCompare_dit (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4)
    (rn : VReg) (op : Bool) (nzcv : BitVec 4) (st : State) :
    (execInstPure (.fpCondCompare ftype rm cond rn op nzcv) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_fpFixedConv_dit (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (scale : BitVec 6) (rn rd : VReg) (st : State) :
    (execInstPure (.fpFixedConv sf ftype rmode opcode scale rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdFabdScalar_dit (is64 : Bool) (rm rn rd : VReg) (st : State) :
    (execInstPure (.simdFabdScalar is64 rm rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdIntToFpScalar_dit (unsigned is64 : Bool) (rn rd : VReg)
    (st : State) :
    (execInstPure (.simdIntToFpScalar unsigned is64 rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdFpToIntScalar_dit (unsigned is64 : Bool) (rn rd : VReg)
    (st : State) :
    (execInstPure (.simdFpToIntScalar unsigned is64 rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdExt_dit (q : Bool) (rm : VReg) (imm4 : BitVec 4) (rn rd : VReg)
    (st : State) :
    (execInstPure (.simdExt q rm imm4 rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  repeat' (first | refine dit_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdDupScalar_dit (imm5 : BitVec 5) (rn rd : VReg) (st : State) :
    (execInstPure (.simdDupScalar imm5 rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl rfl

private theorem execInstPure_simdThreeDiff_dit (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 4) (rn rd : VReg) (st : State) :
    (execInstPure (.simdThreeDiff q u size rm opcode rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl rfl

private theorem execInstPure_simdPermute_fpsr (q : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 3) (rn rd : VReg) (st : State) :
    (execInstPure (.simdPermute q size rm opcode rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  repeat' (first | refine fpsr_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdExt_fpsr (q : Bool) (rm : VReg) (imm4 : BitVec 4) (rn rd : VReg)
    (st : State) :
    (execInstPure (.simdExt q rm imm4 rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  repeat' (first | refine fpsr_ite_aux ?_ ?_ | rfl)

private theorem execInstPure_simdInsDup_fpsr (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : VReg) (st : State) :
    (execInstPure (.simdInsDup q op imm5 imm4 rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  refine fpsr_ite_aux rfl (fpsr_ite_aux rfl (fpsr_ite_aux rfl (fpsr_ite_aux rfl
    (fpsr_ite_aux (by cases q <;> rfl) (fpsr_ite_aux (by cases q <;> rfl) (fpsr_ite_aux rfl rfl))))))

private theorem execInstPure_simdDupScalar_fpsr (imm5 : BitVec 5) (rn rd : VReg) (st : State) :
    (execInstPure (.simdDupScalar imm5 rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl rfl

private theorem execInstPure_simdThreeDiff_fpsr (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 4) (rn rd : VReg) (st : State) :
    (execInstPure (.simdThreeDiff q u size rm opcode rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl rfl

private theorem execInstPure_cryptoSha2Reg_dit (opcode : BitVec 5) (rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha2Reg opcode rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl (dit_ite_aux rfl (applySimdResult_dit st rd _))

private theorem execInstPure_cryptoSha3Reg_dit (opcode : BitVec 3) (rm rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha3Reg opcode rm rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl (dit_ite_aux rfl (applySimdResult_dit st rd _))

private theorem execInstPure_cryptoSha512Reg2_dit (rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha512Reg2 rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl rfl

private theorem execInstPure_cryptoSha512Reg3_dit (opcode : BitVec 2) (rm rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha512Reg3 opcode rm rn rd) st).dit = st.dit := by
  change (if _ then (_ : State) else (_ : State)).dit = st.dit
  exact dit_ite_aux rfl (dit_ite_aux rfl rfl)

private theorem execInstPure_cryptoSha2Reg_fpsr (opcode : BitVec 5) (rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha2Reg opcode rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl (fpsr_ite_aux rfl (applySimdResult_fpsr st rd _))

private theorem execInstPure_cryptoSha3Reg_fpsr (opcode : BitVec 3) (rm rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha3Reg opcode rm rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl (fpsr_ite_aux rfl (applySimdResult_fpsr st rd _))

private theorem execInstPure_cryptoSha512Reg2_fpsr (rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha512Reg2 rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl rfl

private theorem execInstPure_cryptoSha512Reg3_fpsr (opcode : BitVec 2) (rm rn rd : VReg) (st : State) :
    (execInstPure (.cryptoSha512Reg3 opcode rm rn rd) st).fpsr = st.fpsr := by
  change (if _ then (_ : State) else (_ : State)).fpsr = st.fpsr
  exact fpsr_ite_aux rfl (fpsr_ite_aux rfl rfl)

private theorem cryptoSha2Reg_guards_false {opcode : BitVec 5} {rn rd : VReg} {cpu : CpuProfile}
    (hcpu : AtomSep.instrSupportedBy cpu (.cryptoSha2Reg opcode rn rd) = true) :
    ((opcode == 0#5 || opcode == 1#5) && !cpu.sha1) = false ∧
    ((opcode == 2#5) && !cpu.sha256) = false := by
  change (if (opcode == 0#5 || opcode == 1#5) = true then cpu.sha1
    else if (opcode == 2#5) = true then cpu.sha256 else true) = true at hcpu
  cases h01 : (opcode == 0#5 || opcode == 1#5)
  · simp only [h01, Bool.false_eq_true, ↓reduceIte] at hcpu
    cases h2 : (opcode == 2#5)
    · simp
    · simp only [h2, ↓reduceIte] at hcpu
      simp [hcpu]
  · simp only [h01, ↓reduceIte] at hcpu
    have h2 : (opcode == 2#5) = false := by revert h01; revert opcode; decide
    simp [hcpu, h2]

private theorem cryptoSha3Reg_guards_false {opcode : BitVec 3} {rm rn rd : VReg} {cpu : CpuProfile}
    (hcpu : AtomSep.instrSupportedBy cpu (.cryptoSha3Reg opcode rm rn rd) = true) :
    ((opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3) && !cpu.sha1) = false ∧
    ((opcode == 4#3 || opcode == 5#3 || opcode == 6#3) && !cpu.sha256) = false := by
  change (if (opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3) = true then cpu.sha1
    else if (opcode == 4#3 || opcode == 5#3 || opcode == 6#3) = true then cpu.sha256 else true) = true at hcpu
  cases h03 : (opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3)
  · simp only [h03, Bool.false_eq_true, ↓reduceIte] at hcpu
    cases h46 : (opcode == 4#3 || opcode == 5#3 || opcode == 6#3)
    · simp
    · simp only [h46, ↓reduceIte] at hcpu
      simp [hcpu]
  · simp only [h03, ↓reduceIte] at hcpu
    have h46 : (opcode == 4#3 || opcode == 5#3 || opcode == 6#3) = false := by
      revert h03; revert opcode; decide
    simp [hcpu, h46]

private theorem execInstPure_cryptoSha2Reg (opcode : BitVec 5) (rn rd : VReg) (s : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha2Reg opcode rn rd) = true) :
    execInstPure (.cryptoSha2Reg opcode rn rd) s =
      applySimdResult s rd (evalCryptoSha2Reg opcode (s.readVReg128 rd) (s.readVReg128 rn)) := by
  have ⟨h1, h2⟩ := cryptoSha2Reg_guards_false hcpu
  change (if _ = true then _ else if _ = true then _ else _) = _
  rw [ite_false_bool h1, ite_false_bool h2]

private theorem execInstPure_cryptoSha3Reg (opcode : BitVec 3) (rm rn rd : VReg) (s : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha3Reg opcode rm rn rd) = true) :
    execInstPure (.cryptoSha3Reg opcode rm rn rd) s =
      applySimdResult s rd
        (evalCryptoSha3Reg opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm)) := by
  have ⟨h1, h2⟩ := cryptoSha3Reg_guards_false hcpu
  change (if _ = true then _ else if _ = true then _ else _) = _
  rw [ite_false_bool h1, ite_false_bool h2]

private theorem execInstPure_cryptoSha512Reg2 (rn rd : VReg) (s : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha512Reg2 rn rd) = true) :
    execInstPure (.cryptoSha512Reg2 rn rd) s =
      (s.writeVReg128 rd (evalCryptoSha512Reg2 (s.readVReg128 rd) (s.readVReg128 rn))).advancePC := by
  change s.cpu.sha512Enabled = true at hcpu
  change (if !s.cpu.sha512Enabled = true then _ else _) = _
  rw [hcpu]; rfl

private theorem execInstPure_cryptoSha512Reg3 (opcode : BitVec 2) (rm rn rd : VReg) (s : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha512Reg3 opcode rm rn rd) = true) :
    execInstPure (.cryptoSha512Reg3 opcode rm rn rd) s =
      (s.writeVReg128 rd
        (evalCryptoSha512Reg3 opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  change (if (opcode == 3#2) = true then s.cpu.sha3 else s.cpu.sha512Enabled) = true at hcpu
  change (if (opcode == 3#2 && !s.cpu.sha3) = true then _
    else if (opcode != 3#2 && !s.cpu.sha512Enabled) = true then _ else _) = _
  cases h3 : (opcode == 3#2)
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcpu
    simp [hcpu]
  · simp only [h3, ↓reduceIte] at hcpu
    simp [h3, hcpu, bne]

private theorem instEffectsBase_cryptoSha2Reg (opcode : BitVec 5) (rn rd : VReg) (s s' : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha2Reg opcode rn rd) = true) :
    instEffectsBase s s' (.cryptoSha2Reg opcode rn rd) = [] := by
  have ⟨h1, h2⟩ := cryptoSha2Reg_guards_false hcpu
  change (if _ = true then _ else if _ = true then _ else []) = []
  rw [ite_false_bool h1, ite_false_bool h2]

private theorem instEffectsBase_cryptoSha3Reg (opcode : BitVec 3) (rm rn rd : VReg) (s s' : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha3Reg opcode rm rn rd) = true) :
    instEffectsBase s s' (.cryptoSha3Reg opcode rm rn rd) = [] := by
  have ⟨h1, h2⟩ := cryptoSha3Reg_guards_false hcpu
  change (if _ = true then _ else if _ = true then _ else []) = []
  rw [ite_false_bool h1, ite_false_bool h2]

private theorem instEffectsBase_cryptoSha512Reg2 (rn rd : VReg) (s s' : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha512Reg2 rn rd) = true) :
    instEffectsBase s s' (.cryptoSha512Reg2 rn rd) = [] := by
  change s.cpu.sha512Enabled = true at hcpu
  change (if s.cpu.sha512Enabled = true then [] else _) = []
  rw [hcpu]; rfl

private theorem instEffectsBase_cryptoSha512Reg3 (opcode : BitVec 2) (rm rn rd : VReg) (s s' : State)
    (hcpu : AtomSep.instrSupportedBy s.cpu (.cryptoSha512Reg3 opcode rm rn rd) = true) :
    instEffectsBase s s' (.cryptoSha512Reg3 opcode rm rn rd) = [] := by
  change (if (opcode == 3#2) = true then s.cpu.sha3 else s.cpu.sha512Enabled) = true at hcpu
  change (if (opcode == 3#2) = true then (if s.cpu.sha3 = true then [] else _)
    else (if s.cpu.sha512Enabled = true then [] else _)) = []
  cases h3 : (opcode == 3#2)
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcpu ⊢
    rw [hcpu]; rfl
  · simp only [h3, ↓reduceIte] at hcpu ⊢
    rw [hcpu]; rfl

private inductive FmovGprVecCase (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : VReg) (r : RawId) (inLocs outLocs : List Arm64Loc) : Prop
  | wFromS (hRd : rd.toNat < 31) :
      sf = false → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b110#3 →
      r = SimdRawKey.fmovWFromS.toRawId → inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | xFromD (hRd : rd.toNat < 31) :
      sf = true → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b110#3 →
      r = SimdRawKey.fmovXFromD.toRawId → inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | xFromVD1 (hRd : rd.toNat < 31) :
      sf = true → ftype = 0b10#2 → rmode = 0b01#2 → opcode = 0b110#3 →
      r = SimdRawKey.fmovXFromVD1.toRawId → inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | sFromW (hRn : rn.toNat < 31) :
      sf = false → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovSFromW.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | dFromX (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovDFromX.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | vd1FromX (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b10#2 → rmode = 0b01#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovVD1FromX.toRawId →
      inLocs = [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | zero32 :
      rn = 31#5 → sf = false → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovZero.toRawId → inLocs = [] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | zero64 :
      rn = 31#5 → sf = true → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovZero.toRawId → inLocs = [] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | vd1Zero :
      rn = 31#5 → sf = true → ftype = 0b10#2 → rmode = 0b01#2 → opcode = 0b111#3 →
      r = SimdRawKey.fmovVD1Zero.toRawId → inLocs = [Arm64Loc.ofVReg rd] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | ucvtfF32U32 (hRn : rn.toNat < 31) :
      sf = false → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b011#3 →
      r = SimdRawKey.ucvtfF32U32.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | ucvtfF32U64 (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b011#3 →
      r = SimdRawKey.ucvtfF32U64.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | ucvtfF64U32 (hRn : rn.toNat < 31) :
      sf = false → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b011#3 →
      r = SimdRawKey.ucvtfF64U32.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | ucvtfF64U64 (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b011#3 →
      r = SimdRawKey.ucvtfF64U64.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | scvtfF32S32 (hRn : rn.toNat < 31) :
      sf = false → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b010#3 →
      r = SimdRawKey.scvtfF32S32.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | scvtfF32S64 (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b00#2 → rmode = 0b00#2 → opcode = 0b010#3 →
      r = SimdRawKey.scvtfF32S64.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | scvtfF64S32 (hRn : rn.toNat < 31) :
      sf = false → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b010#3 →
      r = SimdRawKey.scvtfF64S32.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | scvtfF64S64 (hRn : rn.toNat < 31) :
      sf = true → ftype = 0b01#2 → rmode = 0b00#2 → opcode = 0b010#3 →
      r = SimdRawKey.scvtfF64S64.toRawId → inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | fcvtIntF32 (hRd : rd.toNat < 31) :
      (opcode = 0b000#3 ∨ opcode = 0b001#3) → ftype = 0b00#2 →
      r = (SimdRawKey.fcvtIntF32 sf (opcode == 0b001#3) rmode).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | fcvtIntF64 (hRd : rd.toNat < 31) :
      (opcode = 0b000#3 ∨ opcode = 0b001#3) → ftype = 0b01#2 →
      r = (SimdRawKey.fcvtIntF64 sf (opcode == 0b001#3) rmode).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs
  | fcvta (hRd : rd.toNat < 31) :
      rmode = 0b00#2 → (opcode = 0b100#3 ∨ opcode = 0b101#3) → (ftype = 0b00#2 ∨ ftype = 0b01#2) →
      r = (SimdRawKey.fcvta (ftype == 0b01#2) sf (opcode == 0b101#3)).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs

private theorem classify_fmovGprVec {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3}
    {rn rd : VReg} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs)) :
    FmovGprVecCase sf ftype rmode opcode rn rd r inLocs outLocs := by
  rcases ite_some_or h with ⟨hOp6, h⟩ | h
  · have hOp6 := eq_of_beq hOp6
    rcases dite_none_eq_some h with ⟨hRd, h⟩
    rcases ite_some_eq_some h with ⟨h1, hEq⟩ | h
    · rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1 :
        (sf = false ∧ ftype = 0b00#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
      rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .wFromS hRd hs hf hm hOp6 hr.symm hi.symm ho.symm
    · rcases ite_some_eq_some h with ⟨h2, hEq⟩ | h
      · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h2 :
          (sf = true ∧ ftype = 0b01#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
        rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
        exact .xFromD hRd hs hf hm hOp6 hr.symm hi.symm ho.symm
      · rcases ite_some_none_eq_some h with ⟨h3, hEq⟩
        rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h3 :
          (sf = true ∧ ftype = 0b10#2) ∧ rmode = 0b01#2) with ⟨⟨hs, hf⟩, hm⟩
        rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
        exact .xFromVD1 hRd hs hf hm hOp6 hr.symm hi.symm ho.symm
  · rcases ite_some_or h with ⟨hOp7, h⟩ | h
    · have hOp7 := eq_of_beq hOp7
      rcases dite_some_or h with ⟨hRn, h⟩ | ⟨hRn, h⟩
      · rcases ite_some_eq_some h with ⟨h1, hEq⟩ | h
        · rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1 :
            (sf = false ∧ ftype = 0b00#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .sFromW hRn hs hf hm hOp7 hr.symm hi.symm ho.symm
        · rcases ite_some_eq_some h with ⟨h2, hEq⟩ | h
          · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h2 :
              (sf = true ∧ ftype = 0b01#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .dFromX hRn hs hf hm hOp7 hr.symm hi.symm ho.symm
          · rcases ite_some_none_eq_some h with ⟨h3, hEq⟩
            rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h3 :
              (sf = true ∧ ftype = 0b10#2) ∧ rmode = 0b01#2) with ⟨⟨hs, hf⟩, hm⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .vd1FromX hRn hs hf hm hOp7 hr.symm hi.symm ho.symm
      · have hRn31 : rn = 31#5 := bv5_eq_31_of_not_lt hRn
        rcases ite_some_eq_some h with ⟨h1, hEq⟩ | h
        · rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1 :
            (sf = false ∧ ftype = 0b00#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .zero32 hRn31 hs hf hm hOp7 hr.symm hi.symm ho.symm
        · rcases ite_some_eq_some h with ⟨h2, hEq⟩ | h
          · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h2 :
              (sf = true ∧ ftype = 0b01#2) ∧ rmode = 0b00#2) with ⟨⟨hs, hf⟩, hm⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .zero64 hRn31 hs hf hm hOp7 hr.symm hi.symm ho.symm
          · rcases ite_some_none_eq_some h with ⟨h3, hEq⟩
            rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h3 :
              (sf = true ∧ ftype = 0b10#2) ∧ rmode = 0b01#2) with ⟨⟨hs, hf⟩, hm⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .vd1Zero hRn31 hs hf hm hOp7 hr.symm hi.symm ho.symm
    · rcases ite_some_or h with ⟨hUc, h⟩ | h
      · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hUc :
          rmode = 0b00#2 ∧ opcode = 0b011#3) with ⟨hm, hop⟩
        rcases dite_none_eq_some h with ⟨hRn, h⟩
        rcases ite_some_eq_some h with ⟨h1, hEq⟩ | h
        · rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1 :
            sf = false ∧ ftype = 0b00#2) with ⟨hs, hf⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .ucvtfF32U32 hRn hs hf hm hop hr.symm hi.symm ho.symm
        · rcases ite_some_eq_some h with ⟨h2, hEq⟩ | h
          · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h2 :
              sf = true ∧ ftype = 0b00#2) with ⟨hs, hf⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .ucvtfF32U64 hRn hs hf hm hop hr.symm hi.symm ho.symm
          · rcases ite_some_eq_some h with ⟨h3, hEq⟩ | h
            · rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h3 :
                sf = false ∧ ftype = 0b01#2) with ⟨hs, hf⟩
              rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .ucvtfF64U32 hRn hs hf hm hop hr.symm hi.symm ho.symm
            · rcases ite_some_none_eq_some h with ⟨h4, hEq⟩
              rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h4 :
                sf = true ∧ ftype = 0b01#2) with ⟨hs, hf⟩
              rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .ucvtfF64U64 hRn hs hf hm hop hr.symm hi.symm ho.symm
      · rcases ite_some_or h with ⟨hSc, h⟩ | h
        · rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hSc :
            rmode = 0b00#2 ∧ opcode = 0b010#3 ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2)) with ⟨hm, hop, hft⟩
          rcases dite_none_eq_some h with ⟨hRn, h⟩
          rcases hft with rfl | rfl
          · cases sf
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .scvtfF32S32 hRn rfl rfl hm hop hr.symm hi.symm ho.symm
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .scvtfF32S64 hRn rfl rfl hm hop hr.symm hi.symm ho.symm
          · cases sf
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .scvtfF64S32 hRn rfl rfl hm hop hr.symm hi.symm ho.symm
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .scvtfF64S64 hRn rfl rfl hm hop hr.symm hi.symm ho.symm
        · rcases ite_some_or h with ⟨hFc, h⟩ | h
          · rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFc :
              (opcode = 0b000#3 ∨ opcode = 0b001#3) ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2)) with ⟨hop, hft⟩
            rcases dite_none_eq_some h with ⟨hRd, h⟩
            rcases hft with rfl | rfl
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .fcvtIntF32 hRd hop rfl hr.symm hi.symm ho.symm
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .fcvtIntF64 hRd hop rfl hr.symm hi.symm ho.symm
          · rcases ite_none_eq_some h with ⟨hFa, h⟩
            rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFa :
              rmode = 0b00#2 ∧ (opcode = 0b100#3 ∨ opcode = 0b101#3) ∧
              (ftype = 0b00#2 ∨ ftype = 0b01#2)) with ⟨hm, hop, hft⟩
            rcases dite_none_eq_some h with ⟨hRd, h⟩
            rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .fcvta hRd hm hop hft hr.symm hi.symm ho.symm

private inductive FpDataProc1Case (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (r : RawId) (inLocs outLocs : List Arm64Loc) : Prop
  | fmovS :
      ftype = 0b00#2 → opcode = 0b000000#6 → r = SimdRawKey.fmovSFromS.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fmovD :
      ftype = 0b01#2 → opcode = 0b000000#6 → r = SimdRawKey.fmovDFromD.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fabsS :
      ftype = 0b00#2 → opcode = 0b000001#6 → r = SimdRawKey.fabsF32.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fabsD :
      ftype = 0b01#2 → opcode = 0b000001#6 → r = SimdRawKey.fabsF64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fnegS :
      ftype = 0b00#2 → opcode = 0b000010#6 → r = SimdRawKey.fnegF32.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fnegD :
      ftype = 0b01#2 → opcode = 0b000010#6 → r = SimdRawKey.fnegF64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fsqrtS :
      ftype = 0b00#2 → opcode = 0b000011#6 → r = SimdRawKey.fsqrtF32.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fcvt32To64 :
      ftype = 0b00#2 → opcode = 0b000101#6 → r = SimdRawKey.fcvt32To64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | fcvt64To32 :
      ftype = 0b01#2 → opcode = 0b000100#6 → r = SimdRawKey.fcvt64To32.toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | frint32 :
      ftype = 0b00#2 → opcode.extractLsb' 3 3 = 0b001#3 →
      frintF64Valid (opcode.truncate 3) = true →
      r = (SimdRawKey.frintF32 (opcode.truncate 3)).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs
  | frint64 :
      ftype = 0b01#2 → opcode.extractLsb' 3 3 = 0b001#3 →
      frintF64Valid (opcode.truncate 3) = true →
      r = (SimdRawKey.frintF64 (opcode.truncate 3)).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc1Case ftype opcode rn rd r inLocs outLocs

private theorem classify_fpDataProc1 {ftype : BitVec 2} {opcode : BitVec 6} {rn rd : VReg}
    {r : RawId} {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs)) :
    FpDataProc1Case ftype opcode rn rd r inLocs outLocs := by
  rcases ite_some_or h with ⟨hop, h⟩ | h
  · have hop := eq_of_beq hop
    rcases ite_some_eq_some h with ⟨hf, hEq⟩ | h
    · rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .fmovS (eq_of_beq hf) hop hr.symm hi.symm ho.symm
    · rcases ite_some_none_eq_some h with ⟨hf, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .fmovD (eq_of_beq hf) hop hr.symm hi.symm ho.symm
  · rcases ite_some_or h with ⟨hop, h⟩ | h
    · have hop := eq_of_beq hop
      rcases ite_some_eq_some h with ⟨hf, hEq⟩ | h
      · rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
        exact .fabsS (eq_of_beq hf) hop hr.symm hi.symm ho.symm
      · rcases ite_some_none_eq_some h with ⟨hf, hEq⟩
        rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
        exact .fabsD (eq_of_beq hf) hop hr.symm hi.symm ho.symm
    · rcases ite_some_or h with ⟨hop, h⟩ | h
      · have hop := eq_of_beq hop
        rcases ite_some_eq_some h with ⟨hf, hEq⟩ | h
        · rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .fnegS (eq_of_beq hf) hop hr.symm hi.symm ho.symm
        · rcases ite_some_none_eq_some h with ⟨hf, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .fnegD (eq_of_beq hf) hop hr.symm hi.symm ho.symm
      · rcases ite_some_eq_some h with ⟨hc, hEq⟩ | h
        · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hc :
            ftype = 0b00#2 ∧ opcode = 0b000011#6) with ⟨hf, hop⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .fsqrtS hf hop hr.symm hi.symm ho.symm
        · rcases ite_some_eq_some h with ⟨hc, hEq⟩ | h
          · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hc :
              ftype = 0b00#2 ∧ opcode = 0b000101#6) with ⟨hf, hop⟩
            rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
            exact .fcvt32To64 hf hop hr.symm hi.symm ho.symm
          · rcases ite_some_eq_some h with ⟨hc, hEq⟩ | h
            · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hc :
                ftype = 0b01#2 ∧ opcode = 0b000100#6) with ⟨hf, hop⟩
              rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
              exact .fcvt64To32 hf hop hr.symm hi.symm ho.symm
            · rcases ite_none_eq_some h with ⟨hFr, h⟩
              rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFr :
                (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ opcode.extractLsb' 3 3 = 0b001#3 ∧
                frintF64Valid (opcode.truncate 3) = true) with ⟨hft, hHi, hVal⟩
              rcases hft with rfl | rfl
              · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
                exact .frint32 rfl hHi hVal hr.symm hi.symm ho.symm
              · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
                exact .frint64 rfl hHi hVal hr.symm hi.symm ho.symm

private inductive FpDataProc2Case (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (r : RawId) (inLocs outLocs : List Arm64Loc) : Prop
  | fmul32 :
      ftype = 0b00#2 → opcode = 0b0000#4 → r = SimdRawKey.fmulF32.toRawId →
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs
  | fmul64 :
      ftype = 0b01#2 → opcode = 0b0000#4 → r = SimdRawKey.fmulF64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs
  | fadd64 :
      ftype = 0b01#2 → opcode = 0b0010#4 → r = SimdRawKey.faddF64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs
  | fsub64 :
      ftype = 0b01#2 → opcode = 0b0011#4 → r = SimdRawKey.fsubF64.toRawId →
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs
  | fp2Op :
      (ftype = 0b00#2 ∨ ftype = 0b01#2) → fp2OpValid opcode = true →
      r = (SimdRawKey.fp2Op (ftype == 0b01#2) opcode).toRawId →
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] → outLocs = [Arm64Loc.ofVReg rd] →
      FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs

private theorem classify_fpDataProc2 {ftype : BitVec 2} {rm : VReg} {opcode : BitVec 4}
    {rn rd : VReg} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify (.fpDataProc2 ftype rm opcode rn rd) = some (r, inLocs, outLocs)) :
    FpDataProc2Case ftype rm opcode rn rd r inLocs outLocs := by
  rcases ite_some_or h with ⟨hop, h⟩ | h
  · have hop := eq_of_beq hop
    rcases ite_some_eq_some h with ⟨hf, hEq⟩ | h
    · rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .fmul32 (eq_of_beq hf) hop hr.symm hi.symm ho.symm
    · rcases ite_some_none_eq_some h with ⟨hf, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .fmul64 (eq_of_beq hf) hop hr.symm hi.symm ho.symm
  · rcases ite_some_or h with ⟨_, hNone⟩ | h
    · exact none_eq_some_elim hNone
    · rcases ite_some_eq_some h with ⟨hc, hEq⟩ | h
      · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hc :
          ftype = 0b01#2 ∧ opcode = 0b0010#4) with ⟨hf, hop⟩
        rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
        exact .fadd64 hf hop hr.symm hi.symm ho.symm
      · rcases ite_some_eq_some h with ⟨hc, hEq⟩ | h
        · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hc :
            ftype = 0b01#2 ∧ opcode = 0b0011#4) with ⟨hf, hop⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .fsub64 hf hop hr.symm hi.symm ho.symm
        · rcases ite_some_none_eq_some h with ⟨hc, hEq⟩
          rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hc :
            (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fp2OpValid opcode = true) with ⟨hf, hv⟩
          rcases Prod.mk.inj hEq with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
          exact .fp2Op hf hv hr.symm hi.symm ho.symm

private inductive FpFixedConvCase (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (scale : BitVec 6) (rn rd : VReg) (r : RawId) (inLocs outLocs : List Arm64Loc) : Prop
  | toF32 (hRn : rn.toNat < 31) :
      ftype = 0b00#2 → fpFixedConvScaleValid sf scale = true →
      rmode = 0b00#2 → (opcode = 0b010#3 ∨ opcode = 0b011#3) →
      r = (SimdRawKey.fpFixedToF32 sf (opcode == 0b011#3) scale).toRawId →
      inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FpFixedConvCase sf ftype rmode opcode scale rn rd r inLocs outLocs
  | toF64 (hRn : rn.toNat < 31) :
      ftype = 0b01#2 → fpFixedConvScaleValid sf scale = true →
      rmode = 0b00#2 → (opcode = 0b010#3 ∨ opcode = 0b011#3) →
      r = (SimdRawKey.fpFixedToF64 sf (opcode == 0b011#3) scale).toRawId →
      inLocs = [.x ⟨rn.toNat, hRn⟩] → outLocs = [Arm64Loc.ofVReg rd] →
      FpFixedConvCase sf ftype rmode opcode scale rn rd r inLocs outLocs
  | toIntF32 (hRd : rd.toNat < 31) :
      ftype = 0b00#2 → fpFixedConvScaleValid sf scale = true →
      rmode = 0b11#2 → (opcode = 0b000#3 ∨ opcode = 0b001#3) →
      r = (SimdRawKey.fcvtzFixedF32 sf (opcode == 0b001#3) scale).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FpFixedConvCase sf ftype rmode opcode scale rn rd r inLocs outLocs
  | toIntF64 (hRd : rd.toNat < 31) :
      ftype = 0b01#2 → fpFixedConvScaleValid sf scale = true →
      rmode = 0b11#2 → (opcode = 0b000#3 ∨ opcode = 0b001#3) →
      r = (SimdRawKey.fcvtzFixedF64 sf (opcode == 0b001#3) scale).toRawId →
      inLocs = [Arm64Loc.ofVReg rn] → outLocs = [.x ⟨rd.toNat, hRd⟩] →
      FpFixedConvCase sf ftype rmode opcode scale rn rd r inLocs outLocs

private theorem classify_fpFixedConv {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3}
    {scale : BitVec 6} {rn rd : VReg} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify (.fpFixedConv sf ftype rmode opcode scale rn rd) = some (r, inLocs, outLocs)) :
    FpFixedConvCase sf ftype rmode opcode scale rn rd r inLocs outLocs := by
  rcases ite_none_eq_some h with ⟨hFtSc, h⟩
  rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFtSc :
    (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fpFixedConvScaleValid sf scale = true) with ⟨hFt, hVal⟩
  rcases ite_some_or h with ⟨hToFp, h⟩ | h
  · rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToFp :
      rmode = 0b00#2 ∧ (opcode = 0b010#3 ∨ opcode = 0b011#3)) with ⟨hm, hop⟩
    rcases dite_none_eq_some h with ⟨hRn, h⟩
    rcases hFt with rfl | rfl
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .toF32 hRn rfl hVal hm hop hr.symm hi.symm ho.symm
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .toF64 hRn rfl hVal hm hop hr.symm hi.symm ho.symm
  · rcases ite_none_eq_some h with ⟨hToInt, h⟩
    rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToInt :
      rmode = 0b11#2 ∧ (opcode = 0b000#3 ∨ opcode = 0b001#3)) with ⟨hm, hop⟩
    rcases dite_none_eq_some h with ⟨hRd, h⟩
    rcases hFt with rfl | rfl
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .toIntF32 hRd rfl hVal hm hop hr.symm hi.symm ho.symm
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨hr, hio⟩; rcases Prod.mk.inj hio with ⟨hi, ho⟩
      exact .toIntF64 hRd rfl hVal hm hop hr.symm hi.symm ho.symm

private abbrev Arm64RawSimdClassifyMeta (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) : Prop :=
  0x100 ≤ r ∧
  (Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true) ∧
  (∃ eff timing retTys,
    arm64RawSimdTable r = some (eff, timing, retTys) ∧
    outLocs.map Arm64Loc.ty = retTys) ∧
  SimdRawKey.ofRawId? r ≠ some .preserveLow64 ∧
  (∀ eff retTys, arm64RawSimdTable r = some (eff, .leakInputs, retTys) →
    (∃ q u size rm opcode rn rd,
      insn = .simdThreeSame q u size rm opcode rn rd ∧
      isDitCovered insn = false) ∨
    (∃ sf ftype rmode opcode rn rd,
      insn = .fmovGprVec sf ftype rmode opcode rn rd ∧
      fmovGprVecIsBitwise sf ftype rmode opcode = true)) ∧
  (∀ eff retTys (s : State),
    arm64RawSimdTable r = some (eff, .ditSafe, retTys) →
    arm64RawSimdPreservesFpsr r = true →
    (execInstPure insn s).fpsr = s.fpsr)

private theorem meta_varTime {insn : Instr} {k : SimdRawKey} {inLocs outLocs : List Arm64Loc}
    {retTys : List Ty}
    (hElig : Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true)
    (hTbl : arm64RawSimdTable k.toRawId = some (.pureDet, .varTime, retTys))
    (hOut : outLocs.map Arm64Loc.ty = retTys)
    (hNe : k ≠ .preserveLow64) :
    Arm64RawSimdClassifyMeta insn k.toRawId inLocs outLocs := by
  refine ⟨SimdRawKey.toRawId_ge_0x100 k, hElig, ⟨.pureDet, .varTime, retTys, hTbl, hOut⟩,
    fun h => hNe (Option.some.inj ((SimdRawKey.ofRawId?_toRawId k).symm.trans h)), ?_, ?_⟩
  · intro _ _ h'; rw [hTbl] at h'; cases h'
  · intro _ _ _ h' _; rw [hTbl] at h'; cases h'

private theorem meta_ditSafe {insn : Instr} {k : SimdRawKey} {inLocs outLocs : List Arm64Loc}
    {retTys : List Ty}
    (hElig : Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true)
    (hTbl : arm64RawSimdTable k.toRawId = some (.pureDet, .ditSafe, retTys))
    (hOut : outLocs.map Arm64Loc.ty = retTys)
    (hNe : k ≠ .preserveLow64)
    (hFpsr : ∀ s : State, (execInstPure insn s).fpsr = s.fpsr) :
    Arm64RawSimdClassifyMeta insn k.toRawId inLocs outLocs := by
  refine ⟨SimdRawKey.toRawId_ge_0x100 k, hElig, ⟨.pureDet, .ditSafe, retTys, hTbl, hOut⟩,
    fun h => hNe (Option.some.inj ((SimdRawKey.ofRawId?_toRawId k).symm.trans h)), ?_, fun _ _ s _ _ => hFpsr s⟩
  intro _ _ h'; rw [hTbl] at h'; cases h'

private theorem meta_leakFmov {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3}
    {rn rd : VReg} {k : SimdRawKey} {inLocs outLocs : List Arm64Loc}
    {retTys : List Ty}
    (hElig : Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true)
    (hTbl : arm64RawSimdTable k.toRawId = some (.pureDet, .leakInputs, retTys))
    (hOut : outLocs.map Arm64Loc.ty = retTys)
    (hNe : k ≠ .preserveLow64)
    (hBw : fmovGprVecIsBitwise sf ftype rmode opcode = true) :
    Arm64RawSimdClassifyMeta (.fmovGprVec sf ftype rmode opcode rn rd) k.toRawId inLocs outLocs := by
  refine ⟨SimdRawKey.toRawId_ge_0x100 k, hElig, ⟨.pureDet, .leakInputs, retTys, hTbl, hOut⟩,
    fun h => hNe (Option.some.inj ((SimdRawKey.ofRawId?_toRawId k).symm.trans h)),
    fun _ _ _ => Or.inr ⟨sf, ftype, rmode, opcode, rn, rd, rfl, hBw⟩, ?_⟩
  intro _ _ _ h' _; rw [hTbl] at h'; cases h'

private theorem classify_simdInsDup_eq (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : VReg) :
    arm64RawSimdClassify (.simdInsDup q op imm5 imm4 rn rd) =
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          if hRn : rn.toNat < 31 then
            some ((SimdRawKey.insDup q op imm5 imm4).toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .dupElem =>
          some ((SimdRawKey.insDup q op imm5 imm4).toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | some .insGpr =>
          if hRn : rn.toNat < 31 then
            some ((SimdRawKey.insDup q op imm5 imm4).toRawId, [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .umov | some .smov =>
          if hRd : rd.toNat < 31 then
            some ((SimdRawKey.insDup q op imm5 imm4).toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
      | some .insElem =>
          some ((SimdRawKey.insDup q op imm5 imm4).toRawId, [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | none => none := rfl

private theorem arm64RawSimdTable_insDup {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {kd : SimdInsDupKind} (hkd : simdInsDupKind? q op imm5 imm4 = some kd) :
    arm64RawSimdTable (SimdRawKey.insDup q op imm5 imm4).toRawId =
      some (.pureDet, .ditSafe, match kd with | .umov | .smov => [.int .w64] | _ => [.v128]) := by
  rw_opt_key (SimdRawKey.ofRawId?_toRawId _)
  have hEq : ∀ opt, opt = some kd → (match opt with
    | some .umov | some .smov => some (RawEffect.pureDet, RawTiming.ditSafe, [Ty.int W.w64])
    | some _ => some (RawEffect.pureDet, RawTiming.ditSafe, [Ty.v128])
    | none => none) =
    some (RawEffect.pureDet, RawTiming.ditSafe,
      match kd with | .umov | .smov => [Ty.int W.w64] | _ => [Ty.v128]) := by
    rintro _ rfl; cases kd <;> rfl
  exact hEq _ hkd

private theorem arm64RawSimdClassify_meta {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    Arm64RawSimdClassifyMeta insn r inLocs outLocs := by
  cases insn <;> try exact none_eq_some_elim h
  case fmovGprVec sf ftype rmode opcode rn rd =>
      cases classify_fmovGprVec h with
      | wFromS hRd h1 h2 h3 h4 h5 h6 h7 | xFromD hRd h1 h2 h3 h4 h5 h6 h7 | xFromVD1 hRd h1 h2 h3 h4 h5 h6 h7
      | sFromW hRd h1 h2 h3 h4 h5 h6 h7 | dFromX hRd h1 h2 h3 h4 h5 h6 h7 | vd1FromX hRd h1 h2 h3 h4 h5 h6 h7 =>
          subst h1 h2 h3 h4 h5 h6 h7
          refine meta_leakFmov ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h) rfl; rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | zero32 h0 h1 h2 h3 h4 h5 h6 h7 | zero64 h0 h1 h2 h3 h4 h5 h6 h7 | vd1Zero h0 h1 h2 h3 h4 h5 h6 h7 =>
          subst h0 h1 h2 h3 h4 h5 h6 h7
          refine meta_leakFmov ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h) rfl; rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | ucvtfF32U32 hRn h1 h2 h3 h4 h5 h6 h7 | ucvtfF32U64 hRn h1 h2 h3 h4 h5 h6 h7
      | ucvtfF64U32 hRn h1 h2 h3 h4 h5 h6 h7 | ucvtfF64U64 hRn h1 h2 h3 h4 h5 h6 h7
      | scvtfF32S32 hRn h1 h2 h3 h4 h5 h6 h7 | scvtfF32S64 hRn h1 h2 h3 h4 h5 h6 h7
      | scvtfF64S32 hRn h1 h2 h3 h4 h5 h6 h7 | scvtfF64S64 hRn h1 h2 h3 h4 h5 h6 h7 =>
          subst h1 h2 h3 h4 h5 h6 h7
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | fcvtIntF32 hRd _ h2 h3 h4 h5 | fcvtIntF64 hRd _ h2 h3 h4 h5 =>
          subst h2 h3 h4 h5
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | fcvta hRd h1 _ _ h4 h5 h6 =>
          subst h1 h4 h5 h6
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
  case fpDataProc1 ftype opcode rn rd =>
      cases classify_fpDataProc1 h with
      | fmovS h1 h2 h3 h4 h5 | fmovD h1 h2 h3 h4 h5
      | fabsS h1 h2 h3 h4 h5 | fabsD h1 h2 h3 h4 h5
      | fnegS h1 h2 h3 h4 h5 | fnegD h1 h2 h3 h4 h5 =>
          subst h1 h2 h3 h4 h5
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | fsqrtS h1 h2 h3 h4 h5 | fcvt32To64 h1 h2 h3 h4 h5 | fcvt64To32 h1 h2 h3 h4 h5 =>
          subst h1 h2 h3 h4 h5
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | frint32 h1 _ hVal h4 h5 h6 | frint64 h1 _ hVal h4 h5 h6 =>
          subst h1 h4 h5 h6
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hVal
  case fpDataProc2 ftype rm opcode rn rd =>
      cases classify_fpDataProc2 h with
      | fmul32 h1 h2 h3 h4 h5 | fmul64 h1 h2 h3 h4 h5 | fadd64 h1 h2 h3 h4 h5 | fsub64 h1 h2 h3 h4 h5 =>
          subst h1 h2 h3 h4 h5
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
      | fp2Op _ hVal h3 h4 h5 =>
          subst h3 h4 h5
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hVal
  case fpDataProc3 ftype o1 rm o0 ra rn rd =>
      rcases ite_some_none_eq_some h with ⟨_, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
  case fpImm ftype imm8 rd =>
      rcases ite_some_none_eq_some h with ⟨_, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
  case fpCompare ftype rm op rn opcode2 =>
      rcases ite_some_none_eq_some h with ⟨_, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hElig : Arm64Loc.eligibleIslandLocs
          (if opcode2.getLsbD 3 then [Arm64Loc.ofVReg rn] else [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]) = true := by
        cases opcode2.getLsbD 3 <;> rfl
      cases hft : (ftype == 0b00#2) <;>
        (refine meta_varTime ⟨hElig, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl)
  case fpCondCompare ftype rm cond rn op nzcv =>
      rcases ite_some_none_eq_some h with ⟨_, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
  case fpFixedConv sf ftype rmode opcode scale rn rd =>
      cases classify_fpFixedConv h with
      | toF32 hRn h1 hVal _ _ h5 h6 h7 | toF64 hRn h1 hVal _ _ h5 h6 h7
      | toIntF32 hRn h1 hVal _ _ h5 h6 h7 | toIntF64 hRn h1 hVal _ _ h5 h6 h7 =>
          subst h1 h5 h6 h7
          refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hVal
  case simdFabdScalar is64 rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      cases is64 <;>
        (refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl)
  case simdIntToFpScalar unsigned is64 rn rd | simdFpToIntScalar unsigned is64 rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_varTime ⟨rfl, rfl⟩ ?_ rfl (by intro h; cases h); rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl
  case simdThreeSame q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hTbl : arm64RawSimdTable (SimdRawKey.threeSame q u size opcode).toRawId =
          some (.pureDet, simdThreeSameTiming size opcode, [.v128]) := by
        rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv
      have hElig : Arm64Loc.eligibleIslandLocs
          (if simdThreeSameReadsRd u size opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
          else if opcode == 0b00101#5 then
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd]
          else
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]) = true := by
        cases simdThreeSameReadsRd u size opcode
        · cases (opcode == 0b00101#5) <;> rfl
        · rfl
      refine ⟨SimdRawKey.toRawId_ge_0x100 _, ⟨hElig, rfl⟩, ⟨_, _, _, hTbl, rfl⟩,
        (fun hEq => by rw [SimdRawKey.ofRawId?_toRawId] at hEq; cases hEq), ?_, ?_⟩
      · intro _ _ hL
        rw [hTbl] at hL; rcases Prod.mk.inj (Option.some.inj hL) with ⟨_, hT⟩
        have hT : simdThreeSameTiming size opcode = .leakInputs := (Prod.mk.inj hT).1
        refine Or.inl ⟨q, u, size, rm, opcode, rn, rd, rfl, ?_⟩
        change (simdThreeSameOpTiming q u size opcode == .ditSafe) = false
        rw [simdThreeSame_valid_dit_eq q u size opcode hv, hT]; rfl
      · intro _ _ s hD hFpsr
        rw [hTbl] at hD; rcases Prod.mk.inj (Option.some.inj hD) with ⟨_, hT⟩
        have hT : simdThreeSameTiming size opcode = .ditSafe := (Prod.mk.inj hT).1
        have hne22 : (opcode != 0b10110#5) = true := by
          change (match SimdRawKey.ofRawId? _ with
            | some (.threeSame _ _ _ opc) => opc != 0b10110#5 | _ => true) = true at hFpsr
          rw [SimdRawKey.ofRawId?_toRawId] at hFpsr; exact hFpsr
        rcases simdThreeSame_step_aux s hv with ⟨_, _, hditExec, _⟩
        rw [hditExec hT hne22]; rfl
  case simdTwoRegMisc q u size opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hTbl : arm64RawSimdTable (SimdRawKey.twoRegMisc q u size opcode).toRawId =
          some (.pureDet, simdTwoRegMiscTiming size opcode, [.v128]) := by
        rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv
      have hElig : Arm64Loc.eligibleIslandLocs
          (if simdTwoRegMiscReadsRd q opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]) = true := by
        cases simdTwoRegMiscReadsRd q opcode <;> rfl
      refine ⟨SimdRawKey.toRawId_ge_0x100 _, ⟨hElig, rfl⟩, ⟨_, _, _, hTbl, rfl⟩,
        (fun hEq => by rw [SimdRawKey.ofRawId?_toRawId] at hEq; cases hEq), ?_, ?_⟩
      · intro _ _ hL
        rw [hTbl] at hL; rcases Prod.mk.inj (Option.some.inj hL) with ⟨_, hT⟩
        have hT : simdTwoRegMiscTiming size opcode = .leakInputs := (Prod.mk.inj hT).1
        have hNe : simdTwoRegMiscTiming size opcode ≠ .leakInputs := by
          unfold simdTwoRegMiscTiming; split <;> intro hc <;> cases hc
        exact absurd hT hNe
      · intro _ _ s _ _
        rcases simdTwoRegMisc_step_aux (rn := rn) (rd := rd) s hv with ⟨_, _, hex⟩
        rw [hex]; rfl
  case simdAcrossLanes q u size opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (fun s => by rcases simdAcrossLanes_step_aux (rn := rn) (rd := rd) s hv with ⟨_, _, hex⟩; rw [hex]; rfl)
  case simdPermute q size rm opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_simdPermute_fpsr q size rm opcode rn rd)
  case simdExt q rm imm4 rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_simdExt_fpsr q rm imm4 rn rd)
  case simdAddpScalar rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl) rfl
        (by intro h; cases h) (fun _ => rfl)
  case simdTbl q rm len isTbx rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨by cases isTbx <;> induction len using bv2_elim <;> rfl, rfl⟩
        (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl) rfl
        (by intro h; cases h) (fun _ => rfl)
  case simdDupScalar imm5 rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_simdDupScalar_fpsr imm5 rn rd)
  case cryptoSha2Reg opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨by cases cryptoSha2RegReadsRd opcode <;> rfl, rfl⟩
        (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_cryptoSha2Reg_fpsr opcode rn rd)
  case cryptoSha3Reg opcode rm rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_cryptoSha3Reg_fpsr opcode rm rn rd)
  case cryptoSha512Reg2 rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl) rfl
        (by intro h; cases h) (execInstPure_cryptoSha512Reg2_fpsr rn rd)
  case cryptoSha512Reg3 opcode rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨by cases cryptoSha512Reg3ReadsRd opcode <;> rfl, rfl⟩
        (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); try rfl) rfl
        (by intro h; cases h) (execInstPure_cryptoSha512Reg3_fpsr opcode rm rn rd)
  case simdThreeDiff q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some h with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      refine meta_ditSafe ⟨by cases simdThreeDiffReadsRd q opcode <;> rfl, rfl⟩
        (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
        (execInstPure_simdThreeDiff_fpsr q u size rm opcode rn rd)
  case simdInsDup q op imm5 imm4 rn rd =>
      rw [classify_simdInsDup_eq] at h
      cases hkd : simdInsDupKind? q op imm5 imm4 with
      | none =>
          rw [hkd] at h; exact none_eq_some_elim h
      | some kd =>
          rw [hkd] at h
          cases kd with
          | dupGpr | insGpr =>
              rcases dite_none_eq_some h with ⟨hRn, h⟩
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
              exact meta_ditSafe ⟨rfl, rfl⟩ (arm64RawSimdTable_insDup hkd) rfl (by intro h; cases h)
                (execInstPure_simdInsDup_fpsr q op imm5 imm4 rn rd)
          | umov | smov =>
              rcases dite_none_eq_some h with ⟨hRd, h⟩
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
              exact meta_ditSafe ⟨rfl, rfl⟩ (arm64RawSimdTable_insDup hkd) rfl (by intro h; cases h)
                (execInstPure_simdInsDup_fpsr q op imm5 imm4 rn rd)
          | dupElem | insElem =>
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
              exact meta_ditSafe ⟨rfl, rfl⟩ (arm64RawSimdTable_insDup hkd) rfl (by intro h; cases h)
                (execInstPure_simdInsDup_fpsr q op imm5 imm4 rn rd)
  case simdImmShift q op immh immb opc rn rd =>
      rcases ite_some_eq_some h with ⟨hv, hEq⟩ | h
      · rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
        refine meta_ditSafe ⟨by cases simdImmShiftReadsRd q op opc <;> rfl, rfl⟩
          (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
          (fun s => by rcases simdImmShift_step_aux (immb := immb) (rn := rn) (rd := rd) s hv with ⟨_, _, hex⟩; rw [hex]; rfl)
      · rcases ite_some_none_eq_some h with ⟨hrmw, hEq⟩
        rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using hrmw :
          (immh = 0#4 ∧ opc.getLsbD 0 = false) ∧ simdModImmRmwValid (opc.extractLsb' 1 4) = true) with
          ⟨⟨rfl, ho2⟩, hv⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
        refine meta_ditSafe ⟨rfl, rfl⟩ (by rw_opt_key (SimdRawKey.ofRawId?_toRawId _); exact ite_true_of hv) rfl (by intro h; cases h)
          (fun s => by rw [simdModImmRmw_step_aux s ho2 hv]; rfl)

/-! ## 6. Exported Soundness Theorems -/

/-- Every classified `Arm64RawSimd` island has `rawId ≥ 0x100`, disjoint from legacy `0..11`. -/
public theorem arm64RawSimdClassify_disjoint_legacy {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    0x100 ≤ r :=
  (arm64RawSimdClassify_meta h).1

/-- `arm64RawSimdTable` returns `none` on all legacy IDs `< 0x100`. -/
public theorem arm64RawSimdTable_lt_0x100 {r : RawId} (h : r < 0x100) :
    arm64RawSimdTable r = none := by
  rw_opt_key (SimdRawKey.ofRawId?_lt_0x100 h)

/-- `arm64RawSimdRel` is `False` on all legacy IDs `< 0x100`. -/
public theorem arm64RawSimdRel_lt_0x100 {r : RawId} {ins outs : List Val} (h : r < 0x100) :
    ¬ arm64RawSimdRel r ins outs := by
  have hk := SimdRawKey.ofRawId?_lt_0x100 h
  intro hRel
  have hEv : arm64RawSimdEval r ins = some outs := by
    change (match SimdRawKey.ofRawId? r with
      | some .preserveLow64 =>
          ∃ vIn vOut : BitVec 128,
            ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64
      | _ => arm64RawSimdEval r ins = some outs) at hRel
    rw [hk] at hRel
    exact hRel
  have hNone : arm64RawSimdEval r ins = none := by rw_opt_key hk
  rw [hNone] at hEv
  exact none_eq_some_elim hEv

private theorem arm64RawSimdRel_table_and_tys {r : RawId} {ins outs : List Val}
    (hRel : arm64RawSimdRel r ins outs) :
    ∃ eff timing retTys,
      arm64RawSimdTable r = some (eff, timing, retTys) ∧ outs.map Val.ty = retTys := by
  cases hk : SimdRawKey.ofRawId? r with
  | none =>
      exfalso
      have hEv : arm64RawSimdEval r ins = some outs := by
        change (match SimdRawKey.ofRawId? r with
          | some .preserveLow64 => _
          | _ => arm64RawSimdEval r ins = some outs) at hRel
        rw [hk] at hRel; exact hRel
      have hNone : arm64RawSimdEval r ins = none := by rw_opt_key hk
      rw [hNone] at hEv; exact none_eq_some_elim hEv
  | some k =>
      have hRelEv : k ≠ .preserveLow64 → arm64RawSimdEval r ins = some outs := fun hne =>
        (arm64RawSimdRel_of_key_ne hk hne ins outs).mp hRel
      cases k with
      | preserveLow64 =>
          have hRel' : ∃ vIn vOut : BitVec 128,
              ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64 := by
            change (match SimdRawKey.ofRawId? r with
              | some .preserveLow64 => _
              | _ => arm64RawSimdEval r ins = some outs) at hRel
            rw [hk] at hRel; exact hRel
          rcases hRel' with ⟨_, _, _, rfl, _⟩
          exact ⟨.pureUndef, .ditSafe, [.v128], by rw_opt_key hk, rfl⟩
      | scalarToV128 w =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          cases w <;>
            (peel_int ins hEv; peel_nil ins hEv
             cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk, rfl⟩)
      | v128ToScalar w =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          cases w <;>
            (peel_val ins hEv; peel_nil ins hEv
             cases hEv; exact ⟨.pureDet, .ditSafe, [.int _], by rw_opt_key hk, rfl⟩)
      | simdReplicate q size =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases bv2_eq_cases size with rfl | rfl | rfl | rfl <;>
            (peel_int ins hEv; peel_nil ins hEv
             cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk, rfl⟩)
      | fmovWFromS | fmovXFromD | fmovXFromVD1
      | fmovSFromS | fmovDFromD | fnegF32 | fnegF64 | fmovF32 | fmovF64
      | fabsF32 | fabsF64 | fsqrtF32 | fcvt32To64 | fcvt64To32
      | simdIntToFpScalar _ _ | simdFpToIntScalar _ _
      | fcvtIntF64 _ _ _ | fcvtIntF32 _ _ _ | fcvta _ _ _ | addpScalar =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmovSFromW | fmovDFromX | ucvtfF32U32 | ucvtfF32U64 | ucvtfF64U32 | ucvtfF64U64
      | scvtfF64S32 | scvtfF64S64 | scvtfF32S32 | scvtfF32S64 =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_int ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmovVD1FromX =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_int ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmovZero =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmovVD1Zero =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmulF32 | fmulF64 | faddF64 | fsubF64 | fabdF32 | fabdF64 | cryptoSha512Reg2 =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fmovImm isF64 _ =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_nil ins hEv
          cases isF64 <;> (cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩)
      | fp3Op isF64 _ _ =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          cases isF64 <;> (cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩)
      | fp2Op isF64 opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          cases isF64 <;>
            (cases hEv; exact ⟨.pureDet, .varTime, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩)
      | frintF64 opc3 | frintF32 opc3 =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_nil ins hEv
          cases hEv
          exact ⟨.pureDet, .varTime, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | fcmpF64 withZero _ | fcmpF32 withZero _ =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          cases withZero
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
          · peel_val ins hEv; peel_nil ins hEv
            cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fccmp _ _ _ _ =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          cases hEv; exact ⟨_, _, _, by rw_opt_key hk; rfl, rfl⟩
      | fpFixedToF64 sf _ scale | fpFixedToF32 sf _ scale =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_int ins hEv; peel_nil ins hEv
          cases hEv
          exact ⟨.pureDet, .varTime, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | fcvtzFixedF64 sf _ scale | fcvtzFixedF32 sf _ scale =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_nil ins hEv
          cases hEv
          exact ⟨.pureDet, .varTime, [.int .w64], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | threeSame q u size opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          have hTbl : arm64RawSimdTable r = some (.pureDet, simdThreeSameTiming size opcode, [.v128]) := by
            rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv)
          refine ⟨_, _, [.v128], hTbl, ?_⟩
          cases hrr : simdThreeSameReadsRd u size opcode <;> rw [hrr] at hEv
          · cases h5 : (opcode == 0b00101#5) <;> rw [h5] at hEv
            · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
              rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
            · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
              rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
      | twoRegMisc q u size opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          have hTbl : arm64RawSimdTable r = some (.pureDet, simdTwoRegMiscTiming size opcode, [.v128]) := by
            rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv)
          refine ⟨_, _, [.v128], hTbl, ?_⟩
          cases hrr : simdTwoRegMiscReadsRd q opcode <;> rw [hrr] at hEv
          · peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
      | acrossLanes q u size opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_nil ins hEv
          rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩
          exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | permute q size opcode | ext q imm4 =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          cases hEv
          exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | tbl q len isTbx =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk, ?_⟩
          cases isTbx
          · exact evalSimdTblArgs_tys hEv
          · peel_val ins hEv
            exact evalSimdTblArgs_tys hEv
      | dupScalar imm5 | modImmRmw _ _ _ _ =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_nil ins hEv
          cases hEv
          exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | cryptoSha2Reg opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), ?_⟩
          cases hrr : cryptoSha2RegReadsRd opcode <;> rw [hrr] at hEv
          · peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
      | cryptoSha3Reg opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
          rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩
          exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), rfl⟩
      | cryptoSha512Reg3 opcode =>
          have hEv := hRelEv (by intro h; cases h)
          have hCong : arm64RawSimdEval r ins = arm64RawSimdEval (SimdRawKey.cryptoSha512Reg3 opcode).toRawId ins := by
            change (match SimdRawKey.ofRawId? r with | none => none | some k => _) =
              (match SimdRawKey.ofRawId? _ with | none => none | some k => _)
            rw [hk, SimdRawKey.ofRawId?_toRawId]
          rw [hCong, eval_cryptoSha512Reg3] at hEv
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk, ?_⟩
          cases hrr : cryptoSha512Reg3ReadsRd opcode <;> simp only [hrr, Bool.false_eq_true, ↓reduceIte] at hEv
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
      | threeDiff q u size opcode =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), ?_⟩
          cases hrr : simdThreeDiffReadsRd q opcode <;> rw [hrr] at hEv
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
      | simdLaneInsert w idx =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          cases w <;>
            (peel_val ins hEv; peel_int ins hEv; peel_nil ins hEv
             cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk, rfl⟩)
      | simdLaneExtract w idx =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          cases w <;>
            (peel_val ins hEv; peel_nil ins hEv
             cases hEv; exact ⟨.pureDet, .ditSafe, [.int _], by rw_opt_key hk, rfl⟩)
      | simdDeinterleave q size selemSub2 regIdx | simdInterleave q size selemSub2 regIdx =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), ?_⟩
          rcases bv2_eq_cases selemSub2 with rfl | rfl | rfl | rfl
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            cases hEv; rfl
          · exact none_eq_some_elim hEv
      | insDup q op imm5 imm4 =>
          have hEv := hRelEv (by intro h; cases h)
          have hCongE : arm64RawSimdEval r ins = arm64RawSimdEval (SimdRawKey.insDup q op imm5 imm4).toRawId ins := by
            change (match SimdRawKey.ofRawId? r with | none => none | some k => _) =
              (match SimdRawKey.ofRawId? _ with | none => none | some k => _)
            rw [hk, SimdRawKey.ofRawId?_toRawId]
          have hCongT : arm64RawSimdTable r = arm64RawSimdTable (SimdRawKey.insDup q op imm5 imm4).toRawId := by
            change (match SimdRawKey.ofRawId? r with | none => none | some k => _) =
              (match SimdRawKey.ofRawId? _ with | none => none | some k => _)
            rw [hk, SimdRawKey.ofRawId?_toRawId]
          rw [hCongE, eval_insDup] at hEv
          cases hkd : simdInsDupKind? q op imm5 imm4 with
          | none => rw [hkd] at hEv; exact none_eq_some_elim hEv
          | some kd =>
              rw [hkd] at hEv
              have hT := hCongT.trans (arm64RawSimdTable_insDup hkd)
              cases kd with
              | dupGpr =>
                  peel_int ins hEv; peel_nil ins hEv
                  cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], hT, rfl⟩
              | dupElem =>
                  peel_val ins hEv; peel_nil ins hEv
                  cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], hT, rfl⟩
              | insGpr =>
                  peel_val ins hEv; peel_int ins hEv; peel_nil ins hEv
                  cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], hT, rfl⟩
              | umov | smov =>
                  peel_val ins hEv; peel_nil ins hEv
                  cases hEv; exact ⟨.pureDet, .ditSafe, [.int .w64], hT, rfl⟩
              | insElem =>
                  peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
                  cases hEv; exact ⟨.pureDet, .ditSafe, [.v128], hT, rfl⟩
      | immShift q op immh immb opc =>
          have hEv := hRelEv (by intro h; cases h)
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some outs at hEv
          rw [hk] at hEv
          rcases ite_none_eq_some hEv with ⟨hv, hEv⟩
          refine ⟨.pureDet, .ditSafe, [.v128], by rw_opt_key hk; exact ite_eq_left_of_eq_true _ _ (eq_true hv), ?_⟩
          cases hrr : simdImmShiftReadsRd q op opc <;> rw [hrr] at hEv
          · peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl
          · peel_val ins hEv; peel_val ins hEv; peel_nil ins hEv
            rcases Option.map_eq_some_iff.mp hEv with ⟨_, _, rfl⟩; rfl

/-- Output types of `arm64RawSimdRel` always match `arm64RawSimdTable`. -/
public theorem arm64RawSimdRel_tys {r : RawId} {ins outs : List Val}
    {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys))
    (hRel : arm64RawSimdRel r ins outs) :
    outs.map Val.ty = retTys := by
  rcases arm64RawSimdRel_table_and_tys hRel with ⟨eff', timing', retTys', hTbl', hTys⟩
  rw [hTbl] at hTbl'
  cases hTbl'
  exact hTys

/-- Output length of `arm64RawSimdRel` matches `rawRetTys arm64RawSimdTable r`. -/
public theorem arm64RawSimdRel_len {r : RawId} {ins outs : List Val}
    (hRel : arm64RawSimdRel r ins outs) :
    outs.length = (rawRetTys arm64RawSimdTable r).length := by
  rcases arm64RawSimdRel_table_and_tys hRel with ⟨eff, timing, retTys, hTbl, hTys⟩
  rw [rawRetTys_eq_of_table hTbl]
  simpa using congrArg List.length hTys

/-- Every input and output location of a classified `Arm64RawSimd` island is eligible (non-`sp`). -/
public theorem arm64RawSimd_eligible (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true :=
  (arm64RawSimdClassify_meta h).2.1

/-- Every classified `Arm64RawSimd` island is registered in `arm64RawSimdTable` with matching
    output location types. -/
public theorem arm64RawSimd_table_ok (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    ∃ eff timing retTys,
      arm64RawSimdTable r = some (eff, timing, retTys) ∧
      outLocs.map Arm64Loc.ty = retTys :=
  (arm64RawSimdClassify_meta h).2.2.1

private theorem fpcrRMode_zero : fpcrRMode 0#32 = .RNE := rfl

private abbrev Arm64RawSimdStepPost (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (timing : RawTiming) (s : State) : Prop :=
  ∃ outs,
    arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
    { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
      Arm64Loc.writeLocs s (outLocs.zip outs) ∧
    (execInstPure insn s).pc = s.pc + 4#64 ∧
    (execInstPure insn s).status = .Running ∧
    (execInstPure insn s).dit = s.dit ∧
    (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
    (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
      execInstPure insn s = (Arm64Loc.writeLocs s (outLocs.zip outs)).advancePC)

private theorem step_sound_vreg_fpcr0 {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : VReg} {s : State} {res : BitVec 128} {flags : BitVec 32}
    (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.v128 res])
    (hExec : execInstPure insn { s with fpcr := 0#32 } =
      (({ s with fpcr := 0#32 }.writeVReg128 rd res).orFpsr flags).advancePC) :
    Arm64RawSimdStepPost insn r inLocs [Arm64Loc.ofVReg rd] .varTime s := by
  have hs : s = { s with fpcr := 0#32 } := by cases s; cases hFpcr; rfl
  exact step_sound_vreg_varTime_orFpsr hRun hRel (by
    calc execInstPure insn s = execInstPure insn { s with fpcr := 0#32 } := congrArg (execInstPure insn) hs
    _ = (({ s with fpcr := 0#32 }.writeVReg128 rd res).orFpsr flags).advancePC := hExec
    _ = ((s.writeVReg128 rd res).orFpsr flags).advancePC :=
        congrArg (fun st => ((st.writeVReg128 rd res).orFpsr flags).advancePC) hs.symm)

private theorem step_sound_gpr_fpcr0 {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : BitVec 5} {hRd : rd.toNat < 31} {s : State} {res : BitVec 64} {flags : BitVec 32}
    (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.int .w64 res])
    (hExec : execInstPure insn { s with fpcr := 0#32 } =
      (({ s with fpcr := 0#32 }.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC) :
    Arm64RawSimdStepPost insn r inLocs [.x ⟨rd.toNat, hRd⟩] .varTime s := by
  have hs : s = { s with fpcr := 0#32 } := by cases s; cases hFpcr; rfl
  exact step_sound_gpr_varTime_orFpsr hRun hRel (by
    calc execInstPure insn s = execInstPure insn { s with fpcr := 0#32 } := congrArg (execInstPure insn) hs
    _ = (({ s with fpcr := 0#32 }.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC := hExec
    _ = ((s.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC :=
        congrArg (fun st => ((st.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC) hs.symm)

private theorem step_sound_flags_fpcr0 {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {s : State} {ps : PState} {flags : BitVec 32}
    (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s))
      [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])
    (hExec : execInstPure insn { s with fpcr := 0#32 } =
      (({ s with fpcr := 0#32 }.setPState ps).orFpsr flags).advancePC) :
    Arm64RawSimdStepPost insn r inLocs Arm64Loc.allFlags .varTime s := by
  have hs : s = { s with fpcr := 0#32 } := by cases s; cases hFpcr; rfl
  exact step_sound_flags_varTime_orFpsr hRun hRel (by
    calc execInstPure insn s = execInstPure insn { s with fpcr := 0#32 } := congrArg (execInstPure insn) hs
    _ = (({ s with fpcr := 0#32 }.setPState ps).orFpsr flags).advancePC := hExec
    _ = ((s.setPState ps).orFpsr flags).advancePC :=
        congrArg (fun st => ((st.setPState ps).orFpsr flags).advancePC) hs.symm)

private theorem arm64RawSimd_step_sound_fmovGprVec {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fmovGprVec sf ftype rmode opcode rn rd) r inLocs outLocs timing s := by
  cases classify_fmovGprVec hCls with
  | wFromS hRd h1 h2 h3 h4 h5 h6 h7 | xFromD hRd h1 h2 h3 h4 h5 h6 h7 | xFromVD1 hRd h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2 h3 h4 h5 h6 h7
      exact step_sound_gpr hRun (by prove_raw_rel_const) rfl
  | sFromW hRn h1 h2 h3 h4 h5 h6 h7 | dFromX hRn h1 h2 h3 h4 h5 h6 h7 | vd1FromX hRn h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2 h3 h4 h5 h6 h7
      exact step_sound_vreg hRun (by prove_raw_rel_const) rfl
  | zero32 h0 h1 h2 h3 h4 h5 h6 h7 | zero64 h0 h1 h2 h3 h4 h5 h6 h7 | vd1Zero h0 h1 h2 h3 h4 h5 h6 h7 =>
      subst h0 h1 h2 h3 h4 h5 h6 h7
      exact step_sound_vreg hRun (by prove_raw_rel_const) rfl
  | ucvtfF32U32 hRn h1 h2 h3 h4 h5 h6 h7 | ucvtfF32U64 hRn h1 h2 h3 h4 h5 h6 h7
  | ucvtfF64U32 hRn h1 h2 h3 h4 h5 h6 h7 | ucvtfF64U64 hRn h1 h2 h3 h4 h5 h6 h7
  | scvtfF32S32 hRn h1 h2 h3 h4 h5 h6 h7 | scvtfF32S64 hRn h1 h2 h3 h4 h5 h6 h7
  | scvtfF64S32 hRn h1 h2 h3 h4 h5 h6 h7 | scvtfF64S64 hRn h1 h2 h3 h4 h5 h6 h7 =>
      subst h1 h2 h3 h4 h5 h6 h7
      extract_tbl_timing hTbl; cases hTbl
      exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel_const) (by close_fpcr0_exec)
  | fcvtIntF32 hRd hOp h2 h3 h4 h5 | fcvtIntF64 hRd hOp h2 h3 h4 h5 =>
      subst h2 h3 h4 h5
      extract_tbl_timing hTbl; cases hTbl
      rcases hOp with rfl | rfl <;> cases sf <;>
        exact step_sound_gpr_fpcr0 hRun hFpcr (by prove_raw_rel) (by close_fpcr0_exec)
  | fcvta hRd h1 hOp hFt h4 h5 h6 =>
      subst h1 h4 h5 h6
      extract_tbl_timing hTbl; cases hTbl
      rcases hFt with rfl | rfl <;> rcases hOp with rfl | rfl <;> cases sf <;>
        exact step_sound_gpr_fpcr0 hRun hFpcr (by prove_raw_rel) (by close_fpcr0_exec)

private theorem arm64RawSimd_step_sound_fpDataProc1 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc1 ftype opcode rn rd) r inLocs outLocs timing s := by
  cases classify_fpDataProc1 hCls with
  | fmovS h1 h2 h3 h4 h5 | fmovD h1 h2 h3 h4 h5
  | fabsS h1 h2 h3 h4 h5 | fabsD h1 h2 h3 h4 h5
  | fnegS h1 h2 h3 h4 h5 | fnegD h1 h2 h3 h4 h5 =>
      subst h1 h2 h3 h4 h5
      exact step_sound_vreg hRun (by prove_raw_rel) rfl
  | fsqrtS h1 h2 h3 h4 h5 | fcvt32To64 h1 h2 h3 h4 h5 | fcvt64To32 h1 h2 h3 h4 h5 =>
      subst h1 h2 h3 h4 h5
      extract_tbl_timing hTbl; cases hTbl
      exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by close_fpcr0_exec)
  | frint32 h1 hHi hVal h4 h5 h6 =>
      subst h1 h4 h5 h6
      extract_tbl_ite hTbl hVal
      rcases frint_eval_conds hHi hVal with ⟨hc0, hc1, hc2, hc5, hc4, hc7, hcFr, _⟩
      apply step_sound_vreg_fpcr0 hRun hFpcr
      · prove_raw_rel; exact (ite_true_of hVal).trans (by rw [frint_opcode_eq hHi])
      · change (if _ then (_ : State) else _) = _
        simp only [hc0, hc1, hc2, hc5, hc4, hc7, hcFr, fpcr_zero_mask, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        unfold_vreg_rw
        rfl
  | frint64 h1 hHi hVal h4 h5 h6 =>
      subst h1 h4 h5 h6
      extract_tbl_ite hTbl hVal
      rcases frint_eval_conds hHi hVal with ⟨hc0, hc1, hc2, hc5, hc4, hc7, hcFr, _⟩
      apply step_sound_vreg_fpcr0 hRun hFpcr
      · prove_raw_rel; exact (ite_true_of hVal).trans (by rw [frint_opcode_eq hHi])
      · change (if _ then (_ : State) else _) = _
        simp only [hc0, hc1, hc2, hc5, hc4, hc7, hcFr, fpcr_zero_mask, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        unfold_vreg_rw
        rfl

private theorem arm64RawSimd_step_sound_fpDataProc2 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc2 ftype rm opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc2 ftype rm opcode rn rd) r inLocs outLocs timing s := by
  cases classify_fpDataProc2 hCls with
  | fmul32 h1 h2 h3 h4 h5 | fmul64 h1 h2 h3 h4 h5 | fadd64 h1 h2 h3 h4 h5 | fsub64 h1 h2 h3 h4 h5 =>
      subst h1 h2 h3 h4 h5
      extract_tbl_timing hTbl; cases hTbl
      exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by close_fpcr0_exec)
  | fp2Op hFt hVal h3 h4 h5 =>
      subst h3 h4 h5
      have hLe : opcode ≤ 0b1000#4 := of_decide_eq_true hVal
      extract_tbl_ite hTbl hVal
      rcases hFt with rfl | rfl <;>
        (apply step_sound_vreg_fpcr0 hRun hFpcr
         · prove_raw_rel <;> exact ite_true_of hVal
         · change (if (0#32 &&& ~~~fpcrRModeMask != 0#32) = true then (_ : State) else if opcode ≤ 0b1000#4 then _ else _) = _
           rw [ite_false_bool fpcr_zero_mask, ite_eq_left_of_eq_true _ _ (eq_true hLe)]
           unfold_vreg_rw
           rfl)

private theorem arm64RawSimd_step_sound_fpDataProc3 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool) (ra rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc3 ftype o1 rm o0 ra rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc3 ftype o1 rm o0 ra rn rd) r inLocs outLocs timing s := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
  extract_tbl_timing hTbl; cases hTbl
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by close_fpcr0_exec)

private theorem arm64RawSimd_step_sound_fpImm {r : RawId}
    {inLocs outLocs : List Arm64Loc} {timing : RawTiming}
    (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (hCls : arm64RawSimdClassify (.fpImm ftype imm8 rd) = some (r, inLocs, outLocs)) :
    Arm64RawSimdStepPost (.fpImm ftype imm8 rd) r inLocs outLocs timing s := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact step_sound_vreg hRun (by prove_raw_rel) rfl

private theorem arm64RawSimd_step_sound_fpCompare {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (ftype : BitVec 2) (rm : VReg) (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5)
    (hCls : arm64RawSimdClassify (.fpCompare ftype rm op rn opcode2) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpCompare ftype rm op rn opcode2) r inLocs outLocs timing s := by
  rcases ite_some_none_eq_some hCls with ⟨hCmp, hEq⟩
  rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc, or_assoc] using hCmp :
    (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ op = 0b00#2 ∧
    (opcode2 = 0b00000#5 ∨ opcode2 = 0b01000#5 ∨ opcode2 = 0b10000#5 ∨ opcode2 = 0b11000#5)) with
    ⟨hFt, rfl, hOp2⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
  rcases hFt with rfl | rfl <;>
    (extract_tbl_timing hTbl; cases hTbl;
     rcases hOp2 with rfl | rfl | rfl | rfl <;>
       exact step_sound_flags_fpcr0 hRun hFpcr
         (by apply arm64RawSimdRel_of_toRawId (by intro h; cases h)
             simp [readLoc_ofVReg]; rw_eval_key; rfl)
         (by close_fpcr0_exec))

private theorem arm64RawSimd_step_sound_fpCondCompare {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4)
    (hCls : arm64RawSimdClassify (.fpCondCompare ftype rm cond rn op nzcv) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpCondCompare ftype rm cond rn op nzcv) r inLocs outLocs timing s := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
  extract_tbl_timing hTbl; cases hTbl
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact step_sound_flags_fpcr0 hRun hFpcr
      (by apply arm64RawSimdRel_of_toRawId (by intro h; cases h)
          simp only [List.map, readLoc_ofVReg]; simp only [Arm64Loc.readLoc]
          rw_eval_key)
      (by close_fpcr0_exec)

private theorem arm64RawSimd_step_sound_fpFixedConv {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (scale : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpFixedConv sf ftype rmode opcode scale rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpFixedConv sf ftype rmode opcode scale rn rd) r inLocs outLocs timing s := by
  cases classify_fpFixedConv hCls with
  | toF32 hRn h1 hVal h3 hOp h5 h6 h7 | toF64 hRn h1 hVal h3 hOp h5 h6 h7 =>
      subst h1 h3 h5 h6 h7
      have hU := fpFixedConv_undef_false hVal
      extract_tbl_ite hTbl hVal
      rcases hOp with rfl | rfl <;> cases sf <;>
        (apply step_sound_vreg_fpcr0 hRun hFpcr
         · prove_raw_rel <;> exact ite_true_of hVal
         · change (if (! _ && decide (scale.toNat < 32)) = true then (_ : State) else if (0#32 &&& ~~~fpcrRModeMask != 0#32) = true then _ else _) = _
           rw [ite_false_bool hU, ite_false_bool fpcr_zero_mask]
           unfold_vreg_rw
           rfl)
  | toIntF32 hRd h1 hVal h3 hOp h5 h6 h7 | toIntF64 hRd h1 hVal h3 hOp h5 h6 h7 =>
      subst h1 h3 h5 h6 h7
      have hU := fpFixedConv_undef_false hVal
      extract_tbl_ite hTbl hVal
      rcases hOp with rfl | rfl <;> cases sf <;>
        (apply step_sound_gpr_fpcr0 hRun hFpcr
         · prove_raw_rel <;> exact ite_true_of hVal
         · change (if (! _ && decide (scale.toNat < 32)) = true then (_ : State) else if (0#32 &&& ~~~fpcrRModeMask != 0#32) = true then _ else _) = _
           rw [ite_false_bool hU, ite_false_bool fpcr_zero_mask]
           unfold_vreg_rw
           rfl)

private theorem simdPermute_sve_of_valid {q : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 3} {rn rd : VReg} (s : State) (hv : simdPermuteValid q size opcode = true) :
    (execInstPure (.simdPermute q size rm opcode rn rd) s).sve = s.sve.clearZHigh rd := by
  have hCases : ((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q)) = true ∨
      ((opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)) = true := by
    revert q size opcode hv; decide
  change (if ((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q)) = true then (_ : State)
    else if ((opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)) = true then (_ : State)
    else _).sve = _
  rcases hCases with h1 | h2
  · rw [ite_true_of h1]; rfl
  · by_cases h1 : ((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
        !(size == 0b11#2 && !q)) = true
    · rw [ite_true_of h1]; rfl
    · rw [ite_false_of h1, ite_true_of h2]; rfl

private theorem simdPermute_not_bad {q : Bool} {size : BitVec 2} {opcode : BitVec 3}
    (hv : simdPermuteValid q size opcode = true) :
    ((opcode == 0b000#3 || opcode == 0b100#3) || (size == 0b11#2 && !q)) = false := by
  revert q size opcode hv; decide

private theorem simdExt_not_bad {q : Bool} {imm4 : BitVec 4}
    (hv : simdExtValid q imm4 = true) : (!q && imm4.getLsbD 3) = false := by
  revert q imm4 hv; decide

private theorem simdDupScalar_ne0 {imm5 : BitVec 5}
    (hv : simdDupScalarValid imm5 = true) : (imm5.extractLsb' 0 4 == 0#4) = false := by
  revert imm5 hv; decide

private theorem cryptoSha512Reg3_eq3 {opcode : BitVec 2}
    (hr : cryptoSha512Reg3ReadsRd opcode = false) : opcode = 3#2 := by
  revert opcode hr; decide

private theorem evalCryptoSha512Reg3_3_vd (vd vn vm : BitVec 128) :
    evalCryptoSha512Reg3 3#2 vd vn vm = evalCryptoSha512Reg3 3#2 0#128 vn vm := by
  unfold evalCryptoSha512Reg3
  simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
    show (3#2 == 2#2) = false from rfl, Bool.false_eq_true, ↓reduceIte]

private theorem simdTblRegs_3 (rn : VReg) :
    simdTblRegs rn 3#2 =
      [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5),
       Arm64Loc.ofVReg (rn + 2#5), Arm64Loc.ofVReg (rn + 3#5)] := rfl

private theorem arm64RawSimd_step_sound_simdInsDup {r : RawId}
    {inLocs outLocs : List Arm64Loc} {timing : RawTiming}
    (s : State) (hRun : s.status = .Running)
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.simdInsDup q op imm5 imm4 rn rd) = some (r, inLocs, outLocs)) :
    Arm64RawSimdStepPost (.simdInsDup q op imm5 imm4 rn rd) r inLocs outLocs timing s := by
  rw [classify_simdInsDup_eq] at hCls
  cases hkd : simdInsDupKind? q op imm5 imm4 with
  | none =>
      rw [hkd] at hCls; exact none_eq_some_elim hCls
  | some kd =>
      rw [hkd] at hCls
      rcases simdInsDupKind?_cases hkd with ⟨hNE0, hspec⟩
      cases kd with
      | dupGpr =>
          rcases dite_none_eq_some hCls with ⟨hRn, hCls⟩
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl, hq64⟩
          apply step_sound_vreg hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then _ else _) = _
            simp only [simdInsDupEsize] at hq64
            simp only [hNE0, hq64, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              beq_self_eq_true]; rfl
      | dupElem =>
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl, hq64⟩
          apply step_sound_vreg hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then _ else _) = _
            simp only [simdInsDupEsize] at hq64
            simp only [hNE0, hq64, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              beq_self_eq_true, show (0b0000#4 == 0b0001#4) = false from rfl, Bool.false_and]; rfl
      | insGpr =>
          rcases dite_none_eq_some hCls with ⟨hRn, hCls⟩
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl, rfl⟩
          apply step_sound_vreg hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then _ else _) = _
            simp only [hNE0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              beq_self_eq_true, show (0b0011#4 == 0b0001#4) = false from rfl,
              show (0b0011#4 == 0b0000#4) = false from rfl, Bool.false_and]; rfl
      | umov =>
          rcases dite_none_eq_some hCls with ⟨hRd, hCls⟩
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl, hcond⟩
          apply step_sound_gpr hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then (_ : State)
              else if (!false && (0b0111#4 == 0b0001#4) && !(simdInsDupEsize imm5 == 64 && !q)) = true then _
              else if (!false && (0b0111#4 == 0b0000#4) && !(simdInsDupEsize imm5 == 64 && !q)) = true then _
              else if (q && !false && (0b0111#4 == 0b0011#4)) = true then _
              else if (!false && (0b0111#4 == 0b0111#4) && ((q && simdInsDupEsize imm5 == 64) || (!q && decide (simdInsDupEsize imm5 < 64)))) = true then
                (s.writeReg (if q then .W64 else .W32) (Reg.fromZRBits rd)
                  ((getSimdLane (s.readVReg128 rn) (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64)).advancePC
              else _) = _
            simp only [hNE0, hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              beq_self_eq_true, show (0b0111#4 == 0b0001#4) = false from rfl,
              show (0b0111#4 == 0b0000#4) = false from rfl,
              show (0b0111#4 == 0b0011#4) = false from rfl, Bool.false_and, Bool.and_false]
            cases q <;> rfl
      | smov =>
          rcases dite_none_eq_some hCls with ⟨hRd, hCls⟩
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl, hcond⟩
          apply step_sound_gpr hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then (_ : State)
              else if (!false && (0b0101#4 == 0b0001#4) && !(simdInsDupEsize imm5 == 64 && !q)) = true then _
              else if (!false && (0b0101#4 == 0b0000#4) && !(simdInsDupEsize imm5 == 64 && !q)) = true then _
              else if (q && !false && (0b0101#4 == 0b0011#4)) = true then _
              else if (!false && (0b0101#4 == 0b0111#4) && ((q && simdInsDupEsize imm5 == 64) || (!q && decide (simdInsDupEsize imm5 < 64)))) = true then _
              else if (!false && (0b0101#4 == 0b0101#4) && ((q && decide (simdInsDupEsize imm5 < 64)) || (!q && decide (simdInsDupEsize imm5 < 32)))) = true then
                (s.writeReg (if q then .W64 else .W32) (Reg.fromZRBits rd)
                  (let elem := (getSimdLane (s.readVReg128 rn) (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
                   if elem.getLsbD (simdInsDupEsize imm5 - 1) then
                     elem ||| ~~~((1#64 <<< simdInsDupEsize imm5) - 1#64)
                   else elem)).advancePC
              else _) = _
            simp only [hNE0, hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              beq_self_eq_true, show (0b0101#4 == 0b0001#4) = false from rfl,
              show (0b0101#4 == 0b0000#4) = false from rfl,
              show (0b0101#4 == 0b0011#4) = false from rfl,
              show (0b0101#4 == 0b0111#4) = false from rfl, Bool.false_and, Bool.and_false]
            cases q <;> rfl
      | insElem =>
          rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
          rcases hspec with ⟨rfl, rfl⟩
          apply step_sound_vreg hRun
          · prove_raw_rel; rw [hkd]
          · change (if (imm5.extractLsb' 0 4 == 0#4) = true then _ else _) = _
            simp only [hNE0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and,
              Bool.and_true]; rfl

/-- Single-step architectural soundness of every classified `Arm64RawSimd` island:
    `execInstPure insn s` never faults, advances `pc` by 4, preserves `dit` (and `fpsr` whenever
    `timing = .ditSafe`), and writes the exact outputs related by `arm64RawSimdRel`. -/
public theorem arm64RawSimd_step_sound {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys))
    (hcpu : AtomSep.instrSupportedBy s.cpu insn = true := by rfl) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s (outLocs.zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s (outLocs.zip outs)).advancePC) := by
  cases insn <;> try exact none_eq_some_elim hCls
  case fmovGprVec sf ftype rmode opcode rn rd =>
      exact arm64RawSimd_step_sound_fmovGprVec s hRun hFpcr sf ftype rmode opcode rn rd hCls hTbl
  case fpDataProc1 ftype opcode rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc1 s hRun hFpcr ftype opcode rn rd hCls hTbl
  case fpDataProc2 ftype rm opcode rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc2 s hRun hFpcr ftype rm opcode rn rd hCls hTbl
  case fpDataProc3 ftype o1 rm o0 ra rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc3 s hRun hFpcr ftype o1 rm o0 ra rn rd hCls hTbl
  case fpImm ftype imm8 rd =>
      exact arm64RawSimd_step_sound_fpImm s hRun ftype imm8 rd hCls
  case fpCompare ftype rm op rn opcode2 =>
      exact arm64RawSimd_step_sound_fpCompare s hRun hFpcr ftype rm op rn opcode2 hCls hTbl
  case fpCondCompare ftype rm cond rn op nzcv =>
      exact arm64RawSimd_step_sound_fpCondCompare s hRun hFpcr ftype rm cond rn op nzcv hCls hTbl
  case fpFixedConv sf ftype rmode opcode scale rn rd =>
      exact arm64RawSimd_step_sound_fpFixedConv s hRun hFpcr sf ftype rmode opcode scale rn rd hCls hTbl
  case simdFabdScalar is64 rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      cases is64 <;>
        (extract_tbl_timing hTbl; cases hTbl;
         exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by unfold_vreg_rw; rfl))
  case simdIntToFpScalar unsigned is64 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      extract_tbl_timing hTbl; cases hTbl
      cases is64 <;> exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by unfold_vreg_rw; rfl)
  case simdFpToIntScalar unsigned is64 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      extract_tbl_timing hTbl; cases hTbl
      cases is64 <;> exact step_sound_vreg_fpcr0 hRun hFpcr (by prove_raw_rel) (by unfold_vreg_rw; rfl)
  case simdThreeSame q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      extract_tbl_ite hTbl hv
      rcases simdThreeSame_step_aux (rm := rm) (rn := rn) (rd := rd) s hv with
        ⟨res, heval, hditExec, hproj, hpc, hst, hdit⟩
      have hne22Of : arm64RawSimdPreservesFpsr (SimdRawKey.threeSame q u size opcode).toRawId = true →
          (opcode != 0b10110#5) = true := fun hF => by
        change (match SimdRawKey.ofRawId? _ with
          | some (.threeSame _ _ _ opc) => opc != 0b10110#5 | _ => true) = true at hF
        rw [SimdRawKey.ofRawId?_toRawId] at hF; exact hF
      have hPack : ∀ (ins' : List Arm64Loc),
          arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId
            (ins'.map (Arm64Loc.readLoc s)) [.v128 res] →
          Arm64RawSimdStepPost (.simdThreeSame q u size rm opcode rn rd)
            (SimdRawKey.threeSame q u size opcode).toRawId ins' [Arm64Loc.ofVReg rd]
            (simdThreeSameTiming size opcode) s := fun ins' hRel =>
        ⟨[.v128 res], hRel,
          by rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hproj,
          hpc, hst.trans hRun, hdit,
          fun hT hF => by rw [hditExec hT (hne22Of hF)]; rfl,
          fun hT hF => by rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hditExec hT (hne22Of hF)⟩
      cases hr : simdThreeSameReadsRd u size opcode with
      | true =>
          simp only [hr, ↓reduceIte] at heval; simp only [↓reduceIte]
          apply hPack; prove_raw_rel
          rw [ite_true_of hv, ite_true_of hr]
          exact congrArg (Option.map fun v => [Val.v128 v]) heval
      | false =>
          simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval; simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : (opcode == 0b00101#5) with
          | true =>
              simp only [↓reduceIte]
              apply hPack; prove_raw_rel
              rw [ite_true_of hv, ite_false_bool hr, ite_true_of h5]
              exact congrArg (Option.map fun v => [Val.v128 v]) heval
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply hPack; prove_raw_rel
              rw [ite_true_of hv, ite_false_bool hr, ite_false_bool h5]
              exact congrArg (Option.map fun v => [Val.v128 v]) heval
  case simdTwoRegMisc q u size opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      rcases simdTwoRegMisc_step_aux (rn := rn) (rd := rd) s hv with ⟨res, heval, hexec⟩
      cases hr : simdTwoRegMiscReadsRd q opcode with
      | true =>
          simp only [hr, ↓reduceIte] at heval; simp only [↓reduceIte]
          exact step_sound_vreg hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_true_of hr]
                exact congrArg (Option.map fun v => [Val.v128 v]) heval) hexec
      | false =>
          simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval; simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_sound_vreg hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_false_bool hr]
                exact congrArg (Option.map fun v => [Val.v128 v]) heval) hexec
  case simdAcrossLanes q u size opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      rcases simdAcrossLanes_step_aux (rn := rn) (rd := rd) s hv with ⟨res, heval, hexec⟩
      exact step_sound_vreg hRun
        (by prove_raw_rel; rw [ite_true_of hv]
            exact congrArg (Option.map fun v => [Val.v128 v]) heval) hexec
  case simdPermute q size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hbad := simdPermute_not_bad hv
      have hEvalP : AtomSep.evalSimdPermutePure? s.pc q size rm opcode rn rd
          (AtomSep.MachineRegs.ofState s) =
          some (s.pc + 4#64, (AtomSep.MachineRegs.ofState s).writeVReg128 rd
            (AtomSep.evalSimdPermuteVal q size opcode (s.readVReg128 rn) (s.readVReg128 rm))) := by
        simp only [AtomSep.evalSimdPermutePure?, hbad, Bool.false_eq_true, ↓reduceIte, readVReg128_ofState]
      have hexec : execInstPure (.simdPermute q size rm opcode rn rd) s =
          (s.writeVReg128 rd
            (AtomSep.evalSimdPermuteVal q size opcode (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
        rw [AtomSep.evalSimdPermutePure?_sound rfl hEvalP, simdPermute_sve_of_valid s hv,
          applyToState_writeVReg128_advancePC]
      exact step_sound_vreg hRun (by prove_raw_rel; exact ite_true_of hv) hexec
  case simdExt q rm imm4 rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hbad := simdExt_not_bad hv
      apply step_sound_vreg hRun
      · prove_raw_rel; exact ite_true_of hv
      · change (if (!q && imm4.getLsbD 3) = true then _ else _) = _
        rw [ite_false_bool hbad]
        cases q <;> rfl
  case simdAddpScalar rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      exact step_sound_vreg hRun (by prove_raw_rel) rfl
  case simdTbl q rm len isTbx rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have hEvalT := AtomSep.evalSimdTblPure?_sound (s := s) (pc := s.pc)
        (q := q) (rm := rm) (len := len) (isTbx := isTbx) (rn := rn) (rd := rd)
        rfl (by rfl : AtomSep.evalSimdTblPure? s.pc q rm len isTbx rn rd
          (AtomSep.MachineRegs.ofState s) = _)
      have hSveT : (execInstPure (.simdTbl q rm len isTbx rn rd) s).sve = s.sve.clearZHigh rd := rfl
      cases isTbx <;> induction len using bv2_elim <;>
        (rw [hSveT, applyToState_writeVReg128_advancePC] at hEvalT;
         simp only [readVReg128_ofState] at hEvalT;
         simp at hEvalT;
         exact step_sound_vreg hRun
           (by apply arm64RawSimdRel_of_toRawId (by intro h; cases h)
               try rw [simdTblRegs_3]
               simp only [simdTblRegs, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append, List.map, readLoc_ofVReg]
               rw [eval_tbl]; rfl)
           hEvalT)
  case simdInsDup q op imm5 imm4 rn rd =>
      exact arm64RawSimd_step_sound_simdInsDup s hRun q op imm5 imm4 rn rd hCls
  case simdImmShift q op immh immb opc rn rd =>
      rcases ite_some_eq_some hCls with ⟨hv, hEq⟩ | hCls
      · rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
        rcases simdImmShift_step_aux (immb := immb) (rn := rn) (rd := rd) s hv with ⟨res, heval, hexec⟩
        cases hr : simdImmShiftReadsRd q op opc with
        | true =>
            simp only [hr, ↓reduceIte] at heval; simp only [↓reduceIte]
            exact step_sound_vreg hRun
              (by prove_raw_rel; rw [ite_true_of hv, ite_true_of hr]
                  exact congrArg (Option.map fun v => [Val.v128 v]) heval) hexec
        | false =>
            simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval; simp only [Bool.false_eq_true, ↓reduceIte]
            exact step_sound_vreg hRun
              (by prove_raw_rel; rw [ite_true_of hv, ite_false_bool hr]
                  exact congrArg (Option.map fun v => [Val.v128 v]) heval) hexec
      · rcases ite_some_none_eq_some hCls with ⟨hrmw, hEq⟩
        rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using hrmw :
          (immh = 0#4 ∧ opc.getLsbD 0 = false) ∧ simdModImmRmwValid (opc.extractLsb' 1 4) = true) with
          ⟨⟨rfl, ho2⟩, hv⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
        exact step_sound_vreg hRun (by prove_raw_rel; exact ite_true_of hv) (simdModImmRmw_step_aux s ho2 hv)
  case simdDupScalar imm5 rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      have h0f := simdDupScalar_ne0 hv
      exact step_sound_vreg (res := evalSimdDupScalar imm5 (s.readVReg128 rn)) hRun
        (by prove_raw_rel; exact ite_true_of hv)
        (by change (if (imm5.extractLsb' 0 4 == 0#4) = true then _ else _) = _; rw [ite_false_bool h0f])
  case cryptoSha2Reg opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      rcases cryptoSha2Reg_step_aux hv (s.readVReg128 rd) (s.readVReg128 rn) with ⟨res, heval, hexec⟩
      have hExec : execInstPure (.cryptoSha2Reg opcode rn rd) s = (s.writeVReg128 rd res).advancePC := by
        rw [execInstPure_cryptoSha2Reg opcode rn rd s hcpu, hexec]; rfl
      cases hr : cryptoSha2RegReadsRd opcode with
      | true =>
          simp only [hr, ↓reduceIte] at heval; simp only [↓reduceIte]
          exact step_sound_vreg hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_true_of hr]
                exact congrArg (fun e => e.toOption.map fun v => [Val.v128 v]) heval) hExec
      | false =>
          simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval; simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_sound_vreg hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_false_bool hr]
                exact congrArg (fun e => e.toOption.map fun v => [Val.v128 v]) heval) hExec
  case cryptoSha3Reg opcode rm rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      rcases cryptoSha3Reg_step_aux hv (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) with ⟨res, hexec⟩
      exact step_sound_vreg (res := res) hRun
        (by prove_raw_rel; rw [ite_true_of hv]
            change (evalCryptoSha3Reg _ _ _ _).toOption.map _ = _; rw [hexec]; rfl)
        (by rw [execInstPure_cryptoSha3Reg opcode rm rn rd s hcpu, hexec]; rfl)
  case cryptoSha512Reg2 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      exact step_sound_vreg hRun (by prove_raw_rel) (execInstPure_cryptoSha512Reg2 rn rd s hcpu)
  case cryptoSha512Reg3 opcode rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      cases hr : cryptoSha512Reg3ReadsRd opcode with
      | true =>
          simp only [↓reduceIte]
          exact step_sound_vreg hRun (by prove_raw_rel; exact ite_true_of hr)
            (execInstPure_cryptoSha512Reg3 opcode rm rn rd s hcpu)
      | false =>
          have h3 := cryptoSha512Reg3_eq3 hr
          subst h3
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_sound_vreg (res := evalCryptoSha512Reg3 3#2 0#128 (s.readVReg128 rn) (s.readVReg128 rm)) hRun
            (by prove_raw_rel)
            (by rw [execInstPure_cryptoSha512Reg3 3#2 rm rn rd s hcpu, evalCryptoSha512Reg3_3_vd])
  case simdThreeDiff q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, rfl⟩
      cases hr : simdThreeDiffReadsRd q opcode with
      | true =>
          simp only [↓reduceIte]
          exact step_sound_vreg
            (res := evalSimdThreeDiff q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm)) hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_true_of hr])
            (by change (if !validSimdThreeDiff size opcode = true then _ else _) = _; rw [hv]; rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_sound_vreg
            (res := evalSimdThreeDiff q u size opcode 0#128 (s.readVReg128 rn) (s.readVReg128 rm)) hRun
            (by prove_raw_rel; rw [ite_true_of hv, ite_false_bool hr])
            (by change (if !validSimdThreeDiff size opcode = true then _ else _) = _
                rw [hv, evalSimdThreeDiff_ignore_vd hr]; rfl)

private theorem cryptoSha2RegValid_cases {opcode : BitVec 5} (hv : cryptoSha2RegValid opcode = true) :
    opcode = 0#5 ∨ opcode = 1#5 ∨ opcode = 2#5 := by
  revert hv; revert opcode; decide

private theorem cryptoSha3RegValid_cases {opcode : BitVec 3} (hv : cryptoSha3RegValid opcode = true) :
    opcode = 0#3 ∨ opcode = 1#3 ∨ opcode = 2#3 ∨ opcode = 3#3 ∨ opcode = 5#3 ∨ opcode = 6#3 := by
  revert hv; revert opcode; decide

private theorem bv2_cases (opcode : BitVec 2) :
    opcode = 0#2 ∨ opcode = 1#2 ∨ opcode = 2#2 ∨ opcode = 3#2 := by
  revert opcode; decide

private theorem simdThreeSame_not3q_of_sz12 {q : Bool} {size : BitVec 2}
    (hsz12 : (size == 0b01#2 || size == 0b10#2) = true) : (size == 0b11#2 && !q) = false := by
  revert q size hsz12; decide

private theorem validSimdThreeDiff_not_bad {size : BitVec 2} {opcode : BitVec 4}
    (hv : validSimdThreeDiff size opcode = true) :
    (size == 3#2 || opcode == 9#4 || opcode == 11#4 ||
      opcode == 13#4 || opcode == 14#4 || opcode == 15#4) = false := by
  revert hv; revert size opcode; decide

private theorem liftSimdSatResult?_of_ok {rb : AtomSep.MachineRegs} {rd : VReg}
    {r : Except String (BitVec 128)} {v : BitVec 128} (hr : r = .ok v)
    (sat : Option (BitVec 32)) :
    ∃ rb', ∀ pc : BitVec 64,
      AtomSep.liftSimdSatResult? pc rb rd r sat = some (pc + 4#64, rb') := by
  rw [hr]; exact liftSimdSatResult?_ok rb rd v sat

private abbrev Arm64RawSimdEvalPurePost (insn : Instr)
    (timing : RawTiming) (rb : AtomSep.MachineRegs) : Prop :=
  (∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
  (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
  AtomSep.Effects.isZeroMemNoSvc insn = true ∧
  (timing = .ditSafe → ∀ (s s' : _root_.Arm64.State),
    AtomSep.instrSupportedBy s.cpu insn = true → instEffectsBase s s' insn = []) ∧
  isDitCovered insn = (timing == .ditSafe)

private theorem arm64RawSimd_evalPure_props_fmovGprVec
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fmovGprVec sf ftype rmode opcode rn rd) timing rb := by
  cases classify_fmovGprVec hCls with
  | wFromS hRd h1 h2 h3 h4 h5 _ _ | xFromD hRd h1 h2 h3 h4 h5 _ _ | xFromVD1 hRd h1 h2 h3 h4 h5 _ _
  | sFromW hRd h1 h2 h3 h4 h5 _ _ | dFromX hRd h1 h2 h3 h4 h5 _ _ | vd1FromX hRd h1 h2 h3 h4 h5 _ _
  | ucvtfF32U32 hRd h1 h2 h3 h4 h5 _ _ | ucvtfF32U64 hRd h1 h2 h3 h4 h5 _ _
  | ucvtfF64U32 hRd h1 h2 h3 h4 h5 _ _ | ucvtfF64U64 hRd h1 h2 h3 h4 h5 _ _
  | scvtfF32S32 hRd h1 h2 h3 h4 h5 _ _ | scvtfF32S64 hRd h1 h2 h3 h4 h5 _ _
  | scvtfF64S32 hRd h1 h2 h3 h4 h5 _ _ | scvtfF64S64 hRd h1 h2 h3 h4 h5 _ _ =>
      subst h1 h2 h3 h4 h5
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fmovGprVec_dit _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  | zero32 h0 h1 h2 h3 h4 h5 _ _ | zero64 h0 h1 h2 h3 h4 h5 _ _ | vd1Zero h0 h1 h2 h3 h4 h5 _ _ =>
      subst h0 h1 h2 h3 h4 h5
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fmovGprVec_dit _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  | fcvtIntF32 hRd hOp h2 h3 _ _ | fcvtIntF64 hRd hOp h2 h3 _ _ =>
      subst h2 h3
      extract_tbl_timing hTbl; cases hTbl
      rcases hOp with rfl | rfl <;> cases sf <;>
        exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fmovGprVec_dit _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  | fcvta hRd h1 hOp hFt h4 _ _ =>
      subst h1 h4
      extract_tbl_timing hTbl; cases hTbl
      rcases hFt with rfl | rfl <;> rcases hOp with rfl | rfl <;> cases sf <;>
        exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fmovGprVec_dit _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_fpDataProc1
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpDataProc1 ftype opcode rn rd) timing rb := by
  cases classify_fpDataProc1 hCls with
  | fmovS h1 h2 h3 _ _ | fmovD h1 h2 h3 _ _
  | fabsS h1 h2 h3 _ _ | fabsD h1 h2 h3 _ _
  | fnegS h1 h2 h3 _ _ | fnegD h1 h2 h3 _ _
  | fsqrtS h1 h2 h3 _ _ | fcvt32To64 h1 h2 h3 _ _ | fcvt64To32 h1 h2 h3 _ _ =>
      subst h1 h2 h3
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpDataProc1_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  | frint32 h1 hHi hVal h4 _ _ =>
      subst h1 h4
      extract_tbl_ite hTbl hVal
      rcases frint_eval_conds hHi hVal with ⟨hc0, hc1, hc2, hc5, hc4, hc7, _, hcFrP⟩
      refine ⟨⟨(rb.writeVReg32 rd (evalFp1Op32 opcode (rb.readVReg32 rn))).orFpsr
          (evalFp1OpFlags32 opcode (rb.readVReg32 rn)), fun pc => ?_⟩,
        execInstPure_fpDataProc1_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩
      rw [evalPureInstr?_fpDataProc1]
      simp only [AtomSep.evalFpDataProc1Pure?, hc0, hc1, hc2, hc5, hc4, hc7, hcFrP, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]; rfl
  | frint64 h1 hHi hVal h4 _ _ =>
      subst h1 h4
      extract_tbl_ite hTbl hVal
      rcases frint_eval_conds hHi hVal with ⟨hc0, hc1, hc2, hc5, hc4, hc7, _, hcFrP⟩
      refine ⟨⟨(rb.writeVReg64 rd (evalFp1Op64 opcode (rb.readVReg64 rn))).orFpsr
          (evalFp1OpFlags64 opcode (rb.readVReg64 rn)), fun pc => ?_⟩,
        execInstPure_fpDataProc1_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩
      rw [evalPureInstr?_fpDataProc1]
      simp only [AtomSep.evalFpDataProc1Pure?, hc0, hc1, hc2, hc5, hc4, hc7, hcFrP, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]; rfl

private theorem arm64RawSimd_evalPure_props_fpDataProc2
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc2 ftype rm opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpDataProc2 ftype rm opcode rn rd) timing rb := by
  cases classify_fpDataProc2 hCls with
  | fmul32 h1 h2 h3 _ _ | fmul64 h1 h2 h3 _ _ | fadd64 h1 h2 h3 _ _ | fsub64 h1 h2 h3 _ _ =>
      subst h1 h2 h3
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpDataProc2_dit _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  | fp2Op hFt hVal h3 _ _ =>
      subst h3
      have hLe : opcode ≤ 0b1000#4 := of_decide_eq_true hVal
      extract_tbl_ite hTbl hVal
      rcases hFt with rfl | rfl <;>
        exact ⟨⟨_, fun pc => by
            rw [evalPureInstr?_fpDataProc2]
            change (if opcode ≤ 0b1000#4 then _ else _) = some _
            rw [ite_eq_left_of_eq_true _ _ (eq_true hLe)]; rfl⟩,
          execInstPure_fpDataProc2_dit _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_fpDataProc3
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool) (ra rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc3 ftype o1 rm o0 ra rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpDataProc3 ftype o1 rm o0 ra rn rd) timing rb := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, _⟩
  extract_tbl_timing hTbl; cases hTbl
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpDataProc3_dit _ _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_fpImm
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (hCls : arm64RawSimdClassify (.fpImm ftype imm8 rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpImm ftype imm8 rd) timing rb := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, _⟩
  extract_tbl_timing hTbl; cases hTbl
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpImm_dit _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_fpCompare
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5)
    (hCls : arm64RawSimdClassify (.fpCompare ftype rm op rn opcode2) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpCompare ftype rm op rn opcode2) timing rb := by
  rcases ite_some_none_eq_some hCls with ⟨hCmp, hEq⟩
  rcases (by simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc, or_assoc] using hCmp :
    (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ op = 0b00#2 ∧
    (opcode2 = 0b00000#5 ∨ opcode2 = 0b01000#5 ∨ opcode2 = 0b10000#5 ∨ opcode2 = 0b11000#5)) with
    ⟨hFt, rfl, hOp2⟩
  rcases Prod.mk.inj hEq with ⟨rfl, _⟩
  rcases hFt with rfl | rfl <;>
    (extract_tbl_timing hTbl; cases hTbl;
     rcases hOp2 with rfl | rfl | rfl | rfl <;>
       exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpCompare_dit _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩)

private theorem arm64RawSimd_evalPure_props_fpCondCompare
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4)
    (hCls : arm64RawSimdClassify (.fpCondCompare ftype rm cond rn op nzcv) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpCondCompare ftype rm cond rn op nzcv) timing rb := by
  rcases ite_some_none_eq_some hCls with ⟨hFt, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, _⟩
  extract_tbl_timing hTbl; cases hTbl
  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hFt : ftype = 0b00#2 ∨ ftype = 0b01#2) with rfl | rfl <;>
    exact ⟨⟨_, fun _ => rfl⟩, execInstPure_fpCondCompare_dit _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_fpFixedConv
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (scale : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpFixedConv sf ftype rmode opcode scale rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost (.fpFixedConv sf ftype rmode opcode scale rn rd) timing rb := by
  cases classify_fpFixedConv hCls with
  | toF32 _ h1 hVal h3 hOp h5 _ _ | toF64 _ h1 hVal h3 hOp h5 _ _
  | toIntF32 _ h1 hVal h3 hOp h5 _ _ | toIntF64 _ h1 hVal h3 hOp h5 _ _ =>
      subst h1 h3 h5
      have hPureOk := fpFixedConv_pure_ok hVal
      extract_tbl_ite hTbl hVal
      rcases hOp with rfl | rfl <;> cases sf <;>
        exact ⟨⟨_, fun pc => by
            rw [evalPureInstr?_fpFixedConv]
            change (if (! _ && !scale.getLsbD 5) = true then none else _) = some _
            rw [ite_false_bool hPureOk]; rfl⟩,
          execInstPure_fpFixedConv_dit _ _ _ _ _ _ _, rfl, (fun h => by cases h), rfl⟩

private theorem arm64RawSimd_evalPure_props_pc_indep {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost insn timing rb := by
  cases insn <;> try exact none_eq_some_elim hCls
  case fmovGprVec sf ftype rmode opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fmovGprVec rb sf ftype rmode opcode rn rd hCls hTbl
  case fpDataProc1 ftype opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc1 rb ftype opcode rn rd hCls hTbl
  case fpDataProc2 ftype rm opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc2 rb ftype rm opcode rn rd hCls hTbl
  case fpDataProc3 ftype o1 rm o0 ra rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc3 rb ftype o1 rm o0 ra rn rd hCls hTbl
  case fpImm ftype imm8 rd =>
      exact arm64RawSimd_evalPure_props_fpImm rb ftype imm8 rd hCls hTbl
  case fpCompare ftype rm op rn opcode2 =>
      exact arm64RawSimd_evalPure_props_fpCompare rb ftype rm op rn opcode2 hCls hTbl
  case fpCondCompare ftype rm cond rn op nzcv =>
      exact arm64RawSimd_evalPure_props_fpCondCompare rb ftype rm cond rn op nzcv hCls hTbl
  case fpFixedConv sf ftype rmode opcode scale rn rd =>
      exact arm64RawSimd_evalPure_props_fpFixedConv rb sf ftype rmode opcode scale rn rd hCls hTbl
  case simdFabdScalar is64 rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      cases is64 <;>
        (extract_tbl_timing hTbl; cases hTbl;
         exact ⟨⟨_, fun _ => rfl⟩, execInstPure_simdFabdScalar_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩)
  case simdIntToFpScalar unsigned is64 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      cases is64 <;>
        exact ⟨⟨_, fun _ => rfl⟩, execInstPure_simdIntToFpScalar_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  case simdFpToIntScalar unsigned is64 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      cases is64 <;>
        exact ⟨⟨_, fun _ => rfl⟩, execInstPure_simdFpToIntScalar_dit _ _ _ _, rfl, (fun h => by cases h), rfl⟩
  case simdThreeSame q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hDitEq : isDitCovered (.simdThreeSame q u size rm opcode rn rd) =
          (simdThreeSameTiming size opcode == .ditSafe) :=
        simdThreeSame_valid_dit_eq q u size opcode hv
      have hDitPres : ∀ st : _root_.Arm64.State,
          (execInstPure (.simdThreeSame q u size rm opcode rn rd) st).dit = st.dit :=
        fun st => by rcases simdThreeSame_step_aux st hv with ⟨_, _, _, _, _, _, hdit⟩; exact hdit
      have hEval : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc
          (.simdThreeSame q u size rm opcode rn rd) rb = some (pc + 4#64, rb') := by
        rcases simdThreeSameValid_opcodes q u size opcode hv with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (cases q <;> cases u <;> induction size using bv2_elim <;> first | exact ⟨_, fun _ => rfl⟩ | cases hv)
      refine ⟨hEval, hDitPres, rfl,
        fun hT _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
          (by rw [isCtPureNoEff_simdThreeSame, hDitEq, hT]; rfl), hDitEq⟩
  case simdTwoRegMisc q u size opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hDitEq : isDitCovered (.simdTwoRegMisc q u size opcode rn rd) =
          (simdTwoRegMiscTiming size opcode == .ditSafe) :=
        simdTwoRegMisc_valid_dit_eq q u size opcode hv
      have hEval : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc
          (.simdTwoRegMisc q u size opcode rn rd) rb = some (pc + 4#64, rb') := by
        rcases simdTwoRegMiscValid_opcodes q u size opcode hv with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (cases q <;> cases u <;> induction size using bv2_elim <;> first | exact ⟨_, fun _ => rfl⟩ | cases hv)
      refine ⟨hEval, fun st => ?_, rfl,
        fun hT _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
          (by rw [isCtPureNoEff_simdTwoRegMisc, hDitEq, hT]; rfl), hDitEq⟩
      rcases simdTwoRegMisc_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
  case simdAcrossLanes q u size opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hEval : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc
          (.simdAcrossLanes q u size opcode rn rd) rb = some (pc + 4#64, rb') := by
        rcases simdAcrossLanesValid_opcodes q u size opcode hv with rfl | rfl | rfl | rfl <;>
          (cases q <;> cases u <;> induction size using bv2_elim <;> first | exact ⟨_, fun _ => rfl⟩ | cases hv)
      have hDitCov : isDitCovered (.simdAcrossLanes q u size opcode rn rd) = true :=
        simdAcrossLanes_valid_dit q u size opcode hv
      refine ⟨hEval, fun st => ?_, rfl,
        fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff (by
          show (isDitCovered (.simdAcrossLanes q u size opcode rn rd) && true) = true
          rw [hDitCov]; rfl),
        hDitCov⟩
      rcases simdAcrossLanes_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
  case simdPermute q size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hbad := simdPermute_not_bad hv
      have hDitCov : isDitCovered (.simdPermute q size rm opcode rn rd) = true :=
        simdPermute_valid_dit q size opcode hv
      refine ⟨⟨_, fun pc => by
          rw [evalPureInstr?_simdPermute]
          simp only [AtomSep.evalSimdPermutePure?, hbad, Bool.false_eq_true, ↓reduceIte]; rfl⟩,
        fun st => ?_, rfl,
        fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff (by
          show (isDitCovered (.simdPermute q size rm opcode rn rd) && true) = true
          rw [hDitCov]; rfl),
        hDitCov⟩
      have hEvalP : AtomSep.evalSimdPermutePure? st.pc q size rm opcode rn rd
          (AtomSep.MachineRegs.ofState st) =
          some (st.pc + 4#64, (AtomSep.MachineRegs.ofState st).writeVReg128 rd
            (AtomSep.evalSimdPermuteVal q size opcode (st.readVReg128 rn) (st.readVReg128 rm))) := by
        simp only [AtomSep.evalSimdPermutePure?, hbad, Bool.false_eq_true, ↓reduceIte, readVReg128_ofState]
      rw [AtomSep.evalSimdPermutePure?_sound rfl hEvalP]; rfl
  case simdExt q rm imm4 rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hbad := simdExt_not_bad hv
      have hDitCov : isDitCovered (.simdExt q rm imm4 rn rd) = true := simdExt_valid_dit q imm4 hv
      refine ⟨?_, execInstPure_simdExt_dit q rm imm4 rn rd, rfl,
        fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
          (by show (isDitCovered (.simdExt q rm imm4 rn rd) && true) = true; rw [hDitCov]; rfl),
        hDitCov⟩
      cases q
      · exact ⟨_, fun pc => by rw [evalPureInstr?_simdExt]; simp only [AtomSep.evalSimdExtPure?, hbad]; simp; rfl⟩
      · exact ⟨_, fun pc => by rw [evalPureInstr?_simdExt]; simp only [AtomSep.evalSimdExtPure?]; simp; rfl⟩
  case simdAddpScalar rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, fun _ => rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  case simdTbl q rm len isTbx rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, fun _ => rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  case simdInsDup q op imm5 imm4 rn rd =>
      rw [classify_simdInsDup_eq] at hCls
      cases hkd : simdInsDupKind? q op imm5 imm4 with
      | none =>
          rw [hkd] at hCls; exact none_eq_some_elim hCls
      | some kd =>
          rw [hkd] at hCls
          have hDitCov : isDitCovered (.simdInsDup q op imm5 imm4 rn rd) = true :=
            simdInsDup_valid_dit q op imm5 imm4 (by rw [hkd]; rfl)
          rcases simdInsDup_evalPure_aux (rn := rn) (rd := rd) rb hkd with ⟨hEval, hDit⟩
          have hFinish : r = (SimdRawKey.insDup q op imm5 imm4).toRawId →
              Arm64RawSimdEvalPurePost (.simdInsDup q op imm5 imm4 rn rd) timing rb := by
            rintro rfl
            rw [arm64RawSimdTable_insDup hkd] at hTbl
            cases kd <;> (cases hTbl; exact ⟨hEval, hDit, rfl,
              fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
                (by show (isDitCovered (.simdInsDup q op imm5 imm4 rn rd) && true) = true; rw [hDitCov]; rfl),
              hDitCov⟩)
          cases kd with
          | dupGpr | insGpr | umov | smov =>
              rcases dite_none_eq_some hCls with ⟨_, hCls⟩
              exact hFinish (Prod.mk.inj (Option.some.inj hCls)).1.symm
          | dupElem | insElem =>
              exact hFinish (Prod.mk.inj (Option.some.inj hCls)).1.symm
  case simdImmShift q op immh immb opc rn rd =>
      rcases ite_some_eq_some hCls with ⟨hv, hEq⟩ | hCls
      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        extract_tbl_ite hTbl hv
        have hDitCov : isDitCovered (.simdImmShift q op immh immb opc rn rd) = true :=
          simdImmShift_valid_dit q op immh opc hv
        have hEval : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc
            (.simdImmShift q op immh immb opc rn rd) rb = some (pc + 4#64, rb') := by
          unfold simdImmShiftValid at hv
          split at hv; · cases hv
          rename_i h0
          have h0f : (immh == 0#4) = false := by cases h : (immh == 0#4) <;> simp_all
          split at hv
          · rename_i hShl; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hShl
            rcases hShl with ⟨⟨rfl, rfl⟩, hq⟩
            exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
          · split at hv
            · rename_i hShll; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hShll
              rcases hShll with ⟨rfl, hb3⟩
              cases op <;>
                exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hb3]; simp; rfl⟩
            · split at hv
              · rename_i hShr
                simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hShr
                rcases hShr with ⟨hopc, hq⟩
                rcases hopc with ((rfl | rfl) | rfl) | rfl
                · cases op <;>
                    exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
                · exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
                · exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
                · exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
              · split at hv
                · rename_i hSli
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hSli
                  rcases hSli with ⟨⟨rfl, hopc⟩, hq⟩
                  rcases hopc with rfl | rfl <;>
                    exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
                · split at hv
                  · rename_i hShrn
                    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hShrn
                    rcases hShrn with ⟨⟨rfl, hopc⟩, hb3⟩
                    rcases hopc with rfl | rfl <;>
                      exact ⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; simp only [AtomSep.evalSimdImmShiftPure?, h0f, hb3]; simp; rfl⟩
                  · cases hv
        refine ⟨hEval, fun st => ?_, rfl,
          fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
            (by rw [isCtPureNoEff_simdImmShift, hDitCov]), hDitCov⟩
        rcases simdImmShift_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
      · rcases ite_some_none_eq_some hCls with ⟨hrmw, hEq⟩
        rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using hrmw :
          (immh = 0#4 ∧ opc.getLsbD 0 = false) ∧ simdModImmRmwValid (opc.extractLsb' 1 4) = true) with
          ⟨⟨rfl, ho2⟩, hv⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        extract_tbl_ite hTbl hv
        have ⟨_, h15, _, _, _⟩ := simdModImmRmw_cmode_props hv
        have hDitCov : isDitCovered (.simdImmShift q op 0#4 immb opc rn rd) = true := by
          change (simdImmShiftOpTiming q op 0#4 opc == .ditSafe) = true
          simp only [simdImmShiftOpTiming, ho2, bne, h15]; rfl
        refine ⟨⟨_, fun pc => by rw [evalPureInstr?_simdImmShift]; exact simdModImmRmw_evalPure rb ho2 hv⟩,
          fun st => by rw [simdModImmRmw_step_aux st ho2 hv]; rfl,
          rfl,
          fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
            (by rw [isCtPureNoEff_simdImmShift, hDitCov]),
          hDitCov⟩
  case simdDupScalar imm5 rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have h0f := simdDupScalar_ne0 hv
      exact ⟨⟨_, fun pc => by rw [evalPureInstr?_simdDupScalar]; change (if _ then none else _) = _; rw [ite_false_bool h0f]⟩,
        execInstPure_simdDupScalar_dit imm5 rn rd, rfl, fun _ _ _ _ => rfl, rfl⟩
  case cryptoSha2Reg opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hEv : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc (.cryptoSha2Reg opcode rn rd) rb =
          some (pc + 4#64, rb') := by
        rcases cryptoSha2RegValid_cases hv with rfl | rfl | rfl <;> exact ⟨_, fun _ => rfl⟩
      exact ⟨hEv, execInstPure_cryptoSha2Reg_dit opcode rn rd, rfl,
        fun _ s s' hcpu => instEffectsBase_cryptoSha2Reg opcode rn rd s s' hcpu, rfl⟩
  case cryptoSha3Reg opcode rm rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hEv : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc (.cryptoSha3Reg opcode rm rn rd) rb =
          some (pc + 4#64, rb') := by
        rcases cryptoSha3RegValid_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, fun _ => rfl⟩
      exact ⟨hEv, execInstPure_cryptoSha3Reg_dit opcode rm rn rd, rfl,
        fun _ s s' hcpu => instEffectsBase_cryptoSha3Reg opcode rm rn rd s s' hcpu, rfl⟩
  case cryptoSha512Reg2 rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      exact ⟨⟨_, fun _ => rfl⟩, execInstPure_cryptoSha512Reg2_dit rn rd, rfl,
        fun _ s s' hcpu => instEffectsBase_cryptoSha512Reg2 rn rd s s' hcpu, rfl⟩
  case cryptoSha512Reg3 opcode rm rn rd =>
      rcases Prod.mk.inj (Option.some.inj hCls) with ⟨rfl, _⟩
      extract_tbl_timing hTbl; cases hTbl
      have hEv : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc (.cryptoSha512Reg3 opcode rm rn rd) rb =
          some (pc + 4#64, rb') := by
        rcases bv2_cases opcode with rfl | rfl | rfl | rfl <;> exact ⟨_, fun _ => rfl⟩
      exact ⟨hEv, execInstPure_cryptoSha512Reg3_dit opcode rm rn rd, rfl,
        fun _ s s' hcpu => instEffectsBase_cryptoSha512Reg3 opcode rm rn rd s s' hcpu, rfl⟩
  case simdThreeDiff q u size rm opcode rn rd =>
      rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      extract_tbl_ite hTbl hv
      have hDitCov := validSimdThreeDiff_ditCovered (q := q) (u := u) (rm := rm) (rn := rn) (rd := rd) hv
      have hNotBad := validSimdThreeDiff_not_bad hv
      have hEv : ∃ rb', ∀ pc : BitVec 64, AtomSep.evalPureInstr? pc (.simdThreeDiff q u size rm opcode rn rd) rb =
          some (pc + 4#64, rb') :=
        ⟨_, fun pc => by
          rw [evalPureInstr?_simdThreeDiff]
          change (if _ then none else _) = _
          rw [ite_false_bool hNotBad]⟩
      exact ⟨hEv, execInstPure_simdThreeDiff_dit q u size rm opcode rn rd, rfl,
        fun _ _ _ _ => AtomSep.Effects.instEffectsBase_eq_nil_of_isCtPureNoEff
          (by rw [isCtPureNoEff_simdThreeDiff, hDitCov]), hDitCov⟩

/-- Every classified `Arm64RawSimd` island succeeds under `AtomSep.evalPureInstr?`, preserves
    `PSTATE.DIT`, has zero memory/syscall effects, emits empty `instEffectsBase` when `.ditSafe`
    and supported by `s.cpu`, and matches `Arm64.isDitCovered` with `timing == .ditSafe`. -/
public theorem arm64RawSimd_evalPure_props {pc : BitVec 64} {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
    AtomSep.Effects.isZeroMemNoSvc insn = true ∧
    (timing = .ditSafe → ∀ (s s' : _root_.Arm64.State),
      AtomSep.instrSupportedBy s.cpu insn = true → instEffectsBase s s' insn = []) ∧
    isDitCovered insn = (timing == .ditSafe) := by
  rcases arm64RawSimd_evalPure_props_pc_indep rb hCls hTbl with ⟨⟨rb', hEv⟩, hDit, hZM, hCt, hCov⟩
  exact ⟨⟨rb', hEv pc⟩, hDit, hZM, hCt, hCov⟩

/-- Every `.ditSafe` classified `Arm64RawSimd` island emits empty per-instruction effects under
    `PSTATE.DIT = 1` and a constant-time-safe trace `[.pc s.pc]`. -/
public theorem arm64RawSimd_ditSafe_ctTrace? {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (s : State) (hDit : s.dit = true)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .ditSafe, retTys))
    (hcpu : AtomSep.instrSupportedBy s.cpu insn = true := by rfl) :
    instEffects s (execInstPure insn s) insn = [] ∧
    AsmCore.ctTrace? (.pc s.pc :: instEffects s (execInstPure insn s) insn) =
      some [.pc s.pc] := by
  have hProps := arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl
  have hBase : instEffectsBase s (execInstPure insn s) insn = [] :=
    hProps.2.2.2.1 rfl s (execInstPure insn s) hcpu
  have hCov : isDitCovered insn = true := hProps.2.2.2.2
  have hEff : instEffects s (execInstPure insn s) insn = [] := by
    change (if s.dit && isDitCovered insn then instEffectsBase s (execInstPure insn s) insn else _) = []
    rw [hDit, hCov, hBase]; rfl
  exact ⟨hEff, by rw [hEff]; rfl⟩

/-- Scalar-to-`v128` bitcast relation (`0x100..0x103`) for SIMD memory rules. -/
public theorem arm64RawSimdRel_scalarToV128 (w : W) (v : BitVec w.bits) :
    arm64RawSimdRel (SimdRawKey.scalarToV128 w).toRawId
      [.int w v] [.v128 (v.zeroExtend 128)] := by
  cases w <;> rfl

/-- `v128`-to-scalar bitcast relation (`0x104..0x107`) for SIMD memory rules. -/
public theorem arm64RawSimdRel_v128ToScalar (w : W) (v : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.v128ToScalar w).toRawId
      [.v128 v] [.int w (v.truncate w.bits)] := by
  cases w <;> rfl

/-- Characterization of `ORR Vd.8B, Vn.8B, Vm.8B` (`0x243`) input-output relation. -/
public theorem arm64RawSimdRel_orr8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false false 2#2 0b00011#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (((vn ||| vm).truncate 64).zeroExtend 128)] := by
  have hv : simdThreeSameValid false false 2#2 0b00011#5 = true := by decide
  have hr : simdThreeSameReadsRd false 2#2 0b00011#5 = false := by decide
  have h5 : (0b00011#5 == 0b00101#5) = false := by decide
  unfold_raw_rel_toRawId
  simp only [hv, hr, h5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      have hev : evalSimdThreeSameVal false false 2#2 0b00011#5 0#128 vn vm =
          some (((vn ||| vm).truncate 64).zeroExtend 128) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | [.v128 _] | .int _ _ :: _ :: _ | .bool _ :: _ :: _
    | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _ | .v128 _ :: .v128 _ :: _ :: _ =>
      dsimp only at h; cases h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only
    have hev : evalSimdThreeSameVal false false 2#2 0b00011#5 0#128 vn vm =
        some (((vn ||| vm).truncate 64).zeroExtend 128) := rfl
    rw [hev]; rfl

/-- Characterization of `CMEQ Vd.8B, Vn.8B, Vm.8B` (`0x291`) input-output relation. -/
public theorem arm64RawSimdRel_cmeq8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false true 0#2 0b10001#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128))] := by
  have hv : simdThreeSameValid false true 0#2 0b10001#5 = true := by decide
  have hr : simdThreeSameReadsRd true 0#2 0b10001#5 = false := by decide
  have h5 : (0b10001#5 == 0b00101#5) = false := by decide
  unfold_raw_rel_toRawId
  simp only [hv, hr, h5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      have hev : evalSimdThreeSameVal false true 0#2 0b10001#5 0#128 vn vm =
          some (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | [.v128 _] | .int _ _ :: _ :: _ | .bool _ :: _ :: _
    | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _ | .v128 _ :: .v128 _ :: _ :: _ =>
      dsimp only at h; cases h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only
    have hev : evalSimdThreeSameVal false true 0#2 0b10001#5 0#128 vn vm =
        some (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Characterization of `CMLT Vd.8B, Vn.8B, #0` (`0x40a`) input-output relation. -/
public theorem arm64RawSimdRel_cmltZero8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc false false 0#2 0b01010#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128))] := by
  have hv : simdTwoRegMiscValid false false 0#2 0b01010#5 = true := by decide
  have hr : simdTwoRegMiscReadsRd false 0b01010#5 = false := rfl
  unfold_raw_rel_toRawId
  simp only [hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdTwoRegMiscVal false false 0#2 0b01010#5 0#128 vn =
          some (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdTwoRegMiscVal false false 0#2 0b01010#5 0#128 vn =
        some (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Characterization of `CMGE Vd.8B, Vn.8B, #0` (`0x488`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc false true 0#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128))] := by
  have hv : simdTwoRegMiscValid false true 0#2 0b01000#5 = true := by decide
  have hr : simdTwoRegMiscReadsRd false 0b01000#5 = false := rfl
  unfold_raw_rel_toRawId
  simp only [hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdTwoRegMiscVal false true 0#2 0b01000#5 0#128 vn =
          some (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdTwoRegMiscVal false true 0#2 0b01000#5 0#128 vn =
        some (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Parameterized characterization of `CMGE Vd.<T>, Vn.<T>, #0` (`simdTwoRegMisc`, `u = true`,
    `opc = 0b01000`) for all valid arrangements (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawSimdRel_cmgeZero_iff (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128))] := by
  have hv : simdTwoRegMiscValid q true size 0b01000#5 = true := by
    simp [simdTwoRegMiscValid]; simpa using hValid
  have hr : simdTwoRegMiscReadsRd q 0b01000#5 = false := by
    simp [simdTwoRegMiscReadsRd]
  have hnot : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  have hev : ∀ vn : BitVec 128,
      evalSimdTwoRegMiscVal q true size 0b01000#5 0#128 vn =
        some (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128)) := by
    intro vn
    unfold evalSimdTwoRegMiscVal
    simp [hnot]
  unfold_raw_rel_toRawId
  simp only [hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      rw [hev vn] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only; rw [hev vn]; rfl

/-- Characterization of `CMGE Vd.16B, Vn.16B, #0` (`0x588`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero16B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 0#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 0#2 (by decide) ins outs

/-- Characterization of `CMGE Vd.4S, Vn.4S, #0` (`0x5c8`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero4S_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 2#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 32 vn (fun a => if !a.getLsbD 31 then 0xffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 2#2 (by decide) ins outs

/-- Characterization of `CMGE Vd.2D, Vn.2D, #0` (`0x5e8`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero2D_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 3#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 64 vn (fun a =>
          if !a.getLsbD 63 then 0xffffffffffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 3#2 (by decide) ins outs

/-- Parameterized characterization of 3-register signed `CMGE Vd.<T>, Vn.<T>, Vm.<T>`
    (`simdThreeSame`, `u = false`, `opc = 0b00111`) for all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawSimdRel_cmge_iff (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q false size 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          let signBit : BitVec 128 := 1#128 <<< (esize - 1)
          zipSimdLanes q esize vn vm (fun a b =>
            if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128))] := by
  have hv : simdThreeSameValid q false size 0b00111#5 = true := by
    simp [simdThreeSameValid]; simpa using hValid
  have hr : simdThreeSameReadsRd false size 0b00111#5 = false := by
    simp [simdThreeSameReadsRd]
  have hne5 : (0b00111#5 == 0b00101#5) = false := rfl
  have hnot : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  have hev : ∀ vn vm : BitVec 128,
      evalSimdThreeSameVal q false size 0b00111#5 0#128 vn vm =
        some (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          let signBit : BitVec 128 := 1#128 <<< (esize - 1)
          zipSimdLanes q esize vn vm (fun a b =>
            if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128)) := by
    intro vn vm
    unfold evalSimdThreeSameVal
    simp [hnot]
  unfold_raw_rel_toRawId
  simp only [hv, hr, hne5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      rw [hev vn vm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [_] | [.int _ _, _] | [.bool _, _] | [.v128 _, .int _ _] | [.v128 _, .bool _]
    | _ :: _ :: _ :: _ => simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only; rw [hev vn vm]; rfl

/-- Characterization of 3-register signed `CMGE Vd.8B, Vn.8B, Vm.8B` (`0x207`). -/
public theorem arm64RawSimdRel_cmge8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false false 0#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff false 0#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.16B, Vn.16B, Vm.16B` (`0x307`). -/
public theorem arm64RawSimdRel_cmge16B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 0#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.4S, Vn.4S, Vm.4S` (`0x347`). -/
public theorem arm64RawSimdRel_cmge4S_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 2#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 32 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128) then 0xffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 2#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.2D, Vn.2D, Vm.2D` (`0x367`). -/
public theorem arm64RawSimdRel_cmge2D_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 3#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 64 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x8000000000000000#128) (a ^^^ 0x8000000000000000#128)
          then 0xffffffffffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 3#2 (by decide) ins outs

/-- Characterization of `UMAXV Bd, Vn.8B` (`0x68a`) input-output relation. -/
public theorem arm64RawSimdRel_umaxv8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes false true 0#2 0b01010#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (Id.run do
          let mut cur : BitVec 128 := 0#128
          for i in [0:8] do
            let lane := (vn >>> (i * 8)) &&& 0xff#128
            if BitVec.ult cur lane then
              cur := lane
          return cur)] := by
  have hv : simdAcrossLanesValid false true 0#2 0b01010#5 = true := by decide
  unfold_raw_rel_toRawId
  simp only [hv, ↓reduceIte]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdAcrossLanesVal false true 0#2 0b01010#5 vn =
          some (Id.run do
            let mut cur : BitVec 128 := 0#128
            for i in [0:8] do
              let lane := (vn >>> (i * 8)) &&& 0xff#128
              if BitVec.ult cur lane then
                cur := lane
            return cur) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdAcrossLanesVal false true 0#2 0b01010#5 vn =
        some (Id.run do
          let mut cur : BitVec 128 := 0#128
          for i in [0:8] do
            let lane := (vn >>> (i * 8)) &&& 0xff#128
            if BitVec.ult cur lane then
              cur := lane
          return cur) := rfl
    rw [hev]; rfl

/-- Characterization of `DUP Vd.8B, Wn` (`0x1011`) input-output relation. -/
public theorem arm64RawSimdRel_dup8BGpr_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup false false 0b00001#5 0b0001#4).toRawId ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧
        outs = [.v128 (mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128))] := by
  have hk : simdInsDupKind? false false 0b00001#5 0b0001#4 = some .dupGpr := by decide
  have he : simdInsDupEsize 0b00001#5 = 8 := by decide
  unfold_raw_rel_toRawId
  simp only [hk, he]
  cases ins with
  | nil => simp
  | cons a r1 =>
    cases a <;> cases r1 <;> try simp
    rename_i w xn
    cases w <;> simp [eq_comm]

/-- Exact relational characterization of `scalarToV128` (`0x100..0x103`). -/
public theorem arm64RawSimdRel_scalarToV128_iff (w : W) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.scalarToV128 w).toRawId ins outs ↔
      ∃ v : BitVec w.bits, ins = [.int w v] ∧ outs = [.v128 (v.zeroExtend 128)] := by
  constructor
  · intro h
    unfold_raw_rel_toRawId_at h
    cases w <;> (
      rcases ins with _ | ⟨v0, _ | _⟩
      · cases h
      · cases v0 with
        | int w0 v =>
          cases w0 <;> first | exact ⟨v, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
        | _ => cases h
      · cases v0 with
        | int w0 _ => cases w0 <;> cases h
        | _ => cases h)
  · rintro ⟨v, rfl, rfl⟩
    exact arm64RawSimdRel_scalarToV128 w v

/-- Exact relational characterization of `v128ToScalar` (`0x104..0x107`). -/
public theorem arm64RawSimdRel_v128ToScalar_iff (w : W) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.v128ToScalar w).toRawId ins outs ↔
      ∃ v : BitVec 128, ins = [.v128 v] ∧ outs = [.int w (v.truncate w.bits)] := by
  constructor
  · intro h
    unfold_raw_rel_toRawId_at h
    cases w <;> (
      rcases ins with _ | ⟨v0, _ | _⟩
      · cases h
      · cases v0 with
        | v128 v => exact ⟨v, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
        | _ => cases h
      · cases v0 with
        | int w0 _ => cases w0 <;> cases h
        | _ => cases h)
  · rintro ⟨v, rfl, rfl⟩
    exact arm64RawSimdRel_v128ToScalar w v

/-- Exact relational characterization of `fmov w, s` (`0x110`). -/
public theorem arm64RawSimdRel_fmovWFromS_iff (ins outs : List Val) :
    arm64RawSimdRel 0x110 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 ((vn.truncate 32).zeroExtend 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovWFromS.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov x, d` (`0x111`). -/
public theorem arm64RawSimdRel_fmovXFromD_iff (ins outs : List Val) :
    arm64RawSimdRel 0x111 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.truncate 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovXFromD.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov s, w` (`0x113`). -/
public theorem arm64RawSimdRel_fmovSFromW_iff (ins outs : List Val) :
    arm64RawSimdRel 0x113 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 ((xn.truncate 32).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovSFromW.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov d, x` (`0x114`). -/
public theorem arm64RawSimdRel_fmovDFromX_iff (ins outs : List Val) :
    arm64RawSimdRel 0x114 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 (xn.zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovDFromX.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmul s, s, s` (`0x120`). -/
public theorem arm64RawSimdRel_fmulF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x120 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmulF32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 with | int w0 _ => cases w0 <;> cases h | _ => cases h
    · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · cases v0 with
      | v128 _ => cases v1 with | int w1 _ => cases w1 <;> cases h | _ => cases h
      | _ => cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmul d, d, d` (`0x121`). -/
public theorem arm64RawSimdRel_fmulF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x121 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmulF64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 with | int w0 _ => cases w0 <;> cases h | _ => cases h
    · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · cases v0 with
      | v128 _ => cases v1 with | int w1 _ => cases w1 <;> cases h | _ => cases h
      | _ => cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fneg s, s` (`0x122`). -/
public theorem arm64RawSimdRel_fnegF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x122 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fnegF32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fneg d, d` (`0x119`). -/
public theorem arm64RawSimdRel_fnegF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x119 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fnegF64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov s, s` (`0x11a`). -/
public theorem arm64RawSimdRel_fmovF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11a ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovF32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov d, d` (`0x11b`). -/
public theorem arm64RawSimdRel_fmovF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11b ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovF64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf s, w` (`0x11c`). -/
public theorem arm64RawSimdRel_ucvtfF32U32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11c ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF32U32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf s, x` (`0x11d`). -/
public theorem arm64RawSimdRel_ucvtfF32U64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11d ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_64 true xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF32U64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf d, w` (`0x11e`). -/
public theorem arm64RawSimdRel_ucvtfF64U32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11e ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF64U32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf d, x` (`0x11f`). -/
public theorem arm64RawSimdRel_ucvtfF64U64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11f ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 true xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF64U64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fadd d, d, d` (`0x123`). -/
public theorem arm64RawSimdRel_faddF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x123 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.faddF64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 with | int w0 _ => cases w0 <;> cases h | _ => cases h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
          | _ => cases h
      | _ => cases h
    · cases v0 with
      | v128 _ => cases v1 with | int w1 _ => cases w1 <;> cases h | _ => cases h
      | _ => cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fsub d, d, d` (`0x124`). -/
public theorem arm64RawSimdRel_fsubF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x124 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fsubF64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 with | int w0 _ => cases w0 <;> cases h | _ => cases h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
          | _ => cases h
      | _ => cases h
    · cases v0 with
      | v128 _ => cases v1 with | int w1 _ => cases w1 <;> cases h | _ => cases h
      | _ => cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `scvtf d, w` (`0x125`). -/
public theorem arm64RawSimdRel_scvtfF64S32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x125 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.scvtfF64S32.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `scvtf d, x` (`0x126`). -/
public theorem arm64RawSimdRel_scvtfF64S64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x126 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 false xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.scvtfF64S64.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
      | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcvt{n,p,m,z}{s,u}` scalar `f64` -> GPR (`0x140..0x14f`). -/
public theorem arm64RawSimdRel_fcvtIntF64_iff (sf unsigned : Bool) (rmode : BitVec 2)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToInt64_64 unsigned rmode (vn.truncate 64)
           else (evalFpToInt32_64 unsigned rmode (vn.truncate 64)).zeroExtend 64)] := by
  unfold_raw_rel_toRawId
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `frint*` scalar `f64` (`0x150..0x157`, `opc3 ≠ 5`). -/
public theorem arm64RawSimdRel_frintF64_iff (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.frintF64 opc3).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 64)).zeroExtend 128)] := by
  unfold_raw_rel_toRawId
  simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcmp` / `fcmpe` scalar `f64` register compare (`withZero = false`). -/
public theorem arm64RawSimdRel_fcmpF64_reg_iff (signalNaN : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcmpF64 false signalNaN).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  unfold_raw_rel_toRawId
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcmp` / `fcmpe` scalar `f64` against `#0.0` (`withZero = true`). -/
public theorem arm64RawSimdRel_fcmpF64_zero_iff (signalNaN : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcmpF64 true signalNaN).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
        ins = [.v128 vn] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  unfold_raw_rel_toRawId
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of fixed-point `scvtf`/`ucvtf` -> `f64` (`0xc00..0xcff`). -/
public theorem arm64RawSimdRel_fpFixedToF64_iff (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128
          ((if sf then evalFixedToFp64_64 unsigned (64 - scale.toNat) xn
            else evalFixedToFp64_32 unsigned (64 - scale.toNat) (xn.truncate 32)).zeroExtend 128)] := by
  unfold_raw_rel_toRawId
  simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of fixed-point `fcvtzs`/`fcvtzu` `f64` -> GPR (`0xd00..0xdff`). -/
public theorem arm64RawSimdRel_fcvtzFixedF64_iff (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToIntRound64_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)).zeroExtend 64)] := by
  unfold_raw_rel_toRawId
  simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational witness for any valid `SimdPermute` island (`0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
    (vn vm : BitVec 128) (hv : simdPermuteValid q size opcode = true) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId [.v128 vn, .v128 vm]
      [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  unfold_raw_rel_toRawId
  simp [hv]

private theorem ite_eq_preserveLow64_step {c : Prop} [Decidable c] {a b : Option SimdRawKey}
    (ha : a ≠ some .preserveLow64) (h : (if c then a else b) = some .preserveLow64) :
    b = some .preserveLow64 := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h; exact absurd h ha
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; exact h

private theorem ofRawId?_eq_preserveLow64_iff (r : RawId) :
    SimdRawKey.ofRawId? r = some .preserveLow64 ↔ r = 0x118 := by
  constructor
  · intro h
    by_cases h1 : r < 0x140
    · have hSmall : ∀ k : Fin 0x140, SimdRawKey.ofRawId? k.val = some .preserveLow64 → k.val = 0x118 := by
        decide +kernel
      exact hSmall ⟨r, h1⟩ h
    · exfalso
      by_cases h2 : r < 0x200
      · rw [SimdRawKey.ofRawId?_0x140_0x200 r (Nat.le_of_not_lt h1) h2] at h
        repeat' (replace h := ite_eq_preserveLow64_step (by intro h'; cases h') h)
        exact none_eq_some_elim h
      · rw [SimdRawKey.ofRawId?_ge_0x200 r (Nat.le_of_not_lt h2)] at h
        repeat' (replace h := ite_eq_preserveLow64_step (by intro h'; cases h') h)
        exact none_eq_some_elim h
  · rintro rfl; rfl

/-- Unfold `arm64RawSimdRel` to its exposed pure evaluator `arm64RawSimdEval` for every
    deterministic SIMD/FP island (`r ≠ 0x118`, i.e., not `preserveLow64`). -/
public theorem arm64RawSimdRel_iff_eval (r : RawId) (ins outs : List Val) (hne : r ≠ 0x118) :
    arm64RawSimdRel r ins outs ↔ arm64RawSimdEval r ins = some outs := by
  unfold arm64RawSimdRel
  cases h : SimdRawKey.ofRawId? r with
  | none => rfl
  | some k =>
      cases k with
      | preserveLow64 => exact False.elim (hne ((ofRawId?_eq_preserveLow64_iff r).mp h))
      | _ => rfl

/-- Every deterministic `arm64RawSimdEval` witness uniquely determines `arm64RawSimdRel` outputs
    (automatic `r ≠ 0x118` since `arm64RawSimdEval 0x118 _ = none`). -/
public theorem arm64RawSimdRel_eq_of_eval {r : RawId} {ins outs outs' : List Val}
    (hRel : arm64RawSimdRel r ins outs') (hEv : arm64RawSimdEval r ins = some outs) :
    outs' = outs := by
  unfold arm64RawSimdRel at hRel
  cases h : SimdRawKey.ofRawId? r with
  | none =>
      rw [h] at hRel
      change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some _ at hEv
      rw [h] at hEv
      exact none_eq_some_elim hEv
  | some k =>
      cases k with
      | preserveLow64 =>
          change (match SimdRawKey.ofRawId? r with | none => none | some k => _) = some _ at hEv
          rw [h] at hEv
          exact none_eq_some_elim hEv
      | _ =>
          rw [h] at hRel
          dsimp only at hRel
          rw [hEv] at hRel
          exact (Option.some.inj hRel).symm

/-- Exact relational characterization of `fmov x, v.d[1]` (`0x112`). -/
public theorem arm64RawSimdRel_fmovXFromVD1_iff (ins outs : List Val) :
    arm64RawSimdRel 0x112 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.extractLsb' 64 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovXFromVD1.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov v.d[1], x` (`0x115`). -/
public theorem arm64RawSimdRel_fmovVD1FromX_iff (ins outs : List Val) :
    arm64RawSimdRel 0x115 ins outs ↔
      ∃ (vd : BitVec 128) (xn : BitVec 64),
        ins = [.v128 vd, .int .w64 xn] ∧ outs = [.v128 (xn ++ vd.truncate 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovVD1FromX.toRawId ins outs at h
    unfold_raw_rel_toRawId_at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 with | int w0 _ => cases w0 <;> cases h | _ => cases h
    · cases v0 with
      | v128 vd =>
          cases v1 with
          | int w1 xn => cases w1 <;> first | exact ⟨vd, xn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | cases h
          | _ => cases h
      | _ => cases h
    · cases v0 with
      | v128 _ => cases v1 with | int w1 _ => cases w1 <;> cases h | _ => cases h
      | _ => cases h
  · rintro ⟨vd, xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdThreeSame` (`0x200..0x3ff`). -/
public theorem arm64RawSimdRel_threeSame_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      simdThreeSameValid q u size opcode = true ∧
      if simdThreeSameReadsRd u size opcode then
        ∃ vd vn vm res : BitVec 128,
          ins = [.v128 vd, .v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode vd vn vm = some res ∧
          outs = [.v128 res]
      else if opcode == 0b00101#5 then
        ∃ vn vm vd res : BitVec 128,
          ins = [.v128 vn, .v128 vm, .v128 vd] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res]
      else
        ∃ vn vm res : BitVec 128,
          ins = [.v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdThreeSameValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases v2 with
                  | v128 vm =>
                      cases he : evalSimdThreeSameVal q u size opcode vd vn vm with
                      | none => simp [he] at h
                      | some res =>
                          simp only [he, Option.map_some, Option.some.injEq] at h
                          exact ⟨vd, vn, vm, res, rfl, he, h.symm⟩
                  | _ => simp at h
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, vm, res, rfl, he, rfl⟩
        simp [he]
    · split
      · constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
          · simp at h
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
                cases v1 with
                | v128 vm =>
                    cases v2 with
                    | v128 vd =>
                        cases he : evalSimdThreeSameVal q u size opcode 0#128 vn vm with
                        | none => simp [he] at h
                        | some res =>
                            simp only [he, Option.map_some, Option.some.injEq] at h
                            exact ⟨vn, vm, vd, res, rfl, he, h.symm⟩
                    | _ => simp at h
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, vd, res, rfl, he, rfl⟩
          simp [he]
      · constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
                cases v1 with
                | v128 vm =>
                    cases he : evalSimdThreeSameVal q u size opcode 0#128 vn vm with
                    | none => simp [he] at h
                    | some res =>
                        simp only [he, Option.map_some, Option.some.injEq] at h
                        exact ⟨vn, vm, res, rfl, he, h.symm⟩
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, res, rfl, he, rfl⟩
          simp [he]

/-- Exact relational characterization of `SimdTwoRegMisc` (`0x400..0x5ff`). -/
public theorem arm64RawSimdRel_twoRegMisc_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      simdTwoRegMiscValid q u size opcode = true ∧
      if simdTwoRegMiscReadsRd q opcode then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdTwoRegMiscValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases he : evalSimdTwoRegMiscVal q u size opcode vd vn with
                  | none => simp [he] at h
                  | some res =>
                      simp only [he, Option.map_some, Option.some.injEq] at h
                      exact ⟨vd, vn, res, rfl, he, h.symm⟩
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, he, rfl⟩
        simp [he]
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
              cases he : evalSimdTwoRegMiscVal q u size opcode 0#128 vn with
              | none => simp [he] at h
              | some res =>
                  simp only [he, Option.map_some, Option.some.injEq] at h
                  exact ⟨vn, res, rfl, he, h.symm⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, he, rfl⟩
        simp [he]

/-- Exact relational characterization of `SimdAcrossLanes` (`0x600..0x7ff`). -/
public theorem arm64RawSimdRel_acrossLanes_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes q u size opcode).toRawId ins outs ↔
      simdAcrossLanesValid q u size opcode = true ∧
      ∃ vn res : BitVec 128,
        ins = [.v128 vn] ∧
        evalSimdAcrossLanesVal q u size opcode vn = some res ∧
        outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdAcrossLanesValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | v128 vn =>
            cases he : evalSimdAcrossLanesVal q u size opcode vn with
            | none => simp [he] at h
            | some res =>
                simp only [he, Option.map_some, Option.some.injEq] at h
                exact ⟨vn, res, rfl, he, h.symm⟩
        | _ => simp at h
      · simp at h
    · rintro ⟨vn, res, rfl, he, rfl⟩
      simp [he]

/-- Exact relational characterization of `SimdPermute` (`0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute_general_iff
    (q : Bool) (size : BitVec 2) (opcode : BitVec 3) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId ins outs ↔
      simdPermuteValid q size opcode = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  unfold_raw_rel_toRawId
  cases hv : simdPermuteValid q size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdExt` (`0x840..0x85f`). -/
public theorem arm64RawSimdRel_ext_general_iff
    (q : Bool) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId ins outs ↔
      simdExtValid q imm4 = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  unfold_raw_rel_toRawId
  cases hv : simdExtValid q imm4
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ADDP Dd, Vn.2D` (`0x860`). -/
public theorem arm64RawSimdRel_addpScalar_general_iff (ins outs : List Val) :
    arm64RawSimdRel SimdRawKey.addpScalar.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)] := by
  unfold_raw_rel_toRawId
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdTbl` (`TBL`/`TBX`, `0x880..0x88f`). -/
public theorem arm64RawSimdRel_tbl_iff
    (q : Bool) (len : BitVec 2) (isTbx : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.tbl q len isTbx).toRawId ins outs ↔
      if isTbx then
        ∃ (vd : BitVec 128) (rest : List Val),
          ins = .v128 vd :: rest ∧ evalSimdTblArgs q len true vd rest = some outs
      else
        evalSimdTblArgs q len false 0#128 ins = some outs := by
  unfold_raw_rel_toRawId
  cases isTbx
  · simp
  · simp only [↓reduceIte]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, rest⟩
      · simp at h
      · cases v0 with
        | v128 vd => exact ⟨vd, rest, rfl, h⟩
        | _ => simp at h
    · rintro ⟨vd, rest, rfl, h⟩; exact h

/-- Exact relational characterization of `SimdInsDup` (`0x1000..0x17ff`). -/
public theorem arm64RawSimdRel_insDup_iff
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId ins outs ↔
      let esize := simdInsDupEsize imm5
      let dstIdx := simdInsDupDstIdx imm5
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          ∃ xn : BitVec 64,
            ins = [.int .w64 xn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => (xn.zeroExtend 128) &&& mask))]
      | some .dupElem =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => getSimdLane vn esize dstIdx))]
      | some .insGpr =>
          ∃ (vd : BitVec 128) (xn : BitVec 64),
            ins = [.v128 vd, .int .w64 xn] ∧
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (((xn.zeroExtend 128) &&& mask) <<< (dstIdx * esize)))]
      | some .umov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            outs = [.int .w64 (if q then elem else (elem.truncate 32).zeroExtend 64)]
      | some .smov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            let signExt :=
              if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
            outs = [.int .w64 (if q then signExt else (signExt.truncate 32).zeroExtend 64)]
      | some .insElem =>
          ∃ vd vn : BitVec 128,
            ins = [.v128 vd, .v128 vn] ∧
            let srcIdx : Nat :=
              if esize == 8 then imm4.toNat
              else if esize == 16 then imm4.toNat >>> 1
              else if esize == 32 then imm4.toNat >>> 2
              else imm4.toNat >>> 3
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (getSimdLane vn esize srcIdx <<< (dstIdx * esize)))]
      | none => False := by
  unfold_raw_rel_toRawId
  cases hk : simdInsDupKind? q op imm5 imm4 with
  | none => simp
  | some k =>
      cases k <;> dsimp only
      · -- dupGpr
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with
            | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨xn, rfl, rfl⟩; rfl
      · -- dupElem
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- insGpr
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vd =>
                cases v1 with
                | int w1 xn => cases w1 <;> first | exact ⟨vd, xn, rfl, (Option.some.inj h).symm⟩ | simp at h
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vd, xn, rfl, rfl⟩; rfl
      · -- umov
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- smov
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- insElem
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
          · simp at h
        · rintro ⟨vd, vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdImmShift` (`0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_immShift_general_iff
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId ins outs ↔
      simdImmShiftValid q op immh opc = true ∧
      if simdImmShiftReadsRd q op opc then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdImmShiftValid q op immh opc
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases he : evalSimdImmShiftVal q op immh immb opc vd vn with
                  | none => simp [he] at h
                  | some res =>
                      simp only [he, Option.map_some, Option.some.injEq] at h
                      exact ⟨vd, vn, res, rfl, he, h.symm⟩
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, he, rfl⟩
        simp [he]
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
              cases he : evalSimdImmShiftVal q op immh immb opc 0#128 vn with
              | none => simp [he] at h
              | some res =>
                  simp only [he, Option.map_some, Option.some.injEq] at h
                  exact ⟨vn, res, rfl, he, h.symm⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, he, rfl⟩
        simp [he]

/-- Exact relational characterization of AdvSIMD read-modify-write modified-immediate
    (`ORR`/`BIC` vector immediate, `0x8000..0xbfff`). -/
public theorem arm64RawSimdRel_modImmRmw_iff
    (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.modImmRmw q op cmode imm8).toRawId ins outs ↔
      simdModImmRmwValid cmode = true ∧
      ∃ vd : BitVec 128,
        ins = [.v128 vd] ∧
        outs = [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)] := by
  unfold_raw_rel_toRawId
  cases hv : simdModImmRmwValid cmode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | v128 vd =>
            simp only [Option.some.injEq] at h
            exact ⟨vd, rfl, h.symm⟩
        | _ => simp at h
      · simp at h
    · rintro ⟨vd, rfl, rfl⟩
      rfl

/-- Exact relational characterization of `FMOV Sd, Sn` (`0x116`). -/
public theorem arm64RawSimdRel_fmovSFromS_iff (ins outs : List Val) :
    arm64RawSimdRel 0x116 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovSFromS.toRawId ins outs at h
    rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h)] at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩
    rfl

/-- Exact relational characterization of `FMOV Dd, Dn` (`0x117`). -/
public theorem arm64RawSimdRel_fmovDFromD_iff (ins outs : List Val) :
    arm64RawSimdRel 0x117 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovDFromD.toRawId ins outs at h
    rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h)] at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩ | _ => cases h
    · rcases v0 with ⟨w0, _⟩ | _ | _
      · cases w0 <;> cases h
      · cases h
      · cases h
  · rintro ⟨vn, rfl, rfl⟩
    rfl

/-- Exact relational characterization of AAPCS64 low-64-bit `d8..d15` preservation (`0x118`). -/
public theorem arm64RawSimdRel_preserveLow64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x118 ins outs ↔
      ∃ vIn vOut : BitVec 128,
        ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64 := by
  rfl

/-- Characterization of two-input `SimdThreeSame` (`!simdThreeSameReadsRd`, `opcode ≠ 0b00101#5`)
    in `arm64RawSimdRel`. -/
public theorem arm64RawSimdRel_threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hValid : simdThreeSameValid q u size opcode = true)
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNoSat : (opcode == 0b00101#5) = false)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      ∃ vn vm res : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
        outs = [.v128 res] := by
  constructor
  · intro h
    unfold_raw_rel_toRawId_at h
    simp only [hValid, hNoRd, hNoSat, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · rename_i vn vm
      rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
      exact ⟨vn, vm, res, rfl, hEv, rfl⟩
    · cases h
  · rintro ⟨vn, vm, res, rfl, hEv, rfl⟩
    unfold_raw_rel_toRawId_eq
    simp only [hValid, hNoRd, hNoSat, ↓reduceIte, Bool.false_eq_true, hEv, Option.map_some]

/-- Characterization of single-input `SimdTwoRegMisc` (`!simdTwoRegMiscReadsRd`) in
    `arm64RawSimdRel`. -/
public theorem arm64RawSimdRel_twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hValid : simdTwoRegMiscValid q u size opcode = true)
    (hNoRd : simdTwoRegMiscReadsRd q opcode = false := by decide) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      ∃ vn res : BitVec 128,
        ins = [.v128 vn] ∧
        evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
        outs = [.v128 res] := by
  constructor
  · intro h
    unfold_raw_rel_toRawId_at h
    simp only [hValid, hNoRd, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · rename_i vn
      rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
      exact ⟨vn, res, rfl, hEv, rfl⟩
    · cases h
  · rintro ⟨vn, res, rfl, hEv, rfl⟩
    unfold_raw_rel_toRawId_eq
    simp only [hValid, hNoRd, ↓reduceIte, Bool.false_eq_true, hEv, Option.map_some]

/-- Exact relational characterization of parameterized `SimdThreeSame` (`0x200..0x3ff`). -/
public theorem arm64RawSimdRel_simdThreeSame_iff (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      simdThreeSameValid q u size opcode = true ∧
      if simdThreeSameReadsRd u size opcode then
        ∃ vd vn vm res : BitVec 128,
          ins = [.v128 vd, .v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode vd vn vm = some res ∧
          outs = [.v128 res]
      else if opcode == 0b00101#5 then
        ∃ vn vm vd res : BitVec 128,
          ins = [.v128 vn, .v128 vm, .v128 vd] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res]
      else
        ∃ vn vm res : BitVec 128,
          ins = [.v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdThreeSameValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdThreeSameReadsRd u size opcode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ho : (opcode == 0b00101#5)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
              cases v1 with
              | v128 vm =>
                rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                exact ⟨vn, vm, res, rfl, hEv, rfl⟩
              | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, res, rfl, hEv, rfl⟩
          simp [hEv]
      · simp only [↓reduceIte]
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
          · simp at h
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
              cases v1 with
              | v128 vm =>
                cases v2 with
                | v128 vd =>
                  rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                  exact ⟨vn, vm, vd, res, rfl, hEv, rfl⟩
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, vd, res, rfl, hEv, rfl⟩
          simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              cases v2 with
              | v128 vm =>
                rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                exact ⟨vd, vn, vm, res, rfl, hEv, rfl⟩
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, vm, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Exact relational characterization of parameterized `SimdTwoRegMisc` (`0x400..0x5ff`). -/
public theorem arm64RawSimdRel_simdTwoRegMisc_iff (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      simdTwoRegMiscValid q u size opcode = true ∧
      if simdTwoRegMiscReadsRd q opcode then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdTwoRegMiscValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdTwoRegMiscReadsRd q opcode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
            rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
            exact ⟨vn, res, rfl, hEv, rfl⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, hEv, rfl⟩
        simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
              exact ⟨vd, vn, res, rfl, hEv, rfl⟩
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Exact relational characterization of parameterized `SimdExt` (`0x840..0x85f`). -/
public theorem arm64RawSimdRel_simdExt_iff (q : Bool) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId ins outs ↔
      simdExtValid q imm4 = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  unfold_raw_rel_toRawId
  cases hv : simdExtValid q imm4
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 with
        | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
        | _ => simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩
      rfl

/-- Exact relational characterization of parameterized `SimdTbl` (`0x880..0x88f`). -/
public theorem arm64RawSimdRel_simdTbl_iff (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.tbl q len isTbx).toRawId ins outs ↔
      if isTbx then
        if len == 0#2 then
          ∃ vd t0 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 0#2 true t0 0#128 0#128 0#128 idxV vd)]
        else if len == 1#2 then
          ∃ vd t0 t1 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 1#2 true t0 t1 0#128 0#128 idxV vd)]
        else if len == 2#2 then
          ∃ vd t0 t1 t2 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 t2, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 2#2 true t0 t1 t2 0#128 idxV vd)]
        else
          ∃ vd t0 t1 t2 t3 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 3#2 true t0 t1 t2 t3 idxV vd)]
      else
        if len == 0#2 then
          ∃ t0 idxV : BitVec 128,
            ins = [.v128 t0, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 0#2 false t0 0#128 0#128 0#128 idxV 0#128)]
        else if len == 1#2 then
          ∃ t0 t1 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 1#2 false t0 t1 0#128 0#128 idxV 0#128)]
        else if len == 2#2 then
          ∃ t0 t1 t2 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 t2, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 2#2 false t0 t1 t2 0#128 idxV 0#128)]
        else
          ∃ t0 t1 t2 t3 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 3#2 false t0 t1 t2 t3 idxV 0#128)] := by
  rw [arm64RawSimdRel_toRawId_ne (by intro h; cases h), eval_tbl]
  cases isTbx
  · induction len using bv2_elim
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨t0, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨t0, t1, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨t0, t1, t2, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨t0, t1, t2, t3, idxV, rfl, rfl⟩; rfl
  · induction len using bv2_elim
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨vd, t0, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨vd, t0, t1, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨vd, t0, t1, t2, idxV, rfl, rfl⟩; rfl
    · constructor
      · intro h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_val ins h; peel_nil ins h
        exact ⟨_, _, _, _, _, _, rfl, (Option.some.inj (show some _ = some outs from h)).symm⟩
      · rintro ⟨vd, t0, t1, t2, t3, idxV, rfl, rfl⟩; rfl

/-- Exact relational characterization of parameterized `SimdImmShift` (`0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_simdImmShift_iff (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId ins outs ↔
      simdImmShiftValid q op immh opc = true ∧
      if simdImmShiftReadsRd q op opc then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold_raw_rel_toRawId
  cases hv : simdImmShiftValid q op immh opc
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdImmShiftReadsRd q op opc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
            rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
            exact ⟨vn, res, rfl, hEv, rfl⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, hEv, rfl⟩
        simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
              exact ⟨vd, vn, res, rfl, hEv, rfl⟩
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Every `.leakInputs` classified `Arm64RawSimd` island is either a non-DIT `simdThreeSame`
    instruction or a bitwise GPR↔SIMD `FMOV (general)` instruction (`fmovGprVecIsBitwise = true`). -/
public theorem arm64RawSimd_leakInputs_cases {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    (∃ q u size rm opcode rn rd,
      insn = .simdThreeSame q u size rm opcode rn rd ∧
      isDitCovered insn = false) ∨
    (∃ sf ftype rmode opcode rn rd,
      insn = .fmovGprVec sf ftype rmode opcode rn rd ∧
      fmovGprVecIsBitwise sf ftype rmode opcode = true) :=
  (arm64RawSimdClassify_meta hCls).2.2.2.2.1 eff retTys hTbl

/-- Every non-saturating `.ditSafe` classified `Arm64RawSimd` island preserves `s.fpsr`
    unconditionally (all `.ditSafe` islands except `SQDMULH`/`SQRDMULH`, `opcode = 22`). -/
public theorem arm64RawSimd_ditSafe_preserves_fpsr {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .ditSafe, retTys))
    (hFpsr : arm64RawSimdPreservesFpsr r = true := by decide) :
    (execInstPure insn s).fpsr = s.fpsr :=
  (arm64RawSimdClassify_meta hCls).2.2.2.2.2 eff retTys s hTbl hFpsr

/-! ## 7. `IslandMachineBridge` & `Arm64.ExecAtEff` Bridge Lemmas -/

private theorem writeLocs_setFpsr (s : State) (fpsr : BitVec 32)
    (updates : List (Arm64Loc × Val)) :
    Arm64Loc.writeLocs { s with fpsr := fpsr } updates =
      { Arm64Loc.writeLocs s updates with fpsr := fpsr } := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨loc, val⟩
      simp only [Arm64Loc.writeLocs_cons]
      have h1 : Arm64Loc.writeLoc { s with fpsr := fpsr } loc val =
          { Arm64Loc.writeLoc s loc val with fpsr := fpsr } := by
        cases loc <;> rfl
      rw [h1, ih]

private theorem readLoc_setFpsr (s : State) (fpsr : BitVec 32) (loc : Arm64Loc) :
    Arm64Loc.readLoc { s with fpsr := fpsr } loc = Arm64Loc.readLoc s loc := by
  cases loc <;> rfl

private theorem vregs_read_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    s₁.vregs.read v = s₂.vregs.read v := by
  have h := hLoc (Arm64Loc.ofVReg v)
  rw [readLoc_ofVReg, readLoc_ofVReg] at h
  exact Val.v128.inj h

private theorem vregWords_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    vregWords s₁ v = vregWords s₂ v := by
  simp [vregWords, vregs_read_eq_of_readLoc_eq hLoc v]

private theorem readReg64_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (reg : Reg) :
    s₁.readReg64 reg = s₂.readReg64 reg := by
  cases reg with
  | xzr => rfl
  | sp =>
      have h := hLoc .sp
      simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h
      exact h
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · have h := hLoc (.x ⟨idx.toNat, hlt⟩)
        have h1 : Arm64Loc.readLoc s₁ (.x ⟨idx.toNat, hlt⟩) = .int .w64 (s₁.readReg64 (.gpr idx)) := by
          simp [Arm64Loc.readLoc, CpuState.readReg64, bv5_ne_31 hlt]
        have h2 : Arm64Loc.readLoc s₂ (.x ⟨idx.toNat, hlt⟩) = .int .w64 (s₂.readReg64 (.gpr idx)) := by
          simp [Arm64Loc.readLoc, CpuState.readReg64, bv5_ne_31 hlt]
        rw [h1, h2] at h
        simpa using h
      · have h31 : idx = 31#5 := bv5_eq_31_of_not_lt hlt
        subst h31
        rfl

private theorem arm64RawSimd_leakInputs_simd_opcode5 {q u : Bool} {size : BitVec 2}
    {rm : VReg} {opcode : BitVec 5} {rn rd : VReg} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (hCls : arm64RawSimdClassify (.simdThreeSame q u size rm opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    u = true ∧ opcode = 0b00101#5 ∧ size ≠ 0b11#2 ∧
      r = (SimdRawKey.threeSame q true size 0b00101#5).toRawId ∧
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd] := by
  rcases ite_some_none_eq_some hCls with ⟨hv, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hio⟩; rcases Prod.mk.inj hio with ⟨rfl, _⟩
  rw [table_threeSame, ite_true_of hv] at hTbl
  have hTim : simdThreeSameTiming size opcode = .leakInputs := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hTbl)).2).1
  have hDec : ∀ (q' u' : Bool) (sz : BitVec 2) (opc : BitVec 5),
      simdThreeSameValid q' u' sz opc = true → simdThreeSameTiming sz opc = .leakInputs →
      u' = true ∧ opc = 0b00101#5 ∧ sz ≠ 0b11#2 := by decide
  rcases hDec q u size opcode hv hTim with ⟨rfl, rfl, hsz⟩
  exact ⟨rfl, rfl, hsz, rfl, rfl⟩

private theorem machineRegs_with_fpsr_self (rb : AtomSep.MachineRegs) :
    { rb with fpsr := rb.fpsr } = rb := by
  cases rb; rfl

/-- Every classified `Arm64RawSimd` island advances `pc` by `4`, keeps status `.Running`, and
    preserves memory, TLS, OS state, exclusive-failure schedule, and `PSTATE.DIT` under
    `execInstPure`. -/
public theorem arm64RawSimd_execInstPure_env
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hRun : s.status = .Running) (hFpcr : s.fpcr = 0#32)
    (hcpu : AtomSep.instrSupportedBy s.cpu insn = true := by rfl) :
    let s' := execInstPure insn s
    s'.status = .Running ∧
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    s'.brkStart = s.brkStart ∧
    s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧
    s'.fs = s.fs ∧
    s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧
    s'.sigAltStack = s.sigAltStack ∧
    s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧
    s'.exclFails = s.exclFails ∧
    s'.dit = s.dit ∧
    s'.fpcr = s.fpcr := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  rcases arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl with
    ⟨⟨rb', hEval⟩, hDit, _, _, _⟩
  have hS := AtomSep.evalPureInstr?_sound (s := s) rfl hFpcr hEval hcpu
  rw [hS, hDit s]
  simp [AtomSep.MachineRegs.applyToState, CpuState.setDit, CpuState.setPC,
    CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs, CpuState.trace,
    CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hRun]

private theorem arm64RawSimdClassify_ne_preserveLow64 {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    SimdRawKey.ofRawId? r ≠ some .preserveLow64 :=
  (arm64RawSimdClassify_meta hCls).2.2.2.1

private theorem arm64RawSimdRel_eq_eval_of_classify {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {ins outs : List Val}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    arm64RawSimdRel r ins outs ↔ arm64RawSimdEval r ins = some outs := by
  have hNe := arm64RawSimdClassify_ne_preserveLow64 hCls
  cases hk : SimdRawKey.ofRawId? r with
  | none =>
      change (match SimdRawKey.ofRawId? r with | some .preserveLow64 => _ | _ => _) ↔ _
      rw [hk]
  | some k =>
      have hkNe : k ≠ .preserveLow64 := fun hEq => hNe (hEq ▸ hk)
      exact arm64RawSimdRel_of_key_ne hk hkNe ins outs

/-- Register-bank determinism for classified `Arm64RawSimd` islands: `execInstPure` depends only
    on `AtomSep.MachineRegs.ofState`. -/
public theorem arm64RawSimd_machineRegs_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hRun₁ : s₁.status = .Running) (hRun₂ : s₂.status = .Running)
    (hFpcr₁ : s₁.fpcr = 0#32) (hFpcr₂ : s₂.fpcr = 0#32)
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂)
    (hcpu₁ : AtomSep.instrSupportedBy s₁.cpu insn = true := by rfl)
    (hcpu₂ : AtomSep.instrSupportedBy s₂.cpu insn = true := by rfl) :
    AtomSep.MachineRegs.ofState (execInstPure insn s₁) =
      AtomSep.MachineRegs.ofState (execInstPure insn s₂) := by
  let _ := hRun₁; let _ := hRun₂
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  rcases (arm64RawSimd_evalPure_props_pc_indep (AtomSep.MachineRegs.ofState s₁) hCls hTbl).1 with
    ⟨rb', hEval⟩
  have hS₁ := AtomSep.evalPureInstr?_sound (s := s₁) rfl hFpcr₁ (hEval s₁.pc) hcpu₁
  have hS₂ := AtomSep.evalPureInstr?_sound (s := s₂) rfl hFpcr₂ (hRegs ▸ hEval s₂.pc) hcpu₂
  rw [hS₁, hS₂]
  have hOf : ∀ (s : State) (d : Bool) (sv : SveState) (p : BitVec 64),
      AtomSep.MachineRegs.ofState ((((rb'.applyToState s).setDit d).setSve sv).setPC p) = rb' :=
    fun s _ _ _ => AtomSep.MachineRegs.ofState_applyToState rb' s
  rw [hOf, hOf]

private theorem instEffects_congr {s₁ s₂ s₁' s₂' : State} {inst : Instr}
    (hDit : s₁.dit = s₂.dit)
    (hBase : instEffectsBase s₁ s₁' inst = instEffectsBase s₂ s₂' inst)
    (hNonDit : nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) =
               nonDitDataVals s₂ s₂' inst (instEffectsBase s₂ s₂' inst)) :
    instEffects s₁ s₁' inst = instEffects s₂ s₂' inst := by
  change (if s₁.dit && isDitCovered inst then instEffectsBase s₁ s₁' inst
    else match nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) with
      | [] => instEffectsBase s₁ s₁' inst
      | vals => instEffectsBase s₁ s₁' inst ++ [.nonDit vals]) = _
  rw [hDit, hNonDit, hBase]; rfl

/-- Architectural effect-trace determinism for classified `Arm64RawSimd` islands: `instEffects`
    depends only on `PSTATE.DIT` and the tracked `Arm64Loc` values. -/
public theorem arm64RawSimd_instEffects_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (_hRun₁ : s₁.status = .Running) (_hRun₂ : s₂.status = .Running)
    (hDit : s₁.dit = s₂.dit)
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l)
    (hcpu₁ : AtomSep.instrSupportedBy s₁.cpu insn = true := by rfl)
    (hcpu₂ : AtomSep.instrSupportedBy s₂.cpu insn = true := by rfl) :
    instEffects s₁ (execInstPure insn s₁) insn =
      instEffects s₂ (execInstPure insn s₂) insn := by
  have hVW : vregWords s₁ = vregWords s₂ := funext (vregWords_eq_of_readLoc_eq hLoc)
  have hVR : ∀ v, s₁.vregs.read v = s₂.vregs.read v := vregs_read_eq_of_readLoc_eq hLoc
  have hR64 : ∀ reg, s₁.readReg64 reg = s₂.readReg64 reg := readReg64_eq_of_readLoc_eq hLoc
  generalize execInstPure insn s₁ = s₁'
  generalize execInstPure insn s₂ = s₂'
  cases insn <;> try exact none_eq_some_elim hCls
  case fpDataProc1 | fpDataProc2 | fpDataProc3 | fpImm | fpCompare | fpCondCompare | fpFixedConv
      | simdFabdScalar | simdIntToFpScalar | simdFpToIntScalar =>
      exact instEffects_congr hDit rfl rfl
  case fmovGprVec sf ftype rmode opcode rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if opcode == 0b110#3 then
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then [(s₁.readVReg32 rn).zeroExtend 64]
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then [s₁.readVReg64 rn]
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then [(s₁.readVReg128 rn).extractLsb' 64 64]
          else []
        else if opcode == 0b111#3 then
          let src := Reg.fromZRBits rn
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then [(s₁.readReg32 src).zeroExtend 64]
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then [s₁.readReg64 src]
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            [(s₁.readVReg128 rd).truncate 64, s₁.readReg64 src]
          else []
        else []) = _
      simp only [CpuState.readVReg32, CpuState.readVReg64, CpuState.readVReg128,
        CpuState.readReg32, hVR, hR64]; rfl
  case simdThreeSame q u size rm opc rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdThreeSameOpTiming q u size opc == .varTime then []
        else vregWords s₁ rn ++ vregWords s₁ rm ++ vregWords s₁ rd) = _
      rw [hVW]; rfl
  case simdTwoRegMisc q u size opc rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdTwoRegMiscOpTiming q u size opc == .varTime then []
        else vregWords s₁ rn ++ vregWords s₁ rd) = _
      rw [hVW]; rfl
  case simdAcrossLanes q u size opc rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdAcrossLanesOpTiming q u size opc == .varTime then []
        else vregWords s₁ rn) = _
      rw [hVW]; rfl
  case simdPermute q size rm opcode rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdPermuteIsValid q size opcode then vregWords s₁ rn ++ vregWords s₁ rm else []) = _
      rw [hVW]; rfl
  case simdExt q rm imm4 rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdExtIsValid q imm4 then vregWords s₁ rn ++ vregWords s₁ rm else []) = _
      rw [hVW]; rfl
  case simdAddpScalar rn rd | simdDupScalar _ rn rd =>
      refine instEffects_congr hDit rfl ?_
      change vregWords s₁ rn = vregWords s₂ rn
      rw [hVW]
  case simdTbl _ rm len isTbx rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (vregWords s₁ rm ++ (if isTbx then vregWords s₁ rd else []) ++
        (List.range (len.toNat + 1)).flatMap fun i => vregWords s₁ (rn + BitVec.ofNat 5 i)) = _
      rw [hVW]; rfl
  case cryptoSha2Reg opcode rn rd =>
      refine instEffects_congr hDit
        ((instEffectsBase_cryptoSha2Reg opcode rn rd s₁ s₁' hcpu₁).trans
          (instEffectsBase_cryptoSha2Reg opcode rn rd s₂ s₂' hcpu₂).symm) ?_
      change vregWords s₁ rd ++ vregWords s₁ rn = vregWords s₂ rd ++ vregWords s₂ rn
      rw [hVW]
  case cryptoSha512Reg2 rn rd =>
      refine instEffects_congr hDit
        ((instEffectsBase_cryptoSha512Reg2 rn rd s₁ s₁' hcpu₁).trans
          (instEffectsBase_cryptoSha512Reg2 rn rd s₂ s₂' hcpu₂).symm) ?_
      change vregWords s₁ rd ++ vregWords s₁ rn = vregWords s₂ rd ++ vregWords s₂ rn
      rw [hVW]
  case cryptoSha3Reg opcode rm rn rd =>
      refine instEffects_congr hDit
        ((instEffectsBase_cryptoSha3Reg opcode rm rn rd s₁ s₁' hcpu₁).trans
          (instEffectsBase_cryptoSha3Reg opcode rm rn rd s₂ s₂' hcpu₂).symm) ?_
      change vregWords s₁ rd ++ vregWords s₁ rn ++ vregWords s₁ rm =
        vregWords s₂ rd ++ vregWords s₂ rn ++ vregWords s₂ rm
      rw [hVW]
  case cryptoSha512Reg3 opcode rm rn rd =>
      refine instEffects_congr hDit
        ((instEffectsBase_cryptoSha512Reg3 opcode rm rn rd s₁ s₁' hcpu₁).trans
          (instEffectsBase_cryptoSha512Reg3 opcode rm rn rd s₂ s₂' hcpu₂).symm) ?_
      change vregWords s₁ rd ++ vregWords s₁ rn ++ vregWords s₁ rm =
        vregWords s₂ rd ++ vregWords s₂ rn ++ vregWords s₂ rm
      rw [hVW]
  case simdThreeDiff _ _ size rm opc rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdThreeDiffOpTiming size opc == .varTime then []
        else vregWords s₁ rn ++ vregWords s₁ rm ++ vregWords s₁ rd) = _
      rw [hVW]; rfl
  case simdInsDup q op imm5 imm4 rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdInsDupIsValid q op imm5 imm4 then
        (if !op then [s₁.readReg64 (Reg.fromZRBits rn)] else []) ++ vregWords s₁ rn ++ vregWords s₁ rd
        else []) = _
      rw [hVW, hR64]; rfl
  case simdImmShift q op immh _ opc rn rd =>
      refine instEffects_congr hDit rfl ?_
      change (if simdImmShiftOpTiming q op immh opc == .varTime then []
        else if immh == 0#4 then
          let cmode := opc.extractLsb' 1 4
          if (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4 then
            vregWords s₁ rd
          else []
        else vregWords s₁ rn ++ vregWords s₁ rd) = _
      rw [hVW]; rfl

/-- Sticky `FPSR` independence for classified `Arm64RawSimd` islands: changing `s.fpsr` prior to
    `execInstPure` leaves all non-`fpsr` fields of `AtomSep.MachineRegs.ofState` identical. -/
public theorem arm64RawSimd_execInstPure_setFpsr
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (s : State) (fpsr : BitVec 32)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hFpcr : s.fpcr = 0#32)
    (hcpu : AtomSep.instrSupportedBy s.cpu insn = true := by rfl) :
    AtomSep.MachineRegs.ofState (execInstPure insn { s with fpsr := fpsr }) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s) with
        fpsr := (execInstPure insn { s with fpsr := fpsr }).fpsr } := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  let s0 : State := { s with status := .Running }
  let s1 : State := { s0 with fpsr := fpsr }
  have hOf0 : AtomSep.MachineRegs.ofState (execInstPure insn s) =
      AtomSep.MachineRegs.ofState (execInstPure insn s0) := by
    rcases (arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl).1
      with ⟨rb', hEval⟩
    have hS := AtomSep.evalPureInstr?_sound (s := s) rfl hFpcr hEval hcpu
    have hS0 := AtomSep.evalPureInstr?_sound (s := s0) rfl hFpcr (by exact hEval) hcpu
    rw [hS, hS0]
    simp [AtomSep.MachineRegs.ofState_applyToState]
  have hOf1 : AtomSep.MachineRegs.ofState (execInstPure insn { s with fpsr := fpsr }) =
      AtomSep.MachineRegs.ofState (execInstPure insn s1) := by
    rcases (arm64RawSimd_evalPure_props (pc := s.pc)
      (AtomSep.MachineRegs.ofState { s with fpsr := fpsr }) hCls hTbl).1 with ⟨rb', hEval⟩
    have hS := AtomSep.evalPureInstr?_sound (s := { s with fpsr := fpsr }) rfl hFpcr hEval hcpu
    have hS1 := AtomSep.evalPureInstr?_sound (s := s1) rfl hFpcr (by exact hEval) hcpu
    rw [hS, hS1]
    simp [AtomSep.MachineRegs.ofState_applyToState]
  rcases arm64RawSimd_step_sound s0 rfl hFpcr hCls hTbl hcpu with ⟨outs0, hRel0, hProj0, _, _, _, _, _⟩
  rcases arm64RawSimd_step_sound s1 rfl hFpcr hCls hTbl hcpu with ⟨outs1, hRel1, hProj1, _, _, _, _, _⟩
  have hIns : inLocs.map (Arm64Loc.readLoc s1) = inLocs.map (Arm64Loc.readLoc s0) :=
    List.map_congr_left fun l _ => readLoc_setFpsr s0 fpsr l
  rw [hIns] at hRel1
  have hOuts : outs1 = outs0 := by
    rw [arm64RawSimdRel_eq_eval_of_classify hCls] at hRel0 hRel1
    rw [hRel0] at hRel1
    exact (Option.some.inj hRel1).symm
  rw [hOuts] at hProj1
  have hProj1' : { execInstPure insn s1 with pc := s.pc, fpsr := fpsr } =
      { execInstPure insn s0 with pc := s.pc, fpsr := fpsr } := by
    have h1 : { execInstPure insn s1 with pc := s.pc, fpsr := fpsr } =
        Arm64Loc.writeLocs s1 (outLocs.zip outs0) := hProj1
    rw [h1, show s1 = { s0 with fpsr := fpsr } from rfl, writeLocs_setFpsr, ← hProj0]
  have hOfEq := congrArg AtomSep.MachineRegs.ofState hProj1'
  have hSet := congrArg (fun rb : AtomSep.MachineRegs =>
    { rb with fpsr := (execInstPure insn s1).fpsr }) hOfEq
  have hMain : AtomSep.MachineRegs.ofState (execInstPure insn s1) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s0) with
        fpsr := (execInstPure insn s1).fpsr } :=
    (machineRegs_with_fpsr_self (AtomSep.MachineRegs.ofState (execInstPure insn s1))).symm.trans hSet
  rw [hOf1, hOf0, hMain]
  have hFpsrEq : (execInstPure insn { s with fpsr := fpsr }).fpsr = (execInstPure insn s1).fpsr :=
    congrArg AtomSep.MachineRegs.fpsr hOf1
  rw [hFpsrEq]

/-- Exact `.nonDit` 64-bit payload words emitted by `Arm64.instEffects` for `.leakInputs` raw
    islands: matches `Arm64.nonDitDataVals` verbatim for all bitwise `FMOV (general)` encodings
    (`fmovWFromS`, `fmovXFromD`, `fmovXFromVD1`, `fmovSFromW`, `fmovDFromX`, `fmovVD1FromX`,
    `fmovZero`, `fmovVD1Zero`) and flattens inputs word-wise for saturating SIMD islands. -/
@[expose] public def arm64RawSimdLeakWords (r : RawId) (ins : List Val) : List (BitVec 64) :=
  let defaultWords : List (BitVec 64) := ins.flatMap fun
    | .int _ v => [v.zeroExtend 64]
    | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
    | .bool b => [if b then 1#64 else 0#64]
  match SimdRawKey.ofRawId? r with
  | some .fmovWFromS =>
      match ins with
      | [.v128 v] => [(v.truncate 32).zeroExtend 64]
      | _ => defaultWords
  | some .fmovXFromD =>
      match ins with
      | [.v128 v] => [v.truncate 64]
      | _ => defaultWords
  | some .fmovXFromVD1 =>
      match ins with
      | [.v128 v] => [v.extractLsb' 64 64]
      | _ => defaultWords
  | some .fmovSFromW =>
      match ins with
      | [.int _ x] => [(x.truncate 32).zeroExtend 64]
      | _ => defaultWords
  | some .fmovDFromX =>
      match ins with
      | [.int _ x] => [x.zeroExtend 64]
      | _ => defaultWords
  | some .fmovVD1FromX =>
      match ins with
      | [.v128 vd, .int _ x] => [vd.truncate 64, x.zeroExtend 64]
      | _ => defaultWords
  | some .fmovZero =>
      match ins with
      | [] => [0#64]
      | _ => defaultWords
  | some .fmovVD1Zero =>
      match ins with
      | [.v128 vd] => [vd.truncate 64, 0#64]
      | _ => defaultWords
  | _ => defaultWords

private theorem instEffects_eq_nonDit {s s' : State} {inst : Instr} {ws : List (BitVec 64)}
    (hBase : instEffectsBase s s' inst = [])
    (hDitCov : isDitCovered inst = false)
    (hNonDit : nonDitDataVals s s' inst [] = ws)
    (hNe : ws ≠ []) :
    instEffects s s' inst = [.nonDit ws] := by
  change (if s.dit && isDitCovered inst then instEffectsBase s s' inst
    else match nonDitDataVals s s' inst (instEffectsBase s s' inst) with
      | [] => instEffectsBase s s' inst
      | vals => instEffectsBase s s' inst ++ [.nonDit vals]) = [.nonDit ws]
  rw [hBase, hDitCov, Bool.and_false, hNonDit]
  cases ws with
  | nil => exact absurd rfl hNe
  | cons _ _ => rfl

/-- Every `.leakInputs` classified `Arm64RawSimd` island emits `.nonDit` matching
    `arm64RawSimdLeakWords r (inLocs.map (Arm64Loc.readLoc s))`. -/
private theorem arm64RawSimdLeakWords_threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (ins : List Val) :
    arm64RawSimdLeakWords (SimdRawKey.threeSame q u size opcode).toRawId ins =
      ins.flatMap (fun
        | .int _ v => [v.zeroExtend 64]
        | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
        | .bool b => [if b then 1#64 else 0#64]) := by
  change (match SimdRawKey.ofRawId? _ with
    | some .fmovWFromS => _ | some .fmovXFromD => _
    | some .fmovXFromVD1 => _ | some .fmovSFromW => _ | some .fmovDFromX => _
    | some .fmovVD1FromX => _ | some .fmovZero => _ | some .fmovVD1Zero => _
    | _ => _) = _
  rw [SimdRawKey.ofRawId?_toRawId]

public theorem arm64RawSimd_leakInputs_effs
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {eff : RawEffect} {retTys : List Ty} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    instEffects s (execInstPure insn s) insn =
      [.nonDit (arm64RawSimdLeakWords r (inLocs.map (Arm64Loc.readLoc s)))] := by
  rcases arm64RawSimd_leakInputs_cases hCls hTbl with
    ⟨q, u, size, rm, opcode, rn, rd, rfl, hDitCov⟩ | ⟨sf, ftype, rmode, opcode, rn, rd, rfl, hBw⟩
  · rcases arm64RawSimd_leakInputs_simd_opcode5 hCls hTbl with ⟨rfl, rfl, hSz, rfl, rfl⟩
    have hOpTim : (simdThreeSameOpTiming q true size 0b00101#5 == .varTime) = false := by
      have hDec : ∀ (q' : Bool) (sz : BitVec 2), sz ≠ 0b11#2 →
          (simdThreeSameOpTiming q' true sz 0b00101#5 == OpTiming.varTime) = false := by decide
      exact hDec q size hSz
    have hLW : arm64RawSimdLeakWords (SimdRawKey.threeSame q true size 0b00101#5).toRawId
        ([Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd].map (Arm64Loc.readLoc s)) =
        vregWords s rn ++ vregWords s rm ++ vregWords s rd := by
      rw [arm64RawSimdLeakWords_threeSame]
      simp only [List.map, readLoc_ofVReg]; rfl
    rw [hLW]
    refine instEffects_eq_nonDit ?_ hDitCov ?_ (by intro h; cases h)
    · change (if (simdThreeSameOpTiming q true size 0b00101#5 == OpTiming.varTime) = true then [Effect.varTime] else []) = []
      rw [ite_false_bool hOpTim]
    · change (if (simdThreeSameOpTiming q true size 0b00101#5 == OpTiming.varTime) = true then []
        else vregWords s rn ++ vregWords s rm ++ vregWords s rd) = _
      rw [ite_false_bool hOpTim]
  · cases classify_fmovGprVec hCls with
    | wFromS hRd h1 h2 h3 h4 h5 h6 h7 | xFromD hRd h1 h2 h3 h4 h5 h6 h7 | xFromVD1 hRd h1 h2 h3 h4 h5 h6 h7
    | sFromW hRd h1 h2 h3 h4 h5 h6 h7 | dFromX hRd h1 h2 h3 h4 h5 h6 h7 | vd1FromX hRd h1 h2 h3 h4 h5 h6 h7 =>
        subst h1 h2 h3 h4 h5 h6 h7
        refine instEffects_eq_nonDit rfl rfl ?_ (by intro h; cases h)
        simp only [List.map]
        try simp only [readLoc_ofVReg]
        try simp only [readLoc_gpr]
        rfl
    | zero32 h0 h1 h2 h3 h4 h5 h6 h7 | zero64 h0 h1 h2 h3 h4 h5 h6 h7 | vd1Zero h0 h1 h2 h3 h4 h5 h6 h7 =>
        subst h0 h1 h2 h3 h4 h5 h6 h7
        refine instEffects_eq_nonDit rfl rfl ?_ (by intro h; cases h)
        simp only [List.map]
        try simp only [readLoc_ofVReg]
        rfl
    | ucvtfF32U32 _ h1 h2 h3 h4 _ _ _ | ucvtfF32U64 _ h1 h2 h3 h4 _ _ _
    | ucvtfF64U32 _ h1 h2 h3 h4 _ _ _ | ucvtfF64U64 _ h1 h2 h3 h4 _ _ _
    | scvtfF32S32 _ h1 h2 h3 h4 _ _ _ | scvtfF32S64 _ h1 h2 h3 h4 _ _ _
    | scvtfF64S32 _ h1 h2 h3 h4 _ _ _ | scvtfF64S64 _ h1 h2 h3 h4 _ _ _ =>
        subst h1 h2 h3 h4; cases hBw
    | fcvtIntF32 _ hOp _ _ _ _ | fcvtIntF64 _ hOp _ _ _ _ =>
        rcases hOp with rfl | rfl <;> cases hBw
    | fcvta _ _ hOp _ _ _ _ =>
        rcases hOp with rfl | rfl <;> cases hBw

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Rn` (`SimdInsDupKind.dupGpr`). -/
public theorem arm64RawSimdRel_insDup_dupGpr {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.int .w64 xn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `UMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.umov`). -/
public theorem arm64RawSimdRel_insDup_umov {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
                         if q then elem else (elem.truncate 32).zeroExtend 64)] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-! ## 9. General Parameterized `arm64RawSimdRel` Characterizations -/

/-- General characterization of 2-input `SimdThreeSame` (`!simdThreeSameReadsRd`, `opcode ≠ 5`). -/
public theorem arm64RawSimdRel_threeSame_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdThreeSameValid q u size opcode = true)
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNo5 : (opcode == 0b00101#5) = false)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId [.v128 vn, .v128 vm] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size opcode 0#128 vn vm = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid, hNoRd, hNo5,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of 3-input `SimdThreeSame` (`simdThreeSameReadsRd = true`,
    inputs `[vd, vn, vm]`). -/
public theorem arm64RawSimdRel_threeSame_readsRd_iff {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5}
    (hValid : simdThreeSameValid q u size opcode = true)
    (hRd : simdThreeSameReadsRd u size opcode = true)
    (vd vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId
      [.v128 vd, .v128 vn, .v128 vm] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size opcode vd vn vm = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid, hRd,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `opcode = 0b00101#5` (`SQSUB`/`UQSUB`) `SimdThreeSame`
    (inputs `[vn, vm, vd]`). -/
public theorem arm64RawSimdRel_threeSame_op5_iff {q u : Bool} {size : BitVec 2}
    (hValid : simdThreeSameValid q u size 0b00101#5 = true)
    (vn vm vd : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size 0b00101#5).toRawId
      [.v128 vn, .v128 vm, .v128 vd] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size 0b00101#5 0#128 vn vm = some v ∧
        outs = [.v128 v] := by
  have hNoRd : simdThreeSameReadsRd u size 0b00101#5 = false := by
    cases u <;> cases size <;> rfl
  unfold_raw_rel_toRawId
  simp only [hValid, hNoRd,
    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdTwoRegMisc` (`0x400..0x5ff`) for 1-input opcodes (`simdTwoRegMiscReadsRd = false`). -/
public theorem arm64RawSimdRel_twoRegMisc_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdTwoRegMiscValid q u size opcode = true)
    (vn : BitVec 128) (outs : List Val)
    (hNoRd : simdTwoRegMiscReadsRd q opcode = false := by decide) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid, hNoRd,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdAcrossLanes` (`0x600..0x7ff`). -/
public theorem arm64RawSimdRel_acrossLanes_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdAcrossLanesValid q u size opcode = true)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes q u size opcode).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdAcrossLanesVal q u size opcode vn = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdPermute` (`UZP1/2`, `TRN1/2`, `ZIP1/2`, `0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute_iff {q : Bool} {size : BitVec 2} {opcode : BitVec 3}
    (hValid : simdPermuteValid q size opcode = true)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId [.v128 vn, .v128 vm] outs ↔
      outs = [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  unfold_raw_rel_toRawId
  simp only [hValid,
    ↓reduceIte, Option.some.injEq, eq_comm]

/-- General characterization of `SimdExt` (`EXT`, `0x840..0x85f`). -/
public theorem arm64RawSimdRel_ext_iff {q : Bool} {imm4 : BitVec 4}
    (hValid : simdExtValid q imm4 = true)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId [.v128 vn, .v128 vm] outs ↔
      outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  unfold_raw_rel_toRawId
  simp only [hValid,
    ↓reduceIte, Option.some.injEq, eq_comm]

/-- General characterization of scalar `ADDP Dd, Vn.2D` (`0x860`). -/
public theorem arm64RawSimdRel_addpScalar_iff (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel SimdRawKey.addpScalar.toRawId [.v128 vn] outs ↔
      outs = [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)] := by
  unfold_raw_rel_toRawId
  simp only [
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Rn` (`SimdInsDupKind.dupGpr`). -/
public theorem arm64RawSimdRel_insDup_dupGpr_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.int .w64 xn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] :=
  arm64RawSimdRel_insDup_dupGpr hKind xn outs

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Vn.<Ts>[idx]` (`SimdInsDupKind.dupElem`). -/
public theorem arm64RawSimdRel_insDup_dupElem_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupElem)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)))] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `INS Vd.<Ts>[idx], Rn` (`SimdInsDupKind.insGpr`). -/
public theorem arm64RawSimdRel_insDup_insGpr_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .insGpr)
    (vd : BitVec 128) (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vd, .int .w64 xn] outs ↔
      outs = [.v128 (let esize := simdInsDupEsize imm5
                     let dstIdx := simdInsDupDstIdx imm5
                     let mask : BitVec 128 := (1#128 <<< esize) - 1#128
                     let elem := (xn.zeroExtend 128) &&& mask
                     let clearMask := ~~~(mask <<< (dstIdx * esize))
                     (vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `UMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.umov`). -/
public theorem arm64RawSimdRel_insDup_umov_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
                         if q then elem else (elem.truncate 32).zeroExtend 64)] :=
  arm64RawSimdRel_insDup_umov hKind vn outs

/-- Characterization of `arm64RawSimdRel` for `SMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.smov`). -/
public theorem arm64RawSimdRel_insDup_smov_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .smov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let esize := simdInsDupEsize imm5
                         let elem := (getSimdLane vn esize (simdInsDupDstIdx imm5)).truncate 64
                         let signExt :=
                           if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
                         if q then signExt else (signExt.truncate 32).zeroExtend 64)] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `INS Vd.<Ts>[dst], Vn.<Ts>[src]` (`SimdInsDupKind.insElem`). -/
public theorem arm64RawSimdRel_insDup_insElem_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .insElem)
    (vd vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vd, .v128 vn] outs ↔
      outs = [.v128 (let esize := simdInsDupEsize imm5
                     let dstIdx := simdInsDupDstIdx imm5
                     let mask : BitVec 128 := (1#128 <<< esize) - 1#128
                     let srcIdx : Nat :=
                       if esize == 8 then imm4.toNat
                       else if esize == 16 then imm4.toNat >>> 1
                       else if esize == 32 then imm4.toNat >>> 2
                       else imm4.toNat >>> 3
                     let elem := getSimdLane vn esize srcIdx
                     let clearMask := ~~~(mask <<< (dstIdx * esize))
                     (vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] := by
  unfold_raw_rel_toRawId
  simp only [hKind,
    Option.some.injEq, eq_comm]

/-- General characterization of 1-input `SimdImmShift` (`!simdImmShiftReadsRd`, `0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_immShift_iff {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdImmShiftVal q op immh immb opc 0#128 vn = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid, hNoRd,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of 2-input `SimdImmShift` (`simdImmShiftReadsRd = true`,
    inputs `[vd, vn]`, e.g. `SLI`/`SRI`/`USRA`/`SSRA`). -/
public theorem arm64RawSimdRel_immShift_readsRd_iff {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hRd : simdImmShiftReadsRd q op opc = true)
    (vd vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId [.v128 vd, .v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdImmShiftVal q op immh immb opc vd vn = some v ∧
        outs = [.v128 v] := by
  unfold_raw_rel_toRawId
  simp only [hValid, hRd,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- `LD1R` scalar-to-vector lane replication relation (`0x130..0x137`). -/
public theorem arm64RawSimdRel_simdReplicate (q : Bool) (size : BitVec 2)
    (v : BitVec (simdSizeToW size).bits) :
    arm64RawSimdRel (SimdRawKey.simdReplicate q size).toRawId
      [.int (simdSizeToW size) v] [.v128 (simdReplicateVal q size (v.zeroExtend 128))] := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;>
    (unfold_raw_rel_toRawId_eq; rfl)

/-- Single-lane insert relation (`0xa00..0xa3f`) for `LD1` single-structure lane loads. -/
public theorem arm64RawSimdRel_simdLaneInsert (w : W) (idx : BitVec 4)
    (vt : BitVec 128) (v : BitVec w.bits) :
    arm64RawSimdRel (SimdRawKey.simdLaneInsert w idx).toRawId
      [.v128 vt, .int w v] [.v128 (setSimdLane vt w.bits idx.toNat (v.zeroExtend 128))] := by
  cases w <;> unfold_raw_rel_toRawId_eq

/-- Single-lane extract relation (`0xa40..0xa7f`) for `ST1` single-structure lane stores. -/
public theorem arm64RawSimdRel_simdLaneExtract (w : W) (idx : BitVec 4) (vt : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdLaneExtract w idx).toRawId
      [.v128 vt] [.int w ((getSimdLane vt w.bits idx.toNat).truncate w.bits)] := by
  cases w <;> unfold_raw_rel_toRawId_eq

/-- Multi-structure deinterleave relations (`0xb00..0xb7f`) for `LD2`/`LD3`/`LD4`. -/
public theorem arm64RawSimdRel_simdDeinterleave2 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 regIdx = true) (c0 c1 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 0#2 regIdx).toRawId
      [.v128 c0, .v128 c1] [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

public theorem arm64RawSimdRel_simdDeinterleave3 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 regIdx = true) (c0 c1 c2 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 1#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2]
      [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

public theorem arm64RawSimdRel_simdDeinterleave4 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 regIdx = true) (c0 c1 c2 c3 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 2#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2, .v128 c3]
      [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

/-- Multi-structure interleave relations (`0xb80..0xbff`) for `ST2`/`ST3`/`ST4`. -/
public theorem arm64RawSimdRel_simdInterleave2 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 chunkIdx = true) (v0 v1 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 0#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1]
      [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

public theorem arm64RawSimdRel_simdInterleave3 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 chunkIdx = true) (v0 v1 v2 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 1#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2]
      [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

public theorem arm64RawSimdRel_simdInterleave4 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 chunkIdx = true) (v0 v1 v2 v3 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 2#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2, .v128 v3]
      [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)] := by
  unfold_raw_rel_toRawId_eq; exact ite_true_of hValid

end ProofLib.Arm64.V4
