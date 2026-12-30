/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodePrefix
public import X86.Trusted.ISA.DecodeAvx

/-!
# x86-64 VEX Prefix (`0xC4` / `0xC5`) & BMI1/BMI2 + AVX Dispatch (`X86.Trusted.ISA.DecodeVex`)

Dispatches 3-byte (`0xC4`) and 2-byte (`0xC5`) VEX instructions (`decodeVex3Instr`,
`decodeVex2Instr`), decoding VEX-encoded BMI1 (`ANDN`, `BEXTR`, `BLSI`, `BLSMSK`, `BLSR`) and
BMI2 (`BZHI`, `MULX`, `PDEP`, `PEXT`, `RORX`, `SHLX`, `SHRX`, `SARX`) scalar instructions and
falling back to `decodeVexVectorInstr` (`X86.Trusted.ISA.DecodeAvx`) for all `AVX`/`AVX2`/
`F16C`/`FMA3` vector instructions while enforcing Intel SDM Vol. 2A §2.3 prefix legality.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-- Decode opmask register width from `(pp, W)` for `KMOV{W,B,Q,D}` (`90`/`91`), `KAND*`/`KOR*`/
    `KXNOR*`/`KXOR*`/`KADD*`, `KNOT*`, `KORTEST*`, and `KTEST*` (`NP+W0 = W16`, `66+W0 = B8`,
    `NP+W1 = Q64`, `66+W1 = D32`). -/
@[inline] def decodeOpmaskSize (pp : BitVec 2) (w : Bool) : Option OpSize :=
  match pp.toNat, w with
  | 0, false => some .W16
  | 1, false => some .B8
  | 0, true  => some .Q64
  | 1, true  => some .D32
  | _, _     => none

/-- Decode opmask register width from `(pp, W)` for GPR-transfer `KMOV{W,B,D,Q}` (`92`/`93`:
    `NP+W0 = W16`, `66+W0 = B8`, `F2+W0 = D32`, `F2+W1 = Q64`). -/
@[inline] def decodeOpmaskGprSize (pp : BitVec 2) (w : Bool) : Option OpSize :=
  match pp.toNat, w with
  | 0, false => some .W16
  | 1, false => some .B8
  | 3, false => some .D32
  | 3, true  => some .Q64
  | _, _     => none

/-- Decode VEX-encoded AVX-512 opmask instructions (`KMOV*`, `KAND*`, `KANDN*`, `KOR*`, `KXNOR*`,
    `KXOR*`, `KADD*`, `KNOT*`, `KSHIFTL*`, `KSHIFTR*`, `KORTEST*`, `KTEST*`), shared across both
    3-byte (`0xC4`) and 2-byte (`0xC5`) VEX paths. -/
def decodeVexOpmaskInstr (pfx : Prefixes) (vex : VexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) := do
  let vpfx := vex.toModRmPrefixes pfx
  match vex.mmmmm.toNat, op.toNat with
  -- Map 0F: KMOV{W,B,Q,D} k1, k2/m (VEX.L0.{NP/66}.0F.W{0/1} 90 /r, RM; vvvv = 1111b, VEX.R = 1)
  | 1, 0x90 =>
    if vex.l || vex.r || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      let dst := KMaskRm.kreg (KMaskReg.ofBits3 m.regBits)
      let src := match m.mem with
        | some addr => KMaskRm.mem addr
        | none      => KMaskRm.kreg (KMaskReg.ofBits3 m.rmBits)
      pure (.opmaskMov sz dst src, c1.pos)
  -- Map 0F: KMOV{W,B,Q,D} m, k1 (VEX.L0.{NP/66}.0F.W{0/1} 91 /r, MR; memory only, vvvv = 1111b, VEX.R = 1)
  | 1, 0x91 =>
    if vex.l || vex.r || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr => pure (.opmaskMov sz (.mem addr) (.kreg (KMaskReg.ofBits3 m.regBits)), c1.pos)
      | none      => none
  -- Map 0F: KMOV{W,B,D,Q} k1, r32/r64 (VEX.L0.{NP/66/F2}.0F.W{0/1} 92 /r, RR; reg only, vvvv = 1111b, VEX.R = 1)
  | 1, 0x92 =>
    if vex.l || vex.r || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskGprSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let dst := KMaskRm.kreg (KMaskReg.ofBits3 m.regBits)
        let src := KMaskRm.gpr (Reg64.ofRexBit vex.b m.rmBits)
        pure (.opmaskMov sz dst src, c1.pos)
  -- Map 0F: KMOV{W,B,D,Q} r32/r64, k1 (VEX.L0.{NP/66/F2}.0F.W{0/1} 93 /r, RR; reg only, vvvv = 1111b)
  | 1, 0x93 =>
    if vex.l || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskGprSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let dst := KMaskRm.gpr (Reg64.ofRexBit vex.r m.regBits)
        let src := KMaskRm.kreg (KMaskReg.ofBits3 m.rmBits)
        pure (.opmaskMov sz dst src, c1.pos)
  -- Map 0F: KAND/KANDN/KOR/KXNOR/KXOR/KADD k1, k2, k3 (VEX.L1.{NP/66}.0F.W{0/1} {41,42,45,46,47,4A} /r, RVR; VEX.R = 1)
  | 1, 0x41 | 1, 0x42 | 1, 0x45 | 1, 0x46 | 1, 0x47 | 1, 0x4A =>
    if !vex.l || vex.r || vex.vvvv.getLsbD 3 then none
    else
      let sz ← decodeOpmaskSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let binOp : OpmaskBinOp :=
          match op.toNat with
          | 0x41 => .kand
          | 0x42 => .kandn
          | 0x45 => .kor
          | 0x46 => .kxnor
          | 0x47 => .kxor
          | _    => .kadd
        let dst := KMaskReg.ofBits3 m.regBits
        let src1 := KMaskReg.ofBits3 (vex.vvvv.extractLsb' 0 3)
        let src2 := KMaskReg.ofBits3 m.rmBits
        pure (.opmaskBin binOp sz dst src1 src2, c1.pos)
  -- Map 0F: KNOT{W,B,Q,D} k1, k2 (VEX.L0.{NP/66}.0F.W{0/1} 44 /r, RR; reg only, vvvv = 1111b, VEX.R = 1)
  | 1, 0x44 =>
    if vex.l || vex.r || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else pure (.opmaskNot sz (KMaskReg.ofBits3 m.regBits) (KMaskReg.ofBits3 m.rmBits), c1.pos)
  -- Map 0F: KORTEST (98) / KTEST (99) k1, k2 (VEX.L0.{NP/66}.0F.W{0/1} 98/99 /r, RR; reg only, vvvv = 1111b, VEX.R = 1)
  | 1, 0x98 | 1, 0x99 =>
    if vex.l || vex.r || vex.vvvv != 0#4 then none
    else
      let sz ← decodeOpmaskSize vex.pp vex.w
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let tOp : OpmaskTestOp := if op.toNat == 0x98 then .kortest else .ktest
        pure (.opmaskTest tOp sz (KMaskReg.ofBits3 m.regBits) (KMaskReg.ofBits3 m.rmBits), c1.pos)
  -- Map 0F3A: KSHIFTR{B,W,D,Q} (30/31) / KSHIFTL{B,W,D,Q} (32/33) (VEX.L0.66.0F3A.W{0/1} 30..33 /r ib, RRI; VEX.R = 1)
  | 3, 0x30 | 3, 0x31 | 3, 0x32 | 3, 0x33 =>
    if vex.l || vex.r || vex.pp != 1#2 || vex.vvvv != 0#4 then none
    else
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let (imm, c2) ← c1.readU8
        let sOp : OpmaskShiftOp := if op.toNat ≤ 0x31 then .kshiftr else .kshiftl
        let isDQ := op.toNat == 0x31 || op.toNat == 0x33
        let sz : OpSize :=
          if isDQ then (if vex.w then .Q64 else .D32)
          else (if vex.w then .W16 else .B8)
        pure (.opmaskShift sOp sz (KMaskReg.ofBits3 m.regBits) (KMaskReg.ofBits3 m.rmBits) imm, c2.pos)
  | _, _ => none

/-- Decode a 3-byte VEX (`0xC4`) instruction: BMI1/BMI2 scalar GP instructions (requiring
    `VEX.L = 0`), VEX-encoded AVX-512 opmask instructions, and `AVX`/`AVX2`/`F16C`/`FMA3`
    vector instructions via `decodeVexVectorInstr`.
    Rejects forbidden preceding prefixes (`LOCK`/`66`/`F2`/`F3`/`REX`). -/
def decodeVex3Instr (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  if !pfx.allowsVex then none
  let (vex, c1) ← decodeVex3 c
  let (op, c2) ← c1.readU8
  let vpfx := vex.toModRmPrefixes pfx
  let sz : OpSize := if vex.w then .Q64 else .D32
  match vex.mmmmm.toNat, vex.pp.toNat, op.toNat with
  -- BMI1: ANDN r32a/r64a, r32b/r64b, r/m32/m64: VEX.LZ.0F38.W0/W1 F2 /r (RVM)
  | 2, 0, 0xF2 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.andn sz (m.reg64 vpfx) vex.vvvvReg (m.rmOp vpfx false), c3.pos)
  -- BMI1: BLSR (/1), BLSMSK (/2), BLSI (/3): VEX.LZ.0F38.W0/W1 F3 /1..3 (VM)
  | 2, 0, 0xF3 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      match m.regBits.toNat with
      | 1 => pure (.blsr sz vex.vvvvReg (m.rmOp vpfx false), c3.pos)
      | 2 => pure (.blsmsk sz vex.vvvvReg (m.rmOp vpfx false), c3.pos)
      | 3 => pure (.blsi sz vex.vvvvReg (m.rmOp vpfx false), c3.pos)
      | _ => none
  -- BMI2: BZHI r32a/r64a, r/m32/m64, r32b/r64b: VEX.LZ.0F38.W0/W1 F5 /r (RMV)
  | 2, 0, 0xF5 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.bzhi sz (m.reg64 vpfx) (m.rmOp vpfx false) vex.vvvvReg, c3.pos)
  -- BMI1: BEXTR r32a/r64a, r/m32/m64, r32b/r64b: VEX.LZ.0F38.W0/W1 F7 /r (RMV)
  | 2, 0, 0xF7 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.bextr sz (m.reg64 vpfx) (m.rmOp vpfx false) vex.vvvvReg, c3.pos)
  -- BMI2: PEXT r32a/r64a, r32b/r64b, r/m32/m64: VEX.LZ.F3.0F38.W0/W1 F5 /r (RVM)
  | 2, 2, 0xF5 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.pext sz (m.reg64 vpfx) vex.vvvvReg (m.rmOp vpfx false), c3.pos)
  -- BMI2: PDEP r32a/r64a, r32b/r64b, r/m32/m64: VEX.LZ.F2.0F38.W0/W1 F5 /r (RVM)
  | 2, 3, 0xF5 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.pdep sz (m.reg64 vpfx) vex.vvvvReg (m.rmOp vpfx false), c3.pos)
  -- BMI2: MULX r32a/r64a, r32b/r64b, r/m32/m64: VEX.LZ.F2.0F38.W0/W1 F6 /r (RVM)
  | 2, 3, 0xF6 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.mulx sz (m.reg64 vpfx) vex.vvvvReg (m.rmOp vpfx false), c3.pos)
  -- BMI2: SHLX r32a/r64a, r/m32/m64, r32b/r64b: VEX.LZ.66.0F38.W0/W1 F7 /r (RMV)
  | 2, 1, 0xF7 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.shlx sz (m.reg64 vpfx) (m.rmOp vpfx false) vex.vvvvReg, c3.pos)
  -- BMI2: SARX r32a/r64a, r/m32/m64, r32b/r64b: VEX.LZ.F3.0F38.W0/W1 F7 /r (RMV)
  | 2, 2, 0xF7 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.sarx sz (m.reg64 vpfx) (m.rmOp vpfx false) vex.vvvvReg, c3.pos)
  -- BMI2: SHRX r32a/r64a, r/m32/m64, r32b/r64b: VEX.LZ.F2.0F38.W0/W1 F7 /r (RMV)
  | 2, 3, 0xF7 =>
    if vex.l then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      pure (.shrx sz (m.reg64 vpfx) (m.rmOp vpfx false) vex.vvvvReg, c3.pos)
  -- BMI2: RORX r32/r64, r/m32/m64, imm8: VEX.LZ.F2.0F3A.W0/W1 F0 /r ib (RMI; VEX.vvvv = 1111b)
  | 3, 3, 0xF0 =>
    if vex.l || vex.vvvv != 0#4 then none
    else
      let (m, c3) ← decodeModRM vpfx c2
      let (imm, c4) ← c3.readU8
      pure (.rorx sz (m.reg64 vpfx) (m.rmOp vpfx false) imm, c4.pos)
  | _, _, _ =>
    match decodeVexOpmaskInstr pfx vex op c2 with
    | some r => some r
    | none   => decodeVexVectorInstr pfx vex op c2

/-- Decode a 2-byte VEX (`0xC5`) instruction: VEX-encoded opmask (`0F.W0`) or `decodeVexVectorInstr`.
    Rejects forbidden preceding prefixes (`LOCK`/`66`/`F2`/`F3`/`REX`). -/
def decodeVex2Instr (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  if !pfx.allowsVex then none
  let (vex, c1) ← decodeVex2 c
  let (op, c2) ← c1.readU8
  match decodeVexOpmaskInstr pfx vex op c2 with
  | some r => some r
  | none   => decodeVexVectorInstr pfx vex op c2

end X86
