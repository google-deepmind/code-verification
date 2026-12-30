/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesSimdMem
public import ProofLib.Arm64.V4.Arm64RulesMemExt

/-!
# Fast-State Cert 1 Memory, SIMD Memory, & Extended Memory Checker Definitions (`ProofLib.Arm64.V4.Arm64FastRulesMemDefs`)

Pure `@[expose]` fast-state memory checker definitions shared between `Arm64AtomBridge.Checkers`
and the soundness proofs in `ProofLib.Arm64.V4.Arm64FastRulesMem`.

- **Layer / Role**: AArch64 V4 L0 → L1 fast memory checker definitions (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-- Structural `Int` equality avoiding `DecidableEq Int`. -/
@[expose] def intEqFast : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Structural `Int` less-or-equal avoiding `DecidableLE Int`. -/
@[expose] def intLeFast : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

/-- Pure `Nat.beq` check for whether a register is a tracked GPR (`X0..X30`), avoiding `dite`. -/
@[expose] def isTrackedGprFast : Reg → Bool
  | .gpr idx => !(Nat.beq idx.toNat 31)
  | _ => false

/-- Direct `FastLocMap` version of `lookupRegOps` (zero `dite` / `LocMap.lookup`). -/
@[expose] def lookupRegOpsFast (fm : FastLocMap) (r : Reg) : Option (List Op × Nat × VarId) :=
  match r with
  | .xzr => some ([.pure (.const .w64 0#64) []], 1, 0)
  | _ =>
      match fm.lookupReg true r with
      | some v => some ([], 0, v)
      | none => none

/-- Direct `FastLocMap` version of `lookupReg32Op` (zero `dite` / `LocMap.lookup`). -/
@[expose] def lookupReg32OpFast (fm : FastLocMap) (r : Reg) : Option Op :=
  match r with
  | .xzr => some (.pure (.const .w32 0#32) [])
  | _ =>
      match fm.lookupReg false r with
      | none => none
      | some vVar => some (.pure (.trunc .w64 .w32) [vVar])

/-- Direct zero-`dite` version of `ldp32ExtOps`. -/
@[expose] def ldp32ExtOpsFast (signed : Bool) (rt1 rt2 : Reg) :
    List Op × Nat × VarId × VarId :=
  match signed with
  | true => ([.pure (.sext .w32 .w64) [3], .pure (.sext .w32 .w64) [1]], 2, 1, 0)
  | false =>
      let has1 := isTrackedGprFast rt1
      let has2 := isTrackedGprFast rt2
      let ops1 : List Op := match has1 with | true => [.pure (.zext .w32 .w64) [3]] | false => []
      let k1 : Nat := match has1 with | true => 1 | false => 0
      let ops2 : List Op := match has2 with | true => [.pure (.zext .w32 .w64) [k1]] | false => []
      let k2 : Nat := match has2 with | true => 1 | false => 0
      (ops1 ++ ops2, Nat.add k1 k2, k2, 0)

/-- Zero-`Decidable` version of `checkSpillDemote`. -/
@[expose] def checkSpillDemoteFast (desc : SpillSlotDesc) (curSpOffset imm slotOff : Int)
    (w : MemW) : Bool :=
  intEqFast (curSpOffset + imm) (desc.offsetFromEntrySp + slotOff) &&
  intLeFast 0 slotOff &&
  intLeFast (slotOff + Int.ofNat w.bytes) (Int.ofNat desc.size)

/-- Fast `checkSpillDemotePrefix` operating directly on `FastStepState` with O(1) empty-spills exit. -/
@[expose] def checkSpillDemotePrefixFast
    (fst : FastStepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match fst.spills with
  | [] => none
  | _ :: _ =>
      match ops with
      | .pure (.allocaAddr slot slotOff) [] :: rest =>
          match fst.spills.any (fun desc =>
              Nat.beq desc.slot slot &&
              checkSpillDemoteFast desc fst.spOffset imm.toInt slotOff accessW) with
          | false => none
          | true =>
              let expectedTail : List Op :=
                [ .pure (.const .w64 imm) [],
                  .pure (.bin .add .w64) [Nat.add spVar 2, 0],
                  .pure (.cmp .eq .w64) [2, 0],
                  .assert 0 ] ++ spAlignAssertOps (Nat.add spVar 4)
              match stripPrefixOps? rest expectedTail with
              | some restTail =>
                  some { pushed := 8, eaVar := 7, wbVar? := none, restOps := restTail }
              | none => none
      | _ => none

/-- Fast `checkAddrOps` over `FastStepState`, using `lookupRegOpsFast`, `stripPrefixOps?`, and
    pure `Nat` comparisons with zero `dite` / `Decidable`. -/
@[expose] def checkAddrOpsFast
    (fst : FastStepState) (addr : AddrMode) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match addr with
  | .Offset base imm | .UnscaledOffset base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let spillRes? : Option AddrCheckRes :=
            match base with
            | .sp => checkSpillDemotePrefixFast fst bVar imm accessW ops
            | _ => none
          match spillRes? with
          | some res => some res
          | none =>
              let (spOps, ks, bVar1) := baseSpOps base bVar
              let basePref := bOps ++ spOps
              match Nat.beq imm.toNat 0 with
              | true => matchOpsPrefix ops basePref (Nat.add kb ks) bVar1 none
              | false =>
                  let addPref := basePref ++
                    [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
                  matchOpsPrefix ops addPref (Nat.add (Nat.add kb ks) 2) 0 none
  | .PreIndex base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
          matchOpsPrefix ops pref (Nat.add (Nat.add kb ks) 2) 0 (some 0)
  | .PostIndex base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
          matchOpsPrefix ops pref (Nat.add (Nat.add kb ks) 2) (Nat.add bVar1 2) (some 0)
  | .RegOffset base index ext amount =>
      match Nat.blt amount 64 with
      | false => none
      | true =>
          match lookupRegOpsFast fst.flm base, lookupRegOpsFast fst.flm index with
          | some (bOps, kb, bVar), some (iOps, ki, iVar0) =>
              let (spOps, ks, bVar1) := baseSpOps base bVar
              let iVar := match Nat.beq ki 0 with
                | true => Nat.add (Nat.add iVar0 kb) ks
                | false => iVar0
              let (eOps, ke, eVar) := extendIdxOps iVar ext amount
              let pref := bOps ++ spOps ++ iOps ++ eOps ++
                [.pure (.bin .add .w64) [Nat.add (Nat.add bVar1 ki) ke, eVar]]
              matchOpsPrefix ops pref (Nat.add (Nat.add (Nat.add (Nat.add kb ks) ki) ke) 1) 0 none
          | _, _ => none

/-- Fast `checkAddrWbUpdate` on `FastStepState` / `FastLocMap`, using `maskHasGprIdx`,
    `canWriteGprIdxFast`, and `setGprIdx` with zero `dite` or `PreservedMap` traversal. -/
@[expose] def checkAddrWbUpdateFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (fmCur : FastLocMap) (wbVar? : Option VarId) :
    Option (FastLocMap × Int) :=
  match addr, wbVar? with
  | .PreIndex base imm, some wbV | .PostIndex base imm, some wbV =>
      match base with
      | .sp =>
          match maskHasGprIdx fst.inRegMask 31 with
          | true => none
          | false => some (fmCur.setGprIdx 31 wbV, fst.spOffset + imm.toInt)
      | .xzr => some (fmCur, fst.spOffset)
      | .gpr idx =>
          let n := idx.toNat
          match Nat.beq n 31 with
          | true => some (fmCur, fst.spOffset)
          | false =>
              match canWriteGprIdxFast cc fst n with
              | true => some (fmCur.setGprIdx n wbV, fst.spOffset)
              | false => none
  | .Offset _ _, none | .UnscaledOffset _ _, none | .RegOffset _ _ _ _, none =>
      some (fmCur, fst.spOffset)
  | _, _ => none

/-- Fast `checkGprWriteUpdate` on `FastStepState` / `FastLocMap` (zero `dite` / `LocMap.set`). -/
@[expose] def checkGprWriteUpdateFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (rt : Reg) (fmCur : FastLocMap) (valVar : VarId) : Option FastLocMap :=
  match rt with
  | .sp => none
  | .xzr => some fmCur
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some fmCur
      | false =>
          match canWriteGprIdxFast cc fst n with
          | true => some (fmCur.setGprIdx n valVar)
          | false => none

/-- Fast `checkVRegWriteUpdate` on `FastStepState` / `FastLocMap` (zero `dite` / `LocMap.set`). -/
@[expose] def checkVRegWriteUpdateFast (fst : FastStepState)
    (vt : VReg) (fmCur : FastLocMap) (valVar : VarId) : Option FastLocMap :=
  match canWriteVRegIdxFast fst vt.toNat with
  | true => some (fmCur.setVRegIdx vt.toNat valVar)
  | false => none

/-- Strip `expected` from `res.restOps`, shift `fst.flm`, and apply writeback. -/
@[expose] def finishAddrStoreFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat) :
    Option (FastStepState × List Op) :=
  match stripPrefixOps? res.restOps expected with
  | none => none
  | some opsRest =>
      match checkAddrWbUpdateFast cc fst addr (fst.flm.shift (Nat.add res.pushed tailShift))
          (res.wbVar?.map (Nat.add · tailShift)) with
      | none => none
      | some (fm1, spOff1) => some ({ fst with flm := fm1, spOffset := spOff1 }, opsRest)

/-- Strip `expected`, apply writeback, and write 1 GPR destination `rt := v`. -/
@[expose] def finishAddrLoad1GprFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (rt : Reg) (v : VarId) : Option (FastStepState × List Op) :=
  match finishAddrStoreFast cc fst addr res expected tailShift with
  | none => none
  | some (fst1, opsRest) =>
      match checkGprWriteUpdateFast cc fst rt fst1.flm v with
      | none => none
      | some fm2 => some ({ fst1 with flm := fm2 }, opsRest)

/-- Strip `expected`, apply writeback, and write 2 GPR destinations `rt1 := v1`, `rt2 := v2`. -/
@[expose] def finishAddrLoad2GprFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (rt1 rt2 : Reg) (v1 v2 : VarId) : Option (FastStepState × List Op) :=
  match finishAddrLoad1GprFast cc fst addr res expected tailShift rt1 v1 with
  | none => none
  | some (fst1, opsRest) =>
      match checkGprWriteUpdateFast cc fst rt2 fst1.flm v2 with
      | none => none
      | some fm3 => some ({ fst1 with flm := fm3 }, opsRest)

/-- Strip `expected`, apply writeback, and write 1 vector register destination `vt := v`. -/
@[expose] def finishAddrLoad1VRegFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (vt : VReg) (v : VarId) : Option (FastStepState × List Op) :=
  match finishAddrStoreFast cc fst addr res expected tailShift with
  | none => none
  | some (fst1, opsRest) =>
      match checkVRegWriteUpdateFast fst vt fst1.flm v with
      | none => none
      | some fm2 => some ({ fst1 with flm := fm2 }, opsRest)

/-- Strip `expected`, apply writeback, and write 2 vector register destinations `vt1 := v1`, `vt2 := v2`. -/
@[expose] def finishAddrLoad2VRegFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (vt1 vt2 : VReg) (v1 v2 : VarId) : Option (FastStepState × List Op) :=
  match finishAddrLoad1VRegFast cc fst addr res expected tailShift vt1 v1 with
  | none => none
  | some (fst1, opsRest) =>
      match checkVRegWriteUpdateFast fst vt2 fst1.flm v2 with
      | none => none
      | some fm3 => some ({ fst1 with flm := fm3 }, opsRest)

/-- Fast direct-prefix checker for scalar loads (`.ldr w sz signed rt addr`). -/
@[expose] def checkLdrInsnFast (cc : CallConv Arm64Loc) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr (arm64MemWidthToMemW sz) remOps with
  | none => none
  | some res =>
      let extOps := loadExtOps w sz signed
      finishAddrLoad1GprFast cc fst addr res (.load (arm64MemWidthToMemW sz) res.eaVar :: extOps)
        (Nat.add 1 extOps.length) rt 0

/-- Fast direct-prefix checker for scalar stores (`.str sz rt addr`). -/
@[expose] def checkStrInsnFast (cc : CallConv Arm64Loc) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr (arm64MemWidthToMemW sz) remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt with
      | none => none
      | some (vOps, kv, vVar) =>
          let ti := strTruncInfo sz res.eaVar vVar kv
          finishAddrStoreFast cc fst addr res
            (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1])
            (Nat.add kv ti.2.1)

/-- Fast direct-prefix checker for packed 32-bit pair loads (`LDP Wt1, Wt2` / `LDPSW Xt1, Xt2`). -/
@[expose] def checkLdp32InsnFast (cc : CallConv Arm64Loc) (w : RegWidth) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match w, signed with
  | .W32, false | .W64, true =>
      match checkAddrOpsFast fst addr .w64 remOps with
      | none => none
      | some res =>
          let extOp : CorePureOp := match signed with | true => .sext .w32 .w64 | false => .zext .w32 .w64
          let expected : List Op :=
            [ .load .w64 res.eaVar, .pure (.trunc .w64 .w32) [0], .pure extOp [0],
              .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
              .pure (.trunc .w64 .w32) [0], .pure extOp [0] ]
          finishAddrLoad2GprFast cc fst addr res expected 7 rt1 rt2 4 0
  | _, _ => none

/-- Fast direct-prefix checker for packed 32-bit pair stores (`STP Wt1, Wt2`). -/
@[expose] def checkStp32InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOpsFast (fst.flm.shift (Nat.add res.pushed k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let v1' := Nat.add v1Var k2
              let ea' := Nat.add (Nat.add res.eaVar k1) k2
              let packTail : List Op :=
                [ .pure (.const .w64 0xffffffff#64) [], .pure (.bin .and .w64) [Nat.add v1' 1, 0],
                  .pure (.const .w64 32#64) [], .pure (.bin .shl .w64) [Nat.add v2Var 3, 0],
                  .pure (.bin .or .w64) [2, 0], .store .w64 (Nat.add ea' 5) 0 ]
              finishAddrStoreFast cc fst addr res (v1Ops ++ v2Ops ++ packTail)
                (Nat.add (Nat.add k1 k2) 5)

/-- Fast direct-prefix checker for SIMD/FP loads (`LDR`/`LDUR` SIMD across all widths). -/
@[expose] def checkLdrSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match v128FromRawId? sz with
      | none => finishAddrLoad1VRegFast cc fst addr res [.load mw res.eaVar] 1 vt 0
      | some rid => finishAddrLoad1VRegFast cc fst addr res [.load mw res.eaVar, .isaRaw rid [0]] 2 vt 0

/-- Fast direct-prefix checker for SIMD/FP stores (`STR`/`STUR` SIMD across all widths). -/
@[expose] def checkStrSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match (fst.flm.shift res.pushed).lookupVRegIdx vt.toNat with
      | none => none
      | some vVar =>
          match v128ToRawId? sz with
          | none => finishAddrStoreFast cc fst addr res [.store mw res.eaVar vVar] 0
          | some rid =>
              finishAddrStoreFast cc fst addr res [.isaRaw rid [vVar], .store mw (Nat.add res.eaVar 1) 0] 1

/-- Fast direct-prefix checker for SIMD/FP pair loads (`LDP` SIMD across all widths). -/
@[expose] def checkLdpSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match v128FromRawId? sz with
      | none =>
          let expected : List Op :=
            [ .load mw res.eaVar, .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load mw 0 ]
          finishAddrLoad2VRegFast cc fst addr res expected 4 vt1 vt2 3 0
      | some rid =>
          let expectedI : List Op :=
            [ .load mw res.eaVar, .isaRaw rid [0], .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0], .load mw 0, .isaRaw rid [0] ]
          let expectedB : List Op :=
            [ .load mw res.eaVar, .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load mw 0,
              .isaRaw rid [3], .isaRaw rid [1] ]
          match finishAddrLoad2VRegFast cc fst addr res expectedI 6 vt1 vt2 4 0 with
          | some r => some r
          | none => finishAddrLoad2VRegFast cc fst addr res expectedB 6 vt1 vt2 1 0

/-- Fast direct-prefix checker for SIMD/FP pair stores (`STP` SIMD across all widths). -/
@[expose] def checkStpSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      let fm0 := fst.flm.shift res.pushed
      match fm0.lookupVRegIdx vt1.toNat, fm0.lookupVRegIdx vt2.toNat with
      | some v1Var, some v2Var =>
          match v128ToRawId? sz with
          | none =>
              let expected : List Op :=
                [ .store mw res.eaVar v1Var, .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [Nat.add res.eaVar 1, 0], .store mw 0 (Nat.add v2Var 2) ]
              finishAddrStoreFast cc fst addr res expected 2
          | some rid =>
              let expectedI : List Op :=
                [ .isaRaw rid [v1Var], .store mw (Nat.add res.eaVar 1) 0,
                  .pure (.const .w64 step) [], .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0],
                  .isaRaw rid [Nat.add v2Var 3], .store mw 1 0 ]
              let expectedB : List Op :=
                [ .isaRaw rid [v1Var], .isaRaw rid [Nat.add v2Var 1],
                  .store mw (Nat.add res.eaVar 2) 1, .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0], .store mw 0 2 ]
              match finishAddrStoreFast cc fst addr res expectedI 4 with
              | some r => some r
              | none => finishAddrStoreFast cc fst addr res expectedB 4
      | _, _ => none

/-- Unified fast direct-prefix checker for hot scalar & SIMD memory instructions handled by
    `findArm64InsnSplitFast` (`.ldr`, `.str`, 32-bit/signed-64 `.ldp`, 32-bit `.stp`,
    `.ldrSimd`, `.strSimd`, `.ldpSimd`, `.stpSimd`). -/
@[expose] def checkArm64MemOrSimdFast (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match insn with
  | .ldr w sz signed rt addr => checkLdrInsnFast cc w sz signed rt addr fst remOps
  | .str sz rt addr => checkStrInsnFast cc sz rt addr fst remOps
  | .ldp w signed rt1 rt2 addr => checkLdp32InsnFast cc w signed rt1 rt2 addr fst remOps
  | .stp .W32 rt1 rt2 addr => checkStp32InsnFast cc rt1 rt2 addr fst remOps
  | .ldrSimd sz vt addr => checkLdrSimdInsnFast cc sz vt addr fst remOps
  | .strSimd sz vt addr => checkStrSimdInsnFast cc sz vt addr fst remOps
  | .ldpSimd sz vt1 vt2 addr => checkLdpSimdInsnFast cc sz vt1 vt2 addr fst remOps
  | .stpSimd sz vt1 vt2 addr => checkStpSimdInsnFast cc sz vt1 vt2 addr fst remOps
  | _ => none

/-- Fast direct-prefix checker for general 64-bit pair loads (`LDP Xt1, Xt2, addr`). -/
@[expose] def checkLdp64InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      let expected : List Op :=
        [ .load .w64 res.eaVar, .pure (.const .w64 8#64) [],
          .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load .w64 0 ]
      finishAddrLoad2GprFast cc fst addr res expected 4 rt1 rt2 3 0

/-- Fast direct-prefix checker for general 64-bit pair stores (`STP Xt1, Xt2, addr`). -/
@[expose] def checkStp64InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOpsFast (fst.flm.shift (Nat.add res.pushed k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let ea1 := Nat.add (Nat.add res.eaVar k1) k2
              let expected : List Op :=
                v1Ops ++ v2Ops ++
                [ .store .w64 ea1 (Nat.add v1Var k2), .pure (.const .w64 8#64) [],
                  .pure (.bin .add .w64) [Nat.add ea1 1, 0], .store .w64 0 (Nat.add v2Var 2) ]
              finishAddrStoreFast cc fst addr res expected (Nat.add (Nat.add k1 k2) 2)

/-- Fast direct-prefix checker for general 32-bit pair loads (`LDP Wt1, Wt2` / `LDPSW Xt1, Xt2`). -/
@[expose] def checkLdp32PairInsnFast (cc : CallConv Arm64Loc) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w32 remOps with
  | none => none
  | some res =>
      let ext := ldp32ExtOpsFast signed rt1 rt2
      let expected : List Op :=
        [ .load .w32 res.eaVar, .pure (.const .w64 4#64) [],
          .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load .w32 0 ] ++ ext.1
      finishAddrLoad2GprFast cc fst addr res expected (Nat.add 4 ext.2.1) rt1 rt2 ext.2.2.1 ext.2.2.2

/-- Fast direct-prefix checker for general 32-bit pair stores (`STP Wt1, Wt2, addr`). -/
@[expose] def checkStp32PairInsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w32 remOps with
  | none => none
  | some res =>
      match lookupReg32OpFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some v1Op =>
          match lookupReg32OpFast (fst.flm.shift (Nat.add res.pushed 1)) rt2 with
          | none => none
          | some v2Op =>
              let expected : List Op :=
                [ v1Op, v2Op, .store .w32 (Nat.add res.eaVar 2) 1,
                  .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0],
                  .store .w32 0 2 ]
              finishAddrStoreFast cc fst addr res expected 4

/-- Fast direct-prefix checker for SP-relative 1-op `allocaAddr 0` address computation. -/
@[expose] def checkSpAllocaAddrInsnFast (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn, remOps with
  | .addSubImm .W64 op rd .sp imm12 shift12, op0 :: opsRest =>
      match op, rd with
      | .ADD, .sp | .SUB, .sp | .ADDS, _ | .SUBS, _ => none
      | _, _ =>
          let imm64 : BitVec 64 :=
            match shift12 with
            | true => (imm12.zeroExtend 64) <<< 12
            | false => imm12.zeroExtend 64
          let signedImm : Int := match op with | .SUB => -imm64.toInt | _ => imm64.toInt
          let off : Int := fst.spOffset + signedImm - localBaseOff
          match arm64OpEq op0 (.pure (.allocaAddr 0 off) []) with
          | false => none
          | true =>
              match checkGprWriteUpdateFast cc fst rd (fst.flm.shift 1) 0 with
              | none => none
              | some fm' => some ({ fst with flm := fm' }, opsRest)
  | _, _ => none

/-- Fast direct-prefix checker for SP-relative 1-op `allocaAddr 0` memory accesses. -/
@[expose] def checkSpAllocaMemInsnFast (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match intEqFast (fst.spOffset % 16) 0, remOps with
  | true, op0 :: rest =>
      match insn with
      | .ldr w sz signed rt (.Offset .sp imm)
      | .ldr w sz signed rt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let extOps := loadExtOps w sz signed
              match stripPrefixOps? rest (.load (arm64MemWidthToMemW sz) 0 :: extOps) with
              | none => none
              | some opsRest =>
                  match checkGprWriteUpdateFast cc fst rt (fst.flm.shift (Nat.add 2 extOps.length)) 0 with
                  | none => none
                  | some fm' => some ({ fst with flm := fm' }, opsRest)
      | .str sz rt (.Offset .sp imm)
      | .str sz rt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match lookupRegOpsFast (fst.flm.shift 1) rt with
              | none => none
              | some (vOps, kv, vVar) =>
                  let ti := strTruncInfo sz 0 vVar kv
                  match stripPrefixOps? rest (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]) with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add 1 kv) ti.2.1) }, opsRest)
      | .str sz rt (.PostIndex .sp imm) =>
          match maskHasGprIdx fst.inRegMask 31 with
          | true => none
          | false =>
              match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset - localBaseOff)) []) with
              | false => none
              | true =>
                  match lookupRegOpsFast (fst.flm.shift 1) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ti := strTruncInfo sz 0 vVar kv
                      match stripPrefixOps? rest (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]) with
                      | none => none
                      | some opsRest =>
                          some ({ fst with
                            flm := (fst.flm.shift (Nat.add (Nat.add 1 kv) ti.2.1)).kill .sp
                            spOffset := fst.spOffset + imm.toInt }, opsRest)
      | .ldp .W32 signed rt1 rt2 (.Offset .sp imm)
      | .ldp .W32 signed rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let interleaved? : Option (FastStepState × List Op) :=
                match signed with
                | true => none
                | false =>
                    let expectedI : List Op :=
                      [ .load .w32 0, .pure (.zext .w32 .w64) [0], .pure (.const .w64 4#64) [],
                        .pure (.bin .add .w64) [3, 0], .load .w32 0, .pure (.zext .w32 .w64) [0] ]
                    match stripPrefixOps? rest expectedI with
                    | none => none
                    | some opsRest =>
                        match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 7) 4 with
                        | none => none
                        | some fm1 =>
                            match checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                            | none => none
                            | some fm2 => some ({ fst with flm := fm2 }, opsRest)
              match interleaved? with
              | some r => some r
              | none =>
                  let ext := ldp32ExtOpsFast signed rt1 rt2
                  let expectedT : List Op :=
                    [ .load .w32 0, .pure (.const .w64 4#64) [],
                      .pure (.bin .add .w64) [2, 0], .load .w32 0 ] ++ ext.1
                  match stripPrefixOps? rest expectedT with
                  | none => none
                  | some opsRest =>
                      match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift (Nat.add 5 ext.2.1)) ext.2.2.1 with
                      | none => none
                      | some fm1 =>
                          match checkGprWriteUpdateFast cc fst rt2 fm1 ext.2.2.2 with
                          | none => none
                          | some fm2 => some ({ fst with flm := fm2 }, opsRest)
      | .ldp .W64 false rt1 rt2 (.Offset .sp imm)
      | .ldp .W64 false rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let expected : List Op :=
                [ .load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0 ]
              match stripPrefixOps? rest expected with
              | none => none
              | some opsRest =>
                  match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 5) 3 with
                  | none => none
                  | some fm1 =>
                      match checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                      | none => none
                      | some fm2 => some ({ fst with flm := fm2 }, opsRest)
      | .stp .W64 rt1 rt2 (.Offset .sp imm)
      | .stp .W64 rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match lookupRegOpsFast (fst.flm.shift 1) rt1 with
              | none => none
              | some (v1Ops, k1, v1Var) =>
                  match lookupRegOpsFast (fst.flm.shift (Nat.add 1 k1)) rt2 with
                  | none => none
                  | some (v2Ops, k2, v2Var) =>
                      let ea1 := Nat.add k1 k2
                      let expected : List Op :=
                        v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 (Nat.add v1Var k2), .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [Nat.add ea1 1, 0], .store .w64 0 (Nat.add v2Var 2) ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest =>
                          some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add (Nat.add 1 k1) k2) 2) }, opsRest)
      | .stp .W32 rt1 rt2 (.Offset .sp imm)
      | .stp .W32 rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let compact? : Option (FastStepState × List Op) :=
                match lookupReg32OpFast (fst.flm.shift 1) rt1, lookupReg32OpFast (fst.flm.shift 2) rt2 with
                | some v1Op, some v2Op =>
                    let expected : List Op :=
                      [ v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                        .pure (.bin .add .w64) [3, 0], .store .w32 0 2 ]
                    match stripPrefixOps? rest expected with
                    | none => none
                    | some opsRest => some ({ fst with flm := fst.flm.shift 5 }, opsRest)
                | _, _ => none
              match compact? with
              | some r => some r
              | none =>
                  match lookupRegOpsFast (fst.flm.shift 1) rt1 with
                  | none => none
                  | some (v1Ops, k1, v1Var) =>
                      match lookupRegOpsFast (fst.flm.shift (Nat.add 1 k1)) rt2 with
                      | none => none
                      | some (v2Ops, k2, v2Var) =>
                          let ea1 := Nat.add k1 k2
                          let expected : List Op :=
                            v1Ops ++ v2Ops ++
                            [ .pure (.trunc .w64 .w32) [Nat.add v1Var k2], .store .w32 (Nat.add ea1 1) 0,
                              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [Nat.add ea1 2, 0],
                              .pure (.trunc .w64 .w32) [Nat.add v2Var 3], .store .w32 1 0 ]
                          match stripPrefixOps? rest expected with
                          | none => none
                          | some opsRest =>
                              some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add (Nat.add 1 k1) k2) 4) }, opsRest)
      | .ldrSimd sz vt (.Offset .sp imm)
      | .ldrSimd sz vt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) &&
              canWriteVRegIdxFast fst vt.toNat with
          | false => none
          | true =>
              match spAllocaV128FromRawId? sz with
              | none =>
                  match stripPrefixOps? rest [.load .w128 0] with
                  | none => none
                  | some opsRest => some ({ fst with flm := (fst.flm.shift 2).setVRegIdx vt.toNat 0 }, opsRest)
              | some rid =>
                  match stripPrefixOps? rest [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] with
                  | none => none
                  | some opsRest => some ({ fst with flm := (fst.flm.shift 3).setVRegIdx vt.toNat 0 }, opsRest)
      | .strSimd sz vt (.Offset .sp imm)
      | .strSimd sz vt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match (fst.flm.shift 1).lookupVRegIdx vt.toNat with
              | none => none
              | some vVar =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      match stripPrefixOps? rest [.store .w128 0 vVar] with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 1 }, opsRest)
                  | some rid =>
                      match stripPrefixOps? rest [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 2 }, opsRest)
      | .ldpSimd sz vt1 vt2 (.Offset .sp imm)
      | .ldpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) &&
              canWriteVRegIdxFast fst vt1.toNat && canWriteVRegIdxFast fst vt2.toNat with
          | false => none
          | true =>
              match spAllocaV128FromRawId? sz with
              | none =>
                  let expected : List Op :=
                    [ .load .w128 0, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0 ]
                  match stripPrefixOps? rest expected with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := ((fst.flm.shift 5).setVRegIdx vt1.toNat 3).setVRegIdx vt2.toNat 0 }, opsRest)
              | some rid =>
                  let mw := spAllocaSimdMemW sz
                  let expected : List Op :=
                    [ .load mw 0, .isaRaw rid [0], .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                      .pure (.bin .add .w64) [3, 0], .load mw 0, .isaRaw rid [0] ]
                  match stripPrefixOps? rest expected with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := ((fst.flm.shift 7).setVRegIdx vt1.toNat 4).setVRegIdx vt2.toNat 0 }, opsRest)
      | .stpSimd sz vt1 vt2 (.Offset .sp imm)
      | .stpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let fm1 := fst.flm.shift 1
              match fm1.lookupVRegIdx vt1.toNat, fm1.lookupVRegIdx vt2.toNat with
              | some v1Var, some v2Var =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      let expected : List Op :=
                        [ .store .w128 0 v1Var, .pure (.const .w64 16#64) [],
                          .pure (.bin .add .w64) [1, 0], .store .w128 0 (Nat.add v2Var 2) ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 3 }, opsRest)
                  | some rid =>
                      let mw := spAllocaSimdMemW sz
                      let expected : List Op :=
                        [ .isaRaw rid [v1Var], .store mw 1 0,
                          .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                          .pure (.bin .add .w64) [2, 0], .isaRaw rid [Nat.add v2Var 3], .store mw 1 0 ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 5 }, opsRest)
              | _, _ => none
      | _ => none
  | _, _ => none

/-- Fast 0-op frame-pointer setup checker (`ADD X29, SP, #imm` when `localBaseOff? = none`). -/
@[expose] def checkArm64FramePtrSetupFast (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .addSubImm .W64 .ADD (.gpr 29#5) .sp _imm12 _shift12 =>
      match canWriteGprIdxFast cc fst 29 with
      | true => some ({ fst with flm := fst.flm.kill .x29 }, remOps)
      | false => none
  | _ => none

/-- Unified fast direct-prefix extended memory checker (`checkSpAllocaAddrInsnFast`,
    `checkSpAllocaMemInsnFast`, `checkLdp64InsnFast`, `checkLdp32PairInsnFast`,
    `checkStp64InsnFast`, `checkStp32PairInsnFast`, and `checkArm64FramePtrSetupFast`). -/
@[expose] def checkArm64MemExtInsnFast (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match localBaseOff? with
  | some localBaseOff =>
      match checkSpAllocaAddrInsnFast cc localBaseOff insn fst remOps with
      | some r => some r
      | none =>
          match checkSpAllocaMemInsnFast cc localBaseOff insn fst remOps with
          | some r => some r
          | none =>
              match insn with
              | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
              | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
              | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
              | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
              | _ => none
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
      | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
      | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ => checkArm64FramePtrSetupFast cc insn fst remOps
      | _ => none

/-- Unified fast direct-prefix checker covering all hot scalar, SIMD, and non-alloca pair memory
    instructions (`LDR*`/`STR*`/32-bit & 64-bit `LDP`/`LDPSW`/`STP`, and SIMD `LDR`/`STR`/`LDP`/`STP`). -/
@[expose] def checkArm64MemInsnFast (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match checkArm64MemOrSimdFast cc insn fst remOps with
  | some r => some r
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
      | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
      | _ => none

end -- public section

end ProofLib.Arm64.V4
