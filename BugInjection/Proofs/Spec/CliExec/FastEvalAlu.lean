/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastState

/-!
# Closure-Free Scalar ALU and Addressing Helpers

Addressing-mode, SIMD-width register, memory-write agreement, and scalar ALU evaluators over
`FastState` (`fastExecAddSub*`, `fastExecLogical*`, `fastExecMoveWide`, `fastExecBitfield`,
`fastExecExtr`, `fastExecCondSelect`, `fastExecCondCompare`, `fastExecDataProc1..3`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState

theorem readVReg64_eq {fs : FastState} {s : State} (h : fs.Agrees s) (idx : BitVec 5) :
    fs.readVReg64 idx = s.readVReg64 idx := by
  simp only [FastState.readVReg64, CpuState.readVReg64, FastState.readVReg128_eq h idx]

theorem readVReg32_eq {fs : FastState} {s : State} (h : fs.Agrees s) (idx : BitVec 5) :
    fs.readVReg32 idx = s.readVReg32 idx := by
  simp only [FastState.readVReg32, CpuState.readVReg32, FastState.readVReg128_eq h idx]

theorem writeVReg64_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (idx : BitVec 5) (val : BitVec 64) :
    (fs.writeVReg64 idx val).Agrees (s.writeVReg64 idx val) :=
  FastState.writeVReg128_agrees h idx (val.zeroExtend 128)

theorem writeVReg32_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (idx : BitVec 5) (val : BitVec 32) :
    (fs.writeVReg32 idx val).Agrees (s.writeVReg32 idx val) :=
  FastState.writeVReg128_agrees h idx (val.zeroExtend 128)

def setTpidrEl0 (fs : FastState) (v : BitVec 64) : FastState :=
  withForcedBV v fun tv =>
    fs.withFields fun rg sp pc ps m _ fp bs bk ph ffs orcl oi ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tv, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

theorem setTpidrEl0_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (v : BitVec 64) :
    (setTpidrEl0 fs v).Agrees { s with tpidrEl0 := v } := by
  simp only [setTpidrEl0, withForcedBV_eq, FastState.withFields_eq]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, rfl, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

@[inline] def fastSpAligned (fs : FastState) : Bool :=
  (fs.sp &&& 0b1111#64) == 0#64

@[inline] def fastCheckRegSPAligned (fs : FastState) (r : Reg) : Bool :=
  match r with
  | .sp => fastSpAligned fs
  | _ => true

@[inline] def fastCheckAddrSPAligned (fs : FastState) (addr : AddrMode) : Bool :=
  fastCheckRegSPAligned fs addr.baseReg

theorem fastSpAligned_eq {fs : FastState} {s : State} (h : fs.Agrees s) :
    fastSpAligned fs = s.spAligned := by
  simp only [fastSpAligned, CpuState.spAligned, h.sp]

theorem fastCheckRegSPAligned_eq {fs : FastState} {s : State} (h : fs.Agrees s) (r : Reg) :
    fastCheckRegSPAligned fs r = checkRegSPAligned s r := by
  cases r <;> simp [fastCheckRegSPAligned, checkRegSPAligned, fastSpAligned_eq h]

theorem fastCheckAddrSPAligned_eq {fs : FastState} {s : State} (h : fs.Agrees s) (addr : AddrMode) :
    fastCheckAddrSPAligned fs addr = checkAddrSPAligned s addr :=
  fastCheckRegSPAligned_eq h addr.baseReg

def fastEvalAddrMode (fs : FastState) (addr : AddrMode) : BitVec 64 × Option (Reg × BitVec 64) :=
  match addr with
  | .Offset base off =>
    withForcedBV (fs.readReg64 base + off) fun ea => (ea, none)
  | .UnscaledOffset base off =>
    withForcedBV (fs.readReg64 base + off) fun ea => (ea, none)
  | .PreIndex base off =>
    withForcedBV (fs.readReg64 base + off) fun ea => (ea, some (base, ea))
  | .PostIndex base off =>
    withForcedBV (fs.readReg64 base) fun baseVal =>
      withForcedBV (baseVal + off) fun wbVal => (baseVal, some (base, wbVal))
  | .RegOffset base index ext amount =>
    withForcedBV (fs.readReg64 base + extendVal .W64 (fs.readReg64 index) ext amount) fun ea =>
      (ea, none)

theorem fastEvalAddrMode_eq {fs : FastState} {s : State} (h : fs.Agrees s) (addr : AddrMode) :
    fastEvalAddrMode fs addr = evalAddrMode s addr := by
  cases addr <;> simp [fastEvalAddrMode, evalAddrMode, FastState.readReg64_eq h]

@[inline] def applyOptPState (fs : FastState) (optPs : Option PState) : FastState :=
  match optPs with
  | some ps => fs.setPState ps
  | none => fs

theorem applyOptPState_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (optPs : Option PState) :
    (applyOptPState fs optPs).Agrees (match optPs with | some ps => s.setPState ps | none => s) := by
  cases optPs with
  | none => exact h
  | some ps => exact FastState.setPState_agrees h ps

@[inline] def applyWriteback (fs : FastState) (wb : Option (Reg × BitVec 64)) : FastState :=
  match wb with
  | some (base, newBase) => fs.writeReg64 base newBase
  | none => fs

theorem applyWriteback_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (wb : Option (Reg × BitVec 64)) :
    (applyWriteback fs wb).Agrees
      (match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s) := by
  cases wb with
  | none => exact h
  | some p => exact FastState.writeReg64_agrees h p.1 p.2


theorem writeSized_setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64) :
    (fs.setMem (fs.mem.writeSized sz addr val)).Agrees
      (s.setMem (s.mem.writeSized sz addr val)) :=
  FastState.setMem_agrees h (FastMem.writeSized_agrees h.mem sz addr val)

theorem writeSized2_setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (sz : MemWidth) (a1 : BitVec 64) (v1 : BitVec 64) (a2 : BitVec 64) (v2 : BitVec 64) :
    (fs.setMem ((fs.mem.writeSized sz a1 v1).writeSized sz a2 v2)).Agrees
      (s.setMem ((s.mem.writeSized sz a1 v1).writeSized sz a2 v2)) :=
  FastState.setMem_agrees h
    (FastMem.writeSized_agrees (FastMem.writeSized_agrees h.mem sz a1 v1) sz a2 v2)

theorem writeSimdSized_setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) :
    (fs.setMem (fs.mem.writeSimdSized sz addr val)).Agrees
      (s.setMem (s.mem.writeSimdSized sz addr val)) :=
  FastState.setMem_agrees h (FastMem.writeSimdSized_agrees h.mem sz addr val)

theorem writeSimdSized2_setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (sz : SimdMemSize) (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128) :
    (fs.setMem ((fs.mem.writeSimdSized sz a1 v1).writeSimdSized sz a2 v2)).Agrees
      (s.setMem ((s.mem.writeSimdSized sz a1 v1).writeSimdSized sz a2 v2)) :=
  FastState.setMem_agrees h
    (FastMem.writeSimdSized_agrees (FastMem.writeSimdSized_agrees h.mem sz a1 v1) sz a2 v2)

theorem writeSimdSized4_setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (sz : SimdMemSize) (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128)
    (a3 : BitVec 64) (v3 : BitVec 128) (a4 : BitVec 64) (v4 : BitVec 128) :
    (fs.setMem ((((fs.mem.writeSimdSized sz a1 v1).writeSimdSized sz a2 v2).writeSimdSized
      sz a3 v3).writeSimdSized sz a4 v4)).Agrees
      (s.setMem ((((s.mem.writeSimdSized sz a1 v1).writeSimdSized sz a2 v2).writeSimdSized
        sz a3 v3).writeSimdSized sz a4 v4)) :=
  FastState.setMem_agrees h
    (FastMem.writeSimdSized_agrees (FastMem.writeSimdSized_agrees
      (FastMem.writeSimdSized_agrees (FastMem.writeSimdSized_agrees h.mem sz a1 v1) sz a2 v2) sz a3 v3) sz a4 v4)

def fastExecAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  let (res, optPs) := evalAddSub w op x imm none
  (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecAddSubImm_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    (fastExecAddSubImm w op rd rn imm12 shift12 fs).Agrees
      (execAddSubImm w op rd rn imm12 shift12 s) := by
  simp only [fastExecAddSubImm, execAddSubImm, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

def fastExecAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let y := extendVal w (fs.readReg64 rm) ext amount
  let (res, optPs) := evalAddSub w op x y none
  (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecAddSubExt_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : AddSubOp) (rd rn rm : Reg) (ext : ExtendType) (amount : Nat) :
    (fastExecAddSubExt w op rd rn rm ext amount fs).Agrees
      (execAddSubExt w op rd rn rm ext amount s) := by
  simp only [fastExecAddSubExt, execAddSubExt, FastState.readReg_eq h, FastState.readReg64_eq h]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

def fastExecAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let y := shiftVal w (fs.readReg w rm) shift amount
  let (res, optPs) := evalAddSub w op x y none
  (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecAddSubShift_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : AddSubOp) (rd rn rm : Reg) (shift : ShiftType) (amount : Nat) :
    (fastExecAddSubShift w op rd rn rm shift amount fs).Agrees
      (execAddSubShift w op rd rn rm shift amount s) := by
  simp only [fastExecAddSubShift, execAddSubShift, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

def fastExecLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let (res, optPs) := evalLogical w op x mask fs.pstate
  (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecLogicalImm_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    (fastExecLogicalImm w op rd rn mask fs).Agrees
      (execLogicalImm w op rd rn mask s) := by
  simp only [fastExecLogicalImm, execLogicalImm, FastState.readReg_eq h, h.pstate]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

def fastExecLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let y := shiftVal w (fs.readReg w rm) shift amount
  let (res, optPs) := evalLogical w op x y fs.pstate
  (applyOptPState (fs.writeReg w rd res) optPs).advancePC

theorem fastExecLogicalShift_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : LogicalOp) (rd rn rm : Reg) (shift : ShiftType) (amount : Nat) :
    (fastExecLogicalShift w op rd rn rm shift amount fs).Agrees
      (execLogicalShift w op rd rn rm shift amount s) := by
  simp only [fastExecLogicalShift, execLogicalShift, FastState.readReg_eq h, h.pstate]
  exact FastState.advancePC_agrees (applyOptPState_agrees (FastState.writeReg_agrees h w rd _) _)

def fastExecMoveWide (w : Width) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (fs : FastState) : FastState :=
  let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
  let res : BitVec 64 :=
    match op with
    | .MOVZ => shifted
    | .MOVN => ~~~shifted
    | .MOVK =>
      let old := fs.readReg w rd
      let clearMask := ~~~(65535#64 <<< hw)
      (old &&& clearMask) ||| shifted
  (fs.writeReg w rd res).advancePC

theorem fastExecMoveWide_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : MoveWideOp) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) :
    (fastExecMoveWide w op rd imm16 hw fs).Agrees
      (execMoveWide w op rd imm16 hw s) := by
  simp only [fastExecMoveWide, execMoveWide, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecBitfield (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (fs : FastState) : FastState :=
  let dst := fs.readReg w rd
  let src := fs.readReg w rn
  let res := evalBitfield w op dst src immr imms
  (fs.writeReg w rd res).advancePC

theorem fastExecBitfield_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : BitfieldOp) (rd rn : Reg) (immr imms : Nat) :
    (fastExecBitfield w op rd rn immr imms fs).Agrees
      (execBitfield w op rd rn immr imms s) := by
  simp only [fastExecBitfield, execBitfield, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecExtr (w : Width) (rd rn rm : Reg) (lsb : Nat) (fs : FastState) : FastState :=
  let res : BitVec 64 :=
    match w with
    | .W32 =>
      let n32 := fs.readReg32 rn
      let m32 := fs.readReg32 rm
      let pair64 : BitVec 64 := n32 ++ m32
      ((pair64 >>> (lsb % 32)).truncate 32).zeroExtend 64
    | .W64 =>
      let n64 := fs.readReg64 rn
      let m64 := fs.readReg64 rm
      let pair128 : BitVec 128 := n64 ++ m64
      (pair128 >>> (lsb % 64)).truncate 64
  (fs.writeReg w rd res).advancePC

theorem fastExecExtr_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) (w : Width) (rd rn rm : Reg) (lsb : Nat) :
    (fastExecExtr w rd rn rm lsb fs).Agrees
      (execInstWithSvc svc (.extr w rd rn rm lsb) s) := by
  simp only [fastExecExtr, execInstWithSvc, FastState.readReg32_eq h, FastState.readReg64_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecCondSelect (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (fs : FastState) : FastState :=
  let holds := ConditionHolds cond fs.pstate
  let res : BitVec 64 :=
    if holds then
      fs.readReg w rn
    else
      let mVal := fs.readReg w rm
      match op with
      | .CSEL  => mVal
      | .CSINC => mVal + 1#64
      | .CSINV => ~~~mVal
      | .CSNEG => 0#64 - mVal
  (fs.writeReg w rd res).advancePC

theorem fastExecCondSelect_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : CondSelectOp) (rd rn rm : Reg) (cond : CondCode) :
    (fastExecCondSelect w op rd rn rm cond fs).Agrees
      (execCondSelect w op rd rn rm cond s) := by
  simp only [fastExecCondSelect, execCondSelect, FastState.readReg_eq h, h.pstate]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecCondCompare (w : Width) (isSub : Bool) (isImm : Bool)
    (rn : Reg) (rhs : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode)
    (fs : FastState) : FastState :=
  if ConditionHolds cond fs.pstate then
    let x := fs.readReg w rn
    let y := if isImm then rhs else fs.readReg w rm
    let op : AddSubOp := if isSub then .SUBS else .ADDS
    let (_, optPs) := evalAddSub w op x y none
    (applyOptPState fs optPs).advancePC
  else
    (fs.setPState (PState.ofBits4 nzcv)).advancePC

theorem fastExecCondCompare_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (isSub isImm : Bool) (rn : Reg) (rhs : BitVec 64) (rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode) :
    (fastExecCondCompare w isSub isImm rn rhs rm nzcv cond fs).Agrees
      (execCondCompare w isSub isImm rn rhs rm nzcv cond s) := by
  simp only [fastExecCondCompare, execCondCompare, FastState.readReg_eq h, h.pstate]
  split
  · exact FastState.advancePC_agrees (applyOptPState_agrees h _)
  · exact FastState.advancePC_agrees (FastState.setPState_agrees h _)

private theorem forIn_list_yield_scalar {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      (forIn (m := Id) xs init (fun i acc => pure (ForInStep.yield (step i acc)))).run =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, Id.run, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, pure, List.foldl_cons]
    exact forIn_list_yield_scalar step xs (step x init)

def fastReverseBits {n : Nat} (bv : BitVec n) : BitVec n :=
  (List.range' 0 n 1).foldl (fun acc i =>
    if bv.getLsbD i then acc ||| (BitVec.ofNat n 1 <<< (n - 1 - i)) else acc) 0

theorem fastReverseBits_eq {n : Nat} (bv : BitVec n) :
    fastReverseBits bv = reverseBits bv := by
  unfold fastReverseBits reverseBits
  dsimp only [bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [← forIn_list_yield_scalar (fun i acc =>
    if bv.getLsbD i then acc ||| (BitVec.ofNat n 1 <<< (n - 1 - i)) else acc) (List.range' 0 n 1) 0]
  congr 1
  apply congrArg (fun f => forIn (m := Id) (List.range' 0 n 1) (0 : BitVec n) f)
  funext i acc
  cases bv.getLsbD i <;> rfl

def fastExecDataProc1 (w : Width) (op : DataProc1Op) (rd rn : Reg) (fs : FastState) : FastState :=
  let v := fs.readReg w rn
  let res : BitVec 64 :=
    match w, op with
    | .W32, .RBIT  => (fastReverseBits (v.truncate 32)).zeroExtend 64
    | .W64, .RBIT  => fastReverseBits v
    | .W32, .REV16 => ((rev16_64 v).truncate 32).zeroExtend 64
    | .W64, .REV16 => rev16_64 v
    | .W32, .REV32 => ((rev32_64 v).truncate 32).zeroExtend 64
    | .W64, .REV32 => rev32_64 v
    | .W32, .REV   => ((rev32_64 v).truncate 32).zeroExtend 64
    | .W64, .REV   => rev64 v
    | .W32, .CLZ   => BitVec.ofNat 64 (countLeadingZeros (v.truncate 32))
    | .W64, .CLZ   => BitVec.ofNat 64 (countLeadingZeros v)
    | .W32, .CLS   => BitVec.ofNat 64 (countLeadingSigns (v.truncate 32))
    | .W64, .CLS   => BitVec.ofNat 64 (countLeadingSigns v)
  (fs.writeReg w rd res).advancePC

theorem fastExecDataProc1_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : DataProc1Op) (rd rn : Reg) :
    (fastExecDataProc1 w op rd rn fs).Agrees (execDataProc1 w op rd rn s) := by
  simp only [fastExecDataProc1, execDataProc1, fastReverseBits_eq, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecDataProc2 (w : Width) (op : DataProc2Op) (rd rn rm : Reg) (fs : FastState) : FastState :=
  let x := fs.readReg w rn
  let y := fs.readReg w rm
  let res : BitVec 64 :=
    match w, op with
    | .W32, .UDIV =>
      let x32 := x.truncate 32
      let y32 := y.truncate 32
      (if y32 == 0#32 then 0#32 else x32 / y32).zeroExtend 64
    | .W64, .UDIV =>
      if y == 0#64 then 0#64 else x / y
    | .W32, .SDIV =>
      let x32 := x.truncate 32
      let y32 := y.truncate 32
      (if y32 == 0#32 then 0#32 else BitVec.sdiv x32 y32).zeroExtend 64
    | .W64, .SDIV =>
      if y == 0#64 then 0#64 else BitVec.sdiv x y
    | .W32, .LSLV => (shift32 (x.truncate 32) .LSL (y.truncate 32).toNat).zeroExtend 64
    | .W64, .LSLV => shift64 x .LSL y.toNat
    | .W32, .LSRV => (shift32 (x.truncate 32) .LSR (y.truncate 32).toNat).zeroExtend 64
    | .W64, .LSRV => shift64 x .LSR y.toNat
    | .W32, .ASRV => (shift32 (x.truncate 32) .ASR (y.truncate 32).toNat).zeroExtend 64
    | .W64, .ASRV => shift64 x .ASR y.toNat
    | .W32, .RORV => (shift32 (x.truncate 32) .ROR (y.truncate 32).toNat).zeroExtend 64
    | .W64, .RORV => shift64 x .ROR y.toNat
  (fs.writeReg w rd res).advancePC

theorem fastExecDataProc2_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : DataProc2Op) (rd rn rm : Reg) :
    (fastExecDataProc2 w op rd rn rm fs).Agrees (execDataProc2 w op rd rn rm s) := by
  simp only [fastExecDataProc2, execDataProc2, FastState.readReg_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)

def fastExecDataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg) (fs : FastState) : FastState :=
  let res : BitVec 64 :=
    match op with
    | .MADD =>
      match w with
      | .W32 => ((fs.readReg32 ra) + (fs.readReg32 rn) * (fs.readReg32 rm)).zeroExtend 64
      | .W64 => (fs.readReg64 ra) + (fs.readReg64 rn) * (fs.readReg64 rm)
    | .MSUB =>
      match w with
      | .W32 => ((fs.readReg32 ra) - (fs.readReg32 rn) * (fs.readReg32 rm)).zeroExtend 64
      | .W64 => (fs.readReg64 ra) - (fs.readReg64 rn) * (fs.readReg64 rm)
    | .SMADDL =>
      let n64 := (fs.readReg32 rn).signExtend 64
      let m64 := (fs.readReg32 rm).signExtend 64
      (fs.readReg64 ra) + n64 * m64
    | .SMSUBL =>
      let n64 := (fs.readReg32 rn).signExtend 64
      let m64 := (fs.readReg32 rm).signExtend 64
      (fs.readReg64 ra) - n64 * m64
    | .UMADDL =>
      let n64 := (fs.readReg32 rn).zeroExtend 64
      let m64 := (fs.readReg32 rm).zeroExtend 64
      (fs.readReg64 ra) + n64 * m64
    | .UMSUBL =>
      let n64 := (fs.readReg32 rn).zeroExtend 64
      let m64 := (fs.readReg32 rm).zeroExtend 64
      (fs.readReg64 ra) - n64 * m64
    | .SMULH =>
      let n128 := (fs.readReg64 rn).signExtend 128
      let m128 := (fs.readReg64 rm).signExtend 128
      ((n128 * m128) >>> 64).truncate 64
    | .UMULH =>
      let n128 := (fs.readReg64 rn).zeroExtend 128
      let m128 := (fs.readReg64 rm).zeroExtend 128
      ((n128 * m128) >>> 64).truncate 64
  (fs.writeReg w rd res).advancePC

theorem fastExecDataProc3_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg) :
    (fastExecDataProc3 w op rd rn rm ra fs).Agrees (execDataProc3 w op rd rn rm ra s) := by
  simp only [fastExecDataProc3, execDataProc3, FastState.readReg32_eq h, FastState.readReg64_eq h]
  exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rd _)


end Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
