/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcHelpers
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcCrc
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcWorker

import Iris.BI.DerivedLaws

/-!
# Spawn Loop, Verify Loop & Epilogue for `c_main` in `lazy_once_crc`

All theorems are proved parametrically over an abstract
`rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

public abbrev cMainWords : List (BitVec 32) :=
  [ 0xa9bb6ffe#32, 0xa9044ff4#32, 0xd503201f#32, 0x100829b3#32,
    0xaa1303e0#32, 0x52a00021#32, 0xa90167fa#32, 0xa9025ff8#32,
    0xa90357f6#32, 0x97ffff57#32, 0xb40006e0#32, 0xaa0003f4#32,
    0xd503201f#32, 0x100827a0#32, 0x97ffff8f#32, 0xd503201f#32,
    0x100827f5#32, 0xaa1503e0#32, 0x97ffff73#32, 0xf100129f#32,
    0x52800088#32, 0xaa1f03fa#32, 0xaa1f03fb#32, 0xd503201f#32,
    0x10102716#32, 0xd0000117#32, 0x912802f7#32, 0x9a883299#32,
    0xd503201f#32, 0x10fffa18#32, 0x9ad90b48#32, 0x8b1a029a#32,
    0xaa1503e0#32, 0x52800021#32, 0x9ad90b49#32, 0x8b08026a#32,
    0xa9002adb#32, 0x9100077b#32, 0xcb080128#32, 0xf9000ac8#32,
    0x97ffff5f#32, 0xaa1803e0#32, 0xaa1603e1#32, 0xaa1703e2#32,
    0x97ffff91#32, 0xeb1b033f#32, 0x910062d6#32, 0x91400af7#32,
    0x54fffdc1#32, 0xd503201f#32, 0x100823a0#32, 0x97ffff5f#32,
    0x90000113#32, 0x9126a273#32, 0xd503201f#32, 0x10082294#32,
    0xa97f8a61#32, 0x2a1f03e0#32, 0x97ffff39#32, 0xb8404688#32,
    0x6b00011f#32, 0x54000141#32, 0xf1000739#32, 0x91006273#32,
    0x54ffff01#32, 0xa9444ff4#32, 0xa94357f6#32, 0xa9425ff8#32,
    0xa94167fa#32, 0xa8c56ffe#32, 0xd65f03c0#32, 0xd503201f#32,
    0x10f7df00#32, 0x97ffff02#32 ]

local macro "mt_fetch " h:ident ", " base:term ", " ws:term ", " idx:num ", " addr:term ", " w:ident : tactic =>
  `(tactic| (
    mt_apply (entails_cut (codeWords_lookup (pc := $base) (ws := $ws) (addr := $addr) $idx (by rfl) (by decide)))
    mt_splitl []; (focus mt_exact $h); mt_intro #$w))

/-! ## 1. Reusable Pure-Step Lemmas for `c_main` -/

public theorem eval_mov64 (pc pc' : BitVec 64) (word : BitVec 32) (rd rm : Reg) (v : BitVec 64)
    (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : rb.readReg .W64 rm = v)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd v) := by
  have hrz : rb.readReg .W64 .xzr = 0#64 := rfl
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalLogicalShiftPure, hrz, hrm, Arm64.shiftVal, Arm64.shift64,
    AtomSep.evalLogicalPure, Bool.false_eq_true, ↓reduceIte,
    AtomSep.applyOptPState, MachineRegs.writeReg, hpc]
  have hs : (0#64 ||| v <<< (0 % 64)) = v := by simp
  rw [hs]

public theorem eval_movz_w32 (pc pc' : BitVec 64) (word : BitVec 32) (rd : Reg)
    (imm : BitVec 16) (hw : Nat) (v : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.moveWide .W32 .MOVZ rd imm hw))
    (hv : ((imm.zeroExtend 64 <<< hw).truncate 32).zeroExtend 64 = v)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd v) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalMoveWidePure, MachineRegs.writeReg, hv, hpc]

public theorem eval_add64_imm (pc pc' : BitVec 64) (word : BitVec 32) (rd rn : Reg)
    (imm : BitVec 12) (shift12 : Bool) (x y res : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD rd rn imm shift12))
    (hrn : rb.readReg .W64 rn = x)
    (hy : (if shift12 then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64) = y)
    (hres : x + y = res) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd res) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubImmPure, hrn, hy, AtomSep.evalAddSubNoCarry, hres,
    AtomSep.applyOptPState, MachineRegs.writeReg, hpc]

public theorem eval_add64_reg (pc pc' : BitVec 64) (word : BitVec 32) (rd rn rm : Reg)
    (x y res : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0))
    (hrn : rb.readReg .W64 rn = x) (hrm : rb.readReg .W64 rm = y)
    (hres : x + y = res) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd res) := by
  have hy : Arm64.shiftVal .W64 y ShiftType.LSL 0 = y := by
    simp [Arm64.shiftVal, Arm64.shift64]
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubShiftPure, hrn, hrm, hy, AtomSep.evalAddSubNoCarry, hres,
    AtomSep.applyOptPState, MachineRegs.writeReg, hpc]

public theorem eval_sub64_reg (pc pc' : BitVec 64) (word : BitVec 32) (rd rn rm : Reg)
    (x y res : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .SUB rd rn rm .LSL 0))
    (hrn : rb.readReg .W64 rn = x) (hrm : rb.readReg .W64 rm = y)
    (hres : x - y = res) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd res) := by
  have hy : Arm64.shiftVal .W64 y ShiftType.LSL 0 = y := by
    simp [Arm64.shiftVal, Arm64.shift64]
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubShiftPure, hrn, hrm, hy, AtomSep.evalAddSubNoCarry, hres,
    AtomSep.applyOptPState, MachineRegs.writeReg, hpc]

public theorem eval_udiv64 (pc pc' : BitVec 64) (word : BitVec 32) (rd rn rm : Reg)
    (a b : Nat) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.dataProc2 .W64 .UDIV rd rn rm))
    (hrn : rb.readReg .W64 rn = BitVec.ofNat 64 a)
    (hrm : rb.readReg .W64 rm = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb_pos : 0 < b) (hb : b < 2 ^ 64) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.writeReg64 rd (BitVec.ofNat 64 (a / b))) := by
  have hne : (BitVec.ofNat 64 b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hdiv : BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    have hq : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hq]
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalDataProc2Pure, hrn, hrm, hne, Bool.false_eq_true, ↓reduceIte, hdiv,
    MachineRegs.writeReg, hpc]

public theorem eval_cmp64_reg (pc pc' : BitVec 64) (word : BitVec 32) (rn rm : Reg)
    (x y : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hrn : rb.readReg .W64 rn = x) (hrm : rb.readReg .W64 rm = y) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc word rb = some (pc', rb.setPState (AtomSep.subPState x y)) := by
  have hy : Arm64.shiftVal .W64 y ShiftType.LSL 0 = y := by
    simp [Arm64.shiftVal, Arm64.shift64]
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubShiftPure, hrn, hrm, hy, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, hpc]

public theorem eval_cmp32_eq (pc pc' : BitVec 64) (word : BitVec 32) (rn rm : Reg)
    (v : BitVec 32) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W32 .SUBS .xzr rn rm .LSL 0))
    (hrn : rb.readReg .W32 rn = v.zeroExtend 64)
    (hrm : rb.readReg .W32 rm = v.zeroExtend 64) (hpc : pc + 4#64 = pc') :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc word rb = some (pc', rb.setPState ps) := by
  have hy : Arm64.shiftVal .W32 (v.zeroExtend 64) ShiftType.LSL 0 = v.zeroExtend 64 := by
    simp [Arm64.shiftVal, Arm64.shift32]
  refine ⟨AtomSep.subPState ((v.zeroExtend 64).truncate 32) ((v.zeroExtend 64).truncate 32), ?_, ?_⟩
  · rw [AtomSep.subPState_z]; simp
  · simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalAddSubShiftPure, hrn, hrm, hy, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, hpc]

public theorem eval_subs64_1 (pc pc' : BitVec 64) (word : BitVec 32) (rd : Reg)
    (rem : Nat) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .SUBS rd rd 1#12 false))
    (hrd : rb.readReg .W64 rd = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64)
    (hpc : pc + 4#64 = pc') :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc word rb =
        some (pc', (rb.writeReg64 rd (BitVec.ofNat 64 rem)).setPState ps) := by
  have hsub : BitVec.ofNat 64 (rem + 1) - BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (rem + 1)) (BitVec.zeroExtend 64 1#12), ?_, ?_⟩
  · rw [AtomSep.subPState_z]
    by_cases h0 : rem = 0
    · subst h0; decide
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.zeroExtend] at this; omega
  · simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalAddSubImmPure, hrd, Bool.false_eq_true, ↓reduceIte,
      AtomSep.evalAddSubNoCarry, hsub, AtomSep.applyOptPState, MachineRegs.writeReg, hpc]

/-! ## 2. `c_main` Epilogue (`0x101055c` .. `0x1010570`) -/

/-- Restores `x19..x27, x30, sp` from the 80-byte frame `[sp1 .. sp1+80)` and executes `ret`. -/
public theorem c_main_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {rb0 rb : MachineRegs} {sp1 : BitVec 64}
    (hsp : rb.sp = sp1) (hsp16 : sp1.toNat % 16 = 0) (hsp_add : sp1 + 80#64 = rb0.sp) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 sp1 (.own 1) rb0.x30 ∗ ptsTo64 (sp1 + 8#64) (.own 1) rb0.x27 ∗
          ptsTo64 (sp1 + 16#64) (.own 1) rb0.x26 ∗ ptsTo64 (sp1 + 24#64) (.own 1) rb0.x25 ∗
          ptsTo64 (sp1 + 32#64) (.own 1) rb0.x24 ∗ ptsTo64 (sp1 + 40#64) (.own 1) rb0.x23 ∗
          ptsTo64 (sp1 + 48#64) (.own 1) rb0.x22 ∗ ptsTo64 (sp1 + 56#64) (.own 1) rb0.x21 ∗
          ptsTo64 (sp1 + 64#64) (.own 1) rb0.x20 ∗ ptsTo64 (sp1 + 72#64) (.own 1) rb0.x19 ∗
          (∀ rbRet : MachineRegs, ⌜rbRet.sp = rb0.sp ∧ rbRet.x30 = rb0.x30 ∧
              rbRet.x19 = rb0.x19 ∧ rbRet.x20 = rb0.x20 ∧ rbRet.x21 = rb0.x21 ∧
              rbRet.x22 = rb0.x22 ∧ rbRet.x23 = rb0.x23 ∧ rbRet.x24 = rb0.x24 ∧
              rbRet.x25 = rb0.x25 ∧ rbRet.x26 = rb0.x26 ∧ rbRet.x27 = rb0.x27⌝ -∗
            regsOwnAt tid rbRet -∗ wpStop Program.pureMem stop tid E rb0.x30)) ⊢
      wpStop Program.pureMem stop tid E 0x101055c#64 := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, ⟨hS9, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x101055c: ldp x20, x19, [sp, #0x40]
  mt_fetch hCode, cMainPc, cMainWords, 65, 0x101055c#64, cw65
  have hS9c : ptsTo64 (Extra := Extra) (sp1 + 72#64) (.own 1) rb0.x19 ⊢
      ptsTo64 (sp1 + 64#64 + 8#64) (.own 1) rb0.x19 := by rw [show sp1 + 64#64 + 8#64 = sp1 + 72#64 by bv_omega]
  mt_apply (entails_cut hS9c); mt_splitl [hS9]; (focus mt_exact hS9); mt_intro hS9
  have hL65 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := 0x101055c#64) (ea := sp1 + 64#64) (off := 64#64) (word := 0xa9444ff4#32)
    (v1 := rb0.x20) (v2 := rb0.x19) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq1 := .own 1) (dq2 := .own 1) (rb := rb)
    (by decide) (by decide) (fun _ => by rwa [hsp]) (by change rb.sp + 64#64 = _; rw [hsp])
  mt_apply (wpStop_step_run_ipm hL65); mt_splitl [hR, hS8, hS9]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x101055c#64 : BitVec 64) + 4#64 = 0x1010560#64 by decide]
  let rb65 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid ((rb.writeReg64 .x20 rb0.x20).writeReg64 .x19 rb0.x19) ⊢ regsOwnAt tid rb65 by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x1010560: ldp x22, x21, [sp, #0x30]
  mt_fetch hCode, cMainPc, cMainWords, 66, 0x1010560#64, cw66
  have hS7c : ptsTo64 (Extra := Extra) (sp1 + 56#64) (.own 1) rb0.x21 ⊢
      ptsTo64 (sp1 + 48#64 + 8#64) (.own 1) rb0.x21 := by rw [show sp1 + 48#64 + 8#64 = sp1 + 56#64 by bv_omega]
  mt_apply (entails_cut hS7c); mt_splitl [hS7]; (focus mt_exact hS7); mt_intro hS7
  have hL66 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := 0x1010560#64) (ea := sp1 + 48#64) (off := 48#64) (word := 0xa94357f6#32)
    (v1 := rb0.x22) (v2 := rb0.x21) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (dq1 := .own 1) (dq2 := .own 1) (rb := rb65)
    (by decide) (by decide) (fun _ => by change rb.sp.toNat % 16 = 0; rwa [hsp])
    (by change rb.sp + 48#64 = _; rw [hsp])
  mt_apply (wpStop_step_run_ipm hL66); mt_splitl [hR, hS6, hS7]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x1010560#64 : BitVec 64) + 4#64 = 0x1010564#64 by decide]
  let rb66 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid ((rb65.writeReg64 .x22 rb0.x22).writeReg64 .x21 rb0.x21) ⊢ regsOwnAt tid rb66 by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x1010564: ldp x24, x23, [sp, #0x20]
  mt_fetch hCode, cMainPc, cMainWords, 67, 0x1010564#64, cw67
  have hS5c : ptsTo64 (Extra := Extra) (sp1 + 40#64) (.own 1) rb0.x23 ⊢
      ptsTo64 (sp1 + 32#64 + 8#64) (.own 1) rb0.x23 := by rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega]
  mt_apply (entails_cut hS5c); mt_splitl [hS5]; (focus mt_exact hS5); mt_intro hS5
  have hL67 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := 0x1010564#64) (ea := sp1 + 32#64) (off := 32#64) (word := 0xa9425ff8#32)
    (v1 := rb0.x24) (v2 := rb0.x23) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (dq1 := .own 1) (dq2 := .own 1) (rb := rb66)
    (by decide) (by decide) (fun _ => by change rb.sp.toNat % 16 = 0; rwa [hsp])
    (by change rb.sp + 32#64 = _; rw [hsp])
  mt_apply (wpStop_step_run_ipm hL67); mt_splitl [hR, hS4, hS5]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x1010564#64 : BitVec 64) + 4#64 = 0x1010568#64 by decide]
  let rb67 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid ((rb66.writeReg64 .x24 rb0.x24).writeReg64 .x23 rb0.x23) ⊢ regsOwnAt tid rb67 by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x1010568: ldp x26, x25, [sp, #0x10]
  mt_fetch hCode, cMainPc, cMainWords, 68, 0x1010568#64, cw68
  have hS3c : ptsTo64 (Extra := Extra) (sp1 + 24#64) (.own 1) rb0.x25 ⊢
      ptsTo64 (sp1 + 16#64 + 8#64) (.own 1) rb0.x25 := by rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega]
  mt_apply (entails_cut hS3c); mt_splitl [hS3]; (focus mt_exact hS3); mt_intro hS3
  have hL68 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := 0x1010568#64) (ea := sp1 + 16#64) (off := 16#64) (word := 0xa94167fa#32)
    (v1 := rb0.x26) (v2 := rb0.x25) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (dq1 := .own 1) (dq2 := .own 1) (rb := rb67)
    (by decide) (by decide) (fun _ => by change rb.sp.toNat % 16 = 0; rwa [hsp])
    (by change rb.sp + 16#64 = _; rw [hsp])
  mt_apply (wpStop_step_run_ipm hL68); mt_splitl [hR, hS2, hS3]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x1010568#64 : BitVec 64) + 4#64 = 0x101056c#64 by decide]
  let rb68 : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                                      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid ((rb67.writeReg64 .x26 rb0.x26).writeReg64 .x25 rb0.x25) ⊢ regsOwnAt tid rb68 by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x101056c: ldp x30, x27, [sp], #0x50
  mt_fetch hCode, cMainPc, cMainWords, 69, 0x101056c#64, cw69
  have hL69 := wpOneStep_ldp64_postIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := 0x101056c#64) (ea := sp1) (off := 80#64) (word := 0xa8c56ffe#32)
    (v1 := rb0.x30) (v2 := rb0.x27) (rn := .sp) (rt1 := .x30) (rt2 := .x27)
    (dq1 := .own 1) (dq2 := .own 1) (rb := rb68)
    (by decide) (by decide) (fun _ => by change rb.sp.toNat % 16 = 0; rwa [hsp])
    (by change rb.sp = _; exact hsp)
  mt_apply (wpStop_step_run_ipm hL69); mt_splitl [hR, hS0, hS1]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
  rw [show (0x101056c#64 : BitVec 64) + 4#64 = 0x1010570#64 by decide]
  let rbEnd : MachineRegs := { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                                       x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
                                       x27 := rb0.x27, x30 := rb0.x30, sp := sp1 + 80#64 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid (((rb68.writeReg64 .sp (sp1 + 80#64)).writeReg64 .x30 rb0.x30).writeReg64 .x27 rb0.x27) ⊢ regsOwnAt tid rbEnd by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x1010570: ret
  mt_fetch hCode, cMainPc, cMainWords, 70, 0x1010570#64, cw70
  mt_step using (eval_ret 0x1010570#64 rbEnd)
  have hpres : rbEnd.sp = rb0.sp ∧ rbEnd.x30 = rb0.x30 ∧
      rbEnd.x19 = rb0.x19 ∧ rbEnd.x20 = rb0.x20 ∧ rbEnd.x21 = rb0.x21 ∧
      rbEnd.x22 = rb0.x22 ∧ rbEnd.x23 = rb0.x23 ∧ rbEnd.x24 = rb0.x24 ∧
      rbEnd.x25 = rb0.x25 ∧ rbEnd.x26 = rb0.x26 ∧ rbEnd.x27 = rb0.x27 :=
    ⟨hsp_add, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mt_apply (entails_cut (pure_emp (Extra := Extra) hpres)); mt_splitl []; (focus mt_frame); mt_intro hPres
  mt_specialize hK with %rbEnd hPres hR
  mt_exact hK

/-! ## 3. Spawn Loop (`0x10104d0` .. `0x1010518`) — Parametric over `MiniThreadRTIface` -/

/-- Per-worker exclusive resources consumed when spawning worker `w`. -/
@[expose] public def spawnSlotBundle {Extra : Nat → Iris.GFunctor} (w : Nat) : MtIPropFor Extra :=
  iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w)) (.own 1) 0#64 ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) (.own 1) 0#64 ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) (.own 1) 0#64 ∗
        ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * w)) (.own 1) (zeroBytes 8192) ∗
        ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w)) (.own 1) 0#32)

/-- Parametric spawn loop specification (`0x10104d0` .. `0x101051c`). -/
public theorem c_main_spawn_loop {Extra : Nat → Iris.GFunctor}
    (rt : MiniThreadRTIface Extra lazyOnceCrcAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {bs : List (BitVec 8)} {workers : Nat} {γWg : rt.WgHandle}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hbs_pos : 0 < bs.length) (hbs_len : bs.length ≤ 65536)
    (hw_pos : 0 < workers) (hw_le : workers ≤ 4)
    (rem : Nat) (hrem_pos : 0 < rem) :
    ∀ (w : Nat) (_hsum : w + rem = workers) (rb : MachineRegs) (r : ExclRes),
      rb.x19 = gDataAddr →
      rb.x20 = BitVec.ofNat 64 bs.length →
      rb.x21 = gWgAddr →
      rb.x22 = gArgsAddr + BitVec.ofNat 64 (24 * w) →
      rb.x23 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x24 = crcWorkerPc →
      rb.x25 = BitVec.ofNat 64 workers →
      rb.x26 = BitVec.ofNat 64 (w * bs.length) →
      rb.x27 = BitVec.ofNat 64 w →
      iprop(rt.RuntimeCode ∗
            codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗
            codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
            codeWords crcWorkerPc crcWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            rt.OnceCell N_once gOnceAddr (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO ∗
            rt.WaitGroup N_wg gWgAddr γWg workers (lazyWgPost bs workers) ∗
            ptsToBytes gDataAddr .discard bs ∗
            erasedTrace ∗
            (singleThread (.own 1) ∨ multiThreaded) ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            tpidrOwnAt tid dqTp tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            rt.WgAdder γWg w ∗
            bigSepFin rem (fun j => spawnSlotBundle (w + j.val)) ∗
            (∀ rb1 : MachineRegs, ⌜rb1.sp = rb.sp ∧ rb1.x25 = BitVec.ofNat 64 workers⌝ -∗
              multiThreaded -∗ regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
              tpidrOwnAt tid dqTp tp -∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
              ownMtFrag (atTid tid (fragSigMask sm)) -∗
              rt.WgAdder γWg workers -∗
              bigSepFin rem (fun j => workerArgRO bs.length workers (w + j.val)) -∗
              wpStop Program.pureMem stop tid ⊤ 0x101051c#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10104d0#64 := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro w hsum rb r hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27
    rw [bigSepFin_succ]
    unfold spawnSlotBundle
    mt_start as ⟨#hRT, ⟨#hInitCode, ⟨#hUpdCode, ⟨#hWCode, ⟨#hMainCode, ⟨#hOnce, ⟨#hWg, ⟨#hData, ⟨#hEr,
      ⟨hMT, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hAdder, ⟨⟨⟨hA0, ⟨hA1, ⟨hA2, ⟨hStkW, hPartW⟩⟩⟩⟩, hRest⟩, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hw_lt : w < workers := by omega
    have hwmul_lt : w * bs.length < 2 ^ 64 := by
      have : w * bs.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hbs_len
      omega
    have hw1mul_lt : (w + 1) * bs.length < 2 ^ 64 := by
      have : (w + 1) * bs.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hbs_len
      omega
    -- 0x10104d0: udiv x8, x26, x25
    mt_fetch hMainCode, cMainPc, cMainWords, 30, 0x10104d0#64, cw30
    mt_step using (eval_udiv64 0x10104d0#64 0x10104d4#64 0x9ad90b48#32 .x8 .x26 .x25
      (w * bs.length) workers rb (by decide) hx26 hx25 hwmul_lt hw_pos (by omega) (by decide))
    let rb30 : MachineRegs := { rb with x8 := BitVec.ofNat 64 (chunkStart bs.length workers w) }
    -- 0x10104d4: add x26, x20, x26
    mt_fetch hMainCode, cMainPc, cMainWords, 31, 0x10104d4#64, cw31
    have hmul : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (w * bs.length) =
        BitVec.ofNat 64 ((w + 1) * bs.length) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (w + 1) * bs.length = bs.length + w * bs.length := by rw [Nat.succ_mul, Nat.add_comm]
      rw [this]; have hlt1 : bs.length < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hwmul_lt]
    mt_step using (eval_add64_reg 0x10104d4#64 0x10104d8#64 0x8b1a029a#32 .x26 .x20 .x26
      (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (w * bs.length)) (BitVec.ofNat 64 ((w + 1) * bs.length))
      rb30 (by decide) hx20 hx26 hmul (by decide))
    let rb31 : MachineRegs := { rb30 with x26 := BitVec.ofNat 64 ((w + 1) * bs.length) }
    -- 0x10104d8: mov x0, x21
    mt_fetch hMainCode, cMainPc, cMainWords, 32, 0x10104d8#64, cw32
    mt_step using (eval_mov64 0x10104d8#64 0x10104dc#64 0xaa1503e0#32 .x0 .x21 gWgAddr rb31 (by decide) hx21 (by decide))
    let rb32 : MachineRegs := { rb31 with x0 := gWgAddr }
    -- 0x10104dc: mov w1, #1
    mt_fetch hMainCode, cMainPc, cMainWords, 33, 0x10104dc#64, cw33
    mt_step using (eval_movz_w32 0x10104dc#64 0x10104e0#64 0x52800021#32 .x1 1#16 0 1#64 rb32 (by decide) (by decide) (by decide))
    let rb33 : MachineRegs := { rb32 with x1 := 1#64 }
    -- 0x10104e0: udiv x9, x26, x25
    mt_fetch hMainCode, cMainPc, cMainWords, 34, 0x10104e0#64, cw34
    mt_step using (eval_udiv64 0x10104e0#64 0x10104e4#64 0x9ad90b49#32 .x9 .x26 .x25
      ((w + 1) * bs.length) workers rb33 (by decide) rfl hx25 hw1mul_lt hw_pos (by omega) (by decide))
    let rb34 : MachineRegs := { rb33 with x9 := BitVec.ofNat 64 (chunkEnd bs.length workers w) }
    -- 0x10104e4: add x10, x19, x8
    mt_fetch hMainCode, cMainPc, cMainWords, 35, 0x10104e4#64, cw35
    mt_step using (eval_add64_reg 0x10104e4#64 0x10104e8#64 0x8b08026a#32 .x10 .x19 .x8
      gDataAddr (BitVec.ofNat 64 (chunkStart bs.length workers w))
      (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w))
      rb34 (by decide) hx19 rfl rfl (by decide))
    let rb35 : MachineRegs := { rb34 with x10 := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w) }
    -- 0x10104e8: stp x27, x10, [x22]
    mt_fetch hMainCode, cMainPc, cMainWords, 36, 0x10104e8#64, cw36
    have hA0c : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + (0 : Fin (rem' + 1)).val))) (.own 1) 0#64 ⊢
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w)) (.own 1) 0#64 := by simp
    have hA1c : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + (0 : Fin (rem' + 1)).val)) + 8#64) (.own 1) 0#64 ⊢
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) (.own 1) 0#64 := by simp
    mt_apply (entails_cut hA0c); mt_splitl [hA0]; (focus mt_exact hA0); mt_intro hA0
    mt_apply (entails_cut hA1c); mt_splitl [hA1]; (focus mt_exact hA1); mt_intro hA1
    have hStp36 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := 0x10104e8#64) (ea := gArgsAddr + BitVec.ofNat 64 (24 * w)) (off := 0#64)
      (word := 0xa9002adb#32) (old1 := 0#64) (old2 := 0#64)
      (rn := .x22) (rt1 := .x27) (rt2 := .x10) (rb := rb35) (r := r)
      (by decide) (by decide) (fun h => absurd h (by decide))
      (by change rb.x22 + 0#64 = _; rw [hx22, BitVec.add_zero])
    mt_apply (wpStop_step_run_ipm hStp36); mt_splitl [hR, hEx, hA0, hA1]; (focus mt_frame)
    mt_intro ⟨hR, ⟨hEx, ⟨hA0, hA1⟩⟩⟩
    rw [show (0x10104e8#64 : BitVec 64) + 4#64 = 0x10104ec#64 by decide]
    -- 0x10104ec: add x27, x27, #1
    mt_fetch hMainCode, cMainPc, cMainWords, 37, 0x10104ec#64, cw37
    have hw1 : BitVec.ofNat 64 w + 1#64 = BitVec.ofNat 64 (w + 1) := by
      apply BitVec.eq_of_toNat_eq; simp
    mt_step using (eval_add64_imm 0x10104ec#64 0x10104f0#64 0x9100077b#32 .x27 .x27 1#12 false
      (BitVec.ofNat 64 w) 1#64 (BitVec.ofNat 64 (w + 1)) rb35 (by decide) hx27 (by decide) hw1 (by decide))
    let rb37 : MachineRegs := rb35.writeReg64 .x27 (BitVec.ofNat 64 (w + 1))
    -- 0x10104f0: sub x8, x9, x8
    mt_fetch hMainCode, cMainPc, cMainWords, 38, 0x10104f0#64, cw38
    have hclen : BitVec.ofNat 64 (chunkEnd bs.length workers w) - BitVec.ofNat 64 (chunkStart bs.length workers w) =
        BitVec.ofNat 64 (chunkLen bs.length workers w) := by
      have hle := chunkStart_le_chunkEnd bs.length workers w
      have hhi := chunkEnd_le_len bs.length workers w hw_lt
      unfold chunkLen; apply BitVec.eq_of_toNat_eq; simp; omega
    mt_step using (eval_sub64_reg 0x10104f0#64 0x10104f4#64 0xcb080128#32 .x8 .x9 .x8
      (BitVec.ofNat 64 (chunkEnd bs.length workers w)) (BitVec.ofNat 64 (chunkStart bs.length workers w))
      (BitVec.ofNat 64 (chunkLen bs.length workers w)) rb37 (by decide) rfl rfl hclen (by decide))
    let rb38 : MachineRegs := rb37.writeReg64 .x8 (BitVec.ofNat 64 (chunkLen bs.length workers w))
    -- 0x10104f4: str x8, [x22, #0x10]
    mt_fetch hMainCode, cMainPc, cMainWords, 39, 0x10104f4#64, cw39
    have hA2c : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + (0 : Fin (rem' + 1)).val)) + 16#64) (.own 1) 0#64 ⊢
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) (.own 1) 0#64 := by simp
    mt_apply (entails_cut hA2c); mt_splitl [hA2]; (focus mt_exact hA2); mt_intro hA2
    have hStr39 := wpOneStep_str64 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := 0x10104f4#64) (ea := gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) (off := 16#64)
      (word := 0xf9000ac8#32) (old := 0#64) (rn := .x22) (rt := .x8) (rb := rb38) (r := none)
      (by decide) (by decide) (by decide) (by change rb.x22 + 16#64 = _; rw [hx22])
    mt_apply (wpStop_step_run_ipm hStr39); mt_splitl [hR, hEx, hA2]; (focus mt_frame)
    mt_intro ⟨hR, ⟨hEx, hA2⟩⟩
    rw [show (0x10104f4#64 : BitVec 64) + 4#64 = 0x10104f8#64 by decide]
    -- Persist `g_args[w]` into persistent `workerArgRO bs.length workers w`
    have hA0p : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * w)) (.own 1) (rb35.readReg64 .x27) ⊢
        |==> ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w)) .discard (BitVec.ofNat 64 w) := by
      have : rb35.readReg64 .x27 = BitVec.ofNat 64 w := hx27
      rw [this]; exact ptsTo64_persist _ _ _
    have hA1p : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) (.own 1) (rb35.readReg64 .x10) ⊢
        |==> ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) .discard
          (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w)) :=
      ptsTo64_persist _ _ _
    have hA2p : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) (.own 1) (rb38.readReg64 .x8) ⊢
        |==> ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) .discard
          (BitVec.ofNat 64 (chunkLen bs.length workers w)) :=
      ptsTo64_persist _ _ _
    mt_apply (entails_cut hA0p); mt_splitl [hA0]; (focus mt_exact hA0); mt_intro hA0m; mt_mod hA0m as hA0d
    mt_apply (entails_cut hA1p); mt_splitl [hA1]; (focus mt_exact hA1); mt_intro hA1m; mt_mod hA1m as hA1d
    mt_apply (entails_cut hA2p); mt_splitl [hA2]; (focus mt_exact hA2); mt_intro hA2m; mt_mod hA2m as hA2d
    mt_cases hA0d as #hA0d; mt_cases hA1d as #hA1d; mt_cases hA2d as #hA2d
    -- 0x10104f8: bl mt_wg_add
    mt_fetch hMainCode, cMainPc, cMainWords, 40, 0x10104f8#64, cw40
    mt_step using (eval_bl 0x10104f8#64 0x97ffff5f#32 (-644#64) mtWgAddPc rb38 (by decide) (by decide))
    let rb40 : MachineRegs := rb38.writeReg64 .x30 (0x10104f8#64 + 4#64)
    mt_apply (rt.wg_add_one_spec (stop := stop) (tid := tid) (N := N_wg) (E := ⊤)
      (pc := mtWgAddPc) (wg := gWgAddr) (γ := γWg) (M := workers) (k := w)
      (Q := lazyWgPost bs workers) (rb := rb40) (r := none)
      rfl (Namespace.sub_top N_wg) rfl rfl hw_lt)
    mt_frame
    mt_intro %rb40' %hcal40 hR hEx hAdder hTok
    rw [show rb40.x30 = 0x10104fc#64 by rfl]
    have hx19_40 : rb40'.x19 = gDataAddr := (cal_x19_eq hcal40).trans hx19
    have hx20_40 : rb40'.x20 = BitVec.ofNat 64 bs.length := (cal_x20_eq hcal40).trans hx20
    have hx21_40 : rb40'.x21 = gWgAddr := (cal_x21_eq hcal40).trans hx21
    have hx22_40 : rb40'.x22 = gArgsAddr + BitVec.ofNat 64 (24 * w) := (cal_x22_eq hcal40).trans hx22
    have hx23_40 : rb40'.x23 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) := (cal_x23_eq hcal40).trans hx23
    have hx24_40 : rb40'.x24 = crcWorkerPc := (cal_x24_eq hcal40).trans hx24
    have hx25_40 : rb40'.x25 = BitVec.ofNat 64 workers := (cal_x25_eq hcal40).trans hx25
    have hx26_40 : rb40'.x26 = BitVec.ofNat 64 ((w + 1) * bs.length) := cal_x26_eq hcal40
    have hx27_40 : rb40'.x27 = BitVec.ofNat 64 (w + 1) := cal_x27_eq hcal40
    have hsp_40  : rb40'.sp  = rb.sp := (cal_sp_eq hcal40).trans rfl
    -- 0x10104fc..0x1010508: mov x0, x24; mov x1, x22; mov x2, x23; bl mt_spawn
    mt_fetch hMainCode, cMainPc, cMainWords, 41, 0x10104fc#64, cw41
    mt_step using (eval_mov64 0x10104fc#64 0x1010500#64 0xaa1803e0#32 .x0 .x24 crcWorkerPc rb40' (by decide) hx24_40 (by decide))
    let rb41 : MachineRegs := { rb40' with x0 := crcWorkerPc }
    mt_fetch hMainCode, cMainPc, cMainWords, 42, 0x1010500#64, cw42
    mt_step using (eval_mov64 0x1010500#64 0x1010504#64 0xaa1603e1#32 .x1 .x22 (gArgsAddr + BitVec.ofNat 64 (24 * w)) rb41 (by decide) hx22_40 (by decide))
    let rb42 : MachineRegs := { rb40' with x0 := crcWorkerPc, x1 := gArgsAddr + BitVec.ofNat 64 (24 * w) }
    mt_fetch hMainCode, cMainPc, cMainWords, 43, 0x1010504#64, cw43
    mt_step using (eval_mov64 0x1010504#64 0x1010508#64 0xaa1703e2#32 .x2 .x23 (gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))) rb42 (by decide) hx23_40 (by decide))
    let rb43 : MachineRegs := { rb40' with x0 := crcWorkerPc, x1 := gArgsAddr + BitVec.ofNat 64 (24 * w), x2 := gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) }
    mt_fetch hMainCode, cMainPc, cMainWords, 44, 0x1010508#64, cw44
    mt_step using (eval_bl 0x1010508#64 0x97ffff91#32 (-444#64) mtSpawnPc rb43 (by decide) (by decide))
    let rb44 : MachineRegs := { rb43 with x30 := 0x1010508#64 + 4#64 }
    -- Align stack and partial-CRC addresses for worker `w`
    let stkTop : BitVec 64 := gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    have hStkTop16 : stkTop.toNat % 16 = 0 := by
      have hw4 : w < 4 := by omega
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    have hStkTopNe16 : stkTop ≠ 16#64 := by
      have hw4 : w < 4 := by omega
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    have hStkAddr : gStacksAddr + BitVec.ofNat 64 (8192 * (w + (0 : Fin (rem' + 1)).val)) = stkTop - 8192#64 := by
      simp only [Fin.val_zero, Nat.add_zero]
      have hw4 : w < 4 := by omega
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    have hStkCast : ptsToBytes (Extra := Extra) (gStacksAddr + BitVec.ofNat 64 (8192 * (w + (0 : Fin (rem' + 1)).val))) (.own 1) (zeroBytes 8192) ⊢
        ptsToBytes (stkTop - 8192#64) (.own 1) (zeroBytes 8192) := by rw [hStkAddr]
    have hPartCast : ptsTo32 (Extra := Extra) (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + (0 : Fin (rem' + 1)).val))) (.own 1) 0#32 ⊢
        ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w)) (.own 1) 0#32 := by simp
    mt_apply (entails_cut hStkCast); mt_splitl [hStkW]; (focus mt_exact hStkW); mt_intro hStkW
    mt_apply (entails_cut hPartCast); mt_splitl [hPartW]; (focus mt_exact hPartW); mt_intro hPartW
    -- Call `rt.spawn_spec_ret`
    let P_child : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗
            codeWords initCrcTablePc initCrcTableWords ∗
            codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
            codeWords crcWorkerPc crcWorkerWords ∗
            rt.OnceCell N_once gOnceAddr (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO ∗
            rt.WaitGroup N_wg gWgAddr γWg workers (lazyWgPost bs workers) ∗
            workerArgRO bs.length workers w ∗
            ptsToBytes gDataAddr .discard bs ∗
            ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w)) (.own 1) 0#32 ∗
            rt.WgWorkerTok γWg w)
    let F_par : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗
            codeWords initCrcTablePc initCrcTableWords ∗
            codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
            codeWords crcWorkerPc crcWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            rt.OnceCell N_once gOnceAddr (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO ∗
            rt.WaitGroup N_wg gWgAddr γWg workers (lazyWgPost bs workers) ∗
            ptsToBytes gDataAddr .discard bs ∗
            workerArgRO bs.length workers w ∗
            rt.WgAdder γWg (w + 1) ∗
            bigSepFin rem' (fun i =>
              iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val))) (.own 1) 0#64 ∗
                    ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 8#64) (.own 1) 0#64 ∗
                    ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 16#64) (.own 1) 0#64 ∗
                    ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * (w + i.succ.val))) (.own 1) (zeroBytes 8192) ∗
                    ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + i.succ.val))) (.own 1) 0#32)) ∗
            (∀ rb1 : MachineRegs, ⌜rb1.sp = rb.sp ∧ rb1.x25 = BitVec.ofNat 64 workers⌝ -∗
              multiThreaded -∗ regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
              tpidrOwnAt tid dqTp tp -∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
              ownMtFrag (atTid tid (fragSigMask sm)) -∗
              rt.WgAdder γWg workers -∗
              bigSepFin (rem' + 1) (fun j => workerArgRO bs.length workers (w + j.val)) -∗
              wpStop Program.pureMem stop tid ⊤ 0x101051c#64))
    mt_apply (rt.spawn_spec_ret (stop := stop) (tid := tid) (E := ⊤)
      (fn := crcWorkerPc) (arg := gArgsAddr + BitVec.ofNat 64 (24 * w)) (stackTop := stkTop)
      (stackSize := 8192) (stackBytes := zeroBytes 8192) (rb := rb44) (r := none)
      (dq := dqTp) (tp := tp) (sas := sas) (sm := sm) (P_child := P_child) (F := F_par)
      hStkTop16 (by omega) (by omega) (zeroBytes_length 8192)
      rfl rfl rfl hStkTopNe16
      -- Parent continuation
      (fun rb44' hcal44 => by
        rw [show rb44.x30 = 0x101050c#64 by rfl]
        dsimp only [F_par]
        mt_start as ⟨#hMT', ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hEr', ⟨#hRT', ⟨#hInit', ⟨#hUpd', ⟨#hW', ⟨#hMain',
          ⟨#hOnce', ⟨#hWg', ⟨#hData', ⟨#hArgW', ⟨hAdder', ⟨hRest', hK'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        have hx19_44 : rb44'.x19 = gDataAddr := (cal_x19_eq hcal44).trans hx19_40
        have hx20_44 : rb44'.x20 = BitVec.ofNat 64 bs.length := (cal_x20_eq hcal44).trans hx20_40
        have hx21_44 : rb44'.x21 = gWgAddr := (cal_x21_eq hcal44).trans hx21_40
        have hx22_44 : rb44'.x22 = gArgsAddr + BitVec.ofNat 64 (24 * w) := (cal_x22_eq hcal44).trans hx22_40
        have hx23_44 : rb44'.x23 = stkTop := (cal_x23_eq hcal44).trans hx23_40
        have hx24_44 : rb44'.x24 = crcWorkerPc := (cal_x24_eq hcal44).trans hx24_40
        have hx25_44 : rb44'.x25 = BitVec.ofNat 64 workers := (cal_x25_eq hcal44).trans hx25_40
        have hx26_44 : rb44'.x26 = BitVec.ofNat 64 ((w + 1) * bs.length) := (cal_x26_eq hcal44).trans hx26_40
        have hx27_44 : rb44'.x27 = BitVec.ofNat 64 (w + 1) := (cal_x27_eq hcal44).trans hx27_40
        have hsp_44  : rb44'.sp  = rb.sp := (cal_sp_eq hcal44).trans hsp_40
        -- 0x101050c: cmp x25, x27
        mt_fetch hMain', cMainPc, cMainWords, 45, 0x101050c#64, cw45
        mt_step using (eval_cmp64_reg 0x101050c#64 0x1010510#64 0xeb1b033f#32 .x25 .x27
          (BitVec.ofNat 64 workers) (BitVec.ofNat 64 (w + 1)) rb44' (by decide) hx25_44 hx27_44 (by decide))
        let rb45 : MachineRegs := { rb44' with pstate := AtomSep.subPState (BitVec.ofNat 64 workers) (BitVec.ofNat 64 (w + 1)) }
        -- 0x1010510: add x22, x22, #0x18
        mt_fetch hMain', cMainPc, cMainWords, 46, 0x1010510#64, cw46
        have h22' : (gArgsAddr + BitVec.ofNat 64 (24 * w)) + 0x18#64 = gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) := by
          have hw4 : w < 4 := by omega
          have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> decide
        mt_step using (eval_add64_imm 0x1010510#64 0x1010514#64 0x910062d6#32 .x22 .x22 0x18#12 false
          (gArgsAddr + BitVec.ofNat 64 (24 * w)) 0x18#64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)))
          rb45 (by decide) hx22_44 (by decide) h22' (by decide))
        let rb46 : MachineRegs := { rb44' with x22 := gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)),
                                               pstate := AtomSep.subPState (BitVec.ofNat 64 workers) (BitVec.ofNat 64 (w + 1)) }
        -- 0x1010514: add x23, x23, #0x2, lsl #12
        mt_fetch hMain', cMainPc, cMainWords, 47, 0x1010514#64, cw47
        have h23' : stkTop + 0x2000#64 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + 1)) := by
          have hw4 : w < 4 := by omega
          have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> decide
        mt_step using (eval_add64_imm 0x1010514#64 0x1010518#64 0x91400af7#32 .x23 .x23 2#12 true
          stkTop 0x2000#64 (gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + 1)))
          rb46 (by decide) hx23_44 (by decide) h23' (by decide))
        let rb47 : MachineRegs := { rb44' with x22 := gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)),
                                               x23 := gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + 1)),
                                               pstate := AtomSep.subPState (BitVec.ofNat 64 workers) (BitVec.ofNat 64 (w + 1)) }
        -- 0x1010518: b.ne 0x10104d0
        mt_fetch hMain', cMainPc, cMainWords, 48, 0x1010518#64, cw48
        have he48 := eval_b_ne_cond 0x1010518#64 0x54fffdc1#32 (-72#64) rb47 (by decide)
        have hps47 : rb47.pstate.z = decide (rem' = 0) := by
          change (AtomSep.subPState (BitVec.ofNat 64 workers) (BitVec.ofNat 64 (w + 1))).z = _
          rw [AtomSep.subPState_z]
          cases rem' with
          | zero =>
            have hweq : workers = w + 1 := by omega
            rw [hweq]; simp
          | succ r'' =>
            simp only [Nat.succ_ne_zero, decide_false, beq_eq_false_iff_ne]
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [hps47] at he48
        mt_step using he48
        cases rem' with
        | zero =>
          rw [show (0x1010518#64 : BitVec 64) + 4#64 = 0x101051c#64 by decide]
          have hw1eq : w + 1 = workers := by omega
          have hAddEq : rt.WgAdder γWg (w + 1) ⊢ rt.WgAdder γWg workers := by rw [hw1eq]
          mt_apply (entails_cut hAddEq); mt_splitl [hAdder']; (focus mt_exact hAdder'); mt_intro hAdder'
          have hpair : rb47.sp = rb.sp ∧ rb47.x25 = BitVec.ofNat 64 workers := ⟨hsp_44, hx25_44⟩
          mt_apply (entails_cut (pure_emp (Extra := Extra) hpair)); mt_splitl []; (focus mt_frame); mt_intro hPair
          mt_specialize hK' with %rb47 hPair hMT' hR hEx hTp hSas hSm hAdder'
          mt_apply hK'
          apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_zero])
          mt_frame
        | succ rem'' =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at *
          rw [show (0x1010518#64 : BitVec 64) + (-72#64) = 0x10104d0#64 by decide]
          have hRestCast : bigSepFin (Extra := Extra) (rem'' + 1) (fun i =>
                iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val))) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 8#64) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 16#64) (.own 1) 0#64 ∗
                      ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * (w + i.succ.val))) (.own 1) (zeroBytes 8192) ∗
                      ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + i.succ.val))) (.own 1) 0#32)) ⊢
              bigSepFin (rem'' + 1) (fun j => spawnSlotBundle (w + 1 + j.val)) := by
            unfold spawnSlotBundle
            have hfn : (fun i : Fin (rem'' + 1) =>
                iprop(ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val))) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 8#64) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 16#64) (.own 1) 0#64 ∗
                      ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * (w + i.succ.val))) (.own 1) (zeroBytes 8192) ∗
                      ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + i.succ.val))) (.own 1) 0#32)) =
                (fun j : Fin (rem'' + 1) =>
                iprop(ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val))) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val)) + 8#64) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val)) + 16#64) (.own 1) 0#64 ∗
                      ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + j.val))) (.own 1) (zeroBytes 8192) ∗
                      ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + 1 + j.val))) (.own 1) 0#32)) := by
              funext j; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
            rw [hfn]
          mt_apply (entails_cut hRestCast); mt_splitl [hRest']; (focus mt_exact hRest'); mt_intro hRest'
          have hOrMT : (multiThreaded (Extra := Extra)) ⊢ iprop(singleThread (.own 1) ∨ multiThreaded) := or_intro_r
          mt_apply (entails_cut hOrMT); mt_splitl []; (focus mt_exact hMT'); mt_intro hOr
          mt_apply (ih (by omega) (w + 1) (by omega) rb47 none
            hx19_44 hx20_44 hx21_44 rfl rfl hx24_44 hx25_44 hx26_44 hx27_44)
          mt_frame
          mt_intro %rbEnd %hpairEnd #hMTEnd hREnd hExEnd hTpEnd hSasEnd hSmEnd hAddEnd hArgsRest
          have hpairEnd' : rbEnd.sp = rb.sp ∧ rbEnd.x25 = BitVec.ofNat 64 workers :=
            ⟨hpairEnd.1.trans hsp_44, hpairEnd.2⟩
          mt_apply (entails_cut (pure_emp (Extra := Extra) hpairEnd')); mt_splitl []; (focus mt_frame); mt_intro hPairE
          mt_specialize hK' with %rbEnd hPairE hMTEnd hREnd hExEnd hTpEnd hSasEnd hSmEnd hAddEnd
          mt_apply hK'
          have hArgsEq : (fun j : Fin (rem'' + 1) => workerArgRO (Extra := Extra) bs.length workers (w + 1 + j.val)) =
              (fun j : Fin (rem'' + 1) => workerArgRO bs.length workers (w + j.succ.val)) := by
            funext j; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
          apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, ← hArgsEq])
          mt_splitl []; (focus mt_exact hArgW')
          mt_exact hArgsRest)
      -- Child thread proof (`crc_worker_spec`)
      (fun childTid childRb stackBytes' _ hcx0 hcsp _ hcstk => by
        dsimp only [P_child]
        mt_start as ⟨hCExit, ⟨⟨#hCRT, ⟨#hCInit, ⟨#hCUpd, ⟨#hCW, ⟨#hCOnce, ⟨#hCWg, ⟨#hCArg, ⟨#hCData, ⟨hCPart, hCTok⟩⟩⟩⟩⟩⟩⟩⟩⟩,
          ⟨_, ⟨hCStk, ⟨hCR, ⟨hCEx, ⟨_, ⟨_, ⟨_, #hCEr⟩⟩⟩⟩⟩⟩⟩⟩⟩
        mt_apply (crc_worker_spec rt ⟨w, hw_lt⟩ (γWg := γWg) hbs_len hw_le hStkTop16 hcstk hcx0 hcsp)
        mt_splitl []; (focus mt_exact hCRT)
        mt_splitl []; (focus mt_exact hCInit)
        mt_splitl []; (focus mt_exact hCUpd)
        mt_splitl []; (focus mt_exact hCW)
        mt_splitl []; (focus mt_exact hCOnce)
        mt_splitl []; (focus mt_exact hCWg)
        mt_splitl []; (focus mt_exact hCArg)
        mt_splitl []; (focus mt_exact hCData)
        mt_splitl []; (focus mt_exact hCEr)
        mt_splitl [hCExit]; (focus mt_exact hCExit)
        mt_splitl [hCStk]; (focus mt_exact hCStk)
        mt_splitl [hCR]; (focus mt_exact hCR)
        mt_splitl [hCEx]; (focus mt_exact hCEx)
        mt_splitl [hCPart]; (focus mt_exact hCPart)
        mt_exact hCTok))
    -- Frame arguments into `spawn_spec_ret`
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl [hMT]; (focus mt_exact hMT)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hTp]; (focus mt_exact hTp)
    mt_splitl [hSas]; (focus mt_exact hSas)
    mt_splitl [hSm]; (focus mt_exact hSm)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hStkW]; (focus mt_exact hStkW)
    mt_splitl [hPartW, hTok]
    · dsimp only [P_child, workerArgRO]
      mt_splitl []; (focus mt_exact hRT)
      mt_splitl []; (focus mt_exact hInitCode)
      mt_splitl []; (focus mt_exact hUpdCode)
      mt_splitl []; (focus mt_exact hWCode)
      mt_splitl []; (focus mt_exact hOnce)
      mt_splitl []; (focus mt_exact hWg)
      mt_splitl []; (focus (mt_splitl []; (focus mt_exact hA0d); mt_splitl []; (focus mt_exact hA1d); mt_exact hA2d))
      mt_splitl []; (focus mt_exact hData)
      mt_splitl [hPartW]; (focus mt_exact hPartW)
      mt_exact hTok
    · dsimp only [F_par, workerArgRO]
      mt_splitl []; (focus mt_exact hRT)
      mt_splitl []; (focus mt_exact hInitCode)
      mt_splitl []; (focus mt_exact hUpdCode)
      mt_splitl []; (focus mt_exact hWCode)
      mt_splitl []; (focus mt_exact hMainCode)
      mt_splitl []; (focus mt_exact hOnce)
      mt_splitl []; (focus mt_exact hWg)
      mt_splitl []; (focus mt_exact hData)
      mt_splitl []; (focus (mt_splitl []; (focus mt_exact hA0d); mt_splitl []; (focus mt_exact hA1d); mt_exact hA2d))
      mt_splitl [hAdder]; (focus mt_exact hAdder)
      mt_splitl [hRest]; (focus mt_exact hRest)
      mt_exact hK

/-! ## 4. Verification Loop (`0x1010538` .. `0x1010558`) — Parametric over `MiniThreadRTIface` -/

/-- Parametric verification loop specification (`0x1010538` .. `0x101055c`).
    Compares every worker's stored `g_part_crc[w]` against sequential `mt_crc32_update`;
    because they match identically, `b.ne mt_panic` is never taken. -/
public theorem c_main_verify_loop {Extra : Nat → Iris.GFunctor}
    (rt : MiniThreadRTIface Extra lazyOnceCrcAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {bs : List (BitVec 8)} {workers : Nat}
    (hbs_len : bs.length ≤ 65536) (hw_le : workers ≤ 4)
    (rem : Nat) (hrem_pos : 0 < rem) :
    ∀ (w : Nat) (_hsum : w + rem = workers) (rb : MachineRegs),
      rb.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64 →
      rb.x20 = gPartCrcAddr + BitVec.ofNat 64 (4 * w) →
      rb.x25 = BitVec.ofNat 64 rem →
      iprop(rt.RuntimeCode ∗
            codeWords (Extra := Extra) cMainPc cMainWords ∗
            ptsToBytes gDataAddr .discard bs ∗
            erasedTrace ∗
            regsOwnAt tid rb ∗
            bigSepFin rem (fun j => workerArgRO bs.length workers (w + j.val)) ∗
            bigSepFin rem (fun j => lazyWgPost bs workers ⟨w + j.val, by omega⟩) ∗
            (∀ rb1 : MachineRegs, ⌜rb1.sp = rb.sp⌝ -∗
              regsOwnAt tid rb1 -∗ wpStop Program.pureMem stop tid ⊤ 0x101055c#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x1010538#64 := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro w hsum rb hx19 hx20 hx25
    rw [bigSepFin_succ, bigSepFin_succ]
    unfold workerArgRO lazyWgPost
    mt_start as ⟨#hRT, ⟨#hMainCode, ⟨#hData, ⟨#hEr, ⟨hR, ⟨⟨⟨#hArgIdx, ⟨#hArgPtr, #hArgLen⟩⟩, hArgsRest⟩,
      ⟨⟨hPart0, hPartRest⟩, hK⟩⟩⟩⟩⟩⟩⟩
    have hw_lt : w < workers := by omega
    -- 0x1010538: ldp x1, x2, [x19, #-8]
    mt_fetch hMainCode, cMainPc, cMainWords, 56, 0x1010538#64, cw56
    have hea56 : rb.x19 + (-8#64) = gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64 := by
      rw [hx19]; bv_omega
    have hArgPtrC : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + (0 : Fin (rem' + 1)).val)) + 8#64) .discard
          (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers (w + (0 : Fin (rem' + 1)).val))) ⊢
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) .discard
          (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w)) := by simp
    have hArgLenC : ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + (0 : Fin (rem' + 1)).val)) + 16#64) .discard
          (BitVec.ofNat 64 (chunkLen bs.length workers (w + (0 : Fin (rem' + 1)).val))) ⊢
        ptsTo64 ((gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) + 8#64) .discard
          (BitVec.ofNat 64 (chunkLen bs.length workers w)) := by
      simp only [Fin.val_zero, Nat.add_zero]
      rw [show (gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) + 8#64 = gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64 by bv_omega]
    mt_apply (entails_cut hArgPtrC); mt_splitl []; (focus mt_exact hArgPtr); mt_intro #hArgPtr'
    mt_apply (entails_cut hArgLenC); mt_splitl []; (focus mt_exact hArgLen); mt_intro #hArgLen'
    have hLdp56 := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := 0x1010538#64) (ea := gArgsAddr + BitVec.ofNat 64 (24 * w) + 8#64) (off := -8#64)
      (word := 0xa97f8a61#32)
      (v1 := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w))
      (v2 := BitVec.ofNat 64 (chunkLen bs.length workers w))
      (rn := .x19) (rt1 := .x1) (rt2 := .x2) (dq1 := .discard) (dq2 := .discard) (rb := rb)
      (by decide) (by decide) (fun h => absurd h (by decide)) hea56
    mt_apply (wpStop_step_run_ipm hLdp56); mt_splitl [hR]; (focus mt_frame); mt_intro ⟨hR, ⟨_, _⟩⟩
    rw [show (0x1010538#64 : BitVec 64) + 4#64 = 0x101053c#64 by decide]
    let rb56 : MachineRegs :=
      (rb.writeReg64 .x1 (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w))).writeReg64
        .x2 (BitVec.ofNat 64 (chunkLen bs.length workers w))
    -- 0x101053c: mov w0, wzr
    mt_fetch hMainCode, cMainPc, cMainWords, 57, 0x101053c#64, cw57
    have he57 : evalPureWord? 0x101053c#64 0x2a1f03e0#32 rb56 = some (0x1010540#64, rb56.writeReg64 .x0 0#64) := by
      have hdec : Arm64.decode 0x2a1f03e0#32 = some (.logicalShift .W32 .ORR .x0 .xzr .xzr .LSL 0) := by decide
      have hrz : rb56.readReg .W32 .xzr = 0#64 := rfl
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hrz, Arm64.shiftVal, Arm64.shift32,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, MachineRegs.writeReg]
      rfl
    mt_step using he57
    -- 0x1010540: bl mt_crc32_update
    mt_fetch hMainCode, cMainPc, cMainWords, 58, 0x1010540#64, cw58
    mt_step using (eval_bl 0x1010540#64 0x97ffff39#32 (-796#64) mtCrc32UpdatePc (rb56.writeReg64 .x0 0#64) (by decide) (by decide))
    let rb58 : MachineRegs := (rb56.writeReg64 .x0 0#64).writeReg64 .x30 (0x1010540#64 + 4#64)
    have hSlice := ptsToBytes_slice_ro (Extra := Extra) gDataAddr bs
      (chunkStart bs.length workers w) (chunkEnd bs.length workers w)
      (chunkStart_le_chunkEnd bs.length workers w)
      (chunkEnd_le_len bs.length workers w hw_lt) (by omega)
    mt_apply (entails_cut hSlice); mt_splitl []; (focus mt_exact hData); mt_intro #hChunkPts
    have hChLen : (workerChunk bs workers w).length = chunkLen bs.length workers w :=
      workerChunk_length bs workers w hw_lt
    -- Call `rt.crc32_update_spec`
    mt_apply (rt.crc32_update_spec (stop := stop) (tid := tid) (E := ⊤)
      (pc := mtCrc32UpdatePc)
      (buf := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w))
      (dq := .discard) (crc := 0#32) (bs := workerChunk bs workers w) (rb := rb58)
      rfl (by rw [hChLen]; unfold chunkLen; have := chunkEnd_le_len bs.length workers w hw_lt; omega)
      rfl rfl (by rw [hChLen]; rfl))
    mt_frame
    mt_intro %rb58' %hpair58 hR _
    rw [show rb58.x30 = 0x1010544#64 by rfl]
    rcases hpair58 with ⟨hx0_58, hcal58⟩
    have hx19_58 : rb58'.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64 := (cal_x19_eq hcal58).trans hx19
    have hx20_58 : rb58'.x20 = gPartCrcAddr + BitVec.ofNat 64 (4 * w) := (cal_x20_eq hcal58).trans hx20
    have hx25_58 : rb58'.x25 = BitVec.ofNat 64 (rem' + 1) := (cal_x25_eq hcal58).trans hx25
    have hsp_58  : rb58'.sp  = rb.sp := (cal_sp_eq hcal58).trans rfl
    -- 0x1010544: ldr w8, [x20], #4
    mt_fetch hMainCode, cMainPc, cMainWords, 59, 0x1010544#64, cw59
    have hPart0c : ptsTo32 (Extra := Extra) (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + (0 : Fin (rem' + 1)).val))) (.own 1)
          (crc32Update 0#32 (workerChunk bs workers (w + (0 : Fin (rem' + 1)).val))) ⊢
        ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * w)) (.own 1)
          (crc32Update 0#32 (workerChunk bs workers w)) := by simp
    mt_apply (entails_cut hPart0c); mt_splitl [hPart0]; (focus mt_exact hPart0); mt_intro hPart0
    have hLdr59 := wpOneStep_ldr32_postIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
      (pc := 0x1010544#64) (ea := gPartCrcAddr + BitVec.ofNat 64 (4 * w)) (off := 4#64)
      (word := 0xb8404688#32) (v := crc32Update 0#32 (workerChunk bs workers w))
      (rn := .x20) (rt := .x8) (dq := .own 1) (rb := rb58')
      (by decide) (by decide) (by decide) hx20_58
    mt_apply (wpStop_step_run_ipm hLdr59); mt_splitl [hR, hPart0]; (focus mt_frame); mt_intro ⟨hR, _⟩
    rw [show (0x1010544#64 : BitVec 64) + 4#64 = 0x1010548#64 by decide]
    let rb59 : MachineRegs :=
      { rb58' with x20 := gPartCrcAddr + BitVec.ofNat 64 (4 * w) + 4#64,
                   x8 := (crc32Update 0#32 (workerChunk bs workers w)).zeroExtend 64 }
    mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid
        ((rb58'.writeReg64 .x20 (gPartCrcAddr + BitVec.ofNat 64 (4 * w) + 4#64)).writeReg64
          .x8 ((crc32Update 0#32 (workerChunk bs workers w)).zeroExtend 64)) ⊢ regsOwnAt tid rb59 by rfl))
    mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
    -- 0x1010548: cmp w8, w0  (BOTH EQUAL -> ps.z = true!)
    mt_fetch hMainCode, cMainPc, cMainWords, 60, 0x1010548#64, cw60
    have hr8_59 : rb59.readReg .W32 .x8 = (crc32Update 0#32 (workerChunk bs workers w)).zeroExtend 64 := by
      change (((crc32Update 0#32 (workerChunk bs workers w)).zeroExtend 64).truncate 32).zeroExtend 64 = _
      rw [trunc32_zext64]
    have hr0_59 : rb59.readReg .W32 .x0 = (crc32Update 0#32 (workerChunk bs workers w)).zeroExtend 64 := by
      change ((rb58'.x0).truncate 32).zeroExtend 64 = _
      rw [hx0_58, trunc32_zext64]
    obtain ⟨ps60, hps60z, he60⟩ := eval_cmp32_eq 0x1010548#64 0x101054c#64 0x6b00011f#32 .x8 .x0
      (crc32Update 0#32 (workerChunk bs workers w)) rb59 (by decide) hr8_59 hr0_59 (by decide)
    mt_step using he60
    let rb60 : MachineRegs := { rb59 with pstate := ps60 }
    -- 0x101054c: b.ne 0x1010574  (NOT TAKEN!)
    mt_fetch hMainCode, cMainPc, cMainWords, 61, 0x101054c#64, cw61
    have he61 := eval_b_ne_cond 0x101054c#64 0x54000141#32 0x28#64 rb60 (by decide)
    have hps60z' : rb60.pstate.z = true := hps60z
    rw [hps60z'] at he61; simp only [↓reduceIte] at he61
    mt_step using he61
    rw [show (0x101054c#64 : BitVec 64) + 4#64 = 0x1010550#64 by decide]
    -- 0x1010550: subs x25, x25, #1
    mt_fetch hMainCode, cMainPc, cMainWords, 62, 0x1010550#64, cw62
    obtain ⟨ps62, hps62z, he62⟩ := eval_subs64_1 0x1010550#64 0x1010554#64 0xf1000739#32 .x25
      rem' rb60 (by decide) hx25_58 (by omega) (by decide)
    mt_step using he62
    let rb62 : MachineRegs := { rb59 with x25 := BitVec.ofNat 64 rem', pstate := ps62 }
    -- 0x1010554: add x19, x19, #0x18
    mt_fetch hMainCode, cMainPc, cMainWords, 63, 0x1010554#64, cw63
    have h19' : (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) + 0x18#64 =
        gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) + 16#64 := by
      have hw4 : w < 4 := by omega
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    mt_step using (eval_add64_imm 0x1010554#64 0x1010558#64 0x91006273#32 .x19 .x19 0x18#12 false
      (gArgsAddr + BitVec.ofNat 64 (24 * w) + 16#64) 0x18#64
      (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) + 16#64)
      rb62 (by decide) hx19_58 (by decide) h19' (by decide))
    let rb63 : MachineRegs := { rb59 with x19 := gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) + 16#64,
                                          x25 := BitVec.ofNat 64 rem', pstate := ps62 }
    -- 0x1010558: b.ne 0x1010538
    mt_fetch hMainCode, cMainPc, cMainWords, 64, 0x1010558#64, cw64
    have he64 := eval_b_ne_cond 0x1010558#64 0x54ffff01#32 (-32#64) rb63 (by decide)
    have hps63 : rb63.pstate.z = decide (rem' = 0) := hps62z
    rw [hps63] at he64
    mt_step using he64
    cases rem' with
    | zero =>
      simp only [decide_true, ↓reduceIte] at *
      rw [show (0x1010558#64 : BitVec 64) + 4#64 = 0x101055c#64 by decide]
      mt_apply (entails_cut (pure_emp (Extra := Extra) hsp_58)); mt_splitl []; (focus mt_frame); mt_intro hSp
      mt_specialize hK with %rb63 hSp hR
      mt_exact hK
    | succ rem'' =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at *
      rw [show (0x1010558#64 : BitVec 64) + (-32#64) = 0x1010538#64 by decide]
      have h20' : gPartCrcAddr + BitVec.ofNat 64 (4 * w) + 4#64 = gPartCrcAddr + BitVec.ofNat 64 (4 * (w + 1)) := by
        have hw4 : w < 4 := by omega
        have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hArgsRestC : bigSepFin (Extra := Extra) (rem'' + 1) (fun i =>
            iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val))) .discard (BitVec.ofNat 64 (w + i.succ.val)) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 8#64) .discard
                    (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers (w + i.succ.val))) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 16#64) .discard
                    (BitVec.ofNat 64 (chunkLen bs.length workers (w + i.succ.val))))) ⊢
          bigSepFin (rem'' + 1) (fun j => workerArgRO bs.length workers (w + 1 + j.val)) := by
        unfold workerArgRO
        have hfn : (fun i : Fin (rem'' + 1) =>
            iprop(ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val))) .discard (BitVec.ofNat 64 (w + i.succ.val)) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 8#64) .discard
                    (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers (w + i.succ.val))) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.succ.val)) + 16#64) .discard
                    (BitVec.ofNat 64 (chunkLen bs.length workers (w + i.succ.val))))) =
            (fun j : Fin (rem'' + 1) =>
            iprop(ptsTo64 (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val))) .discard (BitVec.ofNat 64 (w + 1 + j.val)) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val)) + 8#64) .discard
                    (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers (w + 1 + j.val))) ∗
                  ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + 1 + j.val)) + 16#64) .discard
                    (BitVec.ofNat 64 (chunkLen bs.length workers (w + 1 + j.val))))) := by
          funext j; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
        rw [hfn]
      have hPartRestC : bigSepFin (Extra := Extra) (rem'' + 1) (fun i =>
            ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + i.succ.val))) (.own 1)
              (crc32Update 0#32 (workerChunk bs workers (w + i.succ.val)))) ⊢
          bigSepFin (rem'' + 1) (fun j => lazyWgPost bs workers ⟨w + 1 + j.val, by omega⟩) := by
        unfold lazyWgPost
        have hfn : (fun i : Fin (rem'' + 1) =>
            ptsTo32 (Extra := Extra) (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + i.succ.val))) (.own 1)
              (crc32Update 0#32 (workerChunk bs workers (w + i.succ.val)))) =
            (fun j : Fin (rem'' + 1) =>
            ptsTo32 (gPartCrcAddr + BitVec.ofNat 64 (4 * (w + 1 + j.val))) (.own 1)
              (crc32Update 0#32 (workerChunk bs workers (w + 1 + j.val)))) := by
          funext j; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
        rw [hfn]
      mt_apply (entails_cut hArgsRestC); mt_splitl [hArgsRest]; (focus mt_exact hArgsRest); mt_intro hArgsRest
      mt_apply (entails_cut hPartRestC); mt_splitl [hPartRest]; (focus mt_exact hPartRest); mt_intro hPartRest
      mt_apply (ih (by omega) (w + 1) (by omega) rb63 rfl h20' rfl)
      mt_frame
      mt_intro %rbEnd %hspEnd hREnd
      have hspEnd' : rbEnd.sp = rb.sp := hspEnd.trans hsp_58
      mt_apply (entails_cut (pure_emp (Extra := Extra) hspEnd')); mt_splitl []; (focus mt_frame); mt_intro hSpE
      mt_specialize hK with %rbEnd hSpE hREnd
      mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
