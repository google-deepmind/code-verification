/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesortEnv

import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-!
# Placement-Generic & Runtime-Parametric Proof of `par_sort_worker` and `par_mergesort`

Proves `par_mergesort_spec` by strong induction on `n`, parametrized completely over an abstract
`rt : MiniThreadRTIface Extra addrs` from `Proofs.Runtime.Interface` (zero imports of internal
runtime proof modules and zero unfolding of `rt`'s opaque predicates).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragSigAltStack fragSigMask)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
open Iris Iris.BI

/-! ## 0. O(1) BitVec, Register & Stepping Helpers -/

private theorem bv_add_eq {p a b c : BitVec 64} (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_sub_add_eq {p a b c : BitVec 64} (h : b - a = c) : p - a + b = p + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg, h]

private theorem bv_sub_add_sub_eq {p a b c : BitVec 64} (h : a - b = c) : p - a + b = p - c := by
  subst h
  calc p - a + b = p + (-a) + b := by rw [BitVec.sub_eq_add_neg]
    _ = p + (b + (-a)) := by rw [BitVec.add_assoc, BitVec.add_comm (-a) b]
    _ = p + (b - a) := by rw [← BitVec.sub_eq_add_neg]
    _ = p + -(a - b) := by rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm b (-a)]
    _ = p - (a - b) := by rw [← BitVec.sub_eq_add_neg]

private theorem bv_sub_sub_eq {p a b c : BitVec 64} (h : a + b = c) : p - a - b = p - c := by
  subst h
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.neg_add, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem bv_bl_target (base off tgt : BitVec 64) :
    base + off + (tgt - (base + off)) = tgt := by
  rw [BitVec.add_comm (base + off), BitVec.sub_add_cancel]

private theorem bv_add_neg_eq (p c : BitVec 64) : p + (-c) = p - c := by
  rw [BitVec.sub_eq_add_neg]

private theorem mod16_sub_const {x c : BitVec 64}
    (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) : (x - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]

private theorem zeroExtend64_ofNat32 {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k :=
  setWidth64_ofNat32 hk

private theorem truncate32_ofNat64 {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem writeReg64_overwrite_x8 (rb : MachineRegs) (v1 v2 : BitVec 64) :
    (rb.writeReg64 .x8 v1).writeReg64 .x8 v2 = rb.writeReg64 .x8 v2 := by cases rb; rfl
private theorem writeReg64_overwrite_x9 (rb : MachineRegs) (v1 v2 : BitVec 64) :
    (rb.writeReg64 .x9 v1).writeReg64 .x9 v2 = rb.writeReg64 .x9 v2 := by cases rb; rfl
private theorem writeReg64_overwrite_x0 (rb : MachineRegs) (v1 v2 : BitVec 64) :
    (rb.writeReg64 .x0 v1).writeReg64 .x0 v2 = rb.writeReg64 .x0 v2 := by cases rb; rfl

private theorem entails_cut_pure {Extra : Nat → Iris.GFunctor} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q := by
  mt_start as hK; mt_apply hK; mt_pure; exact h

private theorem parCode_worker_rt {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) :
    ParMergesortCode rt env ⊢
      iprop(codeWords env.workerPc (parSortWorkerWords env) ∗ rt.RuntimeCode) := by
  rw [parMergesortCode_eq]
  mt_start as ⟨#hW, ⟨#hDrop, #hRt⟩⟩
  mt_splitl []; · mt_exact hW
  mt_exact hRt

private theorem parCode_par_rt {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}
    (rt : MiniThreadRTIface Extra addrs) (env : ParMergesortEnv) :
    ParMergesortCode rt env ⊢
      iprop(codeWords env.parSortPc (parMergesortWords env) ∗ rt.RuntimeCode) := by
  rw [parMergesortCode_eq]
  mt_start as ⟨#hDrop, ⟨#hP, #hRt⟩⟩
  mt_splitl []; · mt_exact hP
  mt_exact hRt

private theorem evalPureWord_mov64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : rb.readReg64 rm = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, readReg64_xzr, hrm, Nat.zero_mod, BitVec.shiftLeft_zero,
    BitVec.zero_or, Bool.false_eq_true, hpc]

private theorem evalPureWord_mov32 {pc pc' : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0))
    (hrm : (rb.readReg64 rm).truncate 32 = v.truncate 32)
    (hv : (v.truncate 32).zeroExtend 64 = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  have hz : (0#64 : BitVec 64).truncate 32 = 0#32 := rfl
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    Arm64.shiftVal, Arm64.shift32, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    readReg_W32, writeReg_W32, readReg64_xzr, hrm, hz, Nat.zero_mod, BitVec.shiftLeft_zero,
    Bool.false_eq_true, truncate32_zeroExtend64, hv, hpc]
  rw [show ((0#32 : BitVec 32).zeroExtend 64 ||| v) = v by rw [show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl, BitVec.zero_or]]
  rw [hv]

private theorem evalPureWord_movz32 {pc pc' : BitVec 64} {w : BitVec 32} {rd : Reg}
    {imm : BitVec 16} {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm 0))
    (hv : ((imm.zeroExtend 64).truncate 32).zeroExtend 64 = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    writeReg_W32, BitVec.shiftLeft_zero, hv, hpc]

private theorem evalPureWord_addShift64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {sh : Nat} {rb : MachineRegs} (vn vm : BitVec 64) (hsh : sh < 64)
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL sh))
    (hrn : rb.readReg64 rn = vn) (hrm : rb.readReg64 rm = vm) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (vn + (vm <<< sh))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, hrn, hrm, Nat.mod_eq_of_lt hsh, hpc]

private theorem evalPureWord_subShift64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (vn vm : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUB rd rn rm .LSL 0))
    (hrn : rb.readReg64 rn = vn) (hrm : rb.readReg64 rm = vm) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (vn - vm)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, hrn, hrm, Nat.zero_mod, BitVec.shiftLeft_zero, hpc]

private theorem evalPureWord_addShift32 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (vn vm : BitVec 32)
    (hdec : Arm64.decode w = some (.addSubShift .W32 .ADD rd rn rm .LSL 0))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hrm : (rb.readReg64 rm).truncate 32 = vm)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd ((vn + vm).zeroExtend 64)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift32, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W32, writeReg_W32, hrn, hrm, Nat.zero_mod, BitVec.shiftLeft_zero,
    truncate32_zeroExtend64, hpc]

private theorem evalPureWord_subShift32 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (vn vm : BitVec 32)
    (hdec : Arm64.decode w = some (.addSubShift .W32 .SUB rd rn rm .LSL 0))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hrm : (rb.readReg64 rm).truncate 32 = vm)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd ((vn - vm).zeroExtend 64)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    Arm64.shiftVal, Arm64.shift32, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    readReg_W32, writeReg_W32, hrn, hrm, Nat.zero_mod, BitVec.shiftLeft_zero,
    truncate32_zeroExtend64, hpc]

private theorem evalPureWord_addExt64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {sh : Nat} {rb : MachineRegs} (vn vm : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubExt .W64 .ADD rd rn rm .UXTW sh))
    (hrn : rb.readReg64 rn = vn) (hrm : rb.readReg64 rm = vm) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.writeReg64 rd (vn + Arm64.extendVal .W64 vm .UXTW sh)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubExtPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W64, writeReg_W64, hrn, hrm, hpc]

private theorem evalPureWord_addImm32 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} (vn : BitVec 32)
    (hdec : Arm64.decode w = some (.addSubImm .W32 .ADD rd rn imm false))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.writeReg64 rd ((vn + imm.zeroExtend 32).zeroExtend 64)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W32, writeReg_W32, hrn,
    Bool.false_eq_true, truncate32_zeroExtend64, hpc]
  congr 2; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]

private theorem evalPureWord_addImm64_sh12 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} (vn : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm true))
    (hrn : rb.readReg64 rn = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.writeReg64 rd (vn + ((imm.zeroExtend 64) <<< 12))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W64, writeReg_W64, hrn, hpc]

private theorem evalPureWord_subsImm64_xzr {pc pc' : BitVec 64} {w : BitVec 32} {rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} (vn : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS .xzr rn imm false))
    (hrn : rb.readReg64 rn = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.setPState (AtomSep.subPState vn (imm.zeroExtend 64))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W64, writeReg_W64,
    writeReg64_xzr, hrn, hpc]

private theorem evalPureWord_subsImm32_xzr {pc pc' : BitVec 64} {w : BitVec 32} {rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} (vn : BitVec 32)
    (hdec : Arm64.decode w = some (.addSubImm .W32 .SUBS .xzr rn imm false))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.setPState (AtomSep.subPState vn (imm.zeroExtend 32))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  have himm : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, readReg_W32, writeReg_W32,
    writeReg64_xzr, hrn, himm, hpc]

private theorem evalPureWord_ubfm64_lsr1 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {rb : MachineRegs} {n : Nat} (hn : n < 2 ^ 64)
    (hdec : Arm64.decode w = some (.bitfield .W64 .UBFM rd rn 1 63))
    (hrn : rb.readReg64 rn = BitVec.ofNat 64 n) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (BitVec.ofNat 64 (n / 2))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure,
    readReg_W64, writeReg_W64, hrn, lsr1_ofNat64 hn, hpc]

private theorem evalPureWord_lslv32 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (vn vm : BitVec 32)
    (hdec : Arm64.decode w = some (.dataProc2 .W32 .LSLV rd rn rm))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hrm : (rb.readReg64 rm).truncate 32 = vm)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.writeReg64 rd ((Arm64.shift32 vn .LSL vm.toNat).zeroExtend 64)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure,
    readReg_W32, writeReg_W32, hrn, hrm, truncate32_zeroExtend64, hpc]

private theorem evalPureWord_umaddl {pc pc' : BitVec 64} {w : BitVec 32} {rd rn rm ra : Reg}
    {rb : MachineRegs} (vn vm : BitVec 32) (va : BitVec 64)
    (hdec : Arm64.decode w = some (.dataProc3 .W64 .UMADDL rd rn rm ra))
    (hrn : (rb.readReg64 rn).truncate 32 = vn) (hrm : (rb.readReg64 rm).truncate 32 = vm)
    (hra : rb.readReg64 ra = va) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb =
      some (pc', rb.writeReg64 rd (va + vn.zeroExtend 64 * vm.zeroExtend 64)) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure,
    readReg32_eq, writeReg_W64, hrn, hrm, hra, hpc]

private theorem evalPureWord_bl {pc pc' imm tgt : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bl imm))
    (htgt : pc + imm = tgt) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (tgt, rb.writeReg64 .x30 pc') := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, htgt, hpc]

private theorem evalPureWord_b {pc imm tgt : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.b imm)) (htgt : pc + imm = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, htgt]

private theorem evalPureWord_ret {pc : BitVec 64} (tgt : BitVec 64) {w : BitVec 32}
    {rb : MachineRegs} (hdec : Arm64.decode w = some (.ret .x30)) (hx30 : rb.readReg64 .x30 = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hx30]

private theorem evalPureWord_bCond_false {pc pc' imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = false) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, Bool.false_eq_true, hpc]

private theorem evalPureWord_bCond_true {pc tgt imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = true) (htgt : pc + imm = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, htgt]

local macro "pm_pure" hCode:ident hEr:ident hR:ident idx:term:max hev:term:max : tactic => do
  let halignId := Lean.mkIdent `halign
  let envId := Lean.mkIdent `env
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_pure_at ($envId).parSortPc (parMergesortWords $envId) $idx _ (mod4_add $halignId (by decide)) rfl $hev)
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "pm_pure_lc" hCode:ident hEr:ident hR:ident hLc:ident idx:term:max hev:term:max : tactic => do
  let halignId := Lean.mkIdent `halign
  let envId := Lean.mkIdent `env
  let hRPat ← `(mtPat| $hR:ident)
  let hLcPat ← `(mtPat| $hLc:ident)
  `(tactic| (
    mt_apply (wpStop_pure_at_lc ($envId).parSortPc (parMergesortWords $envId) $idx _ (mod4_add $halignId (by decide)) rfl $hev)
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hLcPat $hRPat))

local macro "pw_pure" hCode:ident hEr:ident hR:ident idx:term:max hev:term:max : tactic => do
  let halignId := Lean.mkIdent `halign
  let envId := Lean.mkIdent `env
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_pure_at ($envId).workerPc (parSortWorkerWords $envId) $idx _ (mod4_add $halignId (by decide)) rfl $hev)
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

/-! ## 1. Spawned Worker (`par_sort_worker`) -/

private theorem par_sort_worker_of_spec {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N : AtomSep.MtIris.Namespace} {env : ParMergesortEnv}
    {argAddr a tmp wgAddr : BitVec 64} {γ : rt.WgHandle}
    {xs tmpOld : List (BitVec 64)} {depth slot : Nat}
    {stkBytes : List (BitVec 8)} {childRb : MachineRegs}
    {tp sm : BitVec 64}
    (henv : env.Valid addrs) (hsp16 : childRb.sp.toNat % 16 = 0)
    (hdepth : depth ≤ 4) (hslot : slot ≤ 15)
    (hstkLen : stkBytes.length = 8192)
    (hx0 : childRb.x0 = argAddr)
    (hPar :
      ∀ (rbCall : MachineRegs) (stkSub : List (BitVec 8)),
        stkSub.length = 8176 → rbCall.sp = childRb.sp - 0x10#64 →
        rbCall.x0 = a → rbCall.x1 = tmp → rbCall.x2 = BitVec.ofNat 64 xs.length →
        rbCall.x3 = BitVec.ofNat 64 depth → rbCall.x4 = BitVec.ofNat 64 slot →
        iprop(ParMergesortCode rt env ∗ erasedTrace ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗
              tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
              ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              regsOwnAt childTid rbCall ∗ exclMonAt childTid none ∗
              ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
              slotBundle env.gWgs env.gArgs env.gStacks slot (slotCount depth) ∗
              ptsToBytes (rbCall.sp - BitVec.ofNat 64 8176) (.own 1) stkSub ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbCall rb'⌝ -∗
                (singleThread (.own 1) ∨ multiThreaded) -∗
                tpidrOwnAt childTid .discard tp -∗
                ownMtFrag (atTid childTid (fragSigAltStack {})) -∗
                ownMtFrag (atTid childTid (fragSigMask sm)) -∗
                regsOwnAt childTid rb' -∗ exclMonAt childTid none -∗
                ptsToU64s a (.own 1) (sortU64 xs) -∗
                (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
                (∃ stk' : List (BitVec 8), ⌜stk'.length = 8176⌝ ∗
                  ptsToBytes (rbCall.sp - BitVec.ofNat 64 8176) (.own 1) stk') -∗
                wpStop Program.pureMem stop childTid ⊤ rbCall.x30)) ⊢
          wpStop Program.pureMem stop childTid ⊤ env.parSortPc) :
    iprop(ParMergesortCode rt env ∗
          rt.WaitGroup N wgAddr γ 1 (fun _ =>
            iprop(ptsToU64s a (.own 1) (sortU64 xs) ∗
                  ∃ t1 : List (BitVec 64), ⌜t1.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) t1)) ∗
          (□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
            wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          erasedTrace ∗ multiThreaded ∗
          tpidrOwnAt childTid .discard tp ∗
          ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid childTid (fragSigMask sm)) ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          ptsToBytes (childRb.sp - BitVec.ofNat 64 8192) (.own 1) stkBytes ∗
          ptsTo64 argAddr (.own 1) a ∗ ptsTo64 (argAddr + 8#64) (.own 1) tmp ∗
          ptsTo64 (argAddr + 0x10#64) (.own 1) (BitVec.ofNat 64 xs.length) ∗
          ptsTo32 (argAddr + 0x18#64) (.own 1) (BitVec.ofNat 32 depth) ∗
          ptsTo32 (argAddr + 0x1c#64) (.own 1) (BitVec.ofNat 32 slot) ∗
          ptsTo64 (argAddr + 0x20#64) (.own 1) wgAddr ∗
          ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
          slotBundle env.gWgs env.gArgs env.gStacks slot (slotCount depth) ∗
          rt.WgWorkerTok γ 0) ⊢
      wpStop Program.pureMem stop childTid ⊤ env.workerPc := by
  have halign := henv.hWorkerAl
  have hstkSplit := ptsToBytes_split_at (Extra := Extra) (childRb.sp - BitVec.ofNat 64 8192) (.own 1)
    stkBytes 8176 (by omega) (by omega)
  have hspOff : (childRb.sp - BitVec.ofNat 64 8192) + BitVec.ofNat 64 8176 = childRb.sp - 0x10#64 :=
    bv_sub_add_sub_eq (a := BitVec.ofNat 64 8192) (b := BitVec.ofNat 64 8176) (c := 0x10#64) rfl
  rw [hstkSplit, hspOff]
  mt_start as ⟨#hAllCode, ⟨#hWgInv, ⟨#hRetExit, ⟨#hEr, ⟨#hMt, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hR, ⟨hEx, ⟨⟨hStkLo, hStkTop⟩, ⟨hA0, ⟨hA1, ⟨hA2, ⟨hA3, ⟨hA4, ⟨hA5, ⟨hArr, ⟨hTmp, ⟨hSlots, hTok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hTopLen : (stkBytes.drop 8176).length = 16 := by simp [hstkLen]
  have hLoLen : (stkBytes.take 8176).length = 8176 := by simp [hstkLen]
  mt_apply (entails_cut (ptsToBytes_to_frame16 (childRb.sp - 0x10#64) _ hTopLen))
  mt_splitl [hStkTop]; · mt_exact hStkTop
  · mt_intro ⟨%s0, ⟨%s1, ⟨hS0, hS1⟩⟩⟩
    mt_apply (entails_cut (parCode_worker_rt rt env)); mt_splitl []; · mt_exact hAllCode
    mt_intro ⟨#hWCode, #hRt⟩
    mt_apply (wpStop_step_one (wpOneStep_stp64_preIdx (ea := childRb.sp - 0x10#64) (old1 := s0) (old2 := s1)
      (rb := childRb) (r := none) halign
      (by decide : Arm64.decode 0xa9bf4ffe#32 = some (.stp .W64 .x30 .x19 (.PreIndex .sp (-0x10#64))))
      (fun _ => hsp16) (by rw [readReg64_sp, bv_add_neg_eq])))
    mt_splitl [hR, hEx, hS0, hS1]
    · mt_splitl []
      · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc)
          (ws := parSortWorkerWords env) 0 rfl (by rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]))
        mt_exact hWCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hS0]; · mt_exact hS0
      mt_exact hS1
    · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hS0, hS1⟩⟩⟩
      let rb1 := childRb.writeReg64 .sp (childRb.sp - 0x10#64)
      have hev1 := evalPureWord_mov64 argAddr (pc := env.workerPc + BitVec.ofNat 64 (4 * 1))
        (pc' := env.workerPc + 8#64) (rb := rb1)
        (by decide : Arm64.decode 0xaa0003f3#32 = some (.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0))
        (by reg_proj [rb1, hx0]) (bv_add_eq (a := 4#64) (b := 4#64) (c := 8#64) rfl)
      pw_pure hWCode hEr hR 1 hev1
      let rb2 := rb1.writeReg64 .x19 argAddr
      mt_apply (wpStop_step_one (wpOneStep_ldr64_offset (ea := argAddr) (v := a) (dq := .own 1) (rb := rb2)
        (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xf9400000#32 = some (.ldr .W64 .W64 false .x0 (.Offset .x0 0#64)))
        (by intro h; cases h) (by rw [show rb2.readReg64 .x0 = argAddr by reg_proj [rb2, rb1, hx0], BitVec.add_zero])))
      mt_splitl [hR, hA0]
      · mt_splitl []
        · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc + 8#64)
            (ws := parSortWorkerWords env) 2 rfl rfl); mt_exact hWCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_exact hA0
      · mt_modintro; mt_intro ⟨hR, hA0⟩
        rw [bv_add_eq (a := 8#64) (b := 4#64) (c := 0x0c#64) rfl]
        let rb3 := rb2.writeReg64 .x0 a
        mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (ea := argAddr + 8#64) (v1 := tmp)
          (v2 := BitVec.ofNat 64 xs.length) (dq := .own 1) (rb := rb3)
          (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xa9408a61#32 = some (.ldp .W64 false .x1 .x2 (.Offset .x19 8#64)))
          (by intro h; cases h) (by reg_proj [rb3, rb2])))
        mt_splitl [hR, hA1, hA2]
        · mt_splitl []
          · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc + 0x0c#64)
              (ws := parSortWorkerWords env) 3 rfl rfl); mt_exact hWCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hA1]; · mt_exact hA1
          rw [bv_add_eq (a := 8#64) (b := 8#64) (c := 0x10#64) rfl]; mt_exact hA2
        · mt_modintro; mt_intro ⟨hR, ⟨hA1, hA2⟩⟩
          rw [bv_add_eq (a := 0x0c#64) (b := 4#64) (c := 0x10#64) rfl]
          let rb4 := (rb3.writeReg64 .x1 tmp).writeReg64 .x2 (BitVec.ofNat 64 xs.length)
          mt_apply (wpStop_step_one (wpOneStep_ldp32_offset (ea := argAddr + 0x18#64)
            (v1 := BitVec.ofNat 32 depth) (v2 := BitVec.ofNat 32 slot) (dq := .own 1) (rb := rb4)
            (mod4_add halign (by decide))
            (by decide : Arm64.decode 0x29431263#32 = some (.ldp .W32 false .x3 .x4 (.Offset .x19 0x18#64)))
            (by intro h; cases h) (by reg_proj [rb4, rb3, rb2])))
          mt_splitl [hR, hA3, hA4]
          · mt_splitl []
            · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc + 0x10#64)
                (ws := parSortWorkerWords env) 4 rfl rfl); mt_exact hWCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hA3]; · mt_exact hA3
            rw [bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl]; mt_exact hA4
          · mt_modintro; mt_intro ⟨hR, ⟨hA3, hA4⟩⟩
            rw [writeReg_W32, writeReg_W32, truncate32_zeroExtend64, truncate32_zeroExtend64,
                zeroExtend64_ofNat32 (by omega : depth < 2 ^ 32),
                zeroExtend64_ofNat32 (by omega : slot < 2 ^ 32),
                bv_add_eq (a := 0x10#64) (b := 4#64) (c := 0x14#64) rfl]
            let rb5 := (rb4.writeReg64 .x3 (BitVec.ofNat 64 depth)).writeReg64 .x4 (BitVec.ofNat 64 slot)
            have hev5 := evalPureWord_bl (pc := env.workerPc + BitVec.ofNat 64 (4 * 5))
              (pc' := env.workerPc + 0x18#64) (tgt := env.parSortPc) (rb := rb5) henv.hDecWorkerCall
              (bv_bl_target env.workerPc 0x14#64 env.parSortPc)
              (bv_add_eq (a := 0x14#64) (b := 4#64) (c := 0x18#64) rfl)
            pw_pure hWCode hEr hR 5 hev5
            let rb6 := rb5.writeReg64 .x30 (env.workerPc + 0x18#64)
            have hrb6sp : rb6.sp = childRb.sp - 0x10#64 := by reg_proj [rb6, rb5, rb4, rb3, rb2, rb1]
            have hstkBaseEq : rb6.sp - BitVec.ofNat 64 8176 = childRb.sp - BitVec.ofNat 64 8192 := by
              rw [hrb6sp]; exact bv_sub_sub_eq (a := 0x10#64) (b := BitVec.ofNat 64 8176) (c := BitVec.ofNat 64 8192) rfl
            rw [← hstkBaseEq]
            mt_apply (hPar rb6 (stkBytes.take 8176) hLoLen hrb6sp
              (by reg_proj [rb6, rb5, rb4, rb3])
              (by reg_proj [rb6, rb5, rb4])
              (by reg_proj [rb6, rb5, rb4])
              (by reg_proj [rb6, rb5])
              (by reg_proj [rb6, rb5]))
            mt_splitl []; · mt_exact hAllCode
            mt_splitl []; · mt_exact hEr
            mt_splitl []
            · mt_apply (BI.or_intro_r (P := singleThread (Extra := Extra) (.own 1)))
              mt_exact hMt
            mt_splitl [hTp]; · mt_exact hTp
            mt_splitl [hSas]; · mt_exact hSas
            mt_splitl [hSm]; · mt_exact hSm
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hEx]; · mt_exact hEx
            mt_splitl [hArr]; · mt_exact hArr
            mt_splitl [hTmp]; · mt_exact hTmp
            mt_splitl [hSlots]; · mt_exact hSlots
            mt_splitl [hStkLo]; · mt_exact hStkLo
            mt_intro %rbP %hcsP _ _ _ _ hR hEx hArrSorted hTmpSorted _
            mt_apply (wpStop_pc_eq (by reg_proj [rb6] : rb6.x30 = env.workerPc + 0x18#64))
            mt_apply (wpStop_step_one (wpOneStep_ldr64_offset (ea := argAddr + 0x20#64) (v := wgAddr)
              (dq := .own 1) (rb := rbP) (mod4_add halign (by decide))
              (by decide : Arm64.decode 0xf9401260#32 = some (.ldr .W64 .W64 false .x0 (.Offset .x19 0x20#64)))
              (by intro h; cases h) (by rw [readReg64_x19, hcsP.x19_eq]; reg_proj [rb6, rb5, rb4, rb3, rb2])))
            mt_splitl [hR, hA5]
            · mt_splitl []
              · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc + 0x18#64)
                  (ws := parSortWorkerWords env) 6 rfl rfl); mt_exact hWCode
              mt_splitl []; · mt_exact hEr
              mt_splitl [hR]; · mt_exact hR
              mt_exact hA5
            · mt_modintro; mt_intro ⟨hR, hA5⟩
              mt_apply (wpStop_pc_eq (bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl))
              let rb7 := rbP.writeReg64 .x0 wgAddr
              have hrb7sp : rb7.sp = childRb.sp - 0x10#64 := by
                rw [show rb7.sp = rbP.sp by reg_proj [rb7], hcsP.sp_eq, hrb6sp]
              have hspP16 : rb7.sp.toNat % 16 = 0 := by
                rw [hrb7sp]; exact mod16_sub_const hsp16 (by decide)
              mt_apply (wpStop_step_one (wpOneStep_ldp64_postIdx (pc := env.workerPc + 0x1c#64) (ea := childRb.sp - 0x10#64)
                (v1 := childRb.readReg64 .x30) (v2 := childRb.readReg64 .x19) (dq := .own 1) (rb := rb7)
                (mod4_add halign (by decide))
                (by decide : Arm64.decode 0xa8c14ffe#32 = some (.ldp .W64 false .x30 .x19 (.PostIndex .sp 0x10#64)))
                (fun _ => hspP16) (by rw [readReg64_sp, hrb7sp])))
              mt_splitl [hR, hS0, hS1]
              · mt_splitl []
                · mt_apply (codeWords_lookup (pc := env.workerPc) (addr := env.workerPc + 0x1c#64)
                    (ws := parSortWorkerWords env) 7 rfl rfl); mt_exact hWCode
                mt_splitl []; · mt_exact hEr
                mt_splitl [hR]; · mt_exact hR
                mt_splitl [hS0]; · mt_exact hS0
                mt_exact hS1
              · mt_modintro; mt_intro ⟨hR, ⟨hS0, hS1⟩⟩
                rw [BitVec.sub_add_cancel childRb.sp 0x10#64,
                    bv_add_eq (a := 0x1c#64) (b := 4#64) (c := 0x20#64) rfl]
                let rb8 := ((rb7.writeReg64 .sp childRb.sp).writeReg64 .x30 (childRb.readReg64 .x30)).writeReg64 .x19 (childRb.readReg64 .x19)
                have hev8 := evalPureWord_b (pc := env.workerPc + BitVec.ofNat 64 (4 * 8))
                  (tgt := env.wgDonePc) (rb := rb8) henv.hDecWorkerDone
                  (bv_bl_target env.workerPc 0x20#64 env.wgDonePc)
                pw_pure hWCode hEr hR 8 hev8
                mt_apply (rt.wg_done_spec (N := N) (E := ⊤) (pc := env.wgDonePc) (wg := wgAddr)
                  (γ := γ) (M := 1) (i := ⟨0, by decide⟩)
                  (Q := fun _ => iprop(ptsToU64s a (.own 1) (sortU64 xs) ∗
                    ∃ t1 : List (BitVec 64), ⌜t1.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) t1))
                  (rb := rb8) (r := none) henv.hWgDoneAddr (Namespace.sub_top N)
                  (by reg_proj [rb8, rb7]))
                mt_splitl []; · mt_exact hRt
                mt_splitl []; · mt_exact hWgInv
                mt_splitl []; · mt_exact hEr
                mt_splitl [hR]; · mt_exact hR
                mt_splitl [hEx]; · mt_exact hEx
                mt_splitl [hTok]; · mt_exact hTok
                mt_splitl [hArrSorted, hTmpSorted]
                · mt_splitl [hArrSorted]; · mt_exact hArrSorted
                  mt_exact hTmpSorted
                mt_intro %rbD %hcsD hR _
                mt_apply (wpStop_pc_eq (by reg_proj [rb8] : rb8.x30 = childRb.x30))
                mt_specialize hRetExit with %rbD
                mt_apply hRetExit
                mt_splitl [hR]; · mt_exact hR
                mt_exact hEr

/-! ## 2. Parallel Branch (`+0x48 .. +0xe8`), Split into 3 Semantic Stages -/

/-- Namespace for WaitGroup `slot` allocated in `par_mergesort`. -/
@[expose] public def parMergeWgNs (slot : Nat) : AtomSep.MtIris.Namespace := nsChild nsRoot slot

/-- Stage 2A: `+0x48 .. +0x80` — compute `halfStep`/`wgAddr`, initialize WaitGroup,
    allocate `WaitGroup` invariant, and call `mt_wg_add(wg, 1)`. -/
private theorem par_branch_wg_init {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs : List (BitVec 64)}
    {depth slot : Nat} {wgOld : BitVec 32}
    {rb : MachineRegs} {r : ExclRes}
    (Q : Fin 1 → MtIPropFor Extra)
    (henv : env.Valid addrs) (hd : depth < 4) (hslotLt : slot < 15)
    (hx4 : rb.x4 = BitVec.ofNat 64 slot)
    (hx19 : rb.x19 = BitVec.ofNat 64 xs.length) (hx20 : rb.x20 = tmp)
    (hx21 : rb.x21 = a) (hx22 : rb.x22 = BitVec.ofNat 64 (xs.length / 2))
    (hx23 : rb.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2)))
    (hx25 : rb.x25 = BitVec.ofNat 64 depth) :
    iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗
          rt.RuntimeCode ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (env.gWgs + BitVec.ofNat 64 (4 * slot)) (.own 1) wgOld ∗
          (∀ (γ : rt.WgHandle) (rbA : MachineRegs),
            ⌜rbA.sp = rb.sp ∧ rbA.x19 = BitVec.ofNat 64 xs.length ∧ rbA.x20 = tmp ∧
             rbA.x21 = a ∧ rbA.x22 = BitVec.ofNat 64 (xs.length / 2) ∧
             rbA.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2)) ∧
             rbA.x24 = BitVec.ofNat 64 slot ∧ rbA.x25 = BitVec.ofNat 64 depth ∧
             rbA.x26 = env.gWgs + BitVec.ofNat 64 (4 * slot) ∧
             rbA.x28 = BitVec.ofNat 64 (2 ^ (3 - depth)) ∧
             rbA.x29 = BitVec.ofNat 64 slot⌝ -∗
            rt.WaitGroup (parMergeWgNs slot) (env.gWgs + BitVec.ofNat 64 (4 * slot)) γ 1 Q -∗
            regsOwnAt tid rbA -∗ exclMonAt tid none -∗
            rt.WgAdder γ 1 -∗ rt.WgWaiter γ -∗ rt.WgWorkerTok γ 0 -∗
            wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 0x80#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 0x48#64) := by
  have halign := henv.hParSortAl
  let mid := xs.length / 2
  let halfStep := 2 ^ (3 - depth)
  let wgAddr := env.gWgs + BitVec.ofNat 64 (4 * slot)
  have hhh : halfStep < 2 ^ 32 := by
    have hc : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  mt_start as ⟨#hPCode, ⟨#hRt, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hWg, hK⟩⟩⟩⟩⟩⟩
  have hev18 := evalPureWord_movz32 3#64 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 18))
    (pc' := env.parSortPc + 0x4c#64) (rb := rb)
    (by decide : Arm64.decode 0x52800068#32 = some (.moveWide .W32 .MOVZ .x8 3#16 0))
    rfl (bv_add_eq (a := 0x48#64) (b := 4#64) (c := 0x4c#64) rfl)
  pm_pure hPCode hEr hR 18 hev18
  let rb18 := rb.writeReg64 .x8 3#64
  have hev19 := evalPureWord_movz32 1#64 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 19))
    (pc' := env.parSortPc + 0x50#64) (rb := rb18)
    (by decide : Arm64.decode 0x52800029#32 = some (.moveWide .W32 .MOVZ .x9 1#16 0))
    rfl (bv_add_eq (a := 0x4c#64) (b := 4#64) (c := 0x50#64) rfl)
  pm_pure hPCode hEr hR 19 hev19
  let rb19 := rb18.writeReg64 .x9 1#64
  have hev20 := evalPureWord_mov32 (BitVec.ofNat 64 slot) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 20))
    (pc' := env.parSortPc + 0x54#64) (rb := rb19)
    (by decide : Arm64.decode 0x2a0403f8#32 = some (.logicalShift .W32 .ORR .x24 .xzr .x4 .LSL 0))
    (by reg_proj [rb19, rb18, hx4])
    (by rw [truncate32_ofNat64 (by omega : slot < 2 ^ 32), zeroExtend64_ofNat32 (by omega)])
    (bv_add_eq (a := 0x50#64) (b := 4#64) (c := 0x54#64) rfl)
  pm_pure hPCode hEr hR 20 hev20
  let rb20 := rb19.writeReg64 .x24 (BitVec.ofNat 64 slot)
  have hev21 := evalPureWord_subShift32 3#32 (BitVec.ofNat 32 depth)
    (pc := env.parSortPc + BitVec.ofNat 64 (4 * 21)) (pc' := env.parSortPc + 0x58#64) (rb := rb20)
    (by decide : Arm64.decode 0x4b190108#32 = some (.addSubShift .W32 .SUB .x8 .x8 .x25 .LSL 0))
    (by reg_proj [rb20, rb19, rb18]; rfl)
    (by rw [show rb20.readReg64 .x25 = BitVec.ofNat 64 depth by reg_proj [rb20, rb19, rb18, hx25],
            truncate32_ofNat64 (by omega : depth < 2 ^ 32)])
    (bv_add_eq (a := 0x54#64) (b := 4#64) (c := 0x58#64) rfl)
  pm_pure hPCode hEr hR 21 hev21
  let rb21 := rb20.writeReg64 .x8 ((3#32 - BitVec.ofNat 32 depth).zeroExtend 64)
  have hev22 := evalPureWord_mov32 (BitVec.ofNat 64 slot) (pc := env.parSortPc + BitVec.ofNat 64 (4 * 22))
    (pc' := env.parSortPc + 0x5c#64) (rb := rb21)
    (by decide : Arm64.decode 0x2a0403fd#32 = some (.logicalShift .W32 .ORR .x29 .xzr .x4 .LSL 0))
    (by reg_proj [rb21, rb20, rb19, rb18, hx4])
    (by rw [truncate32_ofNat64 (by omega : slot < 2 ^ 32), zeroExtend64_ofNat32 (by omega)])
    (bv_add_eq (a := 0x58#64) (b := 4#64) (c := 0x5c#64) rfl)
  pm_pure hPCode hEr hR 22 hev22
  let rb22 := rb21.writeReg64 .x29 (BitVec.ofNat 64 slot)
  have hshiftPow : (Arm64.shift32 1#32 .LSL (3#32 - BitVec.ofNat 32 depth).toNat).zeroExtend 64 =
      BitVec.ofNat 64 halfStep := by
    have hc : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  have hev23 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 23)) 0x1ac8213c#32 rb22 =
      some (env.parSortPc + 0x60#64, rb22.writeReg64 .x28 (BitVec.ofNat 64 halfStep)) := by
    have h := evalPureWord_lslv32 1#32 (3#32 - BitVec.ofNat 32 depth)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 23)) (pc' := env.parSortPc + 0x60#64) (rb := rb22)
      (by decide : Arm64.decode 0x1ac8213c#32 = some (.dataProc2 .W32 .LSLV .x28 .x9 .x8))
      (by reg_proj [rb22, rb21, rb20, rb19]; rfl)
      (by rw [show rb22.readReg64 .x8 = (3#32 - BitVec.ofNat 32 depth).zeroExtend 64 by reg_proj [rb22, rb21],
              truncate32_zeroExtend64])
      (bv_add_eq (a := 0x5c#64) (b := 4#64) (c := 0x60#64) rfl)
    rw [hshiftPow] at h; exact h
  pm_pure hPCode hEr hR 23 hev23
  let rb23 := rb22.writeReg64 .x28 (BitVec.ofNat 64 halfStep)
  mt_apply (wpStop_adrPair env.parSortPc (parMergesortWords env) 24 env.wAdrpWgs env.wAddWgs .x8 env.gWgs rb23
    halign rfl rfl henv.hAdrpWgs (fun _ => by reg_proj []) (writeReg64_overwrite_x8 rb23))
  mt_splitl []; · mt_exact hPCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb25 := rb23.writeReg64 .x8 env.gWgs
  have hev26 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 26)) 0x8b24491a#32 rb25 =
      some (env.parSortPc + 0x6c#64, rb25.writeReg64 .x26 wgAddr) := by
    have h := evalPureWord_addExt64 env.gWgs (BitVec.ofNat 64 slot)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 26)) (pc' := env.parSortPc + 0x6c#64) (rb := rb25)
      (by decide : Arm64.decode 0x8b24491a#32 = some (.addSubExt .W64 .ADD .x26 .x8 .x4 .UXTW 2))
      (by reg_proj [rb25]) (by reg_proj [rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx4])
      (bv_add_eq (a := 0x68#64) (b := 4#64) (c := 0x6c#64) rfl)
    rw [uxtw2_ofNat64 hslotLt] at h; exact h
  pm_pure hPCode hEr hR 26 hev26
  let rb26 := rb25.writeReg64 .x26 wgAddr
  have hev27 := evalPureWord_mov64 wgAddr (pc := env.parSortPc + BitVec.ofNat 64 (4 * 27))
    (pc' := env.parSortPc + 0x70#64) (rb := rb26)
    (by decide : Arm64.decode 0xaa1a03e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x26 .LSL 0))
    (by reg_proj [rb26]) (bv_add_eq (a := 0x6c#64) (b := 4#64) (c := 0x70#64) rfl)
  pm_pure hPCode hEr hR 27 hev27
  let rb27 := rb26.writeReg64 .x0 wgAddr
  have hev28 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 28))
    (pc' := env.parSortPc + 0x74#64) (tgt := env.wgInitPc) (rb := rb27) henv.hDecBlWgInit
    (bv_bl_target env.parSortPc 0x70#64 env.wgInitPc)
    (bv_add_eq (a := 0x70#64) (b := 4#64) (c := 0x74#64) rfl)
  pm_pure hPCode hEr hR 28 hev28
  let rb28 := rb27.writeReg64 .x30 (env.parSortPc + 0x74#64)
  mt_apply (rt.wg_init_spec (wg := wgAddr) (old := wgOld) (rb := rb28) (r := r) henv.hWgInitAddr
    (by reg_proj [rb28, rb27]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWg]; · mt_exact hWg
  mt_intro hR hEx hWg0
  have hWgAl : wgAddr.toNat % 4 = 0 := by
    have h4s : (BitVec.ofNat 64 (4 * slot)).toNat % 4 = 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * slot < 2 ^ 64)]; omega
    exact mod4_add henv.hWgsAl h4s
  have hWgVa : wgAddr.toNat + 4 ≤ USER_VA_LIMIT := by
    have hltU : USER_VA_LIMIT < 2 ^ 64 := by decide
    have h1 : env.gWgs.toNat + 60 ≤ USER_VA_LIMIT := henv.hWgsVa
    have hto : wgAddr.toNat = env.gWgs.toNat + 4 * slot := by
      simp only [wgAddr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * slot < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  mt_apply (entails_cut (rt.wg_alloc (parMergeWgNs slot) ⊤ 1 Q hWgAl hWgVa (by decide)))
  mt_splitl [hWg0]; · mt_exact hWg0
  · mt_intro hModWg; mt_mod hModWg as hWgAlloc
    mt_cases hWgAlloc as ⟨%γ, ⟨#hWgInv, ⟨hAdder, hWaiter⟩⟩⟩
    mt_apply (wpStop_pc_eq (by reg_proj [rb28] : rb28.x30 = env.parSortPc + BitVec.ofNat 64 (4 * 29)))
    have hev29 := evalPureWord_mov64 wgAddr (pc := env.parSortPc + BitVec.ofNat 64 (4 * 29))
      (pc' := env.parSortPc + 0x78#64) (rb := rb28)
      (by decide : Arm64.decode 0xaa1a03e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x26 .LSL 0))
      (by reg_proj [rb28, rb27, rb26]) (bv_add_eq (a := 0x74#64) (b := 4#64) (c := 0x78#64) rfl)
    pm_pure hPCode hEr hR 29 hev29
    let rb29 := rb28.writeReg64 .x0 wgAddr
    have hev30 := evalPureWord_movz32 1#64 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 30))
      (pc' := env.parSortPc + 0x7c#64) (rb := rb29)
      (by decide : Arm64.decode 0x52800021#32 = some (.moveWide .W32 .MOVZ .x1 1#16 0))
      rfl (bv_add_eq (a := 0x78#64) (b := 4#64) (c := 0x7c#64) rfl)
    pm_pure hPCode hEr hR 30 hev30
    let rb30 := rb29.writeReg64 .x1 1#64
    have hev31 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 31))
      (pc' := env.parSortPc + 0x80#64) (tgt := env.wgAddPc) (rb := rb30) henv.hDecBlWgAdd
      (bv_bl_target env.parSortPc 0x7c#64 env.wgAddPc)
      (bv_add_eq (a := 0x7c#64) (b := 4#64) (c := 0x80#64) rfl)
    pm_pure hPCode hEr hR 31 hev31
    let rb31 := rb30.writeReg64 .x30 (env.parSortPc + 0x80#64)
    mt_apply (rt.wg_add_one_spec (N := parMergeWgNs slot) (E := ⊤) (wg := wgAddr) (γ := γ)
      (M := 1) (k := 0) (Q := Q) (rb := rb31) (r := none)
      henv.hWgAddAddr (Namespace.sub_top _) (by reg_proj [rb31, rb30, rb29])
      (by reg_proj [rb31, rb30]; rfl) (by decide))
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hWgInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hAdder]; · mt_exact hAdder
    mt_intro %rbA %hcsA hR hEx hAdder1 hTok
    mt_apply (wpStop_pc_eq (by reg_proj [rb31] : rb31.x30 = env.parSortPc + 0x80#64))
    have hprops : rbA.sp = rb.sp ∧ rbA.x19 = BitVec.ofNat 64 xs.length ∧ rbA.x20 = tmp ∧
        rbA.x21 = a ∧ rbA.x22 = BitVec.ofNat 64 mid ∧
        rbA.x23 = a + BitVec.ofNat 64 (8 * mid) ∧
        rbA.x24 = BitVec.ofNat 64 slot ∧ rbA.x25 = BitVec.ofNat 64 depth ∧
        rbA.x26 = wgAddr ∧ rbA.x28 = BitVec.ofNat 64 halfStep ∧
        rbA.x29 = BitVec.ofNat 64 slot := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcsA.sp_eq]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18]
      · rw [hcsA.x19_eq]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx19]
      · rw [hcsA.x20_eq]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx20]
      · rw [hcsA.x21_eq]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx21]
      · rw [hcsA.x22_eq]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx22, mid]
      · rw [pcr_x23 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx23, mid]
      · rw [pcr_x24 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20]
      · rw [pcr_x25 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22, rb21, rb20, rb19, rb18, hx25]
      · rw [pcr_x26 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26]
      · rw [pcr_x28 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23]
      · rw [pcr_x29 hcsA]; reg_proj [rb31, rb30, rb29, rb28, rb27, rb26, rb25, rb23, rb22]
    mt_specialize hK with %γ %rbA
    mt_apply (entails_cut_pure hprops)
    mt_intro hP
    mt_specialize hK with hP hWgInv hR hEx hAdder1 hWaiter hTok
    mt_exact hK

/-- Stage 2B: `+0xc4 .. +0x150` — parent continuation after `mt_spawn` returns:
    recursively sort the right half, call `mt_wg_wait`, jump to `+0x110`, merge, and return. -/
private theorem par_branch_parent_cont {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs tmpOld : List (BitVec 64)}
    {depth slot stkCap : Nat} {stkBytes : List (BitVec 8)}
    {origRb rbS : MachineRegs} {γ : rt.WgHandle}
    {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (henv : env.Valid addrs) (h64 : 64 ≤ xs.length) (hnMax : xs.length ≤ 8192)
    (hd : depth < 4) (hslotLt : slot < 15)
    (hspOrig : origRb.sp.toNat % 16 = 0)
    (hSsp : rbS.sp = origRb.sp - 0x60#64)
    (hSx19 : rbS.x19 = BitVec.ofNat 64 xs.length) (hSx20 : rbS.x20 = tmp)
    (hSx21 : rbS.x21 = a) (hSx22 : rbS.x22 = BitVec.ofNat 64 (xs.length / 2))
    (hSx23 : rbS.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2)))
    (hSx24 : rbS.x24 = BitVec.ofNat 64 slot)
    (hSx26 : rbS.x26 = env.gWgs + BitVec.ofNat 64 (4 * slot))
    (hSx27 : rbS.x27 = BitVec.ofNat 64 (depth + 1))
    (hSx28 : rbS.x28 = BitVec.ofNat 64 (2 ^ (3 - depth)))
    (hRightPar :
      ∀ (rbCall : MachineRegs),
        rbCall.sp = origRb.sp - 0x60#64 →
        rbCall.x0 = a + BitVec.ofNat 64 (8 * (xs.length / 2)) →
        rbCall.x1 = tmp + BitVec.ofNat 64 (8 * (xs.length / 2)) →
        rbCall.x2 = BitVec.ofNat 64 (xs.length - xs.length / 2) →
        rbCall.x3 = BitVec.ofNat 64 (depth + 1) →
        rbCall.x4 = BitVec.ofNat 64 (slot + 2 ^ (3 - depth)) →
        iprop(ParMergesortCode rt env ∗ erasedTrace ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗
              tpidrOwnAt tid .discard tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              regsOwnAt tid rbCall ∗ exclMonAt tid none ∗
              ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (xs.drop (xs.length / 2)) ∗
              ptsToU64s (tmp + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (tmpOld.drop (xs.length / 2)) ∗
              slotBundle env.gWgs env.gArgs env.gStacks (slot + 2 ^ (3 - depth)) (slotCount (depth + 1)) ∗
              ptsToBytes (rbCall.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbCall rb'⌝ -∗
                (singleThread (.own 1) ∨ multiThreaded) -∗
                tpidrOwnAt tid .discard tp -∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
                ownMtFrag (atTid tid (fragSigMask sm)) -∗
                regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (sortU64 (xs.drop (xs.length / 2))) -∗
                (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length - xs.length / 2⌝ ∗
                  ptsToU64s (tmp + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) tmp') -∗
                (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
                  ptsToBytes (rbCall.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
                wpStop Program.pureMem stop tid ⊤ rbCall.x30)) ⊢
          wpStop Program.pureMem stop tid ⊤ env.parSortPc) :
    iprop(multiThreaded ∗ regsOwnAt tid rbS ∗ exclMonAt tid none ∗
          tpidrOwnAt tid .discard tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          erasedTrace ∗
          ParMergesortCode rt env ∗
          rt.WaitGroup (parMergeWgNs slot) (env.gWgs + BitVec.ofNat 64 (4 * slot)) γ 1 (fun _ =>
            iprop(ptsToU64s a (.own 1) (sortU64 (xs.take (xs.length / 2))) ∗
                  ∃ t1 : List (BitVec 64), ⌜t1.length = xs.length / 2⌝ ∗ ptsToU64s tmp (.own 1) t1)) ∗
          rt.WgAdder γ 1 ∗ rt.WgWaiter γ ∗
          ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (xs.drop (xs.length / 2)) ∗
          ptsToU64s (tmp + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (tmpOld.drop (xs.length / 2)) ∗
          slotBundle env.gWgs env.gArgs env.gStacks (slot + 2 ^ (3 - depth)) (slotCount (depth + 1)) ∗
          ptsToBytes ((origRb.sp - 0x60#64) - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
          frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
            origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
            (singleThread (.own 1) ∨ multiThreaded) -∗
            tpidrOwnAt tid .discard tp -∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
            ownMtFrag (atTid tid (fragSigMask sm)) -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64s a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
            (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
              ptsToBytes ((origRb.sp - 0x60#64) - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
            (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
              ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
            wpStop Program.pureMem stop tid ⊤ origRb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 0xc4#64) := by
  have halign := henv.hParSortAl
  have hbound : 8 * xs.length < 2 ^ 64 := by omega
  let mid := xs.length / 2
  let rlen := xs.length - mid
  let halfStep := 2 ^ (3 - depth)
  let wgAddr := env.gWgs + BitVec.ofNat 64 (4 * slot)
  let Q : Fin 1 → MtIPropFor Extra := fun _ =>
    iprop(ptsToU64s a (.own 1) (sortU64 (xs.take mid)) ∗
          ∃ t1 : List (BitVec 64), ⌜t1.length = mid⌝ ∗ ptsToU64s tmp (.own 1) t1)
  have hhh : halfStep ≤ 8 := by
    have hc : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  have hslotR32 : (BitVec.ofNat 32 halfStep + BitVec.ofNat 32 slot).zeroExtend 64 =
      BitVec.ofNat 64 (slot + halfStep) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : halfStep < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : slot < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : halfStep + slot < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : halfStep + slot < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : slot + halfStep < 2 ^ 64)]
    omega
  mt_start as ⟨#hMt, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨#hEr, ⟨#hAllCode, ⟨#hWgInv, ⟨hAdd1, ⟨hWait, ⟨hAR, ⟨hTR, ⟨hSlotsR, ⟨hStk, ⟨hFr, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (parCode_par_rt rt env)); mt_splitl []; · mt_exact hAllCode
  mt_intro ⟨#hPCode, #hRt⟩
  have hev49 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 49)) 0x8b160e81#32 rbS =
      some (env.parSortPc + 0xc8#64, rbS.writeReg64 .x1 (tmp + BitVec.ofNat 64 (8 * mid))) := by
    have h := evalPureWord_addShift64 tmp (BitVec.ofNat 64 mid) (by decide)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 49)) (pc' := env.parSortPc + 0xc8#64) (rb := rbS)
      (by decide : Arm64.decode 0x8b160e81#32 = some (.addSubShift .W64 .ADD .x1 .x20 .x22 .LSL 3))
      (by reg_proj [hSx20]) (by reg_proj [hSx22, mid])
      (bv_add_eq (a := 0xc4#64) (b := 4#64) (c := 0xc8#64) rfl)
    rw [shl3_ofNat64 (by omega : 8 * mid < 2 ^ 64)] at h; exact h
  pm_pure hPCode hEr hR 49 hev49
  let rb49 := rbS.writeReg64 .x1 (tmp + BitVec.ofNat 64 (8 * mid))
  have hev50 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 50)) 0xcb160262#32 rb49 =
      some (env.parSortPc + 0xcc#64, rb49.writeReg64 .x2 (BitVec.ofNat 64 rlen)) := by
    have h := evalPureWord_subShift64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 mid)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 50)) (pc' := env.parSortPc + 0xcc#64) (rb := rb49)
      (by decide : Arm64.decode 0xcb160262#32 = some (.addSubShift .W64 .SUB .x2 .x19 .x22 .LSL 0))
      (by reg_proj [rb49, hSx19]) (by reg_proj [rb49, hSx22, mid])
      (bv_add_eq (a := 0xc8#64) (b := 4#64) (c := 0xcc#64) rfl)
    rw [show BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 rlen from
      sub_mid_ofNat64 (by omega : xs.length < 2 ^ 64)] at h
    exact h
  pm_pure hPCode hEr hR 50 hev50
  let rb50 := rb49.writeReg64 .x2 (BitVec.ofNat 64 rlen)
  have hev51 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 51)) 0x0b180384#32 rb50 =
      some (env.parSortPc + 0xd0#64, rb50.writeReg64 .x4 (BitVec.ofNat 64 (slot + halfStep))) := by
    have h := evalPureWord_addShift32 (BitVec.ofNat 32 halfStep) (BitVec.ofNat 32 slot)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 51)) (pc' := env.parSortPc + 0xd0#64) (rb := rb50)
      (by decide : Arm64.decode 0x0b180384#32 = some (.addSubShift .W32 .ADD .x4 .x28 .x24 .LSL 0))
      (by rw [show rb50.readReg64 .x28 = BitVec.ofNat 64 halfStep by reg_proj [rb50, rb49, hSx28, halfStep],
              truncate32_ofNat64 (by omega : halfStep < 2 ^ 32)])
      (by rw [show rb50.readReg64 .x24 = BitVec.ofNat 64 slot by reg_proj [rb50, rb49, hSx24],
              truncate32_ofNat64 (by omega : slot < 2 ^ 32)])
      (bv_add_eq (a := 0xcc#64) (b := 4#64) (c := 0xd0#64) rfl)
    rw [hslotR32] at h; exact h
  pm_pure hPCode hEr hR 51 hev51
  let rb51 := rb50.writeReg64 .x4 (BitVec.ofNat 64 (slot + halfStep))
  have hev52 := evalPureWord_mov64 (a + BitVec.ofNat 64 (8 * mid))
    (pc := env.parSortPc + BitVec.ofNat 64 (4 * 52)) (pc' := env.parSortPc + 0xd4#64) (rb := rb51)
    (by decide : Arm64.decode 0xaa1703e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x23 .LSL 0))
    (by reg_proj [rb51, rb50, rb49, hSx23, mid])
    (bv_add_eq (a := 0xd0#64) (b := 4#64) (c := 0xd4#64) rfl)
  pm_pure hPCode hEr hR 52 hev52
  let rb52 := rb51.writeReg64 .x0 (a + BitVec.ofNat 64 (8 * mid))
  have hev53 := evalPureWord_mov32 (BitVec.ofNat 64 (depth + 1))
    (pc := env.parSortPc + BitVec.ofNat 64 (4 * 53)) (pc' := env.parSortPc + 0xd8#64) (rb := rb52)
    (by decide : Arm64.decode 0x2a1b03e3#32 = some (.logicalShift .W32 .ORR .x3 .xzr .x27 .LSL 0))
    (by reg_proj [rb52, rb51, rb50, rb49, hSx27])
    (by rw [truncate32_ofNat64 (by omega : depth + 1 < 2 ^ 32), zeroExtend64_ofNat32 (by omega)])
    (bv_add_eq (a := 0xd4#64) (b := 4#64) (c := 0xd8#64) rfl)
  pm_pure hPCode hEr hR 53 hev53
  let rb53 := rb52.writeReg64 .x3 (BitVec.ofNat 64 (depth + 1))
  have hev54 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 54)) 0xcb160279#32 rb53 =
      some (env.parSortPc + 0xdc#64, rb53.writeReg64 .x25 (BitVec.ofNat 64 rlen)) := by
    have h := evalPureWord_subShift64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 mid)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 54)) (pc' := env.parSortPc + 0xdc#64) (rb := rb53)
      (by decide : Arm64.decode 0xcb160279#32 = some (.addSubShift .W64 .SUB .x25 .x19 .x22 .LSL 0))
      (by reg_proj [rb53, rb52, rb51, rb50, rb49, hSx19])
      (by reg_proj [rb53, rb52, rb51, rb50, rb49, hSx22, mid])
      (bv_add_eq (a := 0xd8#64) (b := 4#64) (c := 0xdc#64) rfl)
    rw [show BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 rlen from
      sub_mid_ofNat64 (by omega : xs.length < 2 ^ 64)] at h
    exact h
  pm_pure hPCode hEr hR 54 hev54
  let rb54 := rb53.writeReg64 .x25 (BitVec.ofNat 64 rlen)
  have hev55 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 55))
    (pc' := env.parSortPc + 0xe0#64) (tgt := env.parSortPc) (rb := rb54) henv.hDecBlSelf
    (bv_bl_target env.parSortPc 0xdc#64 env.parSortPc)
    (bv_add_eq (a := 0xdc#64) (b := 4#64) (c := 0xe0#64) rfl)
  pm_pure hPCode hEr hR 55 hev55
  let rb55 := rb54.writeReg64 .x30 (env.parSortPc + 0xe0#64)
  have hrb55sp : rb55.sp = origRb.sp - 0x60#64 := by
    reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSsp]
  rw [← hrb55sp]
  mt_apply (hRightPar rb55 hrb55sp
    (by reg_proj [rb55, rb54, rb53, rb52, mid])
    (by reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, mid])
    (by reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rlen, mid])
    (by reg_proj [rb55, rb54, rb53])
    (by reg_proj [rb55, rb54, rb53, rb52, rb51, halfStep]))
  mt_splitl []; · mt_exact hAllCode
  mt_splitl []; · mt_exact hEr
  mt_splitl []
  · mt_apply (BI.or_intro_r (P := singleThread (Extra := Extra) (.own 1)))
    mt_exact hMt
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hAR]; · mt_exact hAR
  mt_splitl [hTR]; · mt_exact hTR
  mt_splitl [hSlotsR]; · mt_exact hSlotsR
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro %rbR %hcsR hSpR hTp hSas hSm hR hEx hAR' hTR' hStk'
  mt_cases hTR' as ⟨%tmp2, ⟨%htmp2Len, hTR'⟩⟩
  rw [hrb55sp]
  have hRx26 : rbR.x26 = wgAddr :=
    (pcr_x26 hcsR).trans (by reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx26, wgAddr])
  mt_apply (wpStop_pc_eq (by reg_proj [rb55] : rb55.x30 = env.parSortPc + BitVec.ofNat 64 (4 * 56)))
  have hev56 := evalPureWord_mov64 wgAddr (pc := env.parSortPc + BitVec.ofNat 64 (4 * 56))
    (pc' := env.parSortPc + 0xe4#64) (rb := rbR)
    (by decide : Arm64.decode 0xaa1a03e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x26 .LSL 0))
    (by reg_proj [hRx26]) (bv_add_eq (a := 0xe0#64) (b := 4#64) (c := 0xe4#64) rfl)
  pm_pure_lc hPCode hEr hR hLc 56 hev56
  let rb56 := rbR.writeReg64 .x0 wgAddr
  have hev57 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 57))
    (pc' := env.parSortPc + 0xe8#64) (tgt := env.wgWaitPc) (rb := rb56) henv.hDecBlWgWait
    (bv_bl_target env.parSortPc 0xe4#64 env.wgWaitPc)
    (bv_add_eq (a := 0xe4#64) (b := 4#64) (c := 0xe8#64) rfl)
  pm_pure hPCode hEr hR 57 hev57
  let rb57 := rb56.writeReg64 .x30 (env.parSortPc + 0xe8#64)
  mt_apply (rt.wg_wait_spec (N := parMergeWgNs slot) (E := ⊤) (wg := wgAddr)
    (γ := γ) (M := 1) (Q := Q) (rb := rb57) henv.hWgWaitAddr (Namespace.sub_top _)
    (by reg_proj [rb57, rb56]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hWgInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hLc]; · mt_exact hLc
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hAdd1]; · mt_exact hAdd1
  mt_splitl [hWait]; · mt_exact hWait
  mt_intro %rbW %hcsW hR _ hBigQ
  rw [bigSepFin_succ, bigSepFin_zero]; dsimp only [Q]
  mt_cases hBigQ as ⟨⟨hAL', ⟨%tmp1, ⟨%htmp1Len, hTL'⟩⟩⟩, _⟩
  mt_apply (wpStop_pc_eq (by reg_proj [rb57] : rb57.x30 = env.parSortPc + BitVec.ofNat 64 (4 * 58)))
  have hev58 := evalPureWord_b (pc := env.parSortPc + BitVec.ofNat 64 (4 * 58))
    (tgt := env.parSortPc + 0x110#64) (rb := rbW)
    (by decide : Arm64.decode 0x1400000a#32 = some (.b 0x28#64))
    (bv_add_eq (a := 0xe8#64) (b := 0x28#64) (c := 0x110#64) rfl)
  pm_pure hPCode hEr hR 58 hev58
  have hTeq := (ptsToU64s_append (Extra := Extra) tmp (.own 1) tmp1 tmp2 (by omega)).symm
  rw [htmp1Len] at hTeq
  mt_apply (entails_cut (entails_of_eq hTeq))
  mt_splitl [hTL', hTR']
  · mt_splitl [hTL']; · mt_exact hTL'
    mt_exact hTR'
  · mt_intro hTmpFull
    mt_apply (par_mergesort_merge_and_epilogue rt (a := a) (tmp := tmp) (xs := xs) (tmpOld := tmp1 ++ tmp2)
      (origRb := origRb) (rb := rbW) (r := none) henv (by omega) hbound
      (by simp [htmp1Len, htmp2Len]; omega) hspOrig
      (by rw [hcsW.sp_eq, show rb57.sp = rbR.sp by reg_proj [rb57, rb56], hcsR.sp_eq, hrb55sp])
      (by rw [hcsW.x19_eq, show rb57.x19 = rbR.x19 by reg_proj [rb57, rb56], hcsR.x19_eq]; reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx19])
      (by rw [hcsW.x20_eq, show rb57.x20 = rbR.x20 by reg_proj [rb57, rb56], hcsR.x20_eq]; reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx20])
      (by rw [hcsW.x21_eq, show rb57.x21 = rbR.x21 by reg_proj [rb57, rb56], hcsR.x21_eq]; reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx21])
      (by rw [hcsW.x22_eq, show rb57.x22 = rbR.x22 by reg_proj [rb57, rb56], hcsR.x22_eq]; reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx22])
      (by rw [pcr_x23 hcsW, show rb57.x23 = rbR.x23 by reg_proj [rb57, rb56], pcr_x23 hcsR]; reg_proj [rb55, rb54, rb53, rb52, rb51, rb50, rb49, hSx23])
      (by rw [pcr_x25 hcsW, show rb57.x25 = rbR.x25 by reg_proj [rb57, rb56], pcr_x25 hcsR]; reg_proj [rb55, rb54, rlen, mid]))
    mt_splitl []; · mt_exact hPCode
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hAL']; · mt_exact hAL'
    mt_splitl [hAR']; · mt_exact hAR'
    mt_splitl [hTmpFull]; · mt_exact hTmpFull
    mt_splitl [hFr]; · mt_exact hFr
    mt_intro %rbE %hcsE hR hEx hAF hTmpF hFrF
    mt_specialize hK with %rbE
    mt_apply (entails_cut_pure hcsE)
    mt_intro hP
    mt_specialize hK with hP hSpR hTp hSas hSm hR hEx hAF hTmpF hStk' hFrF
    mt_exact hK

/-- Stage 2C: Full parallel branch (`+0x48 .. +0x150`) composing `par_branch_wg_init`,
    argument-struct population (`+0x80 .. +0xc4`), `mt_spawn`, `par_sort_worker_of_spec`,
    and `par_branch_parent_cont`. -/
private theorem par_mergesort_par_branch {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs tmpOld : List (BitVec 64)}
    {depth slot stkCap : Nat} {stkBytes : List (BitVec 8)}
    {origRb rb : MachineRegs} {r : ExclRes}
    {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (henv : env.Valid addrs) (h64 : 64 ≤ xs.length) (hnMax : xs.length ≤ 8192)
    (hd : depth < 4) (hslotBound : slot + slotCount depth ≤ 15)
    (htmp : tmpOld.length = xs.length)
    (_hstkCap : stkCap < 2 ^ 64) (_hstkLen : stkBytes.length = stkCap)
    (hspOrig : origRb.sp.toNat % 16 = 0) (hsp : rb.sp = origRb.sp - 0x60#64)
    (hx4 : rb.x4 = BitVec.ofNat 64 slot)
    (hx19 : rb.x19 = BitVec.ofNat 64 xs.length) (hx20 : rb.x20 = tmp)
    (hx21 : rb.x21 = a) (hx22 : rb.x22 = BitVec.ofNat 64 (xs.length / 2))
    (hx23 : rb.x23 = a + BitVec.ofNat 64 (8 * (xs.length / 2)))
    (hx25 : rb.x25 = BitVec.ofNat 64 depth)
    (hChildPar :
      ∀ (childTid : Tid) (rbCall : MachineRegs) (stkSub : List (BitVec 8)),
        stkSub.length = 8176 → rbCall.sp.toNat % 16 = 0 →
        rbCall.x0 = a → rbCall.x1 = tmp → rbCall.x2 = BitVec.ofNat 64 (xs.length / 2) →
        rbCall.x3 = BitVec.ofNat 64 (depth + 1) → rbCall.x4 = BitVec.ofNat 64 (slot + 1) →
        iprop(ParMergesortCode rt env ∗ erasedTrace ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗
              tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
              ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              regsOwnAt childTid rbCall ∗ exclMonAt childTid none ∗
              ptsToU64s a (.own 1) (xs.take (xs.length / 2)) ∗
              ptsToU64s tmp (.own 1) (tmpOld.take (xs.length / 2)) ∗
              slotBundle env.gWgs env.gArgs env.gStacks (slot + 1) (slotCount (depth + 1)) ∗
              ptsToBytes (rbCall.sp - BitVec.ofNat 64 8176) (.own 1) stkSub ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbCall rb'⌝ -∗
                (singleThread (.own 1) ∨ multiThreaded) -∗
                tpidrOwnAt childTid .discard tp -∗
                ownMtFrag (atTid childTid (fragSigAltStack {})) -∗
                ownMtFrag (atTid childTid (fragSigMask sm)) -∗
                regsOwnAt childTid rb' -∗ exclMonAt childTid none -∗
                ptsToU64s a (.own 1) (sortU64 (xs.take (xs.length / 2))) -∗
                (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length / 2⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
                (∃ stk' : List (BitVec 8), ⌜stk'.length = 8176⌝ ∗
                  ptsToBytes (rbCall.sp - BitVec.ofNat 64 8176) (.own 1) stk') -∗
                wpStop Program.pureMem stop childTid ⊤ rbCall.x30)) ⊢
          wpStop Program.pureMem stop childTid ⊤ env.parSortPc)
    (hRightPar :
      ∀ (rbCall : MachineRegs),
        rbCall.sp = rb.sp →
        rbCall.x0 = a + BitVec.ofNat 64 (8 * (xs.length / 2)) →
        rbCall.x1 = tmp + BitVec.ofNat 64 (8 * (xs.length / 2)) →
        rbCall.x2 = BitVec.ofNat 64 (xs.length - xs.length / 2) →
        rbCall.x3 = BitVec.ofNat 64 (depth + 1) →
        rbCall.x4 = BitVec.ofNat 64 (slot + 2 ^ (3 - depth)) →
        iprop(ParMergesortCode rt env ∗ erasedTrace ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗
              tpidrOwnAt tid .discard tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              regsOwnAt tid rbCall ∗ exclMonAt tid none ∗
              ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (xs.drop (xs.length / 2)) ∗
              ptsToU64s (tmp + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (tmpOld.drop (xs.length / 2)) ∗
              slotBundle env.gWgs env.gArgs env.gStacks (slot + 2 ^ (3 - depth)) (slotCount (depth + 1)) ∗
              ptsToBytes (rbCall.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbCall rb'⌝ -∗
                (singleThread (.own 1) ∨ multiThreaded) -∗
                tpidrOwnAt tid .discard tp -∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
                ownMtFrag (atTid tid (fragSigMask sm)) -∗
                regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                ptsToU64s (a + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) (sortU64 (xs.drop (xs.length / 2))) -∗
                (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length - xs.length / 2⌝ ∗
                  ptsToU64s (tmp + BitVec.ofNat 64 (8 * (xs.length / 2))) (.own 1) tmp') -∗
                (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
                  ptsToBytes (rbCall.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
                wpStop Program.pureMem stop tid ⊤ rbCall.x30)) ⊢
          wpStop Program.pureMem stop tid ⊤ env.parSortPc) :
    iprop(ParMergesortCode rt env ∗ erasedTrace ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          tpidrOwnAt tid .discard tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
          slotBundle env.gWgs env.gArgs env.gStacks slot (slotCount depth) ∗
          ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
          frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
            origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
            (singleThread (.own 1) ∨ multiThreaded) -∗
            tpidrOwnAt tid .discard tp -∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
            ownMtFrag (atTid tid (fragSigMask sm)) -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64s a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
            (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
            (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
              ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
            wpStop Program.pureMem stop tid ⊤ origRb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 0x48#64) := by
  have halign := henv.hParSortAl
  have hslotLt : slot < 15 := by have := slotCount_par_eq hd; omega
  let mid := xs.length / 2
  let halfStep := 2 ^ (3 - depth)
  let wgAddr := env.gWgs + BitVec.ofNat 64 (4 * slot)
  let argAddr := env.gArgs + BitVec.ofNat 64 (40 * slot)
  let stkBase := env.gStacks + BitVec.ofNat 64 (8192 * slot)
  let stkTop := stkBase + 0x2000#64
  let Q : Fin 1 → MtIPropFor Extra := fun _ =>
    iprop(ptsToU64s a (.own 1) (sortU64 (xs.take mid)) ∗
          ∃ t1 : List (BitVec 64), ⌜t1.length = mid⌝ ∗ ptsToU64s tmp (.own 1) t1)
  rw [ptsToU64s_split_at a (.own 1) xs mid (by omega) (by omega),
      ptsToU64s_split_at tmp (.own 1) tmpOld mid (by omega) (by omega)]
  mt_start as ⟨#hAllCode, ⟨#hEr, ⟨hSp, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hR, ⟨hEx, ⟨⟨hAL, hAR⟩, ⟨⟨hTL, hTR⟩, ⟨hSlots, ⟨hStk, ⟨hFr, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (slotBundle_par_split env.gWgs env.gArgs env.gStacks hd slot))
  mt_splitl [hSlots]; · mt_exact hSlots
  · mt_intro ⟨hSlot0, ⟨hSlotsL, hSlotsR⟩⟩
    mt_apply (entails_cut (entails_of_eq (slotEntry_eq env.gWgs env.gArgs env.gStacks slot)))
    mt_splitl [hSlot0]; · mt_exact hSlot0
    mt_intro ⟨⟨%wgOld, hWg⟩, ⟨⟨%argOld, ⟨%hArgLen, hArg⟩⟩, ⟨%wsBytes, ⟨%hWsLen, hWs⟩⟩⟩⟩
    mt_apply (entails_cut (parCode_par_rt rt env)); mt_splitl []; · mt_exact hAllCode
    mt_intro ⟨#hPCode, #hRt⟩
    mt_apply (par_branch_wg_init rt (wgOld := wgOld) (r := r) Q henv hd hslotLt hx4 hx19 hx20 hx21 hx22 hx23 hx25)
    mt_splitl []; · mt_exact hPCode
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hWg]; · mt_exact hWg
    mt_intro %γ %rbA %hA #hWgInv hR hEx hAdder1 hWaiter hTok
    obtain ⟨hAsp, hAx19, hAx20, hAx21, hAx22, hAx23, hAx24, hAx25, hAx26, hAx28, hAx29⟩ := hA
    have hev32 := evalPureWord_movz32 40#64 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 32))
      (pc' := env.parSortPc + 0x84#64) (rb := rbA)
      (by decide : Arm64.decode 0x52800508#32 = some (.moveWide .W32 .MOVZ .x8 0x28#16 0))
      rfl (bv_add_eq (a := 0x80#64) (b := 4#64) (c := 0x84#64) rfl)
    pm_pure hPCode hEr hR 32 hev32
    let rb32 := rbA.writeReg64 .x8 40#64
    mt_apply (wpStop_adrPair env.parSortPc (parMergesortWords env) 33 env.wAdrpArgs env.wAddArgs .x9 env.gArgs rb32
      halign rfl rfl henv.hAdrpArgs (fun _ => by reg_proj []) (writeReg64_overwrite_x9 rb32))
    mt_splitl []; · mt_exact hPCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb34 := rb32.writeReg64 .x9 env.gArgs
    have hev35 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 35)) 0x9ba82701#32 rb34 =
        some (env.parSortPc + 0x90#64, rb34.writeReg64 .x1 argAddr) := by
      have h := evalPureWord_umaddl (BitVec.ofNat 32 slot) 40#32 env.gArgs
        (pc := env.parSortPc + BitVec.ofNat 64 (4 * 35)) (pc' := env.parSortPc + 0x90#64) (rb := rb34)
        (by decide : Arm64.decode 0x9ba82701#32 = some (.dataProc3 .W64 .UMADDL .x1 .x24 .x8 .x9))
        (by rw [show rb34.readReg64 .x24 = BitVec.ofNat 64 slot by reg_proj [rb34, rb32, hAx24],
                truncate32_ofNat64 (by omega : slot < 2 ^ 32)])
        (by reg_proj [rb34, rb32]; rfl) (by reg_proj [rb34])
        (bv_add_eq (a := 0x8c#64) (b := 4#64) (c := 0x90#64) rfl)
      rw [show (40#32 : BitVec 32).zeroExtend 64 = 40#64 from rfl,
          show (BitVec.ofNat 32 slot).zeroExtend 64 * 40#64 = BitVec.ofNat 64 (40 * slot) from umaddl_40 hslotLt] at h
      exact h
    pm_pure hPCode hEr hR 35 hev35
    let rb35 := rb34.writeReg64 .x1 argAddr
    mt_apply (wpStop_adrPair env.parSortPc (parMergesortWords env) 36 env.wAdrpStacks env.wAddStacks .x9 env.gStacks rb35
      halign rfl rfl henv.hAdrpStacks (fun _ => by reg_proj []) (writeReg64_overwrite_x9 rb35))
    mt_splitl []; · mt_exact hPCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb37 := rb35.writeReg64 .x9 env.gStacks
    have hev38 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 38)) 0x8b1d3529#32 rb37 =
        some (env.parSortPc + 0x9c#64, rb37.writeReg64 .x9 stkBase) := by
      have h := evalPureWord_addShift64 env.gStacks (BitVec.ofNat 64 slot) (by decide)
        (pc := env.parSortPc + BitVec.ofNat 64 (4 * 38)) (pc' := env.parSortPc + 0x9c#64) (rb := rb37)
        (by decide : Arm64.decode 0x8b1d3529#32 = some (.addSubShift .W64 .ADD .x9 .x9 .x29 .LSL 13))
        (by reg_proj [rb37]) (by reg_proj [rb37, rb35, rb34, rb32, hAx29])
        (bv_add_eq (a := 0x98#64) (b := 4#64) (c := 0x9c#64) rfl)
      rw [shl13_ofNat64 hslotLt] at h; exact h
    pm_pure hPCode hEr hR 38 hev38
    let rb38 := rb37.writeReg64 .x9 stkBase
    have hev39 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 39)) 0x1100073b#32 rb38 =
        some (env.parSortPc + 0xa0#64, rb38.writeReg64 .x27 (BitVec.ofNat 64 (depth + 1))) := by
      have h := evalPureWord_addImm32 (BitVec.ofNat 32 depth)
        (pc := env.parSortPc + BitVec.ofNat 64 (4 * 39)) (pc' := env.parSortPc + 0xa0#64) (rb := rb38)
        (by decide : Arm64.decode 0x1100073b#32 = some (.addSubImm .W32 .ADD .x27 .x25 1#12 false))
        (by rw [show rb38.readReg64 .x25 = BitVec.ofNat 64 depth by reg_proj [rb38, rb37, rb35, rb34, rb32, hAx25],
                truncate32_ofNat64 (by omega : depth < 2 ^ 32)])
        (bv_add_eq (a := 0x9c#64) (b := 4#64) (c := 0xa0#64) rfl)
      rw [show (1#12 : BitVec 12).zeroExtend 32 = 1#32 from rfl,
          show (BitVec.ofNat 32 depth + 1#32).zeroExtend 64 = BitVec.ofNat 64 (depth + 1) from
            setWidth64_add1_ofNat32 (by omega : depth + 1 < 2 ^ 32)] at h
      exact h
    pm_pure hPCode hEr hR 39 hev39
    let rb39 := rb38.writeReg64 .x27 (BitVec.ofNat 64 (depth + 1))
    have hev40 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 40)) 0x11000708#32 rb39 =
        some (env.parSortPc + 0xa4#64, rb39.writeReg64 .x8 (BitVec.ofNat 64 (slot + 1))) := by
      have h := evalPureWord_addImm32 (BitVec.ofNat 32 slot)
        (pc := env.parSortPc + BitVec.ofNat 64 (4 * 40)) (pc' := env.parSortPc + 0xa4#64) (rb := rb39)
        (by decide : Arm64.decode 0x11000708#32 = some (.addSubImm .W32 .ADD .x8 .x24 1#12 false))
        (by rw [show rb39.readReg64 .x24 = BitVec.ofNat 64 slot by reg_proj [rb39, rb38, rb37, rb35, rb34, rb32, hAx24],
                truncate32_ofNat64 (by omega : slot < 2 ^ 32)])
        (bv_add_eq (a := 0xa0#64) (b := 4#64) (c := 0xa4#64) rfl)
      rw [show (1#12 : BitVec 12).zeroExtend 32 = 1#32 from rfl,
          show (BitVec.ofNat 32 slot + 1#32).zeroExtend 64 = BitVec.ofNat 64 (slot + 1) from
            setWidth64_add1_ofNat32 (by omega : slot + 1 < 2 ^ 32)] at h
      exact h
    pm_pure hPCode hEr hR 40 hev40
    let rb40 := rb39.writeReg64 .x8 (BitVec.ofNat 64 (slot + 1))
    mt_apply (wpStop_adrPair env.parSortPc (parMergesortWords env) 41 env.wAdrpWorker env.wAddWorker .x0 env.workerPc rb40
      halign rfl rfl henv.hAdrpWorker (fun _ => by reg_proj []) (writeReg64_overwrite_x0 rb40))
    mt_splitl []; · mt_exact hPCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb42 := rb40.writeReg64 .x0 env.workerPc
    have hev43 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 43)) 0x91400922#32 rb42 =
        some (env.parSortPc + 0xb0#64, rb42.writeReg64 .x2 stkTop) := by
      have h := evalPureWord_addImm64_sh12 stkBase
        (pc := env.parSortPc + BitVec.ofNat 64 (4 * 43)) (pc' := env.parSortPc + 0xb0#64) (rb := rb42)
        (by decide : Arm64.decode 0x91400922#32 = some (.addSubImm .W64 .ADD .x2 .x9 2#12 true))
        (by reg_proj [rb42, rb40, rb39, rb38])
        (bv_add_eq (a := 0xac#64) (b := 4#64) (c := 0xb0#64) rfl)
      rw [show ((2#12 : BitVec 12).zeroExtend 64) <<< 12 = 0x2000#64 from rfl] at h
      exact h
    pm_pure hPCode hEr hR 43 hev43
    let rb43 := rb42.writeReg64 .x2 stkTop
    mt_apply (entails_cut (ptsToBytes_to_arg40 argAddr argOld hArgLen))
    mt_splitl [hArg]; · mt_exact hArg
    · mt_intro ⟨%a0, ⟨%a1, ⟨%a2, ⟨%a5, ⟨%a3, ⟨%a4, ⟨hA0, ⟨hA1, ⟨hA2, ⟨hA3, ⟨hA4, hA5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have hrb43_x1 : rb43.readReg64 .x1 = argAddr := by reg_proj [rb43, rb42, rb40, rb39, rb38, rb37, rb35]
      mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := argAddr) (old1 := a0) (old2 := a1)
        (rb := rb43) (r := none) (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xa9005035#32 = some (.stp .W64 .x21 .x20 (.Offset .x1 0#64)))
        (by intro h; cases h) (by rw [hrb43_x1, BitVec.add_zero])))
      mt_splitl [hR, hEx, hA0, hA1]
      · mt_splitl []
        · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0xb0#64)
            (ws := parMergesortWords env) 44 rfl rfl); mt_exact hPCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hA0]; · mt_exact hA0
        mt_exact hA1
      · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hA0, hA1⟩⟩⟩
        rw [show rb43.readReg64 .x21 = a by reg_proj [rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx21],
            show rb43.readReg64 .x20 = tmp by reg_proj [rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx20],
            bv_add_eq (a := 0xb0#64) (b := 4#64) (c := 0xb4#64) rfl]
        mt_apply (wpStop_step_one (wpOneStep_str64_offset (ea := argAddr + 0x10#64) (old := a2)
          (rb := rb43) (r := none) (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xf9000836#32 = some (.str .W64 .x22 (.Offset .x1 0x10#64)))
          (by intro h; cases h) (by rw [hrb43_x1])))
        mt_splitl [hR, hEx, hA2]
        · mt_splitl []
          · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0xb4#64)
              (ws := parMergesortWords env) 45 rfl rfl); mt_exact hPCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_exact hA2
        · mt_modintro; mt_intro ⟨hR, ⟨hEx, hA2⟩⟩
          rw [show rb43.readReg64 .x22 = BitVec.ofNat 64 mid by reg_proj [rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx22, mid],
              bv_add_eq (a := 0xb4#64) (b := 4#64) (c := 0xb8#64) rfl]
          mt_apply (wpStop_step_one (wpOneStep_stp32_offset (ea := argAddr + 0x18#64) (old1 := a3) (old2 := a4)
            (rb := rb43) (r := none) (mod4_add halign (by decide))
            (by decide : Arm64.decode 0x2903203b#32 = some (.stp .W32 .x27 .x8 (.Offset .x1 0x18#64)))
            (by intro h; cases h) (by rw [hrb43_x1])))
          mt_splitl [hR, hEx, hA3, hA4]
          · mt_splitl []
            · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0xb8#64)
                (ws := parMergesortWords env) 46 rfl rfl); mt_exact hPCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hEx]; · mt_exact hEx
            mt_splitl [hA3]; · mt_exact hA3
            rw [bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl]; mt_exact hA4
          · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hA3, hA4⟩⟩⟩
            rw [bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl,
                show (rb43.readReg64 .x27).truncate 32 = BitVec.ofNat 32 (depth + 1) by
                  rw [show rb43.readReg64 .x27 = BitVec.ofNat 64 (depth + 1) by reg_proj [rb43, rb42, rb40, rb39],
                      truncate32_ofNat64 (by omega : depth + 1 < 2 ^ 32)],
                show (rb43.readReg64 .x8).truncate 32 = BitVec.ofNat 32 (slot + 1) by
                  rw [show rb43.readReg64 .x8 = BitVec.ofNat 64 (slot + 1) by reg_proj [rb43, rb42, rb40],
                      truncate32_ofNat64 (by omega : slot + 1 < 2 ^ 32)],
                bv_add_eq (a := 0xb8#64) (b := 4#64) (c := 0xbc#64) rfl]
            mt_apply (wpStop_step_one (wpOneStep_str64_offset (ea := argAddr + 0x20#64) (old := a5)
              (rb := rb43) (r := none) (mod4_add halign (by decide))
              (by decide : Arm64.decode 0xf900103a#32 = some (.str .W64 .x26 (.Offset .x1 0x20#64)))
              (by intro h; cases h) (by rw [hrb43_x1])))
            mt_splitl [hR, hEx, hA5]
            · mt_splitl []
              · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0xbc#64)
                  (ws := parMergesortWords env) 47 rfl rfl); mt_exact hPCode
              mt_splitl []; · mt_exact hEr
              mt_splitl [hR]; · mt_exact hR
              mt_splitl [hEx]; · mt_exact hEx
              mt_exact hA5
            · mt_modintro; mt_intro ⟨hR, ⟨hEx, hA5⟩⟩
              rw [show rb43.readReg64 .x26 = wgAddr by reg_proj [rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx26, wgAddr],
                  bv_add_eq (a := 0xbc#64) (b := 4#64) (c := 0xc0#64) rfl]
              have hev48 := evalPureWord_bl (pc := env.parSortPc + BitVec.ofNat 64 (4 * 48))
                (pc' := env.parSortPc + 0xc4#64) (tgt := env.spawnPc) (rb := rb43) henv.hDecBlSpawn
                (bv_bl_target env.parSortPc 0xc0#64 env.spawnPc)
                (bv_add_eq (a := 0xc0#64) (b := 4#64) (c := 0xc4#64) rfl)
              pm_pure hPCode hEr hR 48 hev48
              let rb48 := rb43.writeReg64 .x30 (env.parSortPc + 0xc4#64)
              have hStkTop16 : stkTop.toNat % 16 = 0 := by
                have h1 : (BitVec.ofNat 64 (8192 * slot)).toNat % 16 = 0 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8192 * slot < 2 ^ 64)]; omega
                have h2 : stkBase.toNat % 16 = 0 := by
                  simp only [stkBase, BitVec.toNat_add]; have := henv.hStacksAl; omega
                simp only [stkTop, BitVec.toNat_add, show (0x2000#64).toNat = 8192 from rfl]; omega
              have hStkTopNz : stkTop ≠ 16#64 := by
                have hltU : USER_VA_LIMIT < 2 ^ 64 := by decide
                have hva : env.gStacks.toNat + 122880 ≤ USER_VA_LIMIT := henv.hStacksVa
                have hlo : 16 ≤ env.gStacks.toNat := henv.hStacksLo
                intro heq
                have hto := congrArg BitVec.toNat heq
                have hsb : stkBase.toNat = env.gStacks.toNat + 8192 * slot := by
                  simp only [stkBase, BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : 8192 * slot < 2 ^ 64)]
                  exact Nat.mod_eq_of_lt (by omega)
                have hst : stkTop.toNat = env.gStacks.toNat + 8192 * slot + 8192 := by
                  simp only [stkTop, BitVec.toNat_add, hsb, show (0x2000#64).toNat = 8192 from rfl]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hst] at hto; change _ = 16 at hto; omega
              have hStkSubEq : stkTop - BitVec.ofNat 64 8192 = stkBase :=
                BitVec.add_sub_cancel stkBase 0x2000#64
              let Pchild : MtIPropFor Extra :=
                iprop(ParMergesortCode rt env ∗ rt.WaitGroup (parMergeWgNs slot) wgAddr γ 1 Q ∗
                      ptsTo64 argAddr (.own 1) a ∗ ptsTo64 (argAddr + 8#64) (.own 1) tmp ∗
                      ptsTo64 (argAddr + 0x10#64) (.own 1) (BitVec.ofNat 64 mid) ∗
                      ptsTo32 (argAddr + 0x18#64) (.own 1) (BitVec.ofNat 32 (depth + 1)) ∗
                      ptsTo32 (argAddr + 0x1c#64) (.own 1) (BitVec.ofNat 32 (slot + 1)) ∗
                      ptsTo64 (argAddr + 0x20#64) (.own 1) wgAddr ∗
                      ptsToU64s a (.own 1) (xs.take mid) ∗
                      ptsToU64s tmp (.own 1) (tmpOld.take mid) ∗
                      slotBundle env.gWgs env.gArgs env.gStacks (slot + 1) (slotCount (depth + 1)) ∗
                      rt.WgWorkerTok γ 0)
              let Fparent : MtIPropFor Extra :=
                iprop(ParMergesortCode rt env ∗ rt.WaitGroup (parMergeWgNs slot) wgAddr γ 1 Q ∗
                      rt.WgAdder γ 1 ∗ rt.WgWaiter γ ∗
                      ptsToU64s (a + BitVec.ofNat 64 (8 * mid)) (.own 1) (xs.drop mid) ∗
                      ptsToU64s (tmp + BitVec.ofNat 64 (8 * mid)) (.own 1) (tmpOld.drop mid) ∗
                      slotBundle env.gWgs env.gArgs env.gStacks (slot + halfStep) (slotCount (depth + 1)) ∗
                      ptsToBytes ((origRb.sp - 0x60#64) - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
                      frame96 (origRb.sp - 0x60#64) origRb.x29 origRb.x30 origRb.x28 origRb.x27
                        origRb.x26 origRb.x25 origRb.x24 origRb.x23 origRb.x22 origRb.x21 origRb.x20 origRb.x19 ∗
                      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs origRb rb'⌝ -∗
                        (singleThread (.own 1) ∨ multiThreaded) -∗
                        tpidrOwnAt tid .discard tp -∗
                        ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
                        ownMtFrag (atTid tid (fragSigMask sm)) -∗
                        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                        ptsToU64s a (.own 1) (sortU64 xs) -∗
                        (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
                        (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
                          ptsToBytes ((origRb.sp - 0x60#64) - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
                        (∃ fr : List (BitVec 8), ⌜fr.length = 96⌝ ∗
                          ptsToBytes (origRb.sp - 0x60#64) (.own 1) fr) -∗
                        wpStop Program.pureMem stop tid ⊤ origRb.x30))
              have htakeLen : (xs.take mid).length = mid := by simp [List.length_take]; omega
              rw [← henv.hSpawnAddr]
              mt_apply (rt.spawn_spec_ret (stop := stop) (tid := tid) (E := ⊤)
                (fn := env.workerPc) (arg := argAddr) (stackTop := stkTop)
                (stackSize := 8192) (stackBytes := wsBytes)
                (rb := rb48) (r := none) (dq := .discard) (tp := tp) (sas := sas) (sm := sm)
                (P_child := Pchild) (F := Fparent)
                hStkTop16 (by decide) (by decide) hWsLen
                (by reg_proj [rb48, rb43, rb42])
                (by reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35])
                (by reg_proj [rb48, rb43]) hStkTopNz
                (fun rbS hcsS => by
                  rw [show rb48.x30 = env.parSortPc + 0xc4#64 by reg_proj [rb48]]
                  exact par_branch_parent_cont rt henv h64 hnMax hd hslotLt hspOrig
                    (by rw [hcsS.sp_eq]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAsp, hsp])
                    (by rw [hcsS.x19_eq]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx19])
                    (by rw [hcsS.x20_eq]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx20])
                    (by rw [hcsS.x21_eq]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx21])
                    (by rw [hcsS.x22_eq]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx22])
                    (by rw [pcr_x23 hcsS]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx23])
                    (by rw [pcr_x24 hcsS]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx24])
                    (by rw [pcr_x26 hcsS]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx26])
                    (by rw [pcr_x27 hcsS]; reg_proj [rb48, rb43, rb42, rb40, rb39])
                    (by rw [pcr_x28 hcsS]; reg_proj [rb48, rb43, rb42, rb40, rb39, rb38, rb37, rb35, rb34, rb32, hAx28])
                    (fun rbCall hspCall => hRightPar rbCall (hspCall.trans hsp.symm)))
                (fun childTid childRb stackBytes' _ hx0C hspC _ hlenC => by
                  dsimp only [Pchild]
                  mt_start as ⟨#hRetExit, ⟨⟨#hAllCodeC, ⟨#hWgInvC, ⟨hA0, ⟨hA1, ⟨hA2, ⟨hA3, ⟨hA4, ⟨hA5, ⟨hAL, ⟨hTL, ⟨hSlotsL, hTok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨#hMtC, ⟨hStkC, ⟨hRC, ⟨hExC, ⟨hTpC, ⟨hSasC, ⟨hSmC, #hErC⟩⟩⟩⟩⟩⟩⟩⟩⟩
                  have hChildSp16 : childRb.sp.toNat % 16 = 0 := by rw [hspC]; exact hStkTop16
                  rw [← hspC]
                  mt_apply (par_sort_worker_of_spec rt (N := parMergeWgNs slot) (env := env)
                    (argAddr := argAddr) (a := a) (tmp := tmp) (wgAddr := wgAddr) (γ := γ)
                    (xs := xs.take mid) (tmpOld := tmpOld.take mid) (depth := depth + 1) (slot := slot + 1)
                    (stkBytes := stackBytes') (childRb := childRb) (tp := tp) (sm := sm)
                    henv hChildSp16 (by omega) (by omega) hlenC hx0C
                    (fun rbCall stkSub hsubLen hsubSp hx0' hx1' hx2' hx3' hx4' => by
                      rw [htakeLen] at hx2'
                      have hsubSp16 : rbCall.sp.toNat % 16 = 0 := by
                        rw [hsubSp]; exact mod16_sub_const hChildSp16 (by decide)
                      have h := hChildPar childTid rbCall stkSub hsubLen hsubSp16 hx0' hx1' hx2' hx3' hx4'
                      simpa only [htakeLen] using h))
                  dsimp only [Q]; rw [htakeLen]
                  mt_splitl []; · mt_exact hAllCodeC
                  mt_splitl []; · mt_exact hWgInvC
                  mt_splitl []; · mt_modintro; mt_exact hRetExit
                  mt_splitl []; · mt_exact hErC
                  mt_splitl []; · mt_exact hMtC
                  mt_splitl [hTpC]; · mt_exact hTpC
                  mt_splitl [hSasC]; · mt_exact hSasC
                  mt_splitl [hSmC]; · mt_exact hSmC
                  mt_splitl [hRC]; · mt_exact hRC
                  mt_splitl [hExC]; · mt_exact hExC
                  mt_splitl [hStkC]; · mt_exact hStkC
                  mt_splitl [hA0]; · mt_exact hA0
                  mt_splitl [hA1]; · mt_exact hA1
                  mt_splitl [hA2]; · mt_exact hA2
                  mt_splitl [hA3]; · mt_exact hA3
                  mt_splitl [hA4]; · mt_exact hA4
                  mt_splitl [hA5]; · mt_exact hA5
                  mt_splitl [hAL]; · mt_exact hAL
                  mt_splitl [hTL]; · mt_exact hTL
                  mt_splitl [hSlotsL]; · mt_exact hSlotsL
                  mt_exact hTok))
              rw [hStkSubEq, hsp]
              mt_splitl []; · mt_exact hRt
              mt_splitl [hSp]; · mt_exact hSp
              mt_splitl [hR]; · mt_exact hR
              mt_splitl [hEx]; · mt_exact hEx
              mt_splitl [hTp]; · mt_exact hTp
              mt_splitl [hSas]; · mt_exact hSas
              mt_splitl [hSm]; · mt_exact hSm
              mt_splitl []; · mt_exact hEr
              mt_splitl [hWs]; · mt_exact hWs
              mt_splitl [hA0, hA1, hA2, hA3, hA4, hA5, hAL, hTL, hSlotsL, hTok]
              · dsimp only [Pchild]
                mt_splitl []; · mt_exact hAllCode
                mt_splitl []; · mt_exact hWgInv
                mt_splitl [hA0]; · mt_exact hA0
                mt_splitl [hA1]; · mt_exact hA1
                mt_splitl [hA2]; · mt_exact hA2
                mt_splitl [hA3]; · mt_exact hA3
                mt_splitl [hA4]; · mt_exact hA4
                mt_splitl [hA5]; · mt_exact hA5
                mt_splitl [hAL]; · mt_exact hAL
                mt_splitl [hTL]; · mt_exact hTL
                mt_splitl [hSlotsL]; · mt_exact hSlotsL
                mt_exact hTok
              · dsimp only [Fparent]
                mt_splitl []; · mt_exact hAllCode
                mt_splitl []; · mt_exact hWgInv
                mt_splitl [hAdder1]; · mt_exact hAdder1
                mt_splitl [hWaiter]; · mt_exact hWaiter
                mt_splitl [hAR]; · mt_exact hAR
                mt_splitl [hTR]; · mt_exact hTR
                mt_splitl [hSlotsR]; · mt_exact hSlotsR
                mt_splitl [hStk]; · mt_exact hStk
                mt_splitl [hFr]; · mt_exact hFr
                mt_exact hK

/-! ## 3. Prologue & Strong-Induction Specification (`par_mergesort_spec`) -/

/-- Stage 3A: `+0x08 .. +0x38` — allocate the 96-byte stack frame, save all 12 callee-saved
    registers into opaque `frame96`, compute `mid`/`a + 8*mid`, and compare `n` with `64`. -/
private theorem par_mergesort_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {n depth slot : Nat}
    {frBytes : List (BitVec 8)} {rb rb0 : MachineRegs}
    (halign : env.parSortPc.toNat % 4 = 0)
    (hnMax : n ≤ 8192) (hfrLen : frBytes.length = 96)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hrb0 : rb0 = rb.setPState (AtomSep.subPState (BitVec.ofNat 64 n) 2#64))
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = tmp) (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hx3 : rb.x3 = BitVec.ofNat 64 depth) (hx4 : rb.x4 = BitVec.ofNat 64 slot) :
    iprop(codeWords (Extra := Extra) env.parSortPc (parMergesortWords env) ∗ erasedTrace ∗
          regsOwnAt tid rb0 ∗ exclMonAt tid none ∗
          ptsToBytes (rb.sp - 0x60#64) (.own 1) frBytes ∗
          (∀ rb11 : MachineRegs,
            ⌜rb11.sp = rb.sp - 0x60#64 ∧
             rb11.pstate = AtomSep.subPState (BitVec.ofNat 64 n) 64#64 ∧
             rb11.x19 = BitVec.ofNat 64 n ∧
             rb11.x20 = tmp ∧ rb11.x21 = a ∧ rb11.x22 = BitVec.ofNat 64 (n / 2) ∧
             rb11.x23 = a + BitVec.ofNat 64 (8 * (n / 2)) ∧
             rb11.x3 = BitVec.ofNat 64 depth ∧ rb11.x4 = BitVec.ofNat 64 slot⌝ -∗
            regsOwnAt tid rb11 -∗ exclMonAt tid none -∗
            frame96 (rb.sp - 0x60#64) rb.x29 rb.x30 rb.x28 rb.x27 rb.x26 rb.x25 rb.x24 rb.x23
              rb.x22 rb.x21 rb.x20 rb.x19 -∗
            wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 0x38#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (env.parSortPc + 8#64) := by
  let mid := n / 2
  let sp' := rb.sp - 0x60#64
  let fl64 := AtomSep.subPState (BitVec.ofNat 64 n) 64#64
  have hsp'16 : sp'.toNat % 16 = 0 := mod16_sub_const hsp16 (by decide)
  subst hrb0
  mt_start as ⟨#hPCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStkFr, hK⟩⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_to_frame96 sp' frBytes hfrLen))
  mt_splitl [hStkFr]; · mt_exact hStkFr
  · mt_intro ⟨%f0, ⟨%f1, ⟨%f2, ⟨%f3, ⟨%f4, ⟨%f5, ⟨%f6, ⟨%f7, ⟨%f8, ⟨%f9, ⟨%f10, ⟨%f11, hFr⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (entails_of_eq (frame96_eq sp' f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11)))
    mt_splitl [hFr]; · mt_exact hFr
    mt_intro ⟨hF0, ⟨hF1, ⟨hF2, ⟨hF3, ⟨hF4, ⟨hF5, ⟨hF6, ⟨hF7, ⟨hF8, ⟨hF9, ⟨hF10, hF11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    let rb0 := rb.setPState (AtomSep.subPState (BitVec.ofNat 64 n) 2#64)
    mt_apply (wpStop_step_one (wpOneStep_stp64_preIdx (ea := sp') (old1 := f0) (old2 := f1)
      (rb := rb0) (r := none) (mod4_add halign (by decide))
      (by decide : Arm64.decode 0xa9ba7bfd#32 = some (.stp .W64 .x29 .x30 (.PreIndex .sp (-0x60#64))))
      (fun _ => by reg_proj [rb0, hsp16]) (by rw [readReg64_sp, show rb0.sp = rb.sp by reg_proj [rb0], bv_add_neg_eq])))
    mt_splitl [hR, hEx, hF0, hF1]
    · mt_splitl []
      · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 8#64)
          (ws := parMergesortWords env) 2 rfl rfl); mt_exact hPCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hF0]; · mt_exact hF0
      mt_exact hF1
    · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF0, hF1⟩⟩⟩
      rw [show rb0.readReg64 .x29 = rb.x29 by reg_proj [rb0],
          show rb0.readReg64 .x30 = rb.x30 by reg_proj [rb0],
          bv_add_eq (a := 8#64) (b := 4#64) (c := 0x0c#64) rfl]
      let rb2 := rb0.writeReg64 .sp sp'
      mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := sp' + 0x40#64) (old1 := f8) (old2 := f9)
        (rb := rb2) (r := none) (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xa90457f6#32 = some (.stp .W64 .x22 .x21 (.Offset .sp 0x40#64)))
        (fun _ => by rw [show rb2.sp = sp' by reg_proj [rb2]]; exact hsp'16)
        (by rw [readReg64_sp]; reg_proj [rb2])))
      mt_splitl [hR, hEx, hF8, hF9]
      · mt_splitl []
        · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x0c#64)
            (ws := parMergesortWords env) 3 rfl rfl); mt_exact hPCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hF8]; · mt_exact hF8
        rw [bv_add_eq (a := 0x40#64) (b := 8#64) (c := 0x48#64) rfl]; mt_exact hF9
      · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF8, hF9⟩⟩⟩
        rw [bv_add_eq (a := 0x40#64) (b := 8#64) (c := 0x48#64) rfl,
            show rb2.readReg64 .x22 = rb.x22 by reg_proj [rb2, rb0],
            show rb2.readReg64 .x21 = rb.x21 by reg_proj [rb2, rb0],
            bv_add_eq (a := 0x0c#64) (b := 4#64) (c := 0x10#64) rfl]
        have hev4 := evalPureWord_ubfm64_lsr1 (by omega : n < 2 ^ 64)
          (pc := env.parSortPc + BitVec.ofNat 64 (4 * 4)) (pc' := env.parSortPc + 0x14#64) (rb := rb2)
          (by decide : Arm64.decode 0xd341fc56#32 = some (.bitfield .W64 .UBFM .x22 .x2 1 63))
          (by reg_proj [rb2, rb0, hx2]) (bv_add_eq (a := 0x10#64) (b := 4#64) (c := 0x14#64) rfl)
        pm_pure hPCode hEr hR 4 hev4
        let rb4 := rb2.writeReg64 .x22 (BitVec.ofNat 64 mid)
        have hev5 := evalPureWord_mov64 a (pc := env.parSortPc + BitVec.ofNat 64 (4 * 5))
          (pc' := env.parSortPc + 0x18#64) (rb := rb4)
          (by decide : Arm64.decode 0xaa0003f5#32 = some (.logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0))
          (by reg_proj [rb4, rb2, rb0, hx0]) (bv_add_eq (a := 0x14#64) (b := 4#64) (c := 0x18#64) rfl)
        pm_pure hPCode hEr hR 5 hev5
        let rb5 := rb4.writeReg64 .x21 a
        mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := sp' + 0x30#64) (old1 := f6) (old2 := f7)
          (rb := rb5) (r := none) (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xa9035ff8#32 = some (.stp .W64 .x24 .x23 (.Offset .sp 0x30#64)))
          (fun _ => by rw [show rb5.sp = sp' by reg_proj [rb5, rb4, rb2]]; exact hsp'16)
          (by rw [readReg64_sp]; reg_proj [rb5, rb4, rb2])))
        mt_splitl [hR, hEx, hF6, hF7]
        · mt_splitl []
          · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x18#64)
              (ws := parMergesortWords env) 6 rfl rfl); mt_exact hPCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_splitl [hF6]; · mt_exact hF6
          rw [bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl]; mt_exact hF7
        · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF6, hF7⟩⟩⟩
          rw [bv_add_eq (a := 0x30#64) (b := 8#64) (c := 0x38#64) rfl,
              show rb5.readReg64 .x24 = rb.x24 by reg_proj [rb5, rb4, rb2, rb0],
              show rb5.readReg64 .x23 = rb.x23 by reg_proj [rb5, rb4, rb2, rb0],
              bv_add_eq (a := 0x18#64) (b := 4#64) (c := 0x1c#64) rfl]
          have hev7 := evalPureWord_subsImm64_xzr (BitVec.ofNat 64 n)
            (pc := env.parSortPc + BitVec.ofNat 64 (4 * 7)) (pc' := env.parSortPc + 0x20#64) (rb := rb5)
            (by decide : Arm64.decode 0xf101005f#32 = some (.addSubImm .W64 .SUBS .xzr .x2 0x40#12 false))
            (by reg_proj [rb5, rb4, rb2, rb0, hx2])
            (bv_add_eq (a := 0x1c#64) (b := 4#64) (c := 0x20#64) rfl)
          pm_pure hPCode hEr hR 7 hev7
          let rb7 := rb5.setPState fl64
          have hev8 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 8)) 0x8b160c17#32 rb7 =
              some (env.parSortPc + 0x24#64, rb7.writeReg64 .x23 (a + BitVec.ofNat 64 (8 * mid))) := by
            have h := evalPureWord_addShift64 a (BitVec.ofNat 64 mid) (by decide)
              (pc := env.parSortPc + BitVec.ofNat 64 (4 * 8)) (pc' := env.parSortPc + 0x24#64) (rb := rb7)
              (by decide : Arm64.decode 0x8b160c17#32 = some (.addSubShift .W64 .ADD .x23 .x0 .x22 .LSL 3))
              (by reg_proj [rb7, rb5, rb4, rb2, rb0, hx0]) (by reg_proj [rb7, rb5, rb4])
              (bv_add_eq (a := 0x20#64) (b := 4#64) (c := 0x24#64) rfl)
            rw [shl3_ofNat64 (by omega : 8 * mid < 2 ^ 64)] at h; exact h
          pm_pure hPCode hEr hR 8 hev8
          let rb8 := rb7.writeReg64 .x23 (a + BitVec.ofNat 64 (8 * mid))
          mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := sp' + 0x50#64) (old1 := f10) (old2 := f11)
            (rb := rb8) (r := none) (mod4_add halign (by decide))
            (by decide : Arm64.decode 0xa9054ff4#32 = some (.stp .W64 .x20 .x19 (.Offset .sp 0x50#64)))
            (fun _ => by rw [show rb8.sp = sp' by reg_proj [rb8, rb7, rb5, rb4, rb2]]; exact hsp'16)
            (by rw [readReg64_sp]; reg_proj [rb8, rb7, rb5, rb4, rb2])))
          mt_splitl [hR, hEx, hF10, hF11]
          · mt_splitl []
            · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x24#64)
                (ws := parMergesortWords env) 9 rfl rfl); mt_exact hPCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hEx]; · mt_exact hEx
            mt_splitl [hF10]; · mt_exact hF10
            rw [bv_add_eq (a := 0x50#64) (b := 8#64) (c := 0x58#64) rfl]; mt_exact hF11
          · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF10, hF11⟩⟩⟩
            rw [bv_add_eq (a := 0x50#64) (b := 8#64) (c := 0x58#64) rfl,
                show rb8.readReg64 .x20 = rb.x20 by reg_proj [rb8, rb7, rb5, rb4, rb2, rb0],
                show rb8.readReg64 .x19 = rb.x19 by reg_proj [rb8, rb7, rb5, rb4, rb2, rb0],
                bv_add_eq (a := 0x24#64) (b := 4#64) (c := 0x28#64) rfl]
            have hev10 := evalPureWord_mov64 (BitVec.ofNat 64 n)
              (pc := env.parSortPc + BitVec.ofNat 64 (4 * 10)) (pc' := env.parSortPc + 0x2c#64) (rb := rb8)
              (by decide : Arm64.decode 0xaa0203f3#32 = some (.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0))
              (by reg_proj [rb8, rb7, rb5, rb4, rb2, rb0, hx2])
              (bv_add_eq (a := 0x28#64) (b := 4#64) (c := 0x2c#64) rfl)
            pm_pure hPCode hEr hR 10 hev10
            let rb10 := rb8.writeReg64 .x19 (BitVec.ofNat 64 n)
            have hev11 := evalPureWord_mov64 tmp
              (pc := env.parSortPc + BitVec.ofNat 64 (4 * 11)) (pc' := env.parSortPc + 0x30#64) (rb := rb10)
              (by decide : Arm64.decode 0xaa0103f4#32 = some (.logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0))
              (by reg_proj [rb10, rb8, rb7, rb5, rb4, rb2, rb0, hx1])
              (bv_add_eq (a := 0x2c#64) (b := 4#64) (c := 0x30#64) rfl)
            pm_pure hPCode hEr hR 11 hev11
            let rb11 := rb10.writeReg64 .x20 tmp
            mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := sp' + 0x10#64) (old1 := f2) (old2 := f3)
              (rb := rb11) (r := none) (mod4_add halign (by decide))
              (by decide : Arm64.decode 0xa9016ffc#32 = some (.stp .W64 .x28 .x27 (.Offset .sp 0x10#64)))
              (fun _ => by rw [show rb11.sp = sp' by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2]]; exact hsp'16)
              (by rw [readReg64_sp]; reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2])))
            mt_splitl [hR, hEx, hF2, hF3]
            · mt_splitl []
              · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x30#64)
                  (ws := parMergesortWords env) 12 rfl rfl); mt_exact hPCode
              mt_splitl []; · mt_exact hEr
              mt_splitl [hR]; · mt_exact hR
              mt_splitl [hEx]; · mt_exact hEx
              mt_splitl [hF2]; · mt_exact hF2
              rw [bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl]; mt_exact hF3
            · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF2, hF3⟩⟩⟩
              rw [bv_add_eq (a := 0x10#64) (b := 8#64) (c := 0x18#64) rfl,
                  show rb11.readReg64 .x28 = rb.x28 by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0],
                  show rb11.readReg64 .x27 = rb.x27 by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0],
                  bv_add_eq (a := 0x30#64) (b := 4#64) (c := 0x34#64) rfl]
              mt_apply (wpStop_step_one (wpOneStep_stp64_offset (ea := sp' + 0x20#64) (old1 := f4) (old2 := f5)
                (rb := rb11) (r := none) (mod4_add halign (by decide))
                (by decide : Arm64.decode 0xa90267fa#32 = some (.stp .W64 .x26 .x25 (.Offset .sp 0x20#64)))
                (fun _ => by rw [show rb11.sp = sp' by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2]]; exact hsp'16)
                (by rw [readReg64_sp]; reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2])))
              mt_splitl [hR, hEx, hF4, hF5]
              · mt_splitl []
                · mt_apply (codeWords_lookup (pc := env.parSortPc) (addr := env.parSortPc + 0x34#64)
                    (ws := parMergesortWords env) 13 rfl rfl); mt_exact hPCode
                mt_splitl []; · mt_exact hEr
                mt_splitl [hR]; · mt_exact hR
                mt_splitl [hEx]; · mt_exact hEx
                mt_splitl [hF4]; · mt_exact hF4
                rw [bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl]; mt_exact hF5
              · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hF4, hF5⟩⟩⟩
                rw [bv_add_eq (a := 0x20#64) (b := 8#64) (c := 0x28#64) rfl,
                    show rb11.readReg64 .x26 = rb.x26 by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0],
                    show rb11.readReg64 .x25 = rb.x25 by reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0],
                    bv_add_eq (a := 0x34#64) (b := 4#64) (c := 0x38#64) rfl]
                have hprops : rb11.sp = sp' ∧ rb11.pstate = fl64 ∧ rb11.x19 = BitVec.ofNat 64 n ∧
                    rb11.x20 = tmp ∧ rb11.x21 = a ∧ rb11.x22 = BitVec.ofNat 64 mid ∧
                    rb11.x23 = a + BitVec.ofNat 64 (8 * mid) ∧
                    rb11.x3 = BitVec.ofNat 64 depth ∧ rb11.x4 = BitVec.ofNat 64 slot := by
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2]
                  · reg_proj [rb11, rb10, rb8, rb7]
                  · reg_proj [rb11, rb10]
                  · reg_proj [rb11]
                  · reg_proj [rb11, rb10, rb8, rb7, rb5]
                  · reg_proj [rb11, rb10, rb8, rb7, rb5, rb4]
                  · reg_proj [rb11, rb10, rb8]
                  · reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0, hx3]
                  · reg_proj [rb11, rb10, rb8, rb7, rb5, rb4, rb2, rb0, hx4]
                mt_specialize hK with %rb11
                mt_apply (entails_cut_pure hprops)
                mt_intro hP
                mt_specialize hK with hP hR hEx
                mt_apply hK
                rw [frame96_eq]
                mt_splitl [hF0]; · mt_exact hF0
                mt_splitl [hF1]; · mt_exact hF1
                mt_splitl [hF2]; · mt_exact hF2
                mt_splitl [hF3]; · mt_exact hF3
                mt_splitl [hF4]; · mt_exact hF4
                mt_splitl [hF5]; · mt_exact hF5
                mt_splitl [hF6]; · mt_exact hF6
                mt_splitl [hF7]; · mt_exact hF7
                mt_splitl [hF8]; · mt_exact hF8
                mt_splitl [hF9]; · mt_exact hF9
                mt_splitl [hF10]; · mt_exact hF10
                mt_exact hF11

private theorem par_mergesort_aux {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop} {env : ParMergesortEnv}
    (henv : env.Valid addrs) :
    ∀ (n : Nat), n ≤ 8192 →
      ∀ (tid : Tid) (a tmp : BitVec 64) (xs tmpOld : List (BitVec 64))
        (depth slot stkCap : Nat) (stkBytes : List (BitVec 8))
        (rb : MachineRegs)
        (tp : BitVec 64) (sas : SigAltStack) (sm : BitVec 64),
        xs.length = n → tmpOld.length = n →
        depth ≤ 4 → slot + slotCount depth ≤ 15 →
        parStackNeed n depth ≤ stkCap → stkCap < 2 ^ 64 → stkBytes.length = stkCap →
        rb.sp.toNat % 16 = 0 →
        rb.x0 = a → rb.x1 = tmp → rb.x2 = BitVec.ofNat 64 n →
        rb.x3 = BitVec.ofNat 64 depth → rb.x4 = BitVec.ofNat 64 slot →
        iprop(ParMergesortCode rt env ∗ erasedTrace ∗
              (singleThread (.own 1) ∨ multiThreaded) ∗
              tpidrOwnAt tid .discard tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
              ownMtFrag (atTid tid (fragSigMask sm)) ∗
              regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
              slotBundle env.gWgs env.gArgs env.gStacks slot (slotCount depth) ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
                (singleThread (.own 1) ∨ multiThreaded) -∗
                tpidrOwnAt tid .discard tp -∗
                ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
                ownMtFrag (atTid tid (fragSigMask sm)) -∗
                regsOwnAt tid rb' -∗ exclMonAt tid none -∗
                ptsToU64s a (.own 1) (sortU64 xs) -∗
                (∃ tmp' : List (BitVec 64), ⌜tmp'.length = n⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
                (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
                  ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
                wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
          wpStop Program.pureMem stop tid ⊤ env.parSortPc := by
  intro n
  refine Nat.strongRecOn n fun n ih hnMax => ?_
  intro tid a tmp xs tmpOld depth slot stkCap stkBytes rb tp sas sm
    hxsLen htmpLen hdLe hslotBound hstkNeed hstkCap hstkLen hsp16 hx0 hx1 hx2 hx3 hx4
  have halign := henv.hParSortAl
  mt_start as ⟨#hAllCode, ⟨#hEr, ⟨hSp, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hR, ⟨hEx, ⟨hA, ⟨hT, ⟨hSlots, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (parCode_par_rt rt env)); mt_splitl []; · mt_exact hAllCode
  · mt_intro ⟨#hPCode, #hRt⟩
    let fl0 := AtomSep.subPState (BitVec.ofNat 64 n) 2#64
    let rb0 := rb.setPState fl0
    have hev0 := evalPureWord_subsImm64_xzr (BitVec.ofNat 64 n)
      (pc := env.parSortPc + BitVec.ofNat 64 (4 * 0)) (pc' := env.parSortPc + 4#64) (rb := rb)
      (by decide : Arm64.decode 0xf100085f#32 = some (.addSubImm .W64 .SUBS .xzr .x2 2#12 false))
      (by reg_proj [hx2]) (bv_add_eq (a := 0#64) (b := 4#64) (c := 4#64) rfl)
    mt_apply (wpStop_pc_eq (by rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] : env.parSortPc = env.parSortPc + BitVec.ofNat 64 (4 * 0)))
    pm_pure hPCode hEr hR 0 hev0
    by_cases hlt2 : n < 2
    · have hcc0 : AsmCore.ConditionHolds .CC rb0.pstate = true := by
        rw [show rb0.pstate = fl0 by reg_proj [rb0]]
        simp only [AsmCore.ConditionHolds, fl0, AtomSep.subPState_c, BitVec.le_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        simp [show ¬ (2 ≤ n) by omega]
      have hev1 := evalPureWord_bCond_true (pc := env.parSortPc + BitVec.ofNat 64 (4 * 1))
        (tgt := env.parSortPc + 0x150#64) (rb := rb0)
        (by decide : Arm64.decode 0x54000a63#32 = some (.bCond .CC 0x14c#64))
        hcc0 (bv_add_eq (a := 4#64) (b := 0x14c#64) (c := 0x150#64) rfl)
      have hev84 := evalPureWord_ret rb.x30 (pc := env.parSortPc + BitVec.ofNat 64 (4 * 84)) (rb := rb0)
        (by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30))
        (by reg_proj [rb0])
      pm_pure hPCode hEr hR 1 hev1
      pm_pure hPCode hEr hR 84 hev84
      have hsort : sortU64 xs = xs := by
        cases xs with
        | nil => simp [sortU64]
        | cons x xs' =>
          cases xs' with
          | nil => simp [sortU64]
          | cons _ _ => simp at hxsLen; omega
      rw [hsort]
      mt_specialize hK with %rb0
      mt_apply (entails_cut_pure (preservesCalleeRegs_setPState rb fl0))
      mt_intro hP
      mt_specialize hK with hP hSp hTp hSas hSm hR hEx hA
      have hTmpPack : ptsToU64s (Extra := Extra) tmp (.own 1) tmpOld ⊢
          iprop(∃ tmp' : List (BitVec 64), ⌜tmp'.length = n⌝ ∗ ptsToU64s tmp (.own 1) tmp') := by
        mt_start as h; mt_exists tmpOld; mt_splitl []; · mt_pure; exact htmpLen
        · mt_exact h
      mt_apply (entails_cut hTmpPack); mt_splitl [hT]; · mt_exact hT
      · mt_intro hTmp'
        mt_specialize hK with hTmp'
        mt_apply hK
        mt_exists stkBytes; mt_splitl []; · mt_pure; exact hstkLen
        · mt_exact hStk
    · have hge2 : 2 ≤ n := by omega
      have hcc0 : AsmCore.ConditionHolds .CC rb0.pstate = false := by
        rw [show rb0.pstate = fl0 by reg_proj [rb0]]
        simp only [AsmCore.ConditionHolds, fl0, AtomSep.subPState_c, BitVec.le_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        simp [show 2 ≤ n by omega]
      have hev1 := evalPureWord_bCond_false (pc := env.parSortPc + BitVec.ofNat 64 (4 * 1))
        (pc' := env.parSortPc + 8#64) (rb := rb0)
        (by decide : Arm64.decode 0x54000a63#32 = some (.bCond .CC 0x14c#64))
        hcc0 (bv_add_eq (a := 4#64) (b := 4#64) (c := 8#64) rfl)
      pm_pure hPCode hEr hR 1 hev1
      have h96 : 96 ≤ stkCap := by unfold parStackNeed at hstkNeed; omega
      let stkCap' := stkCap - 96
      let sp' := rb.sp - 0x60#64
      have hsp'16 : sp'.toNat % 16 = 0 := mod16_sub_const hsp16 (by decide)
      let mid := n / 2
      have hcapEq : BitVec.ofNat 64 stkCap' + 0x60#64 = BitVec.ofNat 64 stkCap := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : stkCap' < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 0x60 < 2 ^ 64),
          Nat.mod_eq_of_lt hstkCap]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hspOff : (rb.sp - BitVec.ofNat 64 stkCap) + BitVec.ofNat 64 stkCap' = sp' := by
        rw [← hcapEq]
        exact bv_sub_add_sub_eq (a := BitVec.ofNat 64 stkCap' + 0x60#64) (b := BitVec.ofNat 64 stkCap') (c := 0x60#64)
          (by rw [BitVec.add_comm, BitVec.add_sub_cancel])
      have hstkSubAddr : rb.sp - BitVec.ofNat 64 stkCap = sp' - BitVec.ofNat 64 stkCap' := by
        rw [← hspOff, BitVec.add_sub_cancel]
      have hstkSplit := ptsToBytes_split_at (Extra := Extra) (rb.sp - BitVec.ofNat 64 stkCap)
        (.own 1) stkBytes stkCap' (by omega) (by omega)
      have hStkEq : ptsToBytes (Extra := Extra) (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes =
          iprop(ptsToBytes (sp' - BitVec.ofNat 64 stkCap') (.own 1) (stkBytes.take stkCap') ∗
                ptsToBytes sp' (.own 1) (stkBytes.drop stkCap')) := by
        rw [hstkSplit, hspOff, hstkSubAddr]
      mt_apply (entails_cut (entails_of_eq hStkEq))
      mt_splitl [hStk]; · mt_exact hStk
      mt_intro ⟨hStkLo, hStkFr⟩
      have hLoLen : (stkBytes.take stkCap').length = stkCap' := by simp [hstkLen]; omega
      have hFrLen : (stkBytes.drop stkCap').length = 96 := by simp [hstkLen]; omega
      mt_apply (par_mergesort_prologue halign hnMax hFrLen hsp16 rfl hx0 hx1 hx2 hx3 hx4)
      mt_splitl []; · mt_exact hPCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStkFr]; · mt_exact hStkFr
      mt_intro %rb11 %h11 hR hEx hFr
      obtain ⟨h11sp, h11ps, h11x19, h11x20, h11x21, h11x22, h11x23, h11x3, h11x4⟩ := h11
      have hReassem : ∀ (stk' fr : List (BitVec 8)), stk'.length = stkCap' → fr.length = 96 →
          iprop(ptsToBytes (Extra := Extra) (sp' - BitVec.ofNat 64 stkCap') (.own 1) stk' ∗
                ptsToBytes sp' (.own 1) fr) ⊢
            iprop(∃ full : List (BitVec 8), ⌜full.length = stkCap⌝ ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) full) := by
        intro stk' fr h1 h2
        mt_start as ⟨h1p, h2p⟩
        mt_exists (stk' ++ fr)
        mt_splitl []; · mt_pure; simp [h1, h2]; omega
        · have heq : iprop(ptsToBytes (Extra := Extra) (sp' - BitVec.ofNat 64 stkCap') (.own 1) stk' ∗
              ptsToBytes sp' (.own 1) fr) =
            ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) (stk' ++ fr) := by
            rw [hstkSubAddr, ptsToBytes_append (sp' - BitVec.ofNat 64 stkCap') (.own 1) stk' fr (by omega),
                h1, ← hstkSubAddr, hspOff]
          mt_apply (entails_of_eq heq)
          mt_splitl [h1p]; · mt_exact h1p
          mt_exact h2p
      by_cases hlt64 : n < 64
      · have hcc64 : AsmCore.ConditionHolds .CC rb11.pstate = true := by
          rw [h11ps]
          simp only [AsmCore.ConditionHolds, AtomSep.subPState_c, BitVec.le_def,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
          simp [show ¬ (64 ≤ n) by omega]
        have hev14 := evalPureWord_bCond_true (pc := env.parSortPc + BitVec.ofNat 64 (4 * 14))
          (tgt := env.parSortPc + 0xec#64) (rb := rb11)
          (by decide : Arm64.decode 0x540005a3#32 = some (.bCond .CC 0xb4#64))
          hcc64 (bv_add_eq (a := 0x38#64) (b := 0xb4#64) (c := 0xec#64) rfl)
        pm_pure hPCode hEr hR 14 hev14
        mt_apply (par_mergesort_seq_branch rt (a := a) (tmp := tmp) (xs := xs) (tmpOld := tmpOld)
          (stkCap := stkCap') (stkBytes := stkBytes.take stkCap')
          (origRb := rb) (rb := rb11) (r := none)
          henv (by omega) (by omega) (by omega)
          (by unfold parStackNeed at hstkNeed; rw [hxsLen]; omega) (by omega) hLoLen hsp16 h11sp
          (by rw [hxsLen]; exact h11x19) h11x20 h11x21
          (by rw [hxsLen]; exact h11x22) (by rw [hxsLen]; exact h11x23))
        mt_splitl []; · mt_exact hPCode
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hA]; · mt_exact hA
        mt_splitl [hT]; · mt_exact hT
        mt_splitl [hStkLo]; · rw [h11sp]; mt_exact hStkLo
        mt_splitl [hFr]; · mt_exact hFr
        mt_intro %rbE %hcsE hR hEx hAF hTmpF hStk' hFr'
        rw [h11sp]
        mt_cases hStk' as ⟨%stk', ⟨%hstk'Len, hStk'⟩⟩
        mt_cases hFr' as ⟨%fr, ⟨%hfrLen, hFr'⟩⟩
        mt_specialize hK with %rbE
        mt_apply (entails_cut_pure hcsE)
        mt_intro hP
        mt_specialize hK with hP hSp hTp hSas hSm hR hEx hAF
        rw [hxsLen]
        mt_specialize hK with hTmpF
        mt_apply hK
        mt_apply (hReassem stk' fr hstk'Len hfrLen)
        mt_splitl [hStk']; · mt_exact hStk'
        mt_exact hFr'
      · have hcc64 : AsmCore.ConditionHolds .CC rb11.pstate = false := by
          rw [h11ps]
          simp only [AsmCore.ConditionHolds, AtomSep.subPState_c, BitVec.le_def,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
          simp [show 64 ≤ n by omega]
        have hev14 := evalPureWord_bCond_false (pc := env.parSortPc + BitVec.ofNat 64 (4 * 14))
          (pc' := env.parSortPc + 0x3c#64) (rb := rb11)
          (by decide : Arm64.decode 0x540005a3#32 = some (.bCond .CC 0xb4#64))
          hcc64 (bv_add_eq (a := 0x38#64) (b := 4#64) (c := 0x3c#64) rfl)
        pm_pure hPCode hEr hR 14 hev14
        have hev15 := evalPureWord_mov32 (BitVec.ofNat 64 depth)
          (pc := env.parSortPc + BitVec.ofNat 64 (4 * 15)) (pc' := env.parSortPc + 0x40#64) (rb := rb11)
          (by decide : Arm64.decode 0x2a0303f9#32 = some (.logicalShift .W32 .ORR .x25 .xzr .x3 .LSL 0))
          (by reg_proj [h11x3])
          (by rw [truncate32_ofNat64 (by omega : depth < 2 ^ 32), zeroExtend64_ofNat32 (by omega)])
          (bv_add_eq (a := 0x3c#64) (b := 4#64) (c := 0x40#64) rfl)
        pm_pure hPCode hEr hR 15 hev15
        let rb15 := rb11.writeReg64 .x25 (BitVec.ofNat 64 depth)
        let flD := AtomSep.subPState (BitVec.ofNat 32 depth) 3#32
        have hev16 : evalPureWord? (env.parSortPc + BitVec.ofNat 64 (4 * 16)) 0x71000c7f#32 rb15 =
            some (env.parSortPc + 0x44#64, rb15.setPState flD) := by
          have h := evalPureWord_subsImm32_xzr (BitVec.ofNat 32 depth)
            (pc := env.parSortPc + BitVec.ofNat 64 (4 * 16)) (pc' := env.parSortPc + 0x44#64) (rb := rb15)
            (by decide : Arm64.decode 0x71000c7f#32 = some (.addSubImm .W32 .SUBS .xzr .x3 3#12 false))
            (by rw [show rb15.readReg64 .x3 = BitVec.ofNat 64 depth by reg_proj [rb15, h11x3],
                    truncate32_ofNat64 (by omega : depth < 2 ^ 32)])
            (bv_add_eq (a := 0x40#64) (b := 4#64) (c := 0x44#64) rfl)
          exact h
        pm_pure hPCode hEr hR 16 hev16
        let rb16 := rb15.setPState flD
        have h16sp : rb16.sp = sp' := by reg_proj [rb16, rb15, h11sp, sp']
        by_cases hdLt4 : depth < 4
        · have hnotHi : AsmCore.ConditionHolds .HI rb16.pstate = false := by
            rw [show rb16.pstate = flD by reg_proj [rb16]]
            have hc : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 := by omega
            rcases hc with rfl | rfl | rfl | rfl <;> decide
          have hev17 := evalPureWord_bCond_false (pc := env.parSortPc + BitVec.ofNat 64 (4 * 17))
            (pc' := env.parSortPc + 0x48#64) (rb := rb16)
            (by decide : Arm64.decode 0x54000548#32 = some (.bCond .HI 0xa8#64))
            hnotHi (bv_add_eq (a := 0x44#64) (b := 4#64) (c := 0x48#64) rfl)
          pm_pure hPCode hEr hR 17 hev17
          have htakeLen : (xs.take mid).length = mid := by simp [List.length_take, hxsLen]; omega
          have htakeTmpLen : (tmpOld.take mid).length = mid := by simp [List.length_take, htmpLen]; omega
          have hdropLen : (xs.drop mid).length = n - mid := by simp [List.length_drop, hxsLen]
          have hdropTmpLen : (tmpOld.drop mid).length = n - mid := by simp [List.length_drop, htmpLen]
          have hslotLBound : slot + 1 + slotCount (depth + 1) ≤ 15 := by
            have := slotCount_par_eq hdLt4; omega
          have hslotRBound : slot + 2 ^ (3 - depth) + slotCount (depth + 1) ≤ 15 := by
            have := slotCount_par_eq hdLt4; have := slotCount_succ_add_one hdLt4; omega
          have hChildStk : parStackNeed mid (depth + 1) ≤ 8176 := by
            unfold parStackNeed
            have h1 : sortStackNeed mid ≤ sortStackNeed 8192 := sortStackNeed_le_of_le (by omega)
            rw [sortStackNeed_8192] at h1; omega
          have hRightStk : parStackNeed (n - mid) (depth + 1) ≤ stkCap' := by
            unfold parStackNeed at hstkNeed ⊢
            have h1 : sortStackNeed (n - mid) ≤ sortStackNeed n := sortStackNeed_le_of_le (by omega)
            omega
          mt_apply (par_mergesort_par_branch rt (a := a) (tmp := tmp) (xs := xs) (tmpOld := tmpOld)
            (depth := depth) (slot := slot) (stkCap := stkCap') (stkBytes := stkBytes.take stkCap')
            (origRb := rb) (rb := rb16) (r := none) (tp := tp) (sas := sas) (sm := sm)
            henv (by omega) (by omega) hdLt4 hslotBound (by omega) (by omega) hLoLen hsp16 h16sp
            (by reg_proj [rb16, rb15, h11x4])
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x19])
            (by reg_proj [rb16, rb15, h11x20])
            (by reg_proj [rb16, rb15, h11x21])
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x22])
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x23])
            (by reg_proj [rb16, rb15])
            (fun childTid rbCall stkSub hsubLen hsubSp16 hx0' hx1' hx2' hx3' hx4' => by
              rw [hxsLen] at hx2' ⊢
              exact ih mid (by omega) (by omega) childTid a tmp (xs.take mid) (tmpOld.take mid)
                (depth + 1) (slot + 1) 8176 stkSub rbCall tp {} sm
                htakeLen htakeTmpLen (by omega) hslotLBound hChildStk (by decide) hsubLen
                hsubSp16 hx0' hx1' hx2' hx3' hx4')
            (fun rbCall hspCall hx0' hx1' hx2' hx3' hx4' => by
              rw [hxsLen] at hx0' hx1' hx2' ⊢
              exact ih (n - mid) (by omega) (by omega) tid
                (a + BitVec.ofNat 64 (8 * mid)) (tmp + BitVec.ofNat 64 (8 * mid))
                (xs.drop mid) (tmpOld.drop mid) (depth + 1) (slot + 2 ^ (3 - depth))
                stkCap' (stkBytes.take stkCap') rbCall tp sas sm
                hdropLen hdropTmpLen (by omega) hslotRBound hRightStk (by omega) hLoLen
                (by rw [hspCall, h16sp]; exact hsp'16) hx0' hx1' hx2' hx3' hx4'))
          mt_splitl []; · mt_exact hAllCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hSp]; · mt_exact hSp
          mt_splitl [hTp]; · mt_exact hTp
          mt_splitl [hSas]; · mt_exact hSas
          mt_splitl [hSm]; · mt_exact hSm
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_splitl [hA]; · mt_exact hA
          mt_splitl [hT]; · mt_exact hT
          mt_splitl [hSlots]; · mt_exact hSlots
          mt_splitl [hStkLo]; · rw [h16sp]; mt_exact hStkLo
          mt_splitl [hFr]; · mt_exact hFr
          mt_intro %rbE %hcsE hSpE hTp hSas hSm hR hEx hAF hTmpF hStk' hFr'
          rw [h16sp]
          mt_cases hStk' as ⟨%stk', ⟨%hstk'Len, hStk'⟩⟩
          mt_cases hFr' as ⟨%fr, ⟨%hfrLen, hFr'⟩⟩
          mt_specialize hK with %rbE
          mt_apply (entails_cut_pure hcsE)
          mt_intro hP
          mt_specialize hK with hP hSpE hTp hSas hSm hR hEx hAF
          rw [hxsLen]
          mt_specialize hK with hTmpF
          mt_apply hK
          mt_apply (hReassem stk' fr hstk'Len hfrLen)
          mt_splitl [hStk']; · mt_exact hStk'
          mt_exact hFr'
        · have hdEq4 : depth = 4 := by omega
          have hHi : AsmCore.ConditionHolds .HI rb16.pstate = true := by
            rw [show rb16.pstate = flD by reg_proj [rb16]]
            dsimp only [flD]; subst hdEq4; decide
          have hev17 := evalPureWord_bCond_true (pc := env.parSortPc + BitVec.ofNat 64 (4 * 17))
            (tgt := env.parSortPc + 0xec#64) (rb := rb16)
            (by decide : Arm64.decode 0x54000548#32 = some (.bCond .HI 0xa8#64))
            hHi (bv_add_eq (a := 0x44#64) (b := 0xa8#64) (c := 0xec#64) rfl)
          pm_pure hPCode hEr hR 17 hev17
          mt_apply (par_mergesort_seq_branch rt (a := a) (tmp := tmp) (xs := xs) (tmpOld := tmpOld)
            (stkCap := stkCap') (stkBytes := stkBytes.take stkCap')
            (origRb := rb) (rb := rb16) (r := none)
            henv (by omega) (by omega) (by omega)
            (by unfold parStackNeed at hstkNeed; rw [hxsLen]; omega) (by omega) hLoLen hsp16 h16sp
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x19])
            (by reg_proj [rb16, rb15, h11x20])
            (by reg_proj [rb16, rb15, h11x21])
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x22])
            (by rw [hxsLen]; reg_proj [rb16, rb15, h11x23]))
          mt_splitl []; · mt_exact hPCode
          mt_splitl []; · mt_exact hRt
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_splitl [hA]; · mt_exact hA
          mt_splitl [hT]; · mt_exact hT
          mt_splitl [hStkLo]; · rw [h16sp]; mt_exact hStkLo
          mt_splitl [hFr]; · mt_exact hFr
          mt_intro %rbE %hcsE hR hEx hAF hTmpF hStk' hFr'
          rw [h16sp]
          mt_cases hStk' as ⟨%stk', ⟨%hstk'Len, hStk'⟩⟩
          mt_cases hFr' as ⟨%fr, ⟨%hfrLen, hFr'⟩⟩
          mt_specialize hK with %rbE
          mt_apply (entails_cut_pure hcsE)
          mt_intro hP
          mt_specialize hK with hP hSp hTp hSas hSm hR hEx hAF
          rw [hxsLen]
          mt_specialize hK with hTmpF
          mt_apply hK
          mt_apply (hReassem stk' fr hstk'Len hfrLen)
          mt_splitl [hStk']; · mt_exact hStk'
          mt_exact hFr'

/-- Placement-generic, runtime-parametric `MtWpUnified` specification for
    `par_mergesort(a, tmp, n, depth, slot)`. -/
public theorem par_mergesort_spec {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {env : ParMergesortEnv}
    {a tmp : BitVec 64} {xs tmpOld : List (BitVec 64)}
    {depth slot stkCap : Nat} {stkBytes : List (BitVec 8)}
    {rb : MachineRegs} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (henv : env.Valid addrs) (hnMax : xs.length ≤ 8192) (htmp : tmpOld.length = xs.length)
    (hdLe : depth ≤ 4) (hslotBound : slot + slotCount depth ≤ 15)
    (hstkNeed : parStackNeed xs.length depth ≤ stkCap) (hstkCap : stkCap < 2 ^ 64)
    (hstkLen : stkBytes.length = stkCap) (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = tmp) (hx2 : rb.x2 = BitVec.ofNat 64 xs.length)
    (hx3 : rb.x3 = BitVec.ofNat 64 depth) (hx4 : rb.x4 = BitVec.ofNat 64 slot) :
    iprop(ParMergesortCode rt env ∗ erasedTrace ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          tpidrOwnAt tid .discard tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
          slotBundle env.gWgs env.gArgs env.gStacks slot (slotCount depth) ∗
          ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            (singleThread (.own 1) ∨ multiThreaded) -∗
            tpidrOwnAt tid .discard tp -∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
            ownMtFrag (atTid tid (fragSigMask sm)) -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToU64s a (.own 1) (sortU64 xs) -∗
            (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
            (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗
              ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
            wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ env.parSortPc :=
  par_mergesort_aux rt henv xs.length hnMax tid a tmp xs tmpOld depth slot stkCap stkBytes rb
    tp sas sm rfl htmp hdLe hslotBound hstkNeed hstkCap hstkLen hsp16 hx0 hx1 hx2 hx3 hx4

end CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
