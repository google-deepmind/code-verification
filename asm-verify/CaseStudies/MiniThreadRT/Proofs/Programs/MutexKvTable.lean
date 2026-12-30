/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvGhost

import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! # `mutex_kv` Open-Addressing Table Functions (`kv_inc_locked`, `kv_get_locked`)

Parametric Iris-ARM64 separation-logic specifications for:
- `kv_inc_locked(uint64_t key)` at `0x101034c` (28 insns),
- `kv_get_locked(uint64_t key)` at `0x10103bc` (20 insns).

Both specs operate on the abstract `ptsToKv gKvAddr dq t` predicate from `MutexKvGhost`
and have zero dependence on `Proofs.Runtime.Impl`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Iris Iris.BI AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open AsmCore AsmCore.Process Arm64 Arm64.Process
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Pure Arithmetic & Instruction Evaluation Helpers -/

private theorem umaddl_slot_addr (idx : Nat) (hidx : idx < 32768) :
    gKvAddr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 (24#64 : BitVec 64)) =
      gKvAddr + BitVec.ofNat 64 (24 * idx) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 32 (24#64 : BitVec 64)) = 24#64 := by decide
  rw [h1, h2]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 by decide,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 24 < 2 ^ 64),
    Nat.mul_comm]

private theorem reg_and_umaddl_inc (rb : MachineRegs) (idx : Nat) (hidx : idx < 32768)
    (hx9 : rb.x9 = 24#64) (hx10 : rb.x10 = gKvAddr)
    (hx11 : rb.x11 &&& 0x7fff#64 = BitVec.ofNat 64 idx) :
    (rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).writeReg64 .x11
      ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg64 .x10 +
        ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x12).zeroExtend 64 *
        ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x9).zeroExtend 64) =
      { rb with x12 := BitVec.ofNat 64 idx, x11 := gKvAddr + BitVec.ofNat 64 (24 * idx) } := by
  have h1 : rb.readReg64 .x11 &&& 0x7fff#64 = BitVec.ofNat 64 idx := hx11
  rw [h1]
  have h2 : (rb.writeReg64 .x12 (BitVec.ofNat 64 idx)).readReg64 .x10 = gKvAddr := hx10
  have h3 : (rb.writeReg64 .x12 (BitVec.ofNat 64 idx)).readReg32 .x12 = (BitVec.ofNat 64 idx).truncate 32 := rfl
  have h4 : (rb.writeReg64 .x12 (BitVec.ofNat 64 idx)).readReg32 .x9 = (24#64 : BitVec 64).truncate 32 := by
    change rb.x9.truncate 32 = _; rw [hx9]
  rw [h2, h3, h4, umaddl_slot_addr idx hidx]; rfl

private theorem reg_and_umaddl_get (rb : MachineRegs) (idx : Nat) (hidx : idx < 32768)
    (hx9 : rb.x9 = 24#64) (hx10 : rb.x10 = gKvAddr)
    (hx11 : rb.x11 &&& 0x7fff#64 = BitVec.ofNat 64 idx) :
    (rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).writeReg64 .x12
      ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg64 .x10 +
        ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x11).zeroExtend 64 *
        ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x9).zeroExtend 64) =
      { rb with x11 := BitVec.ofNat 64 idx, x12 := gKvAddr + BitVec.ofNat 64 (24 * idx) } := by
  have h1 : rb.readReg64 .x11 &&& 0x7fff#64 = BitVec.ofNat 64 idx := hx11
  rw [h1]
  have h2 : (rb.writeReg64 .x11 (BitVec.ofNat 64 idx)).readReg64 .x10 = gKvAddr := hx10
  have h3 : (rb.writeReg64 .x11 (BitVec.ofNat 64 idx)).readReg32 .x11 = (BitVec.ofNat 64 idx).truncate 32 := rfl
  have h4 : (rb.writeReg64 .x11 (BitVec.ofNat 64 idx)).readReg32 .x9 = (24#64 : BitVec 64).truncate 32 := by
    change rb.x9.truncate 32 = _; rw [hx9]
  rw [h2, h3, h4, umaddl_slot_addr idx hidx]; rfl

private theorem sub_one_nz {fuel : Nat} (hf_pos : 0 < fuel) (hf_le : fuel + 1 ≤ 32768) :
    BitVec.ofNat 64 (fuel + 1) - 1#64 = BitVec.ofNat 64 fuel ∧
    (BitVec.ofNat 64 (fuel + 1) != 1#64) = true := by
  have heq : BitVec.ofNat 64 (fuel + 1) - 1#64 = BitVec.ofNat 64 fuel := by
    rw [BitVec.ofNat_add]; bv_omega
  refine ⟨heq, bne_iff_ne.mpr fun h => ?_⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide,
    Nat.mod_eq_of_lt (by omega : fuel + 1 < 2 ^ 64)] at this
  omega

private theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode word = some inst) (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc word rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem kvInc_eq_aux (t : KvTable) (k : BitVec 64) :
    kvInc t k = kvIncAux kvCap_pos t k (kvHash k) 0 32768 := by
  have hm : kvHash k % kvCap = kvHash k := kvHash_mod_kvCap k
  unfold kvInc kvIncN
  rw [hm]; rfl

private theorem kvGet_eq_aux (t : KvTable) (k : BitVec 64) :
    kvGet t k = kvGetAux kvCap_pos t k (kvHash k) 0 32768 := by
  have hm : kvHash k % kvCap = kvHash k := kvHash_mod_kvCap k
  unfold kvGet kvGetN
  rw [hm]; rfl

/-! ### Clean single-instruction evaluators -/

private theorem ev_mov_w8_79b1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x528f3628#32 rb = some (pc + 4#64, rb.writeReg64 .x8 0x79b1#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x8 0x79b1#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_mov_w9_24 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800309#32 rb = some (pc + 4#64, rb.writeReg64 .x9 24#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x9 24#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) (by decide) (by rfl)

private theorem ev_adr_x10_inc (rb : MachineRegs) :
    evalPureWord? 0x1010358#64 0x1008174a#32 rb = some (0x101035c#64, rb.writeReg64 .x10 gKvAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x10 (gKvAddr - 0x1010358#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKvAddr])

private theorem ev_adr_x10_get (rb : MachineRegs) :
    evalPureWord? 0x10103c8#64 0x100813ca#32 rb = some (0x10103cc#64, rb.writeReg64 .x10 gKvAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x10 (gKvAddr - 0x10103c8#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKvAddr])

private theorem ev_mul_x11_x0_x8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9b087c0b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x0 * rb.readReg64 .x8)) :=
  evalPureWord?_of_dec (inst := .dataProc3 .W64 .MADD .x11 .x0 .x8 .xzr) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure,
      MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_w8_32768 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52900008#32 rb = some (pc + 4#64, rb.writeReg64 .x8 32768#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x8 0x8000#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_mov_w8_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800028#32 rb = some (pc + 4#64, rb.writeReg64 .x8 1#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x8 1#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_mov_x0_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) :=
  evalPureWord?_of_dec (inst := .ret .x30) (by decide) (by decide) (by rfl)

private theorem ev_and_x12_x11 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9240396c#32 rb =
      some (pc + 4#64, rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)) :=
  evalPureWord?_of_dec (inst := .logicalImm .W64 .AND .x12 .x11 0x7fff#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_and_x11_x11 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9240396b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)) :=
  evalPureWord?_of_dec (inst := .logicalImm .W64 .AND .x11 .x11 0x7fff#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_umaddl_x11_w12_w9_x10 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9ba9298b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11
        (rb.readReg64 .x10 +
          (rb.readReg32 .x12).zeroExtend 64 * (rb.readReg32 .x9).zeroExtend 64)) :=
  evalPureWord?_of_dec (inst := .dataProc3 .W64 .UMADDL .x11 .x12 .x9 .x10) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure,
      MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg64, MachineRegs.readReg32])

private theorem ev_umaddl_x12_w11_w9_x10 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9ba9296c#32 rb =
      some (pc + 4#64, rb.writeReg64 .x12
        (rb.readReg64 .x10 +
          (rb.readReg32 .x11).zeroExtend 64 * (rb.readReg32 .x9).zeroExtend 64)) :=
  evalPureWord?_of_dec (inst := .dataProc3 .W64 .UMADDL .x12 .x11 .x9 .x10) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure,
      MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg64, MachineRegs.readReg32])

private theorem ev_cmp_x13_x0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb0001bf#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x13) (~~~(rb.readReg64 .x0)) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .SUBS .xzr .x13 .x0 .LSL 0) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, shiftVal, shift64,
        MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_subs_x8_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf1000508#32 rb =
      some (pc + 4#64, { rb.writeReg64 .x8 (rb.readReg64 .x8 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x8) (~~~1#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .x8 .x8 1#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      rfl)

private theorem ev_add_x8_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000508#32 rb =
      some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x8 + 1#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x8 .x8 1#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_add_x11_x12_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100058b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x12 + 1#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x11 .x12 1#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_add_x11_x11_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100056b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x11 + 1#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x11 .x11 1#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_cbz_x13_inc_taken (rb : MachineRegs) (h0 : rb.readReg64 .x13 = 0#64) :
    evalPureWord? 0x1010370#64 0xb400016d#32 rb = some (0x101039c#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x2c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h0])

private theorem ev_cbz_x13_inc_notTaken (rb : MachineRegs) (h1 : rb.readReg64 .x13 = 1#64) :
    evalPureWord? 0x1010370#64 0xb400016d#32 rb = some (0x1010374#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x2c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h1])

private theorem ev_cbz_x13_get_taken (rb : MachineRegs) (h0 : rb.readReg64 .x13 = 0#64) :
    evalPureWord? 0x10103e0#64 0xb40000ed#32 rb = some (0x10103fc#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x1c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h0])

private theorem ev_cbz_x13_get_notTaken (rb : MachineRegs) (h1 : rb.readReg64 .x13 = 1#64) :
    evalPureWord? 0x10103e0#64 0xb40000ed#32 rb = some (0x10103e4#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x1c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h1])

/-! ## 2. `kv_inc_locked` (`0x101034c`, 28 insns) -/

private theorem kv_inc_locked_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {t t' : KvTable} {k : BitVec 64} {rb0 : MachineRegs} :
    ∀ (fuel probe : Nat) (rb : MachineRegs) (r : ExclRes),
      fuel ≤ 32768 →
      kvIncAux kvCap_pos t k (kvHash k) probe fuel = some t' →
      rb.x0 = k →
      rb.x8 = BitVec.ofNat 64 fuel →
      rb.x9 = 24#64 →
      rb.x10 = gKvAddr →
      (rb.x11 &&& 0x7fff#64) = BitVec.ofNat 64 (kvProbeIdx kvCap_pos (kvHash k) probe).val →
      PreservesCalleeRegs rb0 rb →
      rb.x30 = rb0.x30 →
      iprop(codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToKv gKvAddr (.own 1) t ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ptsToKv gKvAddr (.own 1) t' -∗
              wpStop Program.pureMem stop tid E rb0.x30)) ⊢
        wpStop Program.pureMem stop tid E 0x1010364#64 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hinc; simp [kvIncAux] at hinc
  | succ fuel ih =>
    intro probe rb r hf_le hinc hx0 hx8 hx9 hx10 hx11 hcal hx30
    let idx := kvProbeIdx kvCap_pos (kvHash k) probe
    let slotAddr := gKvAddr + BitVec.ofNat 64 (24 * idx.val)
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hEx, ⟨hKv, hPost⟩⟩⟩⟩⟩
    -- +0x18 (6): `and x12, x11, #0x7fff`; +0x1c (7): `umaddl x11, w12, w9, x10`
    mt_step using (ev_and_x12_x11 _ _)
    mt_step using (ev_umaddl_x11_w12_w9_x10 _ _)
    let rb7 := { rb with x12 := BitVec.ofNat 64 idx.val, x11 := slotAddr }
    have hrb7 :
        ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).writeReg64 .x11
          ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg64 .x10 +
            ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x12).zeroExtend 64 *
            ((rb.writeReg64 .x12 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x9).zeroExtend 64)) = rb7 :=
      reg_and_umaddl_inc rb idx.val idx.isLt hx9 hx10 hx11
    mt_apply (entails_cut (entails_of_eq (congrArg (regsOwnAt (Extra := Extra) tid) hrb7)))
    mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
    -- Focus slot `idx` from `ptsToKv`
    mt_apply (entails_cut (ptsToKv_focus_update gKvAddr (.own 1) t idx))
    mt_splitl [hKv]; (focus mt_exact hKv); mt_intro ⟨hSlot, hPut⟩
    have hc8 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x101036c#64 0xf940096d#32 :=
      codeWords_lookup 8 rfl (by decide)
    cases hslot : t idx with
    | none =>
      have hslot' : t (kvProbeIdx kvCap_pos (kvHash k) probe) = none := hslot
      simp only [kvIncAux, hslot', Option.elim_none, Option.some.injEq] at hinc
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) none ⊢
          iprop(∃ k0 v0 : BitVec 64, ptsTo64 slotAddr (.own 1) k0 ∗ ptsTo64 (slotAddr + 8#64) (.own 1) v0 ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 0#64) := by
        rw [ptsToKvSlot_none]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨%k0, ⟨%v0, ⟨hK, ⟨hV, hU⟩⟩⟩⟩
      -- +0x20 (8): `ldr x13, [x11, #0x10]` -> 0
      mt_apply (wpStop_ldr64_offset (pc := 0x101036c#64) (ea := slotAddr + 16#64) (off := 16#64)
        (word := 0xf940096d#32) (v := 0#64) (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb7)
        (by decide) (by decide) (by intro h; cases h) (by simp [rb7, MachineRegs.readReg64, MachineRegs.readGpr]))
      mt_splitl []; (focus (mt_apply hc8; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU]; (focus mt_exact hU)
      mt_intro hRegs hU
      -- +0x24 (9): `cbz x13, 0x101039c` (taken); +0x50 (20): `mov w8, #1`
      mt_step using (ev_cbz_x13_inc_taken _ (by reg_proj []))
      mt_step using (ev_mov_w8_1 _ _)
      let rbEnd := (rb7.writeReg64 .x13 0#64).writeReg64 .x8 1#64
      -- +0x54 (21): `stp x0, x8, [x11]`
      have hc21 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x10103a0#64 0xa9002160#32 :=
        codeWords_lookup 21 rfl (by decide)
      mt_apply (wpStop_stp64_offset (pc := 0x10103a0#64) (ea := slotAddr) (off := 0#64)
        (word := 0xa9002160#32) (old1 := k0) (old2 := v0) (rn := .x11) (rt1 := .x0) (rt2 := .x8) (rb := rbEnd) (r := r)
        (by decide) (by decide) (by intro h; cases h)
        (by reg_proj [rbEnd, rb7, BitVec.add_zero]))
      mt_splitl []; (focus (mt_apply hc21; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hEx]; (focus mt_exact hEx)
      mt_splitl [hK]; (focus mt_exact hK)
      mt_splitl [hV]; (focus mt_exact hV)
      mt_intro hRegs hEx hK hV
      -- +0x58 (22): `str x8, [x11, #0x10]`
      have hc22 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x10103a4#64 0xf9000968#32 :=
        codeWords_lookup 22 rfl (by decide)
      mt_apply (wpStop_str64_offset (pc := 0x10103a4#64) (ea := slotAddr + 16#64) (off := 16#64)
        (word := 0xf9000968#32) (old := 0#64) (rn := .x11) (rt := .x8) (rb := rbEnd) (r := none)
        (by decide) (by decide) (by intro h; cases h)
        (by reg_proj [rbEnd, rb7]))
      mt_splitl []; (focus (mt_apply hc22; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hEx]; (focus mt_exact hEx)
      mt_splitl [hU]; (focus mt_exact hU)
      mt_intro hRegs hEx hU
      -- +0x5c (23): `ret`
      mt_step using (ev_ret _ _)
      have hPackSlot : iprop(ptsTo64 (Extra := Extra) slotAddr (.own 1)
          (rbEnd.readReg64 .x0) ∗ ptsTo64 (slotAddr + 8#64) (.own 1) (rbEnd.readReg64 .x8) ∗
          ptsTo64 (slotAddr + 16#64) (.own 1) (rbEnd.readReg64 .x8)) ⊢
          ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (some (k, 1)) := by
        have hrx0 : rbEnd.readReg64 .x0 = k := by reg_proj [rbEnd, rb7, hx0]
        have hrx8 : rbEnd.readReg64 .x8 = 1#64 := by reg_proj [rbEnd]
        rw [hrx0, hrx8, ptsToKvSlot_some]
      mt_apply (entails_cut hPackSlot); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlot'
      mt_specialize hPut with %(some (k, 1)) hSlot'
      have hcalEnd : PreservesCalleeRegs rb0 rbEnd :=
        hcal.trans (by reg_proj [PreservesCalleeRegs, rbEnd, rb7])
      have hretPc : rbEnd.readReg64 .x30 = rb0.x30 := by reg_proj [rbEnd, rb7, hx30]
      rw [hretPc]
      have hteq : kvSet t idx (some (k, 1)) = t' := hinc
      rw [hteq] at *
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hcalEnd))
      mt_splitl []; (focus mt_frame); mt_intro hP
      mt_specialize hPost with %rbEnd hP hRegs hEx hPut
      mt_exact hPost
    | some p =>
      rcases p with ⟨k', c⟩
      have hslot' : t (kvProbeIdx kvCap_pos (kvHash k) probe) = some (k', c) := hslot
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (some (k', c)) ⊢
          iprop(ptsTo64 slotAddr (.own 1) k' ∗ ptsTo64 (slotAddr + 8#64) (.own 1) (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 1#64) := by
        rw [ptsToKvSlot_some]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨hK, ⟨hV, hU⟩⟩
      -- +0x20 (8): `ldr x13, [x11, #0x10]` -> 1
      mt_apply (wpStop_ldr64_offset (pc := 0x101036c#64) (ea := slotAddr + 16#64) (off := 16#64)
        (word := 0xf940096d#32) (v := 1#64) (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb7)
        (by decide) (by decide) (by intro h; cases h) (by simp [rb7, MachineRegs.readReg64, MachineRegs.readGpr]))
      mt_splitl []; (focus (mt_apply hc8; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU]; (focus mt_exact hU)
      mt_intro hRegs hU
      -- +0x24 (9): `cbz x13, 0x101039c` (not taken)
      mt_step using (ev_cbz_x13_inc_notTaken _ (by reg_proj []))
      -- +0x28 (10): `ldr x13, [x11]` -> k'
      let rb9 := rb7.writeReg64 .x13 1#64
      have hc10 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x1010374#64 0xf940016d#32 :=
        codeWords_lookup 10 rfl (by decide)
      mt_apply (wpStop_ldr64_offset (pc := 0x1010374#64) (ea := slotAddr) (off := 0#64)
        (word := 0xf940016d#32) (v := k') (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb9)
        (by decide) (by decide) (by intro h; cases h)
        (by reg_proj [rb9, rb7, BitVec.add_zero]))
      mt_splitl []; (focus (mt_apply hc10; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hK]; (focus mt_exact hK)
      mt_intro hRegs hK
      -- +0x2c (11): `cmp x13, x0`
      mt_step using (ev_cmp_x13_x0 _ _)
      let rb10 := rb9.writeReg64 .x13 k'
      let rb11 := { rb10 with pstate := (AsmCore.AddWithCarry64 k' k true).2 }
      have hrb11Eq : { rb10 with pstate := (AsmCore.AddWithCarry64 (rb10.readReg64 .x13) (~~~(rb10.readReg64 .x0)) true).2 } =
          { rb10 with pstate := (AsmCore.AddWithCarry64 k' (~~~k) true).2 } := by
        have h13 : rb10.readReg64 .x13 = k' := by reg_proj [rb10]
        have h0 : rb10.readReg64 .x0 = k := by reg_proj [rb10, rb9, rb7, hx0]
        rw [h13, h0]
      let rb11' := { rb10 with pstate := (AsmCore.AddWithCarry64 k' (~~~k) true).2 }
      mt_apply (entails_cut (entails_of_eq (congrArg (regsOwnAt (Extra := Extra) tid) hrb11Eq)))
      mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
      by_cases hkk : k' = k
      · -- Key hit!
        subst hkk
        simp only [kvIncAux, hslot', Option.elim_some, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hinc
        -- +0x30 (12): `b.eq 0x10103ac` (taken)
        have he12 : evalPureWord? 0x101037c#64 0x54000180#32 rb11' = some (0x10103ac#64, rb11') :=
          evalPureWord?_of_dec (inst := .bCond .EQ 0x30#64) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, rb11'])
        mt_step using he12
        -- +0x60 (24): `ldr x8, [x11, #0x8]` -> BitVec.ofNat 64 c
        have hc24 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x10103ac#64 0xf9400568#32 :=
          codeWords_lookup 24 rfl (by decide)
        mt_apply (wpStop_ldr64_offset (pc := 0x10103ac#64) (ea := slotAddr + 8#64) (off := 8#64)
          (word := 0xf9400568#32) (v := BitVec.ofNat 64 c) (rn := .x11) (rt := .x8) (dq := .own 1) (rb := rb11')
          (by decide) (by decide) (by intro h; cases h)
          (by reg_proj [rb11', rb10, rb9, rb7]))
        mt_splitl []; (focus (mt_apply hc24; mt_exact hCode))
        mt_splitl []; (focus mt_exact hEr)
        mt_splitl [hRegs]; (focus mt_exact hRegs)
        mt_splitl [hV]; (focus mt_exact hV)
        mt_intro hRegs hV
        -- +0x64 (25): `add x8, x8, #1`
        mt_step using (ev_add_x8_1 _ _)
        let rb25 := (rb11'.writeReg64 .x8 (BitVec.ofNat 64 c)).writeReg64 .x8 (BitVec.ofNat 64 (c + 1))
        have hrb25Eq : ((rb11'.writeReg64 .x8 (BitVec.ofNat 64 c)).writeReg64 .x8
            ((rb11'.writeReg64 .x8 (BitVec.ofNat 64 c)).readReg64 .x8 + 1#64)) = rb25 := by
          dsimp only [rb25]; congr 1; reg_proj [BitVec.ofNat_add]
        mt_apply (entails_cut (entails_of_eq (congrArg (regsOwnAt (Extra := Extra) tid) hrb25Eq)))
        mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
        -- +0x68 (26): `str x8, [x11, #0x8]`
        have hc26 : codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ⊢ codeWord 0x10103b4#64 0xf9000568#32 :=
          codeWords_lookup 26 rfl (by decide)
        mt_apply (wpStop_str64_offset (pc := 0x10103b4#64) (ea := slotAddr + 8#64) (off := 8#64)
          (word := 0xf9000568#32) (old := BitVec.ofNat 64 c) (rn := .x11) (rt := .x8) (rb := rb25) (r := r)
          (by decide) (by decide) (by intro h; cases h)
          (by reg_proj [rb25, rb11', rb10, rb9, rb7]))
        mt_splitl []; (focus (mt_apply hc26; mt_exact hCode))
        mt_splitl []; (focus mt_exact hEr)
        mt_splitl [hRegs]; (focus mt_exact hRegs)
        mt_splitl [hEx]; (focus mt_exact hEx)
        mt_splitl [hV]; (focus mt_exact hV)
        mt_intro hRegs hEx hV
        -- +0x6c (27): `ret`
        mt_step using (ev_ret _ _)
        have hPackSlot : iprop(ptsTo64 (Extra := Extra) slotAddr (.own 1) k' ∗
            ptsTo64 (slotAddr + 8#64) (.own 1) (rb25.readReg64 .x8) ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 1#64) ⊢
            ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (some (k', c + 1)) := by
          have hrx8 : rb25.readReg64 .x8 = BitVec.ofNat 64 (c + 1) := by reg_proj [rb25]
          rw [hrx8, ptsToKvSlot_some]
        mt_apply (entails_cut hPackSlot); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlot'
        mt_specialize hPut with %(some (k', c + 1)) hSlot'
        have hcalEnd : PreservesCalleeRegs rb0 rb25 :=
          hcal.trans (by reg_proj [PreservesCalleeRegs, rb25, rb11', rb10, rb9, rb7])
        have hretPc : rb25.readReg64 .x30 = rb0.x30 := by reg_proj [rb25, rb11', rb10, rb9, rb7, hx30]
        rw [hretPc]
        have hteq : kvSet t idx (some (k', c + 1)) = t' := hinc
        rw [hteq] at *
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hcalEnd))
        mt_splitl []; (focus mt_frame); mt_intro hP
        mt_specialize hPost with %rb25 hP hRegs hEx hPut
        mt_exact hPost
      · -- Key mismatch -> probe next slot!
        have hbeqF : (k' == k) = false := beq_eq_false_iff_ne.mpr hkk
        simp only [kvIncAux, hslot', Option.elim_some, hbeqF, Bool.false_eq_true, ↓reduceIte] at hinc
        have hfuel_pos : 0 < fuel := by
          cases fuel with
          | zero => simp [kvIncAux] at hinc
          | succ _ => omega
        have hPackOld : iprop(ptsTo64 (Extra := Extra) slotAddr (.own 1) k' ∗
            ptsTo64 (slotAddr + 8#64) (.own 1) (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 1#64) ⊢
            ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (t idx) := by
          rw [hslot, ptsToKvSlot_some]
        mt_apply (entails_cut hPackOld); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlotOld
        mt_specialize hPut with %(t idx) hSlotOld
        have hKvEq : kvSet t idx (t idx) = t := funext fun j => by by_cases hj : j = idx <;> simp [kvSet, hj]
        rw [hKvEq] at *
        -- +0x30 (12): `b.eq` not taken
        have he12 : evalPureWord? 0x101037c#64 0x54000180#32 rb11' = some (0x1010380#64, rb11') :=
          evalPureWord?_of_dec (inst := .bCond .EQ 0x30#64) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, rb11', hbeqF])
        mt_step using he12
        -- +0x34 (13): `subs x8, x8, #1`; +0x38 (14): `add x11, x12, #1`
        obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz hfuel_pos hf_le
        let rb13 := { rb11'.writeReg64 .x8 (BitVec.ofNat 64 fuel) with
          pstate := (AsmCore.AddWithCarry64 (BitVec.ofNat 64 (fuel + 1)) (~~~1#64) true).2 }
        have he13 : evalPureWord? 0x1010380#64 0xf1000508#32 rb11' = some (0x1010384#64, rb13) := by
          rw [ev_subs_x8_1]
          have hx8' : rb11'.readReg64 .x8 = BitVec.ofNat 64 (fuel + 1) := by reg_proj [rb11', rb10, rb9, rb7, hx8]
          rw [hx8', hsub_eq]; rfl
        mt_step using he13
        let rb14 := rb13.writeReg64 .x11 (BitVec.ofNat 64 idx.val + 1#64)
        have he14 : evalPureWord? 0x1010384#64 0x9100058b#32 rb13 = some (0x1010388#64, rb14) := by
          rw [ev_add_x11_x12_1]
          have hx12' : rb13.readReg64 .x12 = BitVec.ofNat 64 idx.val := by reg_proj [rb13, rb11', rb10, rb9, rb7]
          rw [hx12']; rfl
        mt_step using he14
        -- +0x3c (15): `b.ne 0x1010364` (taken)
        have hcond15 : ConditionHolds .NE rb14.pstate = true := by
          change ConditionHolds .NE (AsmCore.AddWithCarry64 (BitVec.ofNat 64 (fuel + 1)) (~~~1#64) true).2 = true
          rw [AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
        have he15 : evalPureWord? 0x1010388#64 0x54fffee1#32 rb14 = some (0x1010364#64, rb14) :=
          evalPureWord?_of_dec (inst := .bCond .NE (0x1010364#64 - 0x1010388#64)) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, hcond15])
        mt_step using he15
        mt_apply (ih (probe + 1) rb14 r (by omega) hinc
          (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx0])
          (by reg_proj [rb14, rb13])
          (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx9])
          (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx10])
          (by reg_proj [rb14, idx]; exact kvProbeIdx_succ_bv (kvHash k) probe)
          (hcal.trans (by reg_proj [PreservesCalleeRegs, rb14, rb13, rb11', rb10, rb9, rb7]))
          (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx30]))
        mt_frame

/-- Full Hoare triple for `kv_inc_locked(k)` at `0x101034c`. -/
public theorem kv_inc_locked_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {t t' : KvTable} {k : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hx0 : rb.x0 = k) (hinc : kvInc t k = some t') :
    iprop(codeWords (Extra := Extra) kvIncLockedPc kvIncLockedWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToKv gKvAddr (.own 1) t ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ ptsToKv gKvAddr (.own 1) t' -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E kvIncLockedPc := by
  have hinc' : kvIncAux kvCap_pos t k (kvHash k) 0 32768 = some t' := by
    rw [← kvInc_eq_aux]; exact hinc
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hEx, ⟨hKv, hPost⟩⟩⟩⟩⟩
  mt_step using (ev_mov_w8_79b1 _ _)
  mt_step using (ev_mov_w9_24 _ _)
  mt_step using (ev_nop _ _)
  mt_step using (ev_adr_x10_inc _)
  mt_step using (ev_mul_x11_x0_x8 _ _)
  mt_step using (ev_mov_w8_32768 _ _)
  have hx11 : ((k * 0x79b1#64) &&& 0x7fff#64) = BitVec.ofNat 64 (kvProbeIdx kvCap_pos (kvHash k) 0).val := by
    have hidx0 : (kvProbeIdx kvCap_pos (kvHash k) 0).val = kvHash k := by
      change (kvHash k + 0) % kvCap = kvHash k
      rw [Nat.add_zero]
      exact kvHash_mod_kvCap k
    rw [hidx0]; exact kvHash_low15 k
  let rb3 := ((rb.writeReg64 .x8 0x79b1#64).writeReg64 .x9 24#64).writeReg64 .x10 gKvAddr
  let rb6 := (rb3.writeReg64 .x11 (rb3.readReg64 .x0 * rb3.readReg64 .x8)).writeReg64 .x8 32768#64
  mt_apply (kv_inc_locked_loop (t := t) (t' := t') (k := k) (rb0 := rb) 32768 0 rb6 r (Nat.le_refl _) hinc'
    (by reg_proj [rb6, rb3, hx0])
    (by reg_proj [rb6])
    (by reg_proj [rb6, rb3])
    (by reg_proj [rb6, rb3])
    (by reg_proj [rb6, rb3, hx0]; exact hx11)
    (by reg_proj [PreservesCalleeRegs, rb6, rb3])
    (by reg_proj [rb6, rb3]))
  mt_frame

/-! ## 3. `kv_get_locked` (`0x10103bc`, 20 insns) -/

private theorem kv_get_locked_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {t : KvTable} {dq : DFrac} {k : BitVec 64} {rb0 : MachineRegs} :
    ∀ (fuel probe : Nat) (rb : MachineRegs),
      1 ≤ fuel → fuel ≤ 32768 →
      rb.x0 = k →
      rb.x8 = BitVec.ofNat 64 fuel →
      rb.x9 = 24#64 →
      rb.x10 = gKvAddr →
      (rb.x11 &&& 0x7fff#64) = BitVec.ofNat 64 (kvProbeIdx kvCap_pos (kvHash k) probe).val →
      PreservesCalleeRegs rb0 rb →
      rb.x30 = rb0.x30 →
      iprop(codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ ptsToKv gKvAddr dq t ∗
            (∀ rb' : MachineRegs,
              ⌜PreservesCalleeRegs rb0 rb' ∧
                rb'.x0 = BitVec.ofNat 64 (kvGetAux kvCap_pos t k (kvHash k) probe fuel)⌝ -∗
              regsOwnAt tid rb' -∗ ptsToKv gKvAddr dq t -∗
              wpStop Program.pureMem stop tid E rb0.x30)) ⊢
        wpStop Program.pureMem stop tid E 0x10103d4#64 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel ih =>
    intro probe rb _ hf_le hx0 hx8 hx9 hx10 hx11 hcal hx30
    let idx := kvProbeIdx kvCap_pos (kvHash k) probe
    let slotAddr := gKvAddr + BitVec.ofNat 64 (24 * idx.val)
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hKv, hPost⟩⟩⟩⟩
    mt_step using (ev_and_x11_x11 _ _)
    mt_step using (ev_umaddl_x12_w11_w9_x10 _ _)
    let rb7 := { rb with x11 := BitVec.ofNat 64 idx.val, x12 := slotAddr }
    have hrb7 :
        ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).writeReg64 .x12
          ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg64 .x10 +
            ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x11).zeroExtend 64 *
            ((rb.writeReg64 .x11 (rb.readReg64 .x11 &&& 0x7fff#64)).readReg32 .x9).zeroExtend 64)) = rb7 :=
      reg_and_umaddl_get rb idx.val idx.isLt hx9 hx10 hx11
    mt_apply (entails_cut (entails_of_eq (congrArg (regsOwnAt (Extra := Extra) tid) hrb7)))
    mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
    mt_apply (entails_cut (ptsToKv_focus gKvAddr dq t idx))
    mt_splitl [hKv]; (focus mt_exact hKv); mt_intro ⟨hSlot, hPut⟩
    have hc8 : codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ⊢ codeWord 0x10103dc#64 0xf940098d#32 :=
      codeWords_lookup 8 rfl (by decide)
    cases hslot : t idx with
    | none =>
      have hslot' : t (kvProbeIdx kvCap_pos (kvHash k) probe) = none := hslot
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) dq none ⊢
          iprop(∃ k0 v0 : BitVec 64, ptsTo64 slotAddr dq k0 ∗ ptsTo64 (slotAddr + 8#64) dq v0 ∗
            ptsTo64 (slotAddr + 16#64) dq 0#64) := by
        rw [ptsToKvSlot_none]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨%k0, ⟨%v0, ⟨hK, ⟨hV, hU⟩⟩⟩⟩
      mt_apply (wpStop_ldr64_offset (pc := 0x10103dc#64) (ea := slotAddr + 16#64) (off := 16#64)
        (word := 0xf940098d#32) (v := 0#64) (rn := .x12) (rt := .x13) (dq := dq) (rb := rb7)
        (by decide) (by decide) (by intro h; cases h) (by simp [rb7, MachineRegs.readReg64, MachineRegs.readGpr]))
      mt_splitl []; (focus (mt_apply hc8; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU]; (focus mt_exact hU)
      mt_intro hRegs hU
      have hPackSlot : iprop(ptsTo64 (Extra := Extra) slotAddr dq k0 ∗ ptsTo64 (slotAddr + 8#64) dq v0 ∗
          ptsTo64 (slotAddr + 16#64) dq 0#64) ⊢
          ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) dq none := by
        rw [ptsToKvSlot_none]
        mt_start as ⟨h1, ⟨h2, h3⟩⟩; mt_exists k0, v0; mt_frame
      mt_apply (entails_cut hPackSlot); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlot'
      mt_specialize hPut with hSlot'
      mt_step using (ev_cbz_x13_get_taken _ (by reg_proj []))
      mt_step using (ev_mov_x0_xzr _ _)
      mt_step using (ev_ret _ _)
      let rbEnd := (rb7.writeReg64 .x13 0#64).writeReg64 .x0 0#64
      have hRes : PreservesCalleeRegs rb0 rbEnd ∧
          rbEnd.x0 = BitVec.ofNat 64 (kvGetAux kvCap_pos t k (kvHash k) probe (fuel + 1)) := by
        refine ⟨hcal.trans (by reg_proj [PreservesCalleeRegs, rbEnd, rb7]), ?_⟩
        reg_proj [kvGetAux, hslot', rbEnd]; rfl
      have hretPc : rbEnd.readReg64 .x30 = rb0.x30 := by reg_proj [rbEnd, rb7, hx30]
      rw [hretPc]
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes)); mt_splitl []; (focus mt_frame); mt_intro hP; mt_specialize hPost with %rbEnd hP hRegs hPut
      mt_exact hPost
    | some p =>
      rcases p with ⟨k', c⟩
      have hslot' : t (kvProbeIdx kvCap_pos (kvHash k) probe) = some (k', c) := hslot
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) dq (some (k', c)) ⊢
          iprop(ptsTo64 slotAddr dq k' ∗ ptsTo64 (slotAddr + 8#64) dq (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) dq 1#64) := by
        rw [ptsToKvSlot_some]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨hK, ⟨hV, hU⟩⟩
      mt_apply (wpStop_ldr64_offset (pc := 0x10103dc#64) (ea := slotAddr + 16#64) (off := 16#64)
        (word := 0xf940098d#32) (v := 1#64) (rn := .x12) (rt := .x13) (dq := dq) (rb := rb7)
        (by decide) (by decide) (by intro h; cases h) (by simp [rb7, MachineRegs.readReg64, MachineRegs.readGpr]))
      mt_splitl []; (focus (mt_apply hc8; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU]; (focus mt_exact hU)
      mt_intro hRegs hU
      mt_step using (ev_cbz_x13_get_notTaken _ (by reg_proj []))
      let rb9 := rb7.writeReg64 .x13 1#64
      have hc10 : codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ⊢ codeWord 0x10103e4#64 0xf940018d#32 :=
        codeWords_lookup 10 rfl (by decide)
      mt_apply (wpStop_ldr64_offset (pc := 0x10103e4#64) (ea := slotAddr) (off := 0#64)
        (word := 0xf940018d#32) (v := k') (rn := .x12) (rt := .x13) (dq := dq) (rb := rb9)
        (by decide) (by decide) (by intro h; cases h)
        (by reg_proj [rb9, rb7, BitVec.add_zero]))
      mt_splitl []; (focus (mt_apply hc10; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hK]; (focus mt_exact hK)
      mt_intro hRegs hK
      mt_step using (ev_cmp_x13_x0 _ _)
      let rb10 := rb9.writeReg64 .x13 k'
      let rb11' := { rb10 with pstate := (AsmCore.AddWithCarry64 k' (~~~k) true).2 }
      have hrb11Eq : { rb10 with pstate := (AsmCore.AddWithCarry64 (rb10.readReg64 .x13) (~~~(rb10.readReg64 .x0)) true).2 } = rb11' := by
        have h13 : rb10.readReg64 .x13 = k' := by reg_proj [rb10]
        have h0 : rb10.readReg64 .x0 = k := by reg_proj [rb10, rb9, rb7, hx0]
        rw [h13, h0]
      mt_apply (entails_cut (entails_of_eq (congrArg (regsOwnAt (Extra := Extra) tid) hrb11Eq)))
      mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
      by_cases hkk : k' = k
      · subst hkk
        have he12 : evalPureWord? 0x10103ec#64 0x540000c0#32 rb11' = some (0x1010404#64, rb11') :=
          evalPureWord?_of_dec (inst := .bCond .EQ 0x18#64) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, rb11'])
        mt_step using he12
        have hc18 : codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ⊢ codeWord 0x1010404#64 0xf9400580#32 :=
          codeWords_lookup 18 rfl (by decide)
        mt_apply (wpStop_ldr64_offset (pc := 0x1010404#64) (ea := slotAddr + 8#64) (off := 8#64)
          (word := 0xf9400580#32) (v := BitVec.ofNat 64 c) (rn := .x12) (rt := .x0) (dq := dq) (rb := rb11')
          (by decide) (by decide) (by intro h; cases h)
          (by reg_proj [rb11', rb10, rb9, rb7]))
        mt_splitl []; (focus (mt_apply hc18; mt_exact hCode))
        mt_splitl []; (focus mt_exact hEr)
        mt_splitl [hRegs]; (focus mt_exact hRegs)
        mt_splitl [hV]; (focus mt_exact hV)
        mt_intro hRegs hV
        have hPackOld : iprop(ptsTo64 (Extra := Extra) slotAddr dq k' ∗
            ptsTo64 (slotAddr + 8#64) dq (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) dq 1#64) ⊢
            ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) dq (some (k', c)) := by
          rw [ptsToKvSlot_some]
        mt_apply (entails_cut hPackOld); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlot'
        mt_specialize hPut with hSlot'
        mt_step using (ev_ret _ _)
        let rbEnd := rb11'.writeReg64 .x0 (BitVec.ofNat 64 c)
        have hRes : PreservesCalleeRegs rb0 rbEnd ∧
            rbEnd.x0 = BitVec.ofNat 64 (kvGetAux kvCap_pos t k' (kvHash k') probe (fuel + 1)) := by
          refine ⟨hcal.trans (by reg_proj [PreservesCalleeRegs, rbEnd, rb11', rb10, rb9, rb7]), ?_⟩
          reg_proj [rbEnd]; simp [kvGetAux, hslot']
        have hretPc : rbEnd.readReg64 .x30 = rb0.x30 := by reg_proj [rbEnd, rb11', rb10, rb9, rb7, hx30]
        rw [hretPc]
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes)); mt_splitl []; (focus mt_frame); mt_intro hP; mt_specialize hPost with %rbEnd hP hRegs hPut
        mt_exact hPost
      · have hPackOld : iprop(ptsTo64 (Extra := Extra) slotAddr dq k' ∗
            ptsTo64 (slotAddr + 8#64) dq (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) dq 1#64) ⊢
            ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) dq (some (k', c)) := by
          rw [ptsToKvSlot_some]
        mt_apply (entails_cut hPackOld); mt_splitl [hK, hV, hU]; (focus mt_frame); mt_intro hSlot'
        mt_specialize hPut with hSlot'
        have hbeqF : (k' == k) = false := beq_eq_false_iff_ne.mpr hkk
        have he12 : evalPureWord? 0x10103ec#64 0x540000c0#32 rb11' = some (0x10103f0#64, rb11') :=
          evalPureWord?_of_dec (inst := .bCond .EQ 0x18#64) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, rb11', hbeqF])
        mt_step using he12
        cases fuel with
        | zero =>
          let rb13 := { rb11'.writeReg64 .x8 0#64 with
            pstate := (AsmCore.AddWithCarry64 1#64 (~~~1#64) true).2 }
          have he13 : evalPureWord? 0x10103f0#64 0xf1000508#32 rb11' = some (0x10103f4#64, rb13) := by
            rw [ev_subs_x8_1]
            have hx8' : rb11'.readReg64 .x8 = 1#64 := by reg_proj [rb11', rb10, rb9, rb7, hx8]
            rw [hx8']; rfl
          mt_step using he13
          let rb14 := rb13.writeReg64 .x11 (BitVec.ofNat 64 idx.val + 1#64)
          have he14 : evalPureWord? 0x10103f4#64 0x9100056b#32 rb13 = some (0x10103f8#64, rb14) := by
            rw [ev_add_x11_x11_1]
            have hx11' : rb13.readReg64 .x11 = BitVec.ofNat 64 idx.val := by reg_proj [rb13, rb11', rb10, rb9, rb7]
            rw [hx11']; rfl
          mt_step using he14
          have hcond15 : ConditionHolds .NE rb14.pstate = false := by
            change ConditionHolds .NE (AsmCore.AddWithCarry64 1#64 (~~~1#64) true).2 = false
            decide
          have he15 : evalPureWord? 0x10103f8#64 0x54fffee1#32 rb14 = some (0x10103fc#64, rb14) :=
            evalPureWord?_of_dec (inst := .bCond .NE (0x10103d4#64 - 0x10103f8#64)) (by decide) (by decide)
              (by simp [AtomSep.evalPureInstr?, hcond15])
          mt_step using he15
          mt_step using (ev_mov_x0_xzr _ _)
          mt_step using (ev_ret _ _)
          let rbEnd := rb14.writeReg64 .x0 0#64
          have hRes : PreservesCalleeRegs rb0 rbEnd ∧
              rbEnd.x0 = BitVec.ofNat 64 (kvGetAux kvCap_pos t k (kvHash k) probe 1) := by
            refine ⟨hcal.trans (by reg_proj [PreservesCalleeRegs, rbEnd, rb14, rb13, rb11', rb10, rb9, rb7]), ?_⟩
            reg_proj [rbEnd]; simp [kvGetAux, hslot', hkk]
          have hretPc : rbEnd.readReg64 .x30 = rb0.x30 := by reg_proj [rbEnd, rb14, rb13, rb11', rb10, rb9, rb7, hx30]
          rw [hretPc]
          mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes)); mt_splitl []; (focus mt_frame); mt_intro hP; mt_specialize hPost with %rbEnd hP hRegs hPut
          mt_exact hPost
        | succ fuel' =>
          obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz (fuel := fuel' + 1) (by omega) hf_le
          let rb13 := { rb11'.writeReg64 .x8 (BitVec.ofNat 64 (fuel' + 1)) with
            pstate := (AsmCore.AddWithCarry64 (BitVec.ofNat 64 (fuel' + 1 + 1)) (~~~1#64) true).2 }
          have he13 : evalPureWord? 0x10103f0#64 0xf1000508#32 rb11' = some (0x10103f4#64, rb13) := by
            rw [ev_subs_x8_1]
            have hx8' : rb11'.readReg64 .x8 = BitVec.ofNat 64 (fuel' + 1 + 1) := by reg_proj [rb11', rb10, rb9, rb7, hx8]
            rw [hx8', hsub_eq]; rfl
          mt_step using he13
          let rb14 := rb13.writeReg64 .x11 (BitVec.ofNat 64 idx.val + 1#64)
          have he14 : evalPureWord? 0x10103f4#64 0x9100056b#32 rb13 = some (0x10103f8#64, rb14) := by
            rw [ev_add_x11_x11_1]
            have hx11' : rb13.readReg64 .x11 = BitVec.ofNat 64 idx.val := by reg_proj [rb13, rb11', rb10, rb9, rb7]
            rw [hx11']; rfl
          mt_step using he14
          have hcond15 : ConditionHolds .NE rb14.pstate = true := by
            change ConditionHolds .NE (AsmCore.AddWithCarry64 (BitVec.ofNat 64 (fuel' + 1 + 1)) (~~~1#64) true).2 = true
            rw [AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
          have he15 : evalPureWord? 0x10103f8#64 0x54fffee1#32 rb14 = some (0x10103d4#64, rb14) :=
            evalPureWord?_of_dec (inst := .bCond .NE (0x10103d4#64 - 0x10103f8#64)) (by decide) (by decide)
              (by simp [AtomSep.evalPureInstr?, hcond15])
          mt_step using he15
          have hGetEq : kvGetAux kvCap_pos t k (kvHash k) probe (fuel' + 1 + 1) =
              kvGetAux kvCap_pos t k (kvHash k) (probe + 1) (fuel' + 1) := by
            simp only [kvGetAux, hslot', Option.elim_some, hbeqF, Bool.false_eq_true, ↓reduceIte]
          mt_apply (ih (probe + 1) rb14 (by omega) (by omega)
            (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx0])
            (by reg_proj [rb14, rb13])
            (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx9])
            (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx10])
            (by reg_proj [rb14, idx]; exact kvProbeIdx_succ_bv (kvHash k) probe)
            (hcal.trans (by reg_proj [PreservesCalleeRegs, rb14, rb13, rb11', rb10, rb9, rb7]))
            (by reg_proj [rb14, rb13, rb11', rb10, rb9, rb7, hx30]))
          mt_splitl []; (focus mt_exact hCode)
          mt_splitl []; (focus mt_exact hEr)
          mt_splitl [hRegs]; (focus mt_exact hRegs)
          mt_splitl [hPut]; (focus mt_exact hPut)
          mt_intro %rb' %hRes hR' hKv'
          rw [← hGetEq] at hRes
          mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes)); mt_splitl []; (focus mt_frame); mt_intro hP; mt_specialize hPost with %rb' hP hR' hKv'
          mt_exact hPost

/-- Full Hoare triple for `kv_get_locked(k)` at `0x10103bc`. -/
public theorem kv_get_locked_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {t : KvTable} {dq : DFrac} {k : BitVec 64} {rb : MachineRegs}
    (hx0 : rb.x0 = k) :
    iprop(codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsToKv gKvAddr dq t ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 (kvGet t k)⌝ -∗
            regsOwnAt tid rb' -∗ ptsToKv gKvAddr dq t -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E kvGetLockedPc := by
  have hgetEq : kvGet t k = kvGetAux kvCap_pos t k (kvHash k) 0 32768 := kvGet_eq_aux t k
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hKv, hPost⟩⟩⟩⟩
  mt_step using (ev_mov_w8_79b1 _ _)
  mt_step using (ev_mov_w9_24 _ _)
  mt_step using (ev_nop _ _)
  mt_step using (ev_adr_x10_get _)
  mt_step using (ev_mul_x11_x0_x8 _ _)
  mt_step using (ev_mov_w8_32768 _ _)
  have hx11 : ((k * 0x79b1#64) &&& 0x7fff#64) = BitVec.ofNat 64 (kvProbeIdx kvCap_pos (kvHash k) 0).val := by
    have hidx0 : (kvProbeIdx kvCap_pos (kvHash k) 0).val = kvHash k := by
      change (kvHash k + 0) % kvCap = kvHash k
      rw [Nat.add_zero]
      exact kvHash_mod_kvCap k
    rw [hidx0]; exact kvHash_low15 k
  let rb3 := ((rb.writeReg64 .x8 0x79b1#64).writeReg64 .x9 24#64).writeReg64 .x10 gKvAddr
  let rb6 := (rb3.writeReg64 .x11 (rb3.readReg64 .x0 * rb3.readReg64 .x8)).writeReg64 .x8 32768#64
  mt_apply (kv_get_locked_loop (t := t) (dq := dq) (k := k) (rb0 := rb) 32768 0 rb6 (by omega) (Nat.le_refl _)
    (by reg_proj [rb6, rb3, hx0])
    (by reg_proj [rb6])
    (by reg_proj [rb6, rb3])
    (by reg_proj [rb6, rb3])
    (by reg_proj [rb6, rb3, hx0]; exact hx11)
    (by reg_proj [PreservesCalleeRegs, rb6, rb3])
    (by reg_proj [rb6, rb3]))
  mt_splitl []; (focus mt_exact hCode)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hKv]; (focus mt_exact hKv)
  mt_intro %rb' %hRes hR' hKv'
  rw [← hgetEq] at hRes
  mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes)); mt_splitl []; (focus mt_frame); mt_intro hP; mt_specialize hPost with %rb' hP hR' hKv'
  mt_exact hPost

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
