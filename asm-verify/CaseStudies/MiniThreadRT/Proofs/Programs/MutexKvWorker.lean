/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvGhost

import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvTable
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! # `mutex_kv` Worker Thread Specification (`kv_worker`)

Parametric Iris-ARM64 proof for `kv_worker(void *arg)` at `0x101040c` (35 insns),
parameterized strictly over the abstract `MiniThreadRTIface MutexKvExtra mutexKvAddrs`
interface (zero dependence on `Proofs.Runtime.Impl`).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Iris Iris.BI AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open AsmCore AsmCore.Process Arm64 Arm64.Process
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Pure Helpers & Single-Instruction Evaluators -/

private theorem kvGetAux_le_kvTotal (t : KvTable) (k : BitVec 64) (base : Nat) :
    ∀ (fuel probe : Nat), kvGetAux kvCap_pos t k base probe fuel ≤ kvTotal t
  | 0, _ => by simp [kvGetAux]
  | fuel + 1, probe => by
    simp only [kvGetAux]
    cases hslot : t (kvProbeIdx kvCap_pos base probe) with
    | none => simp
    | some p =>
      rcases p with ⟨k', c⟩
      simp only [Option.elim_some]
      split
      · exact kvSlot_val_le_kvTotal t (kvProbeIdx kvCap_pos base probe) hslot
      · exact kvGetAux_le_kvTotal t k base fuel (probe + 1)

private theorem kvGet_le_kvTotal (t : KvTable) (k : BitVec 64) : kvGet t k ≤ kvTotal t := by
  unfold kvGet kvGetN
  exact kvGetAux_le_kvTotal t k (kvHash k % kvCap) kvCap 0

private theorem bv64_ofNat_ne_zero {c : Nat} (hpos : 0 < c) (hlt : c < 2 ^ 64) :
    BitVec.ofNat 64 c ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  omega

private theorem bv64_lt_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_le_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem regOff3_addr (i : Nat) (hi : i < 2 ^ 61) :
    gKeysAddr + (BitVec.ofNat 64 i <<< 3) = gKeysAddr + BitVec.ofNat 64 (8 * i) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64),
    Nat.shiftLeft_eq]
  have hlt : i * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode word = some inst) (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc word rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) (by decide) (by rfl)

private theorem ev_cmp_x22_x8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb0802df#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x22) (~~~(rb.readReg64 .x8)) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .SUBS .xzr .x22 .x8 .LSL 0) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, shiftVal, shift64,
        MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_bhs_notTaken (rb : MachineRegs) {a b : BitVec 64}
    (hps : rb.pstate = (AsmCore.AddWithCarry64 a (~~~b) true).2) (hlt : a < b) :
    evalPureWord? 0x1010420#64 0x540002a2#32 rb = some (0x1010424#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .CS 0x54#64) (by decide) (by decide)
    (by
      have hnot : ¬ (b ≤ a) := BitVec.not_le.mpr hlt
      simp [AtomSep.evalPureInstr?, hps, AtomSep.AddWithCarry64_eq, hnot])

private theorem ev_mov_x19_x0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f3#32 rb = some (pc + 4#64, rb.writeReg64 .x19 (rb.readReg64 .x0)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_adr_x23_gKeys (rb : MachineRegs) :
    evalPureWord? 0x101042c#64 0x106810b7#32 rb = some (0x1010430#64, rb.writeReg64 .x23 gKeysAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x23 (gKeysAddr - 0x101042c#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKeysAddr])

private theorem ev_adr_x20_gKvMu (rb : MachineRegs) :
    evalPureWord? 0x1010434#64 0x10781074#32 rb = some (0x1010438#64, rb.writeReg64 .x20 gKvMuAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x20 (gKvMuAddr - 0x1010434#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKvMuAddr])

private theorem ev_mov_x0_x20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x20)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_x0_x21 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1503e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x21)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_x21_x0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x0)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_bl_mutex_lock (rb : MachineRegs) :
    evalPureWord? 0x1010440#64 0x97ffff93#32 rb = some (mtMutexLockPc, rb.writeReg64 .x30 0x1010444#64) :=
  evalPureWord?_of_dec (inst := .bl (mtMutexLockPc - 0x1010440#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtMutexLockPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_bl_kv_inc (rb : MachineRegs) :
    evalPureWord? 0x1010448#64 0x97ffffc1#32 rb = some (kvIncLockedPc, rb.writeReg64 .x30 0x101044c#64) :=
  evalPureWord?_of_dec (inst := .bl (kvIncLockedPc - 0x1010448#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, kvIncLockedPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_bl_kv_get (rb : MachineRegs) :
    evalPureWord? 0x1010450#64 0x97ffffdb#32 rb = some (kvGetLockedPc, rb.writeReg64 .x30 0x1010454#64) :=
  evalPureWord?_of_dec (inst := .bl (kvGetLockedPc - 0x1010450#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, kvGetLockedPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_bl_mutex_unlock (rb : MachineRegs) :
    evalPureWord? 0x101045c#64 0x97ffff90#32 rb = some (mtMutexUnlPc, rb.writeReg64 .x30 0x1010460#64) :=
  evalPureWord?_of_dec (inst := .bl (mtMutexUnlPc - 0x101045c#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtMutexUnlPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_cbz_x21_notTaken (rb : MachineRegs) (hne : rb.readReg64 .x21 ≠ 0#64) :
    evalPureWord? 0x1010460#64 0xb4000175#32 rb = some (0x1010464#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x21 0x2c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, hne])

private theorem ev_add_x22_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x910006d6#32 rb = some (pc + 4#64, rb.writeReg64 .x22 (rb.readReg64 .x22 + 1#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x22 .x22 1#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_blo_taken (rb : MachineRegs) {a b : BitVec 64}
    (hps : rb.pstate = (AsmCore.AddWithCarry64 a (~~~b) true).2) (hlt : a < b) :
    evalPureWord? 0x1010470#64 0x54fffe43#32 rb = some (0x1010438#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .CC (0x1010438#64 - 0x1010470#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, hps, AtomSep.AddWithCarry64_eq, hlt])

private theorem ev_blo_notTaken (rb : MachineRegs) {a b : BitVec 64}
    (hps : rb.pstate = (AsmCore.AddWithCarry64 a (~~~b) true).2) (hge : ¬ (a < b)) :
    evalPureWord? 0x1010470#64 0x54fffe43#32 rb = some (0x1010474#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .CC (0x1010438#64 - 0x1010470#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, hps, AtomSep.AddWithCarry64_eq, hge])

private theorem ev_adr_x0_gWg (rb : MachineRegs) :
    evalPureWord? 0x101047c#64 0x10780e40#32 rb = some (0x1010480#64, rb.writeReg64 .x0 gWgAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x0 (gWgAddr - 0x101047c#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gWgAddr])

private theorem ev_b_wg_done (rb : MachineRegs) :
    evalPureWord? 0x1010488#64 0x17ffff8b#32 rb = some (mtWgDonePc, rb) :=
  evalPureWord?_of_dec (inst := .b (mtWgDonePc - 0x1010488#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtWgDonePc])

/-! ## 2. Parametric Loop Proof (`0x1010438`) -/

private theorem kv_worker_loop
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : KvGhostHandle} {keys : List (BitVec 64)} {n endIdx : Nat}
    {argAddr : BitVec 64}
    (hn_le : n ≤ 16384) (hend_le : endIdx ≤ n) :
    ∀ (remLen i : Nat) (rb : MachineRegs) (r : ExclRes),
      1 ≤ remLen → i + remLen = endIdx →
      rb.x19 = argAddr →
      rb.x20 = gKvMuAddr →
      rb.x22 = BitVec.ofNat 64 i →
      rb.x23 = gKeysAddr →
      iprop(rt.RuntimeCode ∗
            rt.Mutex N_kv_mu gKvMuAddr (kvMutexInv γ keys n) ∗
            kvFinInv N_kv_fin γ keys n ∗
            codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
            erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo64 (argAddr + 8#64) (.own 1) (BitVec.ofNat 64 endIdx) ∗
            bigSepRange i remLen (fun j =>
              iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                    setElem γ.remSet j)) ∗
            (∀ rb' : MachineRegs, ⌜rb'.sp = rb.sp⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              bigSepRange i remLen (fun j =>
                iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                      setElem γ.doneSet j)) -∗
              wpStop Program.pureMem stop tid ⊤ 0x1010474#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x1010438#64 := by
  intro remLen
  induction remLen with
  | zero => intro _ _ _ h1; omega
  | succ remLen' ih =>
    intro i rb r _ hsum hx19 hx20 hx22 hx23
    have hi_lt : i < n := by omega
    have hi_small : i < 2 ^ 61 := by omega
    mt_start as ⟨#hRT, ⟨#hMu, ⟨#hFin, ⟨#hIncCode, ⟨#hGetCode, ⟨#hWCode, ⟨#hEr,
      ⟨hRegs, ⟨hEx, ⟨hArgEnd, ⟨hRemSlice, hPost⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- Peel head element `i` from `bigSepRange i (remLen' + 1)`
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := MutexKvExtra) i remLen'
      (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                      setElem γ.remSet j)))))
    mt_splitl [hRemSlice]; (focus mt_exact hRemSlice)
    mt_intro ⟨⟨hKeyI, hRemI⟩, hRemTail⟩
    -- +0x2c (11): `ldr x21, [x23, x22, lsl #3]`
    have hc11 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
        codeWord 0x1010438#64 0xf8767af5#32 := codeWords_lookup 11 rfl (by decide)
    mt_apply (wpStop_ldr64_regOff3 (pc := 0x1010438#64) (ea := gKeysAddr + BitVec.ofNat 64 (8 * i))
      (word := 0xf8767af5#32) (v := keys.getD i 0#64) (rn := .x23) (rm := .x22) (rt := .x21)
      (dq := .own 1) (rb := rb)
      (by decide) (by decide) (by intro h; cases h)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx22, hx23, regOff3_addr i hi_small]))
    mt_splitl []; (focus (mt_apply hc11; mt_exact hWCode))
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hKeyI]; (focus mt_exact hKeyI)
    mt_intro hRegs hKeyI
    -- +0x30 (12): `mov x0, x20`; +0x34 (13): `bl mt_mutex_lock`
    mt_step using (ev_mov_x0_x20 _ _)
    mt_step using (ev_bl_mutex_lock _)
    let rbLock := ((rb.writeReg64 .x21 (keys.getD i 0#64)).writeReg64 .x0
      ((rb.writeReg64 .x21 (keys.getD i 0#64)).readReg64 .x20)).writeReg64 .x30 0x1010444#64
    mt_apply (rt.mutex_lock_spec (N := N_kv_mu) (pc := mtMutexLockPc) (m := gKvMuAddr) (R := kvMutexInv γ keys n)
      (rb := rbLock) (r := r) rfl CoPset.subseteq_top
      (by simp [rbLock, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hx20]))
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hMu)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_intro %rb1 %hcal1 hRegs hEx hInv
    have hpc1 : rbLock.x30 = 0x1010444#64 := by simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hpc1]
    -- Prepare ghost state under mutex lock
    mt_apply (entails_cut (kvGhost_step_prepare (γ := γ) (keys := keys) (n := n) (i := i)))
    mt_splitl [hInv, hRemI]; (focus mt_frame)
    mt_intro ⟨%rem, ⟨%t, ⟨%hPrep, ⟨hRemHalf, ⟨hAuth, ⟨hRemI, hKv⟩⟩⟩⟩⟩⟩
    rcases hPrep with ⟨hnd, hlt, hmem, hm⟩
    have hdist_lt : kvDistinct t < kvCap := by
      have h1 : kvTotal t + rem.length = n := hm.1
      have h2 : kvDistinct t ≤ kvTotal t := hm.2.1
      have hcap : kvCap = 32768 := rfl
      omega
    obtain ⟨t', hinc⟩ := kvInc_some_of_distinct_lt t (keys.getD i 0#64) hdist_lt
    obtain ⟨hm', hposGet⟩ := kvTableMatches_step hnd hmem hm hinc
    have hget_le : kvGet t' (keys.getD i 0#64) ≤ n := by
      have h1 := kvGet_le_kvTotal t' (keys.getD i 0#64)
      have h2 : kvTotal t' + (rem.erase i).length = n := hm'.1
      omega
    have hget_nz : BitVec.ofNat 64 (kvGet t' (keys.getD i 0#64)) ≠ 0#64 :=
      bv64_ofNat_ne_zero hposGet (by omega)
    have hcal1_x19 : rb1.x19 = argAddr := by
      rw [hcal1.1]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19]
    have hcal1_x20 : rb1.x20 = gKvMuAddr := by
      rw [hcal1.2.1]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20]
    have hcal1_x21 : rb1.x21 = keys.getD i 0#64 := by
      rw [hcal1.2.2.1]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hcal1_x22 : rb1.x22 = BitVec.ofNat 64 i := by
      rw [hcal1.2.2.2.1]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr, hx22]
    have hcal1_x23 : rb1.x23 = gKeysAddr := by
      rw [hcal1.2.2.2.2.1]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr, hx23]
    have hcal1_sp : rb1.sp = rb.sp := by
      rw [hcal1.sp_eq]; simp [rbLock, MachineRegs.writeReg64, MachineRegs.writeGpr]
    -- +0x38 (14): `mov x0, x21`; +0x3c (15): `bl kv_inc_locked`
    mt_step using (ev_mov_x0_x21 _ _)
    mt_step using (ev_bl_kv_inc _)
    let rbInc := (rb1.writeReg64 .x0 (rb1.readReg64 .x21)).writeReg64 .x30 0x101044c#64
    mt_apply (kv_inc_locked_spec (t := t) (t' := t') (k := keys.getD i 0#64) (rb := rbInc) (r := none)
      (by simp [rbInc, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hcal1_x21])
      hinc)
    mt_splitl []; (focus mt_exact hIncCode)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hKv]; (focus mt_exact hKv)
    mt_intro %rb2 %hcal2 hRegs hEx hKv
    have hpc2 : rbInc.x30 = 0x101044c#64 := by simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hpc2]
    have hcal2_x19 : rb2.x19 = argAddr := by
      rw [hcal2.1]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_x19]
    have hcal2_x20 : rb2.x20 = gKvMuAddr := by
      rw [hcal2.2.1]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_x20]
    have hcal2_x21 : rb2.x21 = keys.getD i 0#64 := by
      rw [hcal2.2.2.1]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_x21]
    have hcal2_x22 : rb2.x22 = BitVec.ofNat 64 i := by
      rw [hcal2.2.2.2.1]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_x22]
    have hcal2_x23 : rb2.x23 = gKeysAddr := by
      rw [hcal2.2.2.2.2.1]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_x23]
    have hcal2_sp : rb2.sp = rb.sp := by
      rw [hcal2.sp_eq]; simp [rbInc, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal1_sp]
    -- +0x40 (16): `mov x0, x21`; +0x44 (17): `bl kv_get_locked`
    mt_step using (ev_mov_x0_x21 _ _)
    mt_step using (ev_bl_kv_get _)
    let rbGet := (rb2.writeReg64 .x0 (rb2.readReg64 .x21)).writeReg64 .x30 0x1010454#64
    mt_apply (kv_get_locked_spec (t := t') (dq := .own 1) (k := keys.getD i 0#64) (rb := rbGet)
      (by simp [rbGet, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hcal2_x21]))
    mt_splitl []; (focus mt_exact hGetCode)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hKv]; (focus mt_exact hKv)
    mt_intro %rb3 %hRes3 hRegs hKv
    rcases hRes3 with ⟨hcal3, hx0_3⟩
    have hpc3 : rbGet.x30 = 0x1010454#64 := by simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hpc3]
    -- Commit ghost state under mutex lock (before releasing lock!)
    mt_apply (entails_cut (kvGhost_step_commit (N_fin := N_kv_fin) CoPset.subseteq_top hnd hlt hmem hm hinc))
    mt_splitl [hRemHalf, hAuth, hRemI, hKv]; (focus mt_frame)
    mt_intro hModCommit
    mt_mod hModCommit as hCommit
    mt_cases hCommit as ⟨hInv', hDoneI⟩
    -- +0x48 (18): `mov x21, x0`; +0x4c (19): `mov x0, x20`; +0x50 (20): `bl mt_mutex_unlock`
    mt_step using (ev_mov_x21_x0 _ _)
    mt_step using (ev_mov_x0_x20 _ _)
    mt_step using (ev_bl_mutex_unlock _)
    let rbUnl := (((rb3.writeReg64 .x21 (rb3.readReg64 .x0)).writeReg64 .x0
      ((rb3.writeReg64 .x21 (rb3.readReg64 .x0)).readReg64 .x20)).writeReg64 .x30 0x1010460#64)
    have hcal3_x19 : rb3.x19 = argAddr := by
      rw [hcal3.1]; simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal2_x19]
    have hcal3_x20 : rb3.x20 = gKvMuAddr := by
      rw [hcal3.2.1]; simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal2_x20]
    have hcal3_x22 : rb3.x22 = BitVec.ofNat 64 i := by
      rw [hcal3.2.2.2.1]; simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal2_x22]
    have hcal3_x23 : rb3.x23 = gKeysAddr := by
      rw [hcal3.2.2.2.2.1]; simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal2_x23]
    have hcal3_sp : rb3.sp = rb.sp := by
      rw [hcal3.sp_eq]; simp [rbGet, MachineRegs.writeReg64, MachineRegs.writeGpr, hcal2_sp]
    mt_apply (rt.mutex_unlock_spec (N := N_kv_mu) (pc := mtMutexUnlPc) (m := gKvMuAddr) (R := kvMutexInv γ keys n)
      (rb := rbUnl) (r := none) rfl CoPset.subseteq_top
      (by simp [rbUnl, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hcal3_x20]))
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hMu)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hInv']; (focus mt_exact hInv')
    mt_intro hRegs hEx
    have hpc4 : rbUnl.x30 = 0x1010460#64 := by simp [rbUnl, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hpc4]
    -- +0x54 (21): `cbz x21, 0x101048c` (NOT taken since `x21 = BitVec.ofNat 64 (kvGet t' k) ≠ 0`)
    mt_step using (ev_cbz_x21_notTaken _ (by
      simpa [rbUnl, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hx0_3]
        using hget_nz))
    -- +0x58 (22): `ldr x8, [x19, #0x8]` -> `BitVec.ofNat 64 endIdx`
    have hc22 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
        codeWord 0x1010464#64 0xf9400668#32 := codeWords_lookup 22 rfl (by decide)
    mt_apply (wpStop_ldr64_offset (pc := 0x1010464#64) (ea := argAddr + 8#64) (off := 8#64)
      (word := 0xf9400668#32) (v := BitVec.ofNat 64 endIdx) (rn := .x19) (rt := .x8)
      (dq := .own 1) (rb := rbUnl)
      (by decide) (by decide) (by intro h; cases h)
      (by simp [rbUnl, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hcal3_x19]))
    mt_splitl []; (focus (mt_apply hc22; mt_exact hWCode))
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hArgEnd]; (focus mt_exact hArgEnd)
    mt_intro hRegs hArgEnd
    -- +0x5c (23): `add x22, x22, #1`; +0x60 (24): `cmp x22, x8`
    mt_step using (ev_add_x22_1 _ _)
    mt_step using (ev_cmp_x22_x8 _ _)
    let rbAdd := (rbUnl.writeReg64 .x8 (BitVec.ofNat 64 endIdx)).writeReg64 .x22
      ((rbUnl.writeReg64 .x8 (BitVec.ofNat 64 endIdx)).readReg64 .x22 + 1#64)
    let rbCmp := { rbAdd with pstate := (AsmCore.AddWithCarry64 (rbAdd.readReg64 .x22) (~~~(rbAdd.readReg64 .x8)) true).2 }
    have hadd_x22 : rbAdd.readReg64 .x22 = BitVec.ofNat 64 (i + 1) := by
      reg_proj [rbAdd, rbUnl, hcal3_x22, BitVec.ofNat_add]
    have hadd_x8 : rbAdd.readReg64 .x8 = BitVec.ofNat 64 endIdx := by reg_proj [rbAdd]
    have hpc70 : (0x1010464#64 : BitVec 64) + 4#64 + 4#64 + 4#64 = 0x1010470#64 := by decide
    rw [hpc70]
    have hcmp_x19 : rbCmp.x19 = argAddr := by reg_proj [rbCmp, rbAdd, rbUnl, hcal3_x19]
    have hcmp_x20 : rbCmp.x20 = gKvMuAddr := by reg_proj [rbCmp, rbAdd, rbUnl, hcal3_x20]
    have hcmp_x22 : rbCmp.x22 = BitVec.ofNat 64 (i + 1) := by simpa [rbCmp, MachineRegs.readReg64, MachineRegs.readGpr] using hadd_x22
    have hcmp_x23 : rbCmp.x23 = gKeysAddr := by reg_proj [rbCmp, rbAdd, rbUnl, hcal3_x23]
    have hcmp_sp : rbCmp.sp = rb.sp := by reg_proj [rbCmp, rbAdd, rbUnl, hcal3_sp]
    have hcmp_ps : rbCmp.pstate = (AsmCore.AddWithCarry64 (BitVec.ofNat 64 (i + 1)) (~~~(BitVec.ofNat 64 endIdx)) true).2 := by
      change (AsmCore.AddWithCarry64 (rbAdd.readReg64 .x22) (~~~(rbAdd.readReg64 .x8)) true).2 = _
      rw [hadd_x22, hadd_x8]
    mt_apply (entails_cut (entails_of_eq (show regsOwnAt (Extra := MutexKvExtra) tid _ = regsOwnAt tid rbCmp from rfl)))
    mt_splitl [hRegs]; (focus mt_exact hRegs); mt_intro hRegs
    clear hadd_x22 hadd_x8
    generalize rbCmp = rbC at hcmp_x19 hcmp_x20 hcmp_x22 hcmp_x23 hcmp_sp hcmp_ps ⊢
    have hc25 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
        codeWord 0x1010470#64 0x54fffe43#32 := codeWords_lookup 25 rfl (by decide)
    mt_apply (entails_cut hc25); mt_splitl []; (focus mt_exact hWCode); mt_intro #hW25
    cases remLen' with
    | zero =>
      -- Last iteration: `i + 1 = endIdx`, so `b.lo` is NOT taken!
      have hnotLt : ¬ (BitVec.ofNat 64 (i + 1) < BitVec.ofNat 64 endIdx) := by
        rw [bv64_lt_iff_nat (by omega) (by omega)]; omega
      mt_step using (ev_blo_notTaken rbC hcmp_ps hnotLt)
      -- Re-pack `bigSepRange i 1`
      have hPack1 : iprop(ptsTo64 (Extra := MutexKvExtra) (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) (keys.getD i 0#64) ∗
          setElem γ.doneSet i) ⊢
          bigSepRange i 1 (fun j =>
            iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                  setElem γ.doneSet j)) := by
        rw [bigSepRange_succ, bigSepRange_zero]
        mt_start as ⟨h1, h2⟩; mt_splitl [h1, h2]; (focus mt_frame); mt_frame
      mt_apply (entails_cut hPack1); mt_splitl [hKeyI, hDoneI]; (focus mt_frame); mt_intro hDoneAll
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hcmp_sp))
      mt_splitl []; (focus mt_frame); mt_intro hPsp
      mt_specialize hPost with %rbC hPsp hRegs hEx hDoneAll
      mt_exact hPost
    | succ remLen'' =>
      -- More iterations remain: `i + 1 < endIdx`, so `b.lo` IS taken!
      have hltNext : BitVec.ofNat 64 (i + 1) < BitVec.ofNat 64 endIdx := by
        rw [bv64_lt_iff_nat (by omega) (by omega)]; omega
      mt_step using (ev_blo_taken rbC hcmp_ps hltNext)
      mt_apply (ih (i + 1) rbC none (by omega) (by omega)
        hcmp_x19 hcmp_x20 hcmp_x22 hcmp_x23)
      mt_splitl []; (focus mt_exact hRT)
      mt_splitl []; (focus mt_exact hMu)
      mt_splitl []; (focus mt_exact hFin)
      mt_splitl []; (focus mt_exact hIncCode)
      mt_splitl []; (focus mt_exact hGetCode)
      mt_splitl []; (focus mt_exact hWCode)
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hEx]; (focus mt_exact hEx)
      mt_splitl [hArgEnd]; (focus mt_exact hArgEnd)
      mt_splitl [hRemTail]; (focus mt_exact hRemTail)
      mt_intro %rb' %hsp' hRegs' hEx' hDoneTail
      have hspAll : rb'.sp = rb.sp := hsp'.trans hcmp_sp
      have hPackAll : iprop((ptsTo64 (Extra := MutexKvExtra) (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) (keys.getD i 0#64) ∗
          setElem γ.doneSet i) ∗
          bigSepRange (i + 1) (remLen'' + 1) (fun j =>
            iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                  setElem γ.doneSet j))) ⊢
          bigSepRange i (remLen'' + 1 + 1) (fun j =>
            iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                  setElem γ.doneSet j)) :=
        entails_of_eq (bigSepRange_succ (Extra := MutexKvExtra) i (remLen'' + 1)
          (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                          setElem γ.doneSet j))).symm
      mt_apply (entails_cut hPackAll); mt_splitl [hKeyI, hDoneI, hDoneTail]; (focus mt_frame); mt_intro hDoneAll
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hspAll))
      mt_splitl []; (focus mt_frame); mt_intro hPsp
      mt_specialize hPost with %rb' hPsp hRegs' hEx' hDoneAll
      mt_exact hPost

/-! ## 3. Top-Level Parametric Worker Spec (`kv_worker`, `0x101040c`) -/

/-- Full parametric Hoare triple for `kv_worker` (`0x101040c`), matching `rt.spawn_spec_ret`'s
child thread obligation. -/
public theorem kv_worker_spec
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {childTid : Tid}
    {γ : KvGhostHandle} {γWg : rt.WgHandle}
    {keys : List (BitVec 64)} {n workers : Nat} (w : Fin workers)
    {argAddr stackTop : BitVec 64} {stackBytes : List (BitVec 8)}
    {childRb : MachineRegs}
    (hn_le : n ≤ 16384) (hw_pos : 0 < workers) (hw_le : workers ≤ n)
    (hstack_align : stackTop.toNat % 16 = 0)
    (hstack_len : stackBytes.length = 8192)
    (hx0 : childRb.x0 = argAddr)
    (hsp : childRb.sp = stackTop) :
    iprop(rt.RuntimeCode ∗
          rt.Mutex N_kv_mu gKvMuAddr (kvMutexInv γ keys n) ∗
          kvFinInv N_kv_fin γ keys n ∗
          rt.WaitGroup N_kv_wg gWgAddr γWg workers (kvWgPost γ keys n workers) ∗
          codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
          erasedTrace ∗
          (□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := MutexKvExtra) childTid childRb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          ptsTo64 argAddr (.own 1) (BitVec.ofNat 64 (kvStart n workers w.val)) ∗
          ptsTo64 (argAddr + 8#64) (.own 1) (BitVec.ofNat 64 (kvStop n workers w.val)) ∗
          rt.WgWorkerTok γWg w.val ∗
          bigSepRange (kvStart n workers w.val) (kvStop n workers w.val - kvStart n workers w.val)
            (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                            setElem γ.remSet j))) ⊢
      wpStop Program.pureMem stop childTid ⊤ kvWorkerPc := by
  have hlt_ss : kvStart n workers w.val < kvStop n workers w.val :=
    kvStart_lt_kvStop n workers w.val hw_pos hw_le
  have hstop_le : kvStop n workers w.val ≤ n := kvStop_le_n n workers w.val w.isLt
  have hsp1_align : (stackTop - 0x30#64).toNat % 16 = 0 := by
    have h48 : (0x30#64 : BitVec 64).toNat = 48 := by decide
    rw [BitVec.toNat_sub, h48]; omega
  mt_start as ⟨#hRT, ⟨#hMu, ⟨#hFin, ⟨#hWg, ⟨#hIncCode, ⟨#hGetCode, ⟨#hWCode, ⟨#hEr, ⟨#hRet,
    ⟨hStk, ⟨hRegs, ⟨hEx, ⟨hArg0, ⟨hArg1, ⟨hTok, hRemSlice⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Carve 48-byte stack frame from 8192-byte worker stack
  mt_apply (entails_cut (workerStack_carve48 stackTop stackBytes hstack_len))
  mt_splitl [hStk]; (focus mt_exact hStk)
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, hS5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp1 := stackTop - 0x30#64
  -- +0x00 (0): `stp x30, x23, [sp, #-0x30]!`
  have hc0 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x101040c#64 0xa9bd5ffe#32 := codeWords_lookup 0 rfl (by decide)
  mt_apply (wpStop_stp64_preIdx (pc := 0x101040c#64) (ea := sp1) (off := -0x30#64)
    (word := 0xa9bd5ffe#32) (old1 := v0) (old2 := v1) (rn := .sp) (rt1 := .x30) (rt2 := .x23) (rb := childRb) (r := none)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hstack_align)
    (by simp [sp1, MachineRegs.readReg64, hsp]; bv_omega))
  mt_splitl []; (focus (mt_apply hc0; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS0]; (focus mt_exact hS0)
  mt_splitl [hS1]; (focus mt_exact hS1)
  mt_intro hRegs hEx hS0 hS1
  let rb0 := childRb.writeReg64 .sp sp1
  -- +0x04 (1): `stp x22, x21, [sp, #0x10]`
  have hc1 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010410#64 0xa90157f6#32 := codeWords_lookup 1 rfl (by decide)
  mt_apply (wpStop_stp64_offset (pc := 0x1010410#64) (ea := sp1 + 16#64) (off := 16#64)
    (word := 0xa90157f6#32) (old1 := v2) (old2 := v3) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb0) (r := none)
    (by decide) (by decide) (fun _ => hsp1_align)
    (by simp [rb0, MachineRegs.readReg64, MachineRegs.writeReg64]))
  mt_splitl []; (focus (mt_apply hc1; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS2]; (focus mt_exact hS2)
  mt_splitl [hS3]; (focus (rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega]; mt_exact hS3))
  mt_intro hRegs hEx hS2 hS3
  -- +0x08 (2): `ldp x22, x8, [x0]`
  have hc2 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010414#64 0xa9402016#32 := codeWords_lookup 2 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010414#64) (ea := argAddr) (off := 0#64)
    (word := 0xa9402016#32)
    (v1 := BitVec.ofNat 64 (kvStart n workers w.val)) (v2 := BitVec.ofNat 64 (kvStop n workers w.val))
    (rn := .x0) (rt1 := .x22) (rt2 := .x8) (dq := .own 1) (rb := rb0)
    (by decide) (by decide) (by intro h; cases h)
    (by simp [rb0, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, hx0]))
  mt_splitl []; (focus (mt_apply hc2; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hArg0]; (focus mt_exact hArg0)
  mt_splitl [hArg1]; (focus mt_exact hArg1)
  mt_intro hRegs hArg0 hArg1
  let rb2 := (rb0.writeReg64 .x22 (BitVec.ofNat 64 (kvStart n workers w.val))).writeReg64 .x8
    (BitVec.ofNat 64 (kvStop n workers w.val))
  -- +0x0c (3): `stp x20, x19, [sp, #0x20]`
  have hc3 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010418#64 0xa9024ff4#32 := codeWords_lookup 3 rfl (by decide)
  mt_apply (wpStop_stp64_offset (pc := 0x1010418#64) (ea := sp1 + 32#64) (off := 32#64)
    (word := 0xa9024ff4#32) (old1 := v4) (old2 := v5) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb2) (r := none)
    (by decide) (by decide) (fun _ => hsp1_align)
    (by reg_proj [rb2, rb0]))
  mt_splitl []; (focus (mt_apply hc3; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS4]; (focus mt_exact hS4)
  mt_splitl [hS5]; (focus (rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega]; mt_exact hS5))
  mt_intro hRegs hEx hS4 hS5
  -- +0x10 (4): `cmp x22, x8`; +0x14 (5): `b.hs 0x1010474` (NOT taken since `start < stop`)
  mt_step using (ev_cmp_x22_x8 _ _)
  have hltBV : rb2.readReg64 .x22 < rb2.readReg64 .x8 := by
    change BitVec.ofNat 64 (kvStart n workers w.val) < BitVec.ofNat 64 (kvStop n workers w.val)
    rw [bv64_lt_iff_nat (by omega) (by omega)]; exact hlt_ss
  mt_step using (ev_bhs_notTaken _ rfl hltBV)
  -- +0x18..+0x28 (6..10): `mov x19, x0; nop; adr x23, g_keys; nop; adr x20, g_kv_mu`
  mt_step using (ev_mov_x19_x0 _ _)
  mt_step using (ev_nop _ _)
  mt_step using (ev_adr_x23_gKeys _)
  mt_step using (ev_nop _ _)
  mt_step using (ev_adr_x20_gKvMu _)
  let rbCmp0 := { rb2 with pstate := (AsmCore.AddWithCarry64 (rb2.readReg64 .x22) (~~~(rb2.readReg64 .x8)) true).2 }
  let rbLoop := ((rbCmp0.writeReg64 .x19 (rbCmp0.readReg64 .x0)).writeReg64 .x23 gKeysAddr).writeReg64 .x20 gKvMuAddr
  -- Invoke parametric loop on `[kvStart, kvStop)`
  mt_apply (kv_worker_loop rt (γ := γ) (keys := keys) hn_le hstop_le (kvStop n workers w.val - kvStart n workers w.val)
    (kvStart n workers w.val) rbLoop none (by omega) (by omega)
    (by exact hx0)
    (by reg_proj [rbLoop])
    (by reg_proj [rbLoop, rbCmp0, rb2])
    (by reg_proj [rbLoop]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hMu)
  mt_splitl []; (focus mt_exact hFin)
  mt_splitl []; (focus mt_exact hIncCode)
  mt_splitl []; (focus mt_exact hGetCode)
  mt_splitl []; (focus mt_exact hWCode)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hArg1]; (focus mt_exact hArg1)
  mt_splitl [hRemSlice]; (focus mt_exact hRemSlice)
  mt_intro %rbE %hspE hRegs hEx hDoneAll
  have hspE_eq : rbE.sp = sp1 := by
    rw [hspE]; reg_proj [rbLoop, rbCmp0, rb2, rb0]
  -- Epilogue at `0x1010474`:
  -- +0x68 (26): `ldp x20, x19, [sp, #0x20]`
  have hc26 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010474#64 0xa9424ff4#32 := codeWords_lookup 26 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010474#64) (ea := sp1 + 32#64) (off := 32#64)
    (word := 0xa9424ff4#32) (v1 := rb2.readReg64 .x20) (v2 := rb2.readReg64 .x19)
    (rn := .sp) (rt1 := .x20) (rt2 := .x19) (dq := .own 1) (rb := rbE)
    (by decide) (by decide) (fun _ => by rw [hspE_eq]; exact hsp1_align)
    (by simp [MachineRegs.readReg64, hspE_eq]))
  mt_splitl []; (focus (mt_apply hc26; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS4]; (focus mt_exact hS4)
  mt_splitl [hS5]; (focus mt_exact hS5)
  mt_intro hRegs hS4 hS5
  -- +0x6c (27): `nop`; +0x70 (28): `adr x0, g_wg`
  mt_step using (ev_nop _ _)
  mt_step using (ev_adr_x0_gWg _)
  let rbE1 := ((rbE.writeReg64 .x20 (rb2.readReg64 .x20)).writeReg64 .x19 (rb2.readReg64 .x19)).writeReg64 .x0 gWgAddr
  -- +0x74 (29): `ldp x22, x21, [sp, #0x10]`
  have hc29 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010480#64 0xa94157f6#32 := codeWords_lookup 29 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010480#64) (ea := sp1 + 16#64) (off := 16#64)
    (word := 0xa94157f6#32) (v1 := rb0.readReg64 .x22) (v2 := rb0.readReg64 .x21)
    (rn := .sp) (rt1 := .x22) (rt2 := .x21) (dq := .own 1) (rb := rbE1)
    (by decide) (by decide) (fun _ => by rw [show rbE1.sp = sp1 from hspE_eq]; exact hsp1_align)
    (by reg_proj [rbE1, hspE_eq]))
  mt_splitl []; (focus (mt_apply hc29; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS2]; (focus mt_exact hS2)
  mt_splitl [hS3]; (focus mt_exact hS3)
  mt_intro hRegs hS2 hS3
  let rbE2 := (rbE1.writeReg64 .x22 (rb0.readReg64 .x22)).writeReg64 .x21 (rb0.readReg64 .x21)
  -- +0x78 (30): `ldp x30, x23, [sp], #0x30`
  have hc30 : codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ⊢
      codeWord 0x1010484#64 0xa8c35ffe#32 := codeWords_lookup 30 rfl (by decide)
  mt_apply (wpStop_ldp64_postIdx (pc := 0x1010484#64) (ea := sp1) (off := 0x30#64)
    (word := 0xa8c35ffe#32) (v1 := childRb.readReg64 .x30) (v2 := childRb.readReg64 .x23)
    (rn := .sp) (rt1 := .x30) (rt2 := .x23) (dq := .own 1) (rb := rbE2)
    (by decide) (by decide) (fun _ => by rw [show rbE2.sp = sp1 from hspE_eq]; exact hsp1_align)
    (by reg_proj [rbE2, rbE1, hspE_eq]))
  mt_splitl []; (focus (mt_apply hc30; mt_exact hWCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS0]; (focus mt_exact hS0)
  mt_splitl [hS1]; (focus mt_exact hS1)
  mt_intro hRegs hS0 hS1
  -- +0x7c (31): `b mt_wg_done` (tail call!)
  mt_step using (ev_b_wg_done _)
  let rbTail := ((rbE2.writeReg64 .x30 (childRb.readReg64 .x30)).writeReg64 .x23 (childRb.readReg64 .x23)).writeReg64 .sp
    (sp1 + 0x30#64)
  have hPackPost : bigSepRange (kvStart n workers w.val) (kvStop n workers w.val - kvStart n workers w.val)
      (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                      setElem γ.doneSet j)) ⊢ kvWgPost γ keys n workers w := by
    rw [kvWgPost_def]
  mt_apply (entails_cut hPackPost); mt_splitl [hDoneAll]; (focus mt_exact hDoneAll); mt_intro hWgQ
  mt_apply (rt.wg_done_spec (N := N_kv_wg) (pc := mtWgDonePc) (wg := gWgAddr) (γ := γWg) (M := workers) (i := w)
    (Q := kvWgPost γ keys n workers) (rb := rbTail) (r := none)
    rfl CoPset.subseteq_top
    (by reg_proj [rbTail, rbE2, rbE1]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hWg)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hTok]; (focus mt_exact hTok)
  mt_splitl [hWgQ]; (focus mt_exact hWgQ)
  mt_intro %rbFinal %hcalF hRegs _
  have hretPc : rbTail.x30 = childRb.x30 := by reg_proj [rbTail]
  rw [hretPc]
  mt_specialize hRet with %rbFinal
  mt_apply hRet
  mt_frame

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
