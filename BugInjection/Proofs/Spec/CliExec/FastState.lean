/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastFs

/-!
# Closure-Free `Program.pureMem` Machine State (`FastState`)

Defines `FastState`, a closure-free representation of `Arm64.State` backed by `FastRegs`, `FastMem`,
and `FastFs`, together with extensional `FastState.Agrees` preservation lemmas across GPR, SIMD, PC,
flag, memory, file-system, break, physical-memory, and oracle updates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.FastState

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastFs

abbrev NondetOracle := Arm64.Oracle

/-- Closure-free AArch64 + Linux process machine state backed by `FastRegs`, `FastMem`, and `FastFs`. -/
structure FastState where
  regs         : FastRegs := FastRegs.empty
  sp           : BitVec 64 := 0#64
  pc           : BitVec 64 := 0#64
  pstate       : PState := PState.zero
  mem          : FastMem
  tpidrEl0     : BitVec 64 := 0#64
  fpsr         : BitVec 32 := 0#32
  brkStart     : BitVec 64 := 0#64
  brk          : BitVec 64 := 0#64
  physMemAvail : Nat := 0
  fs           : FastFs := {}
  oracle       : NondetOracle := {}
  oracleIdx    : Nat := 0
  exclFails    : List Bool := []
  trace        : List TraceEvent := []
  status       : ExecStatus := .Running
  sigAltStack  : SigAltStack := {}

namespace FastState

/-- Extensional agreement between `FastState` and `Arm64.State`. -/
structure Agrees (fst : FastState) (s : State) : Prop where
  regs         : fst.regs.Agrees s.regs s.vregs
  sp           : fst.sp = s.sp
  pc           : fst.pc = s.pc
  pstate       : fst.pstate = s.pstate
  mem          : fst.mem.Agrees s.mem
  tpidrEl0     : fst.tpidrEl0 = s.tpidrEl0
  fpsr         : fst.fpsr = s.fpsr
  brkStart     : fst.brkStart = s.brkStart
  brk          : fst.brk = s.brk
  physMemAvail : fst.physMemAvail = s.physMemAvail
  fs           : fst.fs.Agrees s.fs
  oracle       : fst.oracle = s.oracle
  oracleIdx    : fst.oracleIdx = s.oracleIdx
  exclFails    : fst.exclFails = s.exclFails
  trace        : fst.trace = s.trace
  status       : fst.status = s.status
  sigAltStack  : fst.sigAltStack = s.sigAltStack

def readReg64 (fs : FastState) (r : Reg) : BitVec 64 :=
  match r with
  | .gpr idx => if idx == 31#5 then 0#64 else fs.regs.readGpr idx
  | .sp      => fs.sp
  | .xzr     => 0#64

@[inline] def withFields {α : Type} (fs : FastState) (k : FastRegs → BitVec 64 → BitVec 64 → PState →
    FastMem → BitVec 64 → BitVec 32 → BitVec 64 → BitVec 64 → Nat → FastFs →
    NondetOracle → Nat → List Bool → List TraceEvent → ExecStatus → SigAltStack → α) : α :=
  match fs with
  | ⟨r, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
    k r sp pc ps m tp fp bs bk ph ffs orcl oi ex tr st sg

@[simp] theorem withFields_eq {α : Type} (fs : FastState) (k) :
    fs.withFields (α := α) k = k fs.regs fs.sp fs.pc fs.pstate fs.mem fs.tpidrEl0 fs.fpsr
      fs.brkStart fs.brk fs.physMemAvail fs.fs fs.oracle fs.oracleIdx fs.exclFails
      fs.trace fs.status fs.sigAltStack := by unfold withFields; cases fs; rfl

def writeReg64 (fs : FastState) (r : Reg) (val : BitVec 64) : FastState :=
  match r with
  | .gpr idx =>
    if idx == 31#5 then fs
    else match fs with
      | ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
        match rg.writeGpr idx val with
        | ⟨g', v'⟩ => ⟨⟨g', v'⟩, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  | .sp =>
    match fs with
    | ⟨rg, _, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
      match val.toNat with
      | 0 => ⟨rg, 0#64, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
      | k + 1 => ⟨rg, BitVec.ofNat 64 (Nat.succ k), pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  | .xzr => fs

def readReg32 (fs : FastState) (r : Reg) : BitVec 32 := (fs.readReg64 r).truncate 32
def writeReg32 (fs : FastState) (r : Reg) (val : BitVec 32) : FastState := fs.writeReg64 r (val.zeroExtend 64)

def readReg (fs : FastState) (w : Width) (r : Reg) : BitVec 64 :=
  match w with | .W32 => (fs.readReg32 r).zeroExtend 64 | .W64 => fs.readReg64 r

def writeReg (fs : FastState) (w : Width) (r : Reg) (val : BitVec 64) : FastState :=
  fs.writeReg64 r (match w with | .W32 => (val.truncate 32).zeroExtend 64 | .W64 => val)

def readVReg128 (fs : FastState) (idx : BitVec 5) : BitVec 128 := fs.regs.readVReg idx

def writeVReg128 (fs : FastState) (idx : BitVec 5) (val : BitVec 128) : FastState :=
  match fs with
  | ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
    match rg.writeVReg idx val with
    | ⟨g', v'⟩ => ⟨⟨g', v'⟩, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

def readVReg64 (fs : FastState) (idx : BitVec 5) : BitVec 64 := (fs.readVReg128 idx).truncate 64
def writeVReg64 (fs : FastState) (idx : BitVec 5) (val : BitVec 64) : FastState := fs.writeVReg128 idx (val.zeroExtend 128)
def readVReg32 (fs : FastState) (idx : BitVec 5) : BitVec 32 := (fs.readVReg128 idx).truncate 32
def writeVReg32 (fs : FastState) (idx : BitVec 5) (val : BitVec 32) : FastState := fs.writeVReg128 idx (val.zeroExtend 128)

def setPC (fs : FastState) (newPC : BitVec 64) : FastState :=
  match fs with
  | ⟨rg, sp, _, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
    match newPC.toNat with
    | 0 => ⟨rg, sp, 0#64, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
    | k + 1 => ⟨rg, sp, BitVec.ofNat 64 (Nat.succ k), ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

def advancePC (fs : FastState) : FastState := fs.setPC (fs.pc + 4#64)

def setPState (fs : FastState) (ps' : PState) : FastState :=
  match fs with
  | ⟨rg, sp, pc, _, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩ =>
    ⟨rg, sp, pc, canonPState ps', m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

def setFpsr (fs : FastState) (fpsr : BitVec 32) : FastState :=
  withForcedBV fpsr fun f =>
    fs.withFields fun rg sp pc ps m tp _ bs bk ph ffs orcl oi ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tp, f, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

def orFpsr (fs : FastState) (flags : BitVec 32) : FastState := fs.setFpsr (fs.fpsr ||| flags)

def setMem (fs : FastState) (fm : FastMem) : FastState :=
  match fs, fm with
  | ⟨rg, sp, pc, ps, _, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩, ⟨lines, sb, top⟩ =>
    ⟨rg, sp, pc, ps, ⟨lines, sb, top⟩, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩

def setStatus (fs : FastState) (st' : ExecStatus) : FastState :=
  withForcedExecStatus st' fun st'' =>
    fs.withFields fun rg sp pc ps m tp fp bs bk ph ffs orcl oi ex tr _ sg =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st'', sg⟩

def appendTrace (fs : FastState) (evs : List TraceEvent) : FastState :=
  fs.withFields fun rg sp pc ps m tp fp bs bk ph ffs orcl oi ex tr st sg =>
    withForcedListSpine (tr ++ evs) fun tr' =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr', st, sg⟩

def setFs (fs : FastState) (newFs : FastFs) : FastState :=
  withForcedFastFs newFs fun ffs' =>
    fs.withFields fun rg sp pc ps m tp fp bs bk ph _ orcl oi ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs', orcl, oi, ex, tr, st, sg⟩

theorem readReg64_eq {fs : FastState} {s : State} (h : fs.Agrees s) (r : Reg) :
    fs.readReg64 r = s.readReg64 r := by
  cases r with
  | gpr idx =>
    simp only [readReg64, CpuState.readReg64]
    by_cases h31 : idx == 31#5
    · simp [h31]
    · simp [h31, FastRegs.readGpr_eq h.regs idx]
  | sp => exact h.sp
  | xzr => rfl

theorem readReg32_eq {fs : FastState} {s : State} (h : fs.Agrees s) (r : Reg) :
    fs.readReg32 r = s.readReg32 r := by
  simp only [readReg32, CpuState.readReg32, readReg64_eq h r]

theorem readReg_eq {fs : FastState} {s : State} (h : fs.Agrees s) (w : Width) (r : Reg) :
    fs.readReg w r = s.readReg w r := by
  cases w <;> simp [readReg, CpuState.readReg, readReg32_eq h r, readReg64_eq h r]

theorem readVReg128_eq {fs : FastState} {s : State} (h : fs.Agrees s) (idx : BitVec 5) :
    fs.readVReg128 idx = s.readVReg128 idx :=
  FastRegs.readVReg_eq h.regs idx

private theorem cleanBV64_eq (v : BitVec 64) (k : Nat) (hn : v.toNat = k) : BitVec.ofNat 64 k = v := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt v.isLt]

theorem writeReg64_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (r : Reg) (val : BitVec 64) :
    (fs.writeReg64 r val).Agrees (s.writeReg64 r val) := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  simp only [writeReg64, CpuState.writeReg64]
  cases r with
  | gpr idx =>
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]; exact h
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hg := FastRegs.writeGpr_agrees h.regs idx val
      rcases hrg : rg.writeGpr idx val with ⟨g', v'⟩; rw [hrg] at hg
      exact ⟨hg, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
        h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩
  | sp =>
    cases hn : val.toNat with
    | zero => exact ⟨h.regs, cleanBV64_eq val 0 hn, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
        h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩
    | succ k => exact ⟨h.regs, cleanBV64_eq val (Nat.succ k) hn, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
        h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩
  | xzr => exact h

theorem writeReg32_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (r : Reg) (val : BitVec 32) :
    (fs.writeReg32 r val).Agrees (s.writeReg32 r val) := writeReg64_agrees h r (val.zeroExtend 64)

theorem writeReg_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (w : Width) (r : Reg) (val : BitVec 64) :
    (fs.writeReg w r val).Agrees (s.writeReg w r val) := writeReg64_agrees h r _

theorem writeVReg128_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (idx : BitVec 5) (val : BitVec 128) :
    (fs.writeVReg128 idx val).Agrees (s.writeVReg128 idx val) := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  have hv := FastRegs.writeVReg_agrees h.regs idx val
  dsimp only [writeVReg128]; rcases hrv : rg.writeVReg idx val with ⟨g', v'⟩; rw [hrv] at hv
  exact ⟨hv, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
    h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

theorem setPC_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (newPC : BitVec 64) :
    (fs.setPC newPC).Agrees (s.setPC newPC) := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  dsimp only [setPC, CpuState.setPC]
  cases hn : newPC.toNat with
  | zero => exact ⟨h.regs, h.sp, cleanBV64_eq newPC 0 hn, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
      h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩
  | succ k => exact ⟨h.regs, h.sp, cleanBV64_eq newPC (Nat.succ k) hn, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
      h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

theorem advancePC_agrees {fs : FastState} {s : State} (h : fs.Agrees s) :
    fs.advancePC.Agrees s.advancePC := by
  simp only [advancePC, CpuState.advancePC, ← h.pc]
  exact setPC_agrees h (fs.pc + 4#64)

theorem setPState_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (ps : PState) :
    (fs.setPState ps).Agrees (s.setPState ps) := by
  rcases fs with ⟨rg, sp, pc, _, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  unfold setPState CpuState.setPState; rw [canonPState_eq]; rcases ps with ⟨n, z, c, v⟩
  exact ⟨h.regs, h.sp, h.pc, rfl, h.mem, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
    h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

theorem setFpsr_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (fpsr : BitVec 32) :
    (fs.setFpsr fpsr).Agrees (s.setFpsr fpsr) := by
  simp only [setFpsr, withForcedBV_eq, withFields_eq, CpuState.setFpsr]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, rfl,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

theorem orFpsr_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (flags : BitVec 32) :
    (fs.orFpsr flags).Agrees (s.orFpsr flags) := by
  simp only [orFpsr, CpuState.orFpsr, ← h.fpsr]
  exact setFpsr_agrees h (fs.fpsr ||| flags)

theorem setMem_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    {fm : FastMem} {m : Memory} (hm : fm.Agrees m) :
    (fs.setMem fm).Agrees (s.setMem m) := by
  rcases fs with ⟨rg, sp, pc, ps, _, tp, fp, bs, bk, ph, ffs, orcl, oi, ex, tr, st, sg⟩
  rcases fm with ⟨lines, sb, top⟩
  exact ⟨h.regs, h.sp, h.pc, h.pstate, hm, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
    h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

theorem setStatus_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (st : ExecStatus) :
    (fs.setStatus st).Agrees (s.setStatus st) := by
  simp only [setStatus, withForcedExecStatus_eq, withFields_eq]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, rfl, h.sigAltStack⟩

theorem appendTrace_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    (evs : List TraceEvent) :
    (fs.appendTrace evs).Agrees (s.appendTrace evs) := by
  simp only [appendTrace, withFields_eq, withForcedListSpine_eq, CpuState.appendTrace]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    by simpa only [CpuState.trace] using congrArg (· ++ evs) h.trace, h.status, h.sigAltStack⟩

theorem setFs_agrees {fs : FastState} {s : State} (h : fs.Agrees s)
    {ffs : FastFs} {sfs : FsState} (hfs : ffs.Agrees sfs) :
    (fs.setFs ffs).Agrees (s.setFs sfs) := by
  simp only [setFs, withForcedFastFs_eq, withFields_eq]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, hfs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

end FastState

end Symbolic.BugInjection.Proofs.CliExec.FastState
