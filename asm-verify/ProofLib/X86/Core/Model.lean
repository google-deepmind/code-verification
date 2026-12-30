/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.World
public import ProofLib.X86.Core.Decode
public import ProofLib.X86.Process.MtSingleBridge
import ProofLib.Core.LinuxMemHelpers

/-!
# x86-64 Operational Execution Model, Adequacy, & Raw Step Rules (`ProofLib.X86.Core.Model`)

- **Layer / Role**: Internal engine model (`ProofLib.X86:Proof`, imported privately by
  `ProofLib.X86.Logic.Core` and `ProofLib.X86.Core.ModelSyscalls`).
- **Purpose**:
  1. Defines `SafeRun` (inductive total-correctness predicate over nondeterministic `X86.Step`,
     handling `EvalResult.undefFlags`, `EvalResult.undefGpr`, and optional fault postconditions
     `onFault`) and proves adequacy into `X86.Process.ProcessRunsTo` (when `onFault = False`)
     and `X86.StepReaches` (for faulting instructions).
  2. Defines `ExecAtRaw` and continuation-passing `ReachesRaw` over `UPred X86WorldUR`, proving
     structural rules and adequacy.
  3. Provides primitive single-step rules (`step_raw_general`, `step_svc_raw_general`,
     `step_pure_raw`, `step_pure_det_raw`, `step_fault_raw`, `step_mem_fault_raw`,
     `step_mem_read_raw`, `step_mem_write_ptsTo_raw`, `step_mem_write_uninit_raw`,
     `step_fs_read_raw`, `step_fs_write_ptsTo_raw`, `step_fs_write_uninit_raw`,
     `step_mem_read_write_uninit_raw`, `step_mem_read_write_ptsTo_raw`).
-/

public section

local stepindex Nat

set_option autoImplicit false

namespace X86.Model

open Iris
open X86 X86.Process X86.World
open AtomSep (DiscreteVal DataCellUR DataCellRel DataExclTag ExclOptRel DfracAgreeOptRel
  GhostUR agree_eq_of_op_eq_toAgree)

/-! ## 1. Nondeterministic Safe Execution (`SafeRun`) & Adequacy -/

/-- Total-correctness predicate over nondeterministic `X86.Step`: every branch of execution
    terminates cleanly satisfying `onExit`, stops at `.OutOfMemory` satisfying `oom`, faults
    with `.Exception msg` satisfying `onFault` (default `fun _ => False`), or reaches a `.Running`
    stop point satisfying `onStop` (default `fun _ => False`). -/
inductive SafeRun (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False)
    (onStop : X86.State → Prop := fun _ => False) : X86.State → Prop where
  | exited {s : X86.State} {out : AsmCore.Process.ProcessOutcome}
      (h : SingleTerminatedOutcome s out) (hok : onExit out) :
      SafeRun prog onExit oom onFault onStop s
  | oom_stop {s : X86.State}
      (h : s.status = .OutOfMemory) (hok : oom s) :
      SafeRun prog onExit oom onFault onStop s
  | faulted {s : X86.State} {msg : String}
      (h : s.status = .Exception msg) (hok : onFault msg) :
      SafeRun prog onExit oom onFault onStop s
  | stopped {s : X86.State}
      (hrun : s.status = .Running) (hstop : onStop s) :
      SafeRun prog onExit oom onFault onStop s
  | step {s : X86.State}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → SafeRun prog onExit oom onFault onStop s') :
      SafeRun prog onExit oom onFault onStop s

theorem SafeRun.mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {onStop : X86.State → Prop} {s : X86.State}
    (hmono : ∀ out, onExit1 out → onExit2 out)
    (h : SafeRun prog onExit1 oom onFault onStop s) :
    SafeRun prog onExit2 oom onFault onStop s := by
  induction h with
  | exited hterm hok => exact .exited hterm (hmono _ hok)
  | oom_stop hoom hok => exact .oom_stop hoom hok
  | faulted hflt hok => exact .faulted hflt hok
  | stopped hrun hstop => exact .stopped hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem step_requires_running {prog : X86.Program} {s s' : X86.State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

theorem SafeRun.preserved_by_steps {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {s1 s2 : X86.State}
    (hs : SafeRun prog onExit oom onFault (fun _ => False) s1) (hsteps : Steps prog s1 s2) :
    SafeRun prog onExit oom onFault (fun _ => False) s2 := by
  induction hsteps with
  | refl => exact hs
  | step h1 _ ih =>
    cases hs with
    | exited hterm _ =>
      have hrun := step_requires_running h1
      rcases hterm with ⟨_, hex, _⟩ | ⟨_, hsig, _⟩
      · rw [hrun] at hex; cases hex
      · rw [hrun] at hsig; cases hsig
    | oom_stop hoom _ =>
      have hrun := step_requires_running h1; rw [hrun] at hoom; cases hoom
    | faulted hflt _ =>
      have hrun := step_requires_running h1; rw [hrun] at hflt; cases hflt
    | stopped _ hstop => exact False.elim hstop
    | step _ _ hnext =>
      exact ih (hnext _ h1)

private theorem stepsTrace_to_steps {prog : X86.Program} {s1 s2 : X86.State}
    {tr : List X86.Effect} (h : X86.StepsTrace prog s1 s2 tr) :
    X86.Steps prog s1 s2 := by
  induction h with
  | refl s => exact X86.Steps.refl s
  | step h1 _ ih => exact X86.Steps.step h1 ih

theorem SafeRun.to_processPartialRunsTo {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) (fun _ => False) s0) :
    SingleProcessPartialRunsTo prog s0 onExit oom := by
  intro s' _ hsteps
  cases h.preserved_by_steps (stepsTrace_to_steps hsteps) with
  | exited hterm hok => exact ⟨trivial, Or.inl ⟨_, hterm, hok, trivial⟩⟩
  | oom_stop hoom hok => exact ⟨trivial, Or.inr (Or.inl ⟨hoom, hok⟩)⟩
  | faulted _ hok => exact False.elim hok
  | stopped _ hstop => exact False.elim hstop
  | step hrun hprog _ => exact ⟨trivial, Or.inr (Or.inr ⟨hrun, hprog⟩)⟩

private theorem SafeRun.to_stepReachesTrace {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) (fun _ => False) s0) (tr : List X86.Effect) :
    X86.StepReachesTrace prog
      (fun sf _ =>
        (∃ out, SingleTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ oom sf))
      s0 tr := by
  induction h generalizing tr with
  | exited hterm hok =>
    exact X86.StepReachesTrace.here (Or.inl ⟨_, hterm, hok, trivial⟩)
  | oom_stop hoom hok =>
    exact X86.StepReachesTrace.here (Or.inr ⟨hoom, hok⟩)
  | faulted _ hok =>
    exact False.elim hok
  | stopped _ hstop =>
    exact False.elim hstop
  | step hrun hprog _ ih =>
    exact X86.StepReachesTrace.step hrun hprog (fun s' hstep => ih s' hstep _)

theorem SafeRun.to_processRunsTo {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) (fun _ => False) s0) :
    SingleProcessRunsTo prog s0 onExit oom :=
  h.to_stepReachesTrace []

/-- Fault adequacy: when `onExit = False`, `oom = False`, and `onStop = False`, `SafeRun` implies
    demonic `StepReaches` to an architectural fault satisfying `onFault`. -/
theorem SafeRun.to_stepReaches_fault {prog : X86.Program}
    {onFault : String → Prop} {s0 : X86.State}
    (h : SafeRun prog (fun _ => False) (fun _ => False) onFault (fun _ => False) s0) :
    X86.StepReaches prog (fun sf => ∃ msg, sf.status = .Exception msg ∧ onFault msg) s0 := by
  induction h with
  | exited _ hok => exact False.elim hok
  | oom_stop _ hok => exact False.elim hok
  | faulted hflt hok => exact X86.StepReaches.here ⟨_, hflt, hok⟩
  | stopped _ hstop => exact False.elim hstop
  | step hrun hprog _ ih => exact X86.StepReaches.step hrun hprog ih

/-- Stop adequacy: when `onExit = False`, `oom = False`, and `onFault = False`, `SafeRun` implies
    demonic `StepReaches` to a `.Running` stop state satisfying `onStop`. -/
theorem SafeRun.to_stepReaches_stop {prog : X86.Program}
    {onStop : X86.State → Prop} {s0 : X86.State}
    (h : SafeRun prog (fun _ => False) (fun _ => False) (fun _ => False) onStop s0) :
    X86.StepReaches prog onStop s0 := by
  induction h with
  | exited _ hok => exact False.elim hok
  | oom_stop _ hok => exact False.elim hok
  | faulted _ hok => exact False.elim hok
  | stopped _ hstop => exact X86.StepReaches.here hstop
  | step hrun hprog _ ih => exact X86.StepReaches.step hrun hprog ih

theorem evalResult_agrees_refl {OsExt VmExt : Type} (res : EvalResult OsExt VmExt) :
    res.Agrees res.state :=
  ⟨RegFile.agreeExceptMask_refl _ _ _, rfl, rfl, rfl, rfl,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any `NondetHwStep` transition implies `execInstPure` remains `.Running` (disabled forms fault
    via `Step.exec`, never `Step.exec_nondet`). -/
theorem nondetHwStep_execInstPure_running {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    {inst : Instr} {len : Nat} {s s' : CpuState OsExt VmExt}
    (hrun : s.status = .Running) (h_hw : NondetHwStep inst len s s') :
    (execInstPure inst len s).state.status = .Running := by
  unfold NondetHwStep at h_hw
  split at h_hw
  · next sz _ =>
    rcases h_hw with ⟨hen, _⟩
    dsimp only [execInstPure, execInstWithSvc]
    cases sz <;> simp [evalRdrand, hen, EvalResult.pure,
      CpuState.writeRegSize, CpuState.writeReg8, CpuState.writeReg16, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, hrun]
  · next sz _ =>
    rcases h_hw with ⟨hen, _⟩
    dsimp only [execInstPure, execInstWithSvc]
    cases sz <;> simp [evalRdseed, hen, EvalResult.pure,
      CpuState.writeRegSize, CpuState.writeReg8, CpuState.writeReg16, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, hrun]
  · dsimp only [execInstPure, execInstWithSvc]
    simp [evalRdtsc, EvalResult.pure, CpuState.writeReg32, CpuState.setRip, hrun]
  · rcases h_hw with ⟨hen, _⟩
    dsimp only [execInstPure, execInstWithSvc]
    simp [evalRdtscp, hen, EvalResult.pure, CpuState.writeReg32, CpuState.setRip, hrun]
  · dsimp only [execInstPure, execInstWithSvc]
    simp [evalCpuid, EvalResult.pure, CpuState.writeReg32, CpuState.setRip, hrun]
  · rcases h_hw with ⟨hxsave, hosxsave, hrcx, _⟩
    dsimp only [execInstPure, execInstWithSvc]
    simp [evalXgetbv, hxsave, hosxsave, hrcx, EvalResult.pure, CpuState.writeReg32, CpuState.setRip, hrun]
  · exact False.elim h_hw

/-- Every `NondetHwStep` transition preserves `mem`, `os`, `fsBase`, `gsBase`, `cpu`, `kmasks`,
    `xmms`, `vecHi`, `mxcsr`, and `status`. -/
theorem nondetHwStep_preserves {OsExt VmExt : Type} {inst : Instr} {len : Nat}
    {s s' : CpuState OsExt VmExt} (h_hw : NondetHwStep inst len s s') :
    s'.mem = s.mem ∧ s'.os = s.os ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
    s'.cpu = s.cpu ∧ s'.kmasks = s.kmasks ∧ s'.xmms = s.xmms ∧ s'.vecHi = s.vecHi ∧
    s'.mxcsr = s.mxcsr ∧ s'.status = s.status := by
  unfold NondetHwStep at h_hw
  split at h_hw
  · next sz _ =>
    rcases h_hw with ⟨_, rfl | ⟨_, rfl⟩⟩ <;>
      cases sz <;>
      simp [CpuState.writeRegSize, CpuState.writeReg8, CpuState.writeReg16,
        CpuState.writeReg32, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]
  · next sz _ =>
    rcases h_hw with ⟨_, rfl | ⟨_, rfl⟩⟩ <;>
      cases sz <;>
      simp [CpuState.writeRegSize, CpuState.writeReg8, CpuState.writeReg16,
        CpuState.writeReg32, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]
  · rcases h_hw with ⟨_, _, rfl⟩
    simp [CpuState.writeReg32, CpuState.setRip]
  · rcases h_hw with ⟨_, _, _, _, rfl⟩
    simp [CpuState.writeReg32, CpuState.setRip]
  · rcases h_hw with ⟨_, _, _, _, _, rfl⟩
    simp [CpuState.writeReg32, CpuState.setRip]
  · rcases h_hw with ⟨_, _, _, _, _, rfl⟩
    simp [CpuState.writeReg32, CpuState.setRip]
  · exact False.elim h_hw

/-- Every instruction with `inst.mayUndefGprHi32 = false` leaves `undefGprHi32 = 0#16`. -/
theorem execInstPure_undefGprHi32_zero {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    {inst : Instr} {len : Nat} {s : CpuState OsExt VmExt}
    (h : inst.mayUndefGprHi32 = false) :
    (execInstPure inst len s).undefGprHi32 = 0#16 := by
  cases inst with
  | bsf sz dst src =>
    cases sz <;> first | exact absurd h (by decide) | (dsimp only [execInstPure, execInstWithSvc, evalBitScan]; repeat (first | rfl | split <;> try contradiction))
  | bsr sz dst src =>
    cases sz <;> first | exact absurd h (by decide) | (dsimp only [execInstPure, execInstWithSvc, evalBitScan]; repeat (first | rfl | split <;> try contradiction))
  | tzcnt sz dst src =>
    cases sz <;> first | exact absurd h (by decide) | (dsimp only [execInstPure, execInstWithSvc, evalBitCount, evalBitScan]; repeat (first | rfl | split <;> try contradiction))
  | lzcnt sz dst src =>
    cases sz <;> first | exact absurd h (by decide) | (dsimp only [execInstPure, execInstWithSvc, evalBitCount, evalBitScan]; repeat (first | rfl | split <;> try contradiction))
  | cmpxchg sz dst src =>
    cases sz <;> cases dst <;> first | exact absurd h (by decide) | (dsimp only [execInstPure, execInstWithSvc, evalCmpxchg]; repeat (first | rfl | split <;> try contradiction))
  | lockCmpxchg sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg]; repeat (first | rfl | split <;> try contradiction)
  | _ =>
    dsimp only [execInstPure, execInstWithSvc, evalAlu, evalTest, evalUnary, evalImul2, evalImul3, evalMulDiv, evalShift,
      evalShldShrd, evalBitTest, evalPopcnt, evalAndn, evalBextr, evalBlsi, evalBlsmsk,
      evalBlsr, evalBzhi, evalMulx, evalPdep, evalPext, evalRorx, evalShiftX, evalAdcxAdox,
      evalCmpxchg16b, evalXadd, evalCpuid, evalXgetbv, evalMovbeLoad, evalMovbeStore,
      evalCrc32, evalPushf, evalPopf, evalLahf, evalSahf, evalLods, evalSseMove128,
      evalMovScalar, evalMovqXmm, evalSseHalfMem, evalSseBitwise, evalSsePackedInt,
      evalSsePackedIntExt, evalPalignr, evalSsePmovExt, evalPextr, evalPinsr, evalPinsrw,
      evalPextrw41, evalPtest, evalPcmpStr, evalSseBlendImm, evalSseBlendVar, evalSseShufFp,
      evalSseMovmskFp, evalInsertps, evalExtractps, evalSseRound, evalSseCvt, evalSseFpBin,
      evalSseFpSqrt, evalSseFpCmp, evalSseFpLane, evalSsePackedFp, evalSsePackedFpCmp,
      evalCvtS2Si, evalCvtSi2S, evalMovnt128, evalMovntdqa, evalMovnti, evalLddqu,
      evalAesRound, evalAesImc, evalAesKeygenAssist, evalPclmulqdq, evalShaOp, evalSha1Rnds4,
      evalGf2p8Affine, evalGf2p8Mul, evalVaesRound, evalVaesImc, evalVaesKeygenAssist,
      evalVpclmulqdq, evalVgf2p8Affine, evalVgf2p8Mul, evalRdrand, evalRdseed, evalRdtsc,
      evalRdtscp, evalCacheFlush, evalVexMoveLoad, evalVexMoveStore, evalVexBitwise,
      evalVexPackedInt, evalVexPackedIntExt, evalVexShiftImm, evalVexShiftReg, evalVexVarShift,
      evalVexShuffle, evalVexPalignr, evalVexPerm, evalVexPerm2x128, evalVexBroadcast,
      evalVexInsert128, evalVexExtract128, evalVexBlendImm, evalVexBlendVar, evalVexPmovExt,
      evalVexTest, evalVexMovmsk, evalVexMaskmovLoad, evalVexMaskmovStore, evalVexMovdToXmm,
      evalVexMovdFromXmm, evalVexMovqToXmm, evalVexMovqFromXmm, evalVexMovqXmm,
      evalVexMovqStore, evalVexPextr, evalVexPinsr, evalVexScalarFp, evalVexScalarFpCmp,
      evalVexUcomi, evalVexScalarCvt, evalVexCvtFpToGp, evalVexCvtGpToFp, evalVexPackedFp,
      evalVexPackedFpCmp, evalVexShufFp, evalVexFpLane, evalVexRound, evalVexCvt, evalVexFma,
      evalVexMovScalarLoad, evalVexMovScalarStore, evalVexMovScalarReg, evalVexHalfMemLoad,
      evalVexHalfMemStore, evalVexInsertps, evalVexExtractps, evalVcvtph2ps, evalVcvtps2ph,
      evalVzeroupper, evalVzeroall, evalOpmaskBin, evalOpmaskNot, evalOpmaskShift,
      evalOpmaskMov, evalOpmaskTest, evalEvexMove, evalEvexBin, evalEvexBinImm, evalEvexUnary,
      evalEvexTernary, evalEvexBroadcast, evalEvexBroadcastGpr, evalEvexLaneXfer,
      evalEvexCmpMask, evalEvexVecMaskCvt, evalEvexCompressExpand, evalEvexMovGpr,
      evalEvexMovq, EvalResult.pure, EvalResult.fault]
    repeat (first | rfl | split)

private theorem cpu_writeRmOperand {O V : Type} [AsmCore.VmMeta V]
    {s s' : CpuState O V} {sz : OpSize} {dst : RmOperand} {v : BitVec 64} {len : Nat}
    (h : writeRmOperand s sz dst v len = .ok s') : s'.cpu = s.cpu := by
  unfold writeRmOperand at h
  cases dst with
  | reg r => cases h; cases sz <;> rfl
  | reg8 r => cases h; rfl
  | mem a =>
    dsimp only at h
    cases hw : writeOpSize s.mem sz (evalAddr s a len) v <;> rw [hw] at h <;> cases h; rfl

private theorem cpu_writePextrDst {O V : Type} [AsmCore.VmMeta V]
    {s s' : CpuState O V} {sz : OpSize} {dst : RmOperand} {v : BitVec 64} {len : Nat}
    (h : writePextrDst s sz dst v len = .ok s') : s'.cpu = s.cpu := by
  unfold writePextrDst at h
  cases dst with
  | reg r => cases h; rfl
  | reg8 r => cases h; rfl
  | mem a =>
    dsimp only at h
    cases hw : writeOpSize s.mem sz (evalAddr s a len) v <;> rw [hw] at h <;> cases h; rfl

private theorem evalAlu_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (op : AluOp) (sz : OpSize) (dst : RmOperand) (src : Operand) (len : Nat) (s : CpuState O V) :
    (evalAlu op sz dst src len s).state.cpu = s.cpu := by
  unfold evalAlu
  cases readRmOperand s sz dst len <;> try rfl
  cases readOperand s sz src len <;> try rfl
  dsimp only
  cases op <;> dsimp only <;>
    (try split) <;>
    first
    | rfl
    | contradiction
    | (split
       · rfl
       · rename_i h; have h' := cpu_writeRmOperand h; exact h')

private theorem evalUnary_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (op : UnaryOp) (sz : OpSize) (dst : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalUnary op sz dst len s).state.cpu = s.cpu := by
  dsimp only [evalUnary, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  (repeat (first | rfl | (split <;> try dsimp only))) <;>
    (try dsimp only [CpuState.setRip, CpuState.setRFlags]) <;>
    exact cpu_writeRmOperand ‹_›

private theorem evalShift_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (op : ShiftOp) (sz : OpSize) (dst : RmOperand) (cnt : ShiftCount) (len : Nat) (s : CpuState O V) :
    (evalShift op sz dst cnt len s).state.cpu = s.cpu := by
  unfold evalShift
  cases readRmOperand s sz dst len <;> try rfl
  dsimp only
  generalize (readShiftCount s cnt &&& if sz == .Q64 then 63 else 31) = c
  split
  · split
    · rfl
    · rename_i h; have h' := cpu_writeRmOperand h; exact h'
  · cases h : writeRmOperand s sz dst _ len with
    | error _ => rfl
    | ok s' => have h' := cpu_writeRmOperand h; exact h'

private theorem evalShldShrd_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (isLeft : Bool) (sz : OpSize) (dst : RmOperand) (src : Reg64) (cnt : ShiftCount) (len : Nat) (s : CpuState O V) :
    (evalShldShrd isLeft sz dst src cnt len s).state.cpu = s.cpu := by
  unfold evalShldShrd
  cases readRmOperand s sz dst len <;> try rfl
  dsimp only
  generalize (readShiftCount s cnt &&& if sz == .Q64 then 63 else 31) = c
  split
  · split
    · rfl
    · rename_i h; have h' := cpu_writeRmOperand h; exact h'
  · split
    · split
      · rfl
      · rename_i h; have h' := cpu_writeRmOperand h; exact h'
    · split
      · rfl
      · rename_i h; have h' := cpu_writeRmOperand h; exact h'

private theorem evalBitTest_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (op : BitTestOp) (sz : OpSize) (dst : RmOperand) (bit : Operand) (len : Nat) (s : CpuState O V) :
    (evalBitTest op sz dst bit len s).state.cpu = s.cpu := by
  dsimp only [evalBitTest, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  (repeat (first | rfl | (split <;> try dsimp only))) <;>
    (try dsimp only [CpuState.setRip, CpuState.setRFlags]) <;>
    exact cpu_writeRmOperand ‹_›

private theorem evalCmpxchg_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalCmpxchg sz dst src len s).state.cpu = s.cpu := by
  unfold evalCmpxchg
  cases readRmOperand s sz dst len <;> try rfl
  cases readRmOperand s sz src len <;> try rfl
  dsimp only; split
  · split
    · rfl
    · rename_i h; have h' := cpu_writeRmOperand h; exact h'
  · cases dst <;> dsimp only <;> (try split) <;> first | rfl | (cases sz <;> rfl)

private theorem evalXadd_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalXadd sz dst src len s).state.cpu = s.cpu := by
  unfold evalXadd
  split
  · rfl
  · rfl
  · dsimp only
    cases dst <;> dsimp only <;>
      (split
       · rfl
       · rename_i h1
         split
         · rfl
         · rename_i h2
           have h1' := cpu_writeRmOperand h1
           have h2' := cpu_writeRmOperand h2
           exact h2'.trans h1')

private theorem evalMulDiv_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (op : MulDivOp) (sz : OpSize) (src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalMulDiv op sz src len s).state.cpu = s.cpu := by
  dsimp only [evalMulDiv, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  repeat (first | rfl | (split <;> try dsimp only))

private theorem evalSseWriteRm_cpu_eq {O V : Type} [AsmCore.VmMeta V]
    (inst : Instr) (len : Nat) (s : CpuState O V)
    (h : match inst with
      | .mov .. | .xchg .. | .setcc .. | .pop .. | .xchgMem .. | .movdFromXmm .. | .movqFromXmm ..
      | .pextr .. | .pextrw41 .. | .extractps ..
      | .vexMovdFromXmm .. | .vexMovqFromXmm .. | .vexPextr .. | .vexExtractps ..
      | .evexMovGpr .. => True
      | _ => False) :
    (execInstPure inst len s).state.cpu = s.cpu := by
  cases inst <;> try exact False.elim h
  all_goals
    dsimp only [execInstPure, execInstWithSvc, evalPextr, evalPextrw41, evalExtractps,
      evalVexMovdFromXmm, evalVexMovqFromXmm, evalVexPextr, evalVexExtractps, evalEvexMovGpr,
      CpuState.writeRegSize, CpuState.writeZmm, EvalResult.pure, EvalResult.fault]
    (repeat (first | rfl | (split <;> try dsimp only))) <;>
      (try dsimp only [CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64]) <;>
      first
      | (rename_i h; have h' := cpu_writeRmOperand h; exact h')
      | (rename_i h; have h' := cpu_writePextrDst h; exact h')
      | (refine (cpu_writeRmOperand ‹_›).trans ?_; exact cpu_writeRmOperand ‹_›)
      | (split
         · rfl
         · rename_i h1
           split
           · rfl
           · rename_i h2
             have h1' := cpu_writeRmOperand h1
             have h2' := cpu_writeRmOperand h2
             exact h2'.trans h1')

private theorem execInstPure_cpu_eq_vex_evex {O V : Type} [AsmCore.VmMeta V]
    (inst : Instr) (len : Nat) (s : CpuState O V)
    (h : match inst with
      | .vzeroupper | .vzeroall | .vexMoveLoad .. | .vexMoveStore .. | .vexMovdToXmm ..
      | .vexMovqToXmm .. | .vexMovqXmm .. | .vexMovqStore .. | .vexMovScalarLoad ..
      | .vexMovScalarStore .. | .vexMovScalarReg .. | .vexHalfMemLoad .. | .vexHalfMemStore ..
      | .vexBitwise .. | .vexTest .. | .vexMovmsk .. | .vexPackedInt .. | .vexPackedIntExt ..
      | .vexShuffle .. | .vexShiftImm .. | .vexShiftReg .. | .vexVarShift .. | .vexPalignr ..
      | .vexBlendImm .. | .vexBlendVar .. | .vexPmovExt .. | .vexPinsr .. | .vexInsertps ..
      | .vexBroadcast .. | .vexInsert128 .. | .vexExtract128 .. | .vexPerm2x128 .. | .vexPerm ..
      | .vexShufFp .. | .vexFpLane .. | .vexMaskmovLoad .. | .vexMaskmovStore ..
      | .vexScalarFp .. | .vexScalarFpCmp .. | .vexUcomi .. | .vexScalarCvt ..
      | .vexCvtFpToGp .. | .vexCvtGpToFp .. | .vexPackedFp .. | .vexPackedFpCmp ..
      | .vexCvt .. | .vexRound .. | .vcvtph2ps .. | .vcvtps2ph .. | .vexFma ..
      | .vaesRound .. | .vaesImc .. | .vaesKeygenAssist .. | .vpclmulqdq ..
      | .vgf2p8Affine .. | .vgf2p8Mul ..
      | .opmaskMov .. | .opmaskBin .. | .opmaskNot .. | .opmaskShift .. | .opmaskTest ..
      | .evexMove .. | .evexMovq .. | .evexUnary .. | .evexBin .. | .evexBinImm ..
      | .evexTernary .. | .evexCmpMask .. | .evexVecMaskCvt .. | .evexBroadcast ..
      | .evexBroadcastGpr .. | .evexLaneXfer .. | .evexCompressExpand .. => True
      | _ => False) :
    (execInstPure inst len s).state.cpu = s.cpu := by
  cases inst <;> try exact False.elim h
  all_goals
    dsimp only [execInstPure, execInstWithSvc, evalVzeroupper, evalVzeroall,
      evalVexMoveLoad, evalVexMoveStore, evalVexMovdToXmm, evalVexMovqToXmm, evalVexMovqXmm,
      evalVexMovqStore, evalVexMovScalarLoad, evalVexMovScalarStore, evalVexMovScalarReg,
      evalVexHalfMemLoad, evalVexHalfMemStore, evalVexBitwise, evalVexTest, evalVexMovmsk,
      evalVexPackedInt, evalVexPackedIntExt, evalVexShuffle, evalVexShiftImm, evalVexShiftReg,
      evalVexVarShift, evalVexPalignr, evalVexBlendImm, evalVexBlendVar, evalVexPmovExt,
      evalVexPinsr, evalVexInsertps, evalVexBroadcast, evalVexInsert128, evalVexExtract128,
      evalVexPerm2x128, evalVexPerm, evalVexShufFp, evalVexFpLane, evalVexMaskmovLoad,
      evalVexMaskmovStore, evalVexScalarFp, evalVexScalarFpCmp, evalVexUcomi, evalSseFpCmp, evalVexScalarCvt,
      evalVexCvtFpToGp, evalVexCvtGpToFp, evalCvtS2Si, evalCvtSi2S, evalVexPackedFp, evalVexPackedFpCmp, evalVexCvt,
      evalVexRound, evalVcvtph2ps, evalVcvtps2ph, evalVexFma,
      evalVaesRound, evalVaesImc, evalVaesKeygenAssist, evalVpclmulqdq, evalVgf2p8Affine, evalVgf2p8Mul,
      evalOpmaskBin, evalOpmaskNot, evalOpmaskShift, evalOpmaskMov, evalOpmaskTest,
      evalEvexMove, evalEvexMovq, evalEvexUnary, evalEvexBin, evalEvexBinImm, evalEvexTernary,
      evalEvexCmpMask, evalEvexVecMaskCvt, evalEvexBroadcast, evalEvexBroadcastGpr,
      evalEvexLaneXfer, evalEvexCompressExpand,
      writeVexWidth, writeZmmWidth, CpuState.writeRegSize, CpuState.writeZmm,
      EvalResult.pure, EvalResult.fault]
    repeat (first | rfl | split)

/-- Every non-`SYSCALL` instruction preserves `s.cpu` (`noSyscalls` also preserves `s.cpu`). -/
theorem execInstPure_cpu_eq {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (inst : Instr) (len : Nat) (s : CpuState OsExt VmExt) :
    (execInstPure inst len s).state.cpu = s.cpu := by
  cases inst with
  | alu op sz dst src => exact evalAlu_cpu_eq op sz dst src len s
  | lockAlu op sz addr src => exact evalAlu_cpu_eq op sz (.mem addr) src len s
  | unary op sz dst => exact evalUnary_cpu_eq op sz dst len s
  | lockIncDec op sz addr => exact evalUnary_cpu_eq op sz (.mem addr) len s
  | mulDiv op sz src => exact evalMulDiv_cpu_eq op sz src len s
  | shift op sz dst cnt => exact evalShift_cpu_eq op sz dst cnt len s
  | shld sz dst src cnt => exact evalShldShrd_cpu_eq true sz dst src cnt len s
  | shrd sz dst src cnt => exact evalShldShrd_cpu_eq false sz dst src cnt len s
  | bitTest op sz dst bit => exact evalBitTest_cpu_eq op sz dst bit len s
  | lockBitTest op sz addr bit => exact evalBitTest_cpu_eq op sz (.mem addr) bit len s
  | cmpxchg sz dst src => exact evalCmpxchg_cpu_eq sz dst src len s
  | lockCmpxchg sz addr src => exact evalCmpxchg_cpu_eq sz (.mem addr) src len s
  | xadd sz dst src => exact evalXadd_cpu_eq sz dst src len s
  | lockXadd sz addr src => exact evalXadd_cpu_eq sz (.mem addr) src len s
  | _ =>
    first
    | exact evalSseWriteRm_cpu_eq _ len s trivial
    | exact execInstPure_cpu_eq_vex_evex _ len s trivial
    | (dsimp only [execInstPure, execInstWithSvc, noSyscalls, evalTest, evalImul2, evalImul3,
        evalImulBin, evalBitScan, evalBitCount, evalPopcnt, evalAndn, evalBextr, evalBlsi,
        evalBlsmsk, evalBlsr, evalBzhi, evalMulx, evalPdep, evalPext, evalRorx, evalShiftX,
        evalAdcxAdox, evalCmpxchg16b, evalCpuid, evalXgetbv, evalMovbeLoad, evalMovbeStore,
        evalCrc32, evalPushf, evalPopf, evalLahf, evalSahf, evalLods, evalSseMove128,
        evalMovScalar, evalMovqXmm, evalSseHalfMem, evalSseBitwise, evalSsePackedInt,
        evalSsePackedIntExt, evalPalignr, evalSsePmovExt, evalPinsr, evalPinsrw,
        evalPtest, evalPcmpStr, evalSseBlendImm, evalSseBlendVar, evalSseShufFp,
        evalSseMovmskFp, evalInsertps, evalSseRound, evalSseCvt, evalSseFpBin,
        evalSseFpSqrt, evalSseFpCmp, evalSseFpLane, evalSsePackedFp, evalSsePackedFpCmp,
        evalCvtS2Si, evalCvtSi2S, evalMovnt128, evalMovntdqa, evalMovnti, evalLddqu,
        evalAesRound, evalAesImc, evalAesKeygenAssist, evalPclmulqdq, evalShaOp, evalSha1Rnds4,
        evalGf2p8Affine, evalGf2p8Mul, evalRdrand, evalRdseed, evalRdtsc, evalRdtscp,
        evalCacheFlush, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
       repeat (first | rfl | (split <;> try dsimp only)))

/-- True iff `inst` is `LDMXCSR`, the sole architectural instruction that overwrites MXCSR control
    or reserved bits (`[31:6]`). -/
@[expose] def isLdmxcsr : Instr → Bool
  | .ldmxcsr _ => true
  | _ => false

theorem not_ldmxcsr_of_running_empty {inst : Instr} {len : Nat} {s : X86.State}
    (hmem : s.mem = AsmCore.Mem.empty)
    (hrun : (execInstPure inst len s).state.status = .Running) :
    isLdmxcsr inst = false := by
  cases inst with
  | ldmxcsr src =>
    exfalso
    dsimp only [execInstPure, execInstWithSvc, readOpSize] at hrun
    have hcr : s.mem.canRead (evalAddr s src len) OpSize.D32.bytes = false := by
      rw [hmem]; rfl
    simp only [hcr, Bool.not_false, ↓reduceIte, EvalResult.fault] at hrun
    cases hrun
  | _ => rfl

private theorem mxcsr_or_mask_eq {m f : BitVec 32} (hf : (f &&& mxcsrCtrlMaskAll) = 0#32) :
    ((m ||| f) &&& mxcsrCtrlMaskAll) = (m &&& mxcsrCtrlMaskAll) := by
  rw [BitVec.and_or_distrib_right, hf, BitVec.or_zero]

private theorem mxcsrFlag_or_zero {f1 f2 : BitVec 32}
    (h1 : (f1 &&& mxcsrCtrlMaskAll) = 0#32) (h2 : (f2 &&& mxcsrCtrlMaskAll) = 0#32) :
    ((f1 ||| f2) &&& mxcsrCtrlMaskAll) = 0#32 := by
  rw [BitVec.and_or_distrib_right, h1, h2, BitVec.or_zero]

private theorem mxcsrZero_mask : (0#32 &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrZeroOfNat_mask : (BitVec.ofNat 32 0 &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrIE_mask : (mxcsrIE &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrDE_mask : (mxcsrDE &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrZE_mask : (mxcsrZE &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrOE_mask : (mxcsrOE &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrUE_mask : (mxcsrUE &&& mxcsrCtrlMaskAll) = 0#32 := by decide
private theorem mxcsrPE_mask : (mxcsrPE &&& mxcsrCtrlMaskAll) = 0#32 := by decide

private theorem fpDenormFlag1_mask (fmt : FpFormat) (a : BitVec fmt.width) :
    (fpDenormFlag1 fmt a &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpDenormFlag1; split <;> first | exact mxcsrDE_mask | exact mxcsrZeroOfNat_mask

private theorem fpDenormFlag2_mask (fmt : FpFormat) (a b : BitVec fmt.width) :
    (fpDenormFlag2 fmt a b &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpDenormFlag2; split <;> first | exact mxcsrDE_mask | exact mxcsrZeroOfNat_mask

private theorem fpDenormFlag3_mask (fmt : FpFormat) (a b c : BitVec fmt.width) :
    (fpDenormFlag3 fmt a b c &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpDenormFlag3; split <;> first | exact mxcsrDE_mask | exact mxcsrZeroOfNat_mask

private theorem processNaNs2_mask (fmt : FpFormat) (a b : BitVec fmt.width)
    {res : BitVec fmt.width × BitVec 32} (h : processNaNs2 fmt a b = some res) :
    (res.2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold processNaNs2 at h
  cases ha : fmt.unpackFp a <;> cases hb : fmt.unpackFp b <;> simp only [ha, hb] at h <;>
    try cases h
  all_goals (split <;> first | exact mxcsrIE_mask | exact mxcsrZero_mask)

private theorem processNaNs3_mask (fmt : FpFormat) (a b c : BitVec fmt.width)
    {res : BitVec fmt.width × BitVec 32} (h : processNaNs3 fmt a b c = some res) :
    (res.2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold processNaNs3 at h
  dsimp only at h
  split at h
  · cases h; split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  · split at h
    · cases h; split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
    · split at h
      · cases h; split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
      · cases h

private theorem roundDyadic_mask (fmt : FpFormat) (rm : FpRoundMode) (sign : Bool)
    (sig : Nat) (exp2 : Int) (stickyIn : Bool) :
    ((roundDyadic fmt rm sign sig exp2 stickyIn).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold roundDyadic
  split
  · exact mxcsrZero_mask
  · extract_lets; split; extract_lets; split
    split
    · exact mxcsrFlag_or_zero mxcsrOE_mask mxcsrPE_mask
    · extract_lets _ flags
      have hfl : (flags &&& mxcsrCtrlMaskAll) = 0#32 := by
        dsimp only [flags]
        exact mxcsrFlag_or_zero
          (by split <;> first | exact mxcsrUE_mask | exact mxcsrZero_mask)
          (by split <;> first | exact mxcsrPE_mask | exact mxcsrZero_mask)
      split <;> exact hfl

private theorem addFiniteDyadic_mask (fmt : FpFormat) (rm : FpRoundMode)
    (signA : Bool) (sigA : Nat) (expA : Int) (signB : Bool) (sigB : Nat) (expB : Int) :
    ((addFiniteDyadic fmt rm signA sigA expA signB sigB expB).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold addFiniteDyadic
  split; extract_lets; split
  split
  · exact roundDyadic_mask ..
  · split
    · split
      · exact mxcsrZero_mask
      · split <;> exact roundDyadic_mask ..
    · exact roundDyadic_mask ..

private theorem addFiniteDyadicWide_mask (fmt : FpFormat) (rm : FpRoundMode)
    (signA : Bool) (sigA : Nat) (expA : Int) (signB : Bool) (sigB : Nat) (expB : Int) :
    ((addFiniteDyadicWide fmt rm signA sigA expA signB sigB expB).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold addFiniteDyadicWide
  split; extract_lets; split
  split
  · exact roundDyadic_mask ..
  · split
    · split
      · exact mxcsrZero_mask
      · split <;> exact roundDyadic_mask ..
    · exact roundDyadic_mask ..

private theorem fpAdd_mask (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    ((fpAdd fmt rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpAdd
  cases hp : processNaNs2 fmt a b with
  | some res => exact processNaNs2_mask fmt a b hp
  | none =>
    dsimp only
    cases fmt.unpackFp a <;> cases fmt.unpackFp b <;> dsimp only <;>
      first
      | exact mxcsrZeroOfNat_mask
      | exact fpDenormFlag2_mask ..
      | (split <;> first | exact mxcsrZeroOfNat_mask | exact mxcsrIE_mask)
      | exact mxcsrFlag_or_zero (addFiniteDyadic_mask ..) (fpDenormFlag2_mask ..)

private theorem fpSub_mask (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    ((fpSub fmt rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpSub
  cases hp : processNaNs2 fmt a b with
  | some res => exact processNaNs2_mask fmt a b hp
  | none => exact fpAdd_mask ..

private theorem fpMul_mask (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    ((fpMul fmt rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpMul
  cases hp : processNaNs2 fmt a b with
  | some res => exact processNaNs2_mask fmt a b hp
  | none =>
    dsimp only
    split <;>
      first
      | exact mxcsrZeroOfNat_mask
      | exact mxcsrIE_mask
      | exact fpDenormFlag2_mask ..
      | exact mxcsrFlag_or_zero (roundDyadic_mask ..) (fpDenormFlag2_mask ..)

private theorem fpDiv_mask (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    ((fpDiv fmt rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpDiv
  cases hp : processNaNs2 fmt a b with
  | some res => exact processNaNs2_mask fmt a b hp
  | none =>
    dsimp only
    split <;>
      first
      | exact mxcsrZeroOfNat_mask
      | exact mxcsrIE_mask
      | exact mxcsrZE_mask
      | exact fpDenormFlag2_mask ..
      | exact mxcsrFlag_or_zero (roundDyadic_mask ..) (fpDenormFlag2_mask ..)

private theorem fpSqrt_mask (fmt : FpFormat) (rm : FpRoundMode) (a : BitVec fmt.width) :
    ((fpSqrt fmt rm a).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpSqrt
  cases fmt.unpackFp a with
  | nan s => cases s <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  | inf s => cases s <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  | zero _ => exact mxcsrZeroOfNat_mask
  | finite s _ _ =>
    cases s
    · exact mxcsrFlag_or_zero (roundDyadic_mask ..) (fpDenormFlag1_mask ..)
    · exact mxcsrIE_mask

private theorem fpMin_mask (fmt : FpFormat) (a b : BitVec fmt.width) :
    ((fpMin fmt a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpMin; dsimp only; split <;> first | exact mxcsrIE_mask | exact fpDenormFlag2_mask ..

private theorem fpMax_mask (fmt : FpFormat) (a b : BitVec fmt.width) :
    ((fpMax fmt a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpMax; dsimp only; split <;> first | exact mxcsrIE_mask | exact fpDenormFlag2_mask ..

private theorem fpCmp_mask (fmt : FpFormat) (ordered : Bool) (a b : BitVec fmt.width) :
    ((fpCmp fmt ordered a b).mxcsrFlags &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpCmp; dsimp only
  split
  · dsimp only; split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  · split <;> try split
    all_goals exact fpDenormFlag2_mask ..

private theorem cvtSi2Fp_mask (fmt : FpFormat) {w : Nat} (rm : FpRoundMode) (x : BitVec w) :
    ((cvtSi2Fp fmt rm x).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold cvtSi2Fp; dsimp only
  split
  · exact mxcsrZero_mask
  · exact roundDyadic_mask ..

private theorem cvtFp2Si_mask (fmt : FpFormat) (w : Nat) (rm : FpRoundMode) (x : BitVec fmt.width) :
    ((cvtFp2Si fmt w rm x).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold cvtFp2Si; dsimp only
  cases fmt.unpackFp x with
  | nan _ | inf _ => exact mxcsrIE_mask
  | zero _ => exact mxcsrZero_mask
  | finite _ _ _ =>
    repeat (first | exact mxcsrIE_mask | exact mxcsrPE_mask | exact mxcsrZero_mask | split)

private theorem fpConvert_mask (src dst : FpFormat) (rm : FpRoundMode) (x : BitVec src.width) :
    ((fpConvert src dst rm x).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpConvert; dsimp only
  cases src.unpackFp x with
  | nan s => dsimp only; split <;> first | exact mxcsrIE_mask | exact mxcsrZero_mask
  | inf _ | zero _ => exact mxcsrZero_mask
  | finite _ _ _ => exact mxcsrFlag_or_zero (roundDyadic_mask ..) (fpDenormFlag1_mask ..)

private theorem fpCmpPred_mask (fmt : FpFormat) (pred3 : Nat) (a b : BitVec fmt.width) :
    ((fpCmpPred fmt pred3 a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpCmpPred; dsimp only
  split
  · split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  · exact fpDenormFlag2_mask ..

private theorem fpRoundToInt_mask (fmt : FpFormat) (rm : FpRoundMode) (suppressPE : Bool)
    (x : BitVec fmt.width) :
    ((fpRoundToInt fmt rm suppressPE x).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpRoundToInt
  split
  · dsimp only; split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  · exact mxcsrZeroOfNat_mask
  · exact mxcsrZeroOfNat_mask
  · split
    · exact mxcsrZeroOfNat_mask
    · extract_lets; split; extract_lets _ _ _ flags
      have hfl : (flags &&& mxcsrCtrlMaskAll) = 0#32 := by
        dsimp only [flags]
        split <;> first | exact mxcsrPE_mask | exact mxcsrZeroOfNat_mask
      split <;> exact hfl

private theorem f16ToF32WithFlags_mask (bits : BitVec 16) :
    ((f16ToF32WithFlags bits).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold f16ToF32WithFlags; dsimp only
  cases fpFormat16.unpackFp bits with
  | nan _ => dsimp only; split <;> first | exact mxcsrIE_mask | exact mxcsrZero_mask
  | inf _ | zero _ | finite _ _ _ => exact mxcsrZero_mask

private theorem fpFma_mask (fmt : FpFormat) (rm : FpRoundMode) (negProd negAdd : Bool)
    (a b c : BitVec fmt.width) :
    ((fpFma fmt rm negProd negAdd a b c).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpFma
  cases hp : processNaNs3 fmt a b c with
  | some res => exact processNaNs3_mask fmt a b c hp
  | none =>
    dsimp only
    split <;>
      first
      | exact mxcsrZeroOfNat_mask
      | exact mxcsrIE_mask
      | exact fpDenormFlag3_mask ..
      | (split <;> first | exact fpDenormFlag3_mask .. | exact mxcsrIE_mask)
      | exact mxcsrFlag_or_zero (roundDyadic_mask ..) (fpDenormFlag3_mask ..)
      | exact mxcsrFlag_or_zero (addFiniteDyadicWide_mask ..) (fpDenormFlag3_mask ..)

private theorem cvtss2sd_mask (x : BitVec 32) (rm : FpRoundMode) :
    ((cvtss2sd x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpConvert_mask ..
private theorem cvtsd2ss_mask (x : BitVec 64) (rm : FpRoundMode) :
    ((cvtsd2ss x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpConvert_mask ..
private theorem cvtsi2ss32_mask (x : BitVec 32) (rm : FpRoundMode) :
    ((cvtsi2ss32 x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := cvtSi2Fp_mask ..
private theorem cvtsi2sd32_mask (x : BitVec 32) (rm : FpRoundMode) :
    ((cvtsi2sd32 x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := cvtSi2Fp_mask ..
private theorem cvtss2si32_mask (x : BitVec 32) (rm : FpRoundMode) :
    ((cvtss2si32 x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := cvtFp2Si_mask ..
private theorem cvtsd2si32_mask (x : BitVec 64) (rm : FpRoundMode) :
    ((cvtsd2si32 x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := cvtFp2Si_mask ..
private theorem roundss_mask (x : BitVec 32) (rm : FpRoundMode) (s : Bool) :
    ((roundss x rm s).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpRoundToInt_mask ..
private theorem roundsd_mask (x : BitVec 64) (rm : FpRoundMode) (s : Bool) :
    ((roundsd x rm s).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpRoundToInt_mask ..
private theorem f32ToF16WithFlags_mask (x : BitVec 32) (rm : FpRoundMode) :
    ((f32ToF16WithFlags x rm).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpConvert_mask ..
private theorem fmaF32WithFlags_mask (a b c : BitVec 32) (rm : FpRoundMode) (np na : Bool) :
    ((fmaF32WithFlags a b c rm np na).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpFma_mask ..
private theorem fmaF64WithFlags_mask (a b c : BitVec 64) (rm : FpRoundMode) (np na : Bool) :
    ((fmaF64WithFlags a b c rm np na).2 &&& mxcsrCtrlMaskAll) = 0#32 := fpFma_mask ..

private theorem fpCmpPred5_mask (fmt : FpFormat) (imm : BitVec 8) (a b : BitVec fmt.width) :
    ((fpCmpPred5 fmt imm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold fpCmpPred5
  extract_lets _ _ _ _ _ flags _ _
  change (flags &&& mxcsrCtrlMaskAll) = 0#32
  dsimp only [flags]
  split
  · split <;> first | exact mxcsrIE_mask | exact mxcsrZeroOfNat_mask
  · exact fpDenormFlag2_mask ..

private theorem computePackedPs_mask (op : SsePackedFpOp) (rm : FpRoundMode) (a b : BitVec 128) :
    ((computePackedPs op rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold computePackedPs
  cases op
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpAdd_mask ..) (fpAdd_mask ..)) (fpAdd_mask ..)) (fpAdd_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpSub_mask ..) (fpSub_mask ..)) (fpSub_mask ..)) (fpSub_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpMul_mask ..) (fpMul_mask ..)) (fpMul_mask ..)) (fpMul_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpDiv_mask ..) (fpDiv_mask ..)) (fpDiv_mask ..)) (fpDiv_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpSqrt_mask ..) (fpSqrt_mask ..)) (fpSqrt_mask ..)) (fpSqrt_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpMin_mask ..) (fpMin_mask ..)) (fpMin_mask ..)) (fpMin_mask ..)
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero (fpMax_mask ..) (fpMax_mask ..)) (fpMax_mask ..)) (fpMax_mask ..)

private theorem computePackedPd_mask (op : SsePackedFpOp) (rm : FpRoundMode) (a b : BitVec 128) :
    ((computePackedPd op rm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold computePackedPd
  cases op
  · exact mxcsrFlag_or_zero (fpAdd_mask ..) (fpAdd_mask ..)
  · exact mxcsrFlag_or_zero (fpSub_mask ..) (fpSub_mask ..)
  · exact mxcsrFlag_or_zero (fpMul_mask ..) (fpMul_mask ..)
  · exact mxcsrFlag_or_zero (fpDiv_mask ..) (fpDiv_mask ..)
  · exact mxcsrFlag_or_zero (fpSqrt_mask ..) (fpSqrt_mask ..)
  · exact mxcsrFlag_or_zero (fpMin_mask ..) (fpMin_mask ..)
  · exact mxcsrFlag_or_zero (fpMax_mask ..) (fpMax_mask ..)

private theorem computePackedFpCmp_mask (w : SsePackedFpWidth) (pred3 : Nat) (a b : BitVec 128) :
    ((computePackedFpCmp w pred3 a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold computePackedFpCmp
  cases w
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero
      (fpCmpPred_mask ..) (fpCmpPred_mask ..)) (fpCmpPred_mask ..)) (fpCmpPred_mask ..)
  · exact mxcsrFlag_or_zero (fpCmpPred_mask ..) (fpCmpPred_mask ..)

private theorem computeVexPackedFpCmp128_mask (fpW : SsePackedFpWidth) (imm : BitVec 8)
    (a b : BitVec 128) :
    ((computeVexPackedFpCmp128 fpW imm a b).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold computeVexPackedFpCmp128
  cases fpW
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero
      (fpCmpPred5_mask ..) (fpCmpPred5_mask ..)) (fpCmpPred5_mask ..)) (fpCmpPred5_mask ..)
  · exact mxcsrFlag_or_zero (fpCmpPred5_mask ..) (fpCmpPred5_mask ..)

private theorem computeRoundPacked128_mask (isPd : Bool) (rm : FpRoundMode) (suppressPE : Bool)
    (v : BitVec 128) :
    ((computeRoundPacked128 isPd rm suppressPE v).2 &&& mxcsrCtrlMaskAll) = 0#32 := by
  unfold computeRoundPacked128
  cases isPd
  · exact mxcsrFlag_or_zero (mxcsrFlag_or_zero (mxcsrFlag_or_zero
      (fpRoundToInt_mask ..) (fpRoundToInt_mask ..)) (fpRoundToInt_mask ..)) (fpRoundToInt_mask ..)
  · exact mxcsrFlag_or_zero (fpRoundToInt_mask ..) (fpRoundToInt_mask ..)

private theorem mxcsr_writeRmOperand {O V : Type} [AsmCore.VmMeta V]
    {s s' : CpuState O V} {sz : OpSize} {dst : RmOperand} {v : BitVec 64} {len : Nat}
    (h : writeRmOperand s sz dst v len = .ok s') : s'.mxcsr = s.mxcsr := by
  unfold writeRmOperand at h
  cases dst with
  | reg r => cases h; cases sz <;> rfl
  | reg8 r => cases h; rfl
  | mem a =>
    dsimp only at h
    cases hw : writeOpSize s.mem sz (evalAddr s a len) v <;> rw [hw] at h <;> cases h; rfl

private theorem mxcsr_writePextrDst {O V : Type} [AsmCore.VmMeta V]
    {s s' : CpuState O V} {sz : OpSize} {dst : RmOperand} {v : BitVec 64} {len : Nat}
    (h : writePextrDst s sz dst v len = .ok s') : s'.mxcsr = s.mxcsr := by
  unfold writePextrDst at h
  cases dst with
  | reg r => cases h; rfl
  | reg8 r => cases h; rfl
  | mem a =>
    dsimp only at h
    cases hw : writeOpSize s.mem sz (evalAddr s a len) v <;> rw [hw] at h <;> cases h; rfl

private theorem evalAlu_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (op : AluOp) (sz : OpSize) (dst : RmOperand) (src : Operand) (len : Nat) (s : CpuState O V) :
    (evalAlu op sz dst src len s).state.mxcsr = s.mxcsr := by
  unfold evalAlu
  cases readRmOperand s sz dst len <;> try rfl
  cases readOperand s sz src len <;> try rfl
  dsimp only
  cases op <;> dsimp only <;>
    (try split) <;>
    first
    | rfl
    | contradiction
    | (split
       · rfl
       · rename_i h; have h' := mxcsr_writeRmOperand h; exact h')

private theorem evalUnary_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (op : UnaryOp) (sz : OpSize) (dst : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalUnary op sz dst len s).state.mxcsr = s.mxcsr := by
  dsimp only [evalUnary, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  (repeat (first | rfl | (split <;> try dsimp only))) <;>
    (try dsimp only [CpuState.setRip, CpuState.setRFlags]) <;>
    exact mxcsr_writeRmOperand ‹_›

private theorem evalShift_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (op : ShiftOp) (sz : OpSize) (dst : RmOperand) (cnt : ShiftCount) (len : Nat) (s : CpuState O V) :
    (evalShift op sz dst cnt len s).state.mxcsr = s.mxcsr := by
  unfold evalShift
  cases readRmOperand s sz dst len <;> try rfl
  dsimp only
  generalize (readShiftCount s cnt &&& if sz == .Q64 then 63 else 31) = c
  split
  · split
    · rfl
    · rename_i h; have h' := mxcsr_writeRmOperand h; exact h'
  · cases h : writeRmOperand s sz dst _ len with
    | error _ => rfl
    | ok s' => have h' := mxcsr_writeRmOperand h; exact h'

private theorem evalShldShrd_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (isLeft : Bool) (sz : OpSize) (dst : RmOperand) (src : Reg64) (cnt : ShiftCount) (len : Nat)
    (s : CpuState O V) :
    (evalShldShrd isLeft sz dst src cnt len s).state.mxcsr = s.mxcsr := by
  unfold evalShldShrd
  cases readRmOperand s sz dst len <;> try rfl
  dsimp only
  generalize (readShiftCount s cnt &&& if sz == .Q64 then 63 else 31) = c
  split
  · split
    · rfl
    · rename_i h; have h' := mxcsr_writeRmOperand h; exact h'
  · split
    · split
      · rfl
      · rename_i h; have h' := mxcsr_writeRmOperand h; exact h'
    · split
      · rfl
      · rename_i h; have h' := mxcsr_writeRmOperand h; exact h'

private theorem evalBitTest_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (op : BitTestOp) (sz : OpSize) (dst : RmOperand) (bit : Operand) (len : Nat) (s : CpuState O V) :
    (evalBitTest op sz dst bit len s).state.mxcsr = s.mxcsr := by
  dsimp only [evalBitTest, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  (repeat (first | rfl | (split <;> try dsimp only))) <;>
    (try dsimp only [CpuState.setRip, CpuState.setRFlags]) <;>
    exact mxcsr_writeRmOperand ‹_›

private theorem evalCmpxchg_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalCmpxchg sz dst src len s).state.mxcsr = s.mxcsr := by
  unfold evalCmpxchg
  cases readRmOperand s sz dst len <;> try rfl
  cases readRmOperand s sz src len <;> try rfl
  dsimp only; split
  · split
    · rfl
    · rename_i h; have h' := mxcsr_writeRmOperand h; exact h'
  · cases dst <;> dsimp only <;> (try split) <;> first | rfl | (cases sz <;> rfl)

private theorem evalXadd_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (sz : OpSize) (dst src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalXadd sz dst src len s).state.mxcsr = s.mxcsr := by
  unfold evalXadd
  split
  · rfl
  · rfl
  · dsimp only
    cases dst <;> dsimp only <;>
      (split
       · rfl
       · rename_i h1
         split
         · rfl
         · rename_i h2
           have h1' := mxcsr_writeRmOperand h1
           have h2' := mxcsr_writeRmOperand h2
           exact h2'.trans h1')

private theorem evalMulDiv_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (op : MulDivOp) (sz : OpSize) (src : RmOperand) (len : Nat) (s : CpuState O V) :
    (evalMulDiv op sz src len s).state.mxcsr = s.mxcsr := by
  dsimp only [evalMulDiv, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
  repeat (first | rfl | (split <;> try dsimp only))

private theorem evalSseWriteRm_mxcsr_eq {O V : Type} [AsmCore.VmMeta V]
    (inst : Instr) (len : Nat) (s : CpuState O V)
    (h : match inst with
      | .mov .. | .xchg .. | .setcc .. | .pop .. | .xchgMem .. | .movdFromXmm .. | .movqFromXmm ..
      | .pextr .. | .pextrw41 .. | .extractps ..
      | .vexMovdFromXmm .. | .vexMovqFromXmm .. | .vexPextr .. | .vexExtractps ..
      | .evexMovGpr .. => True
      | _ => False) :
    (execInstPure inst len s).state.mxcsr = s.mxcsr := by
  cases inst <;> try exact False.elim h
  all_goals
    dsimp only [execInstPure, execInstWithSvc, evalPextr, evalPextrw41, evalExtractps,
      evalVexMovdFromXmm, evalVexMovqFromXmm, evalVexPextr, evalVexExtractps, evalEvexMovGpr,
      CpuState.writeRegSize, CpuState.writeZmm, EvalResult.pure, EvalResult.fault]
    (repeat (first | rfl | (split <;> try dsimp only))) <;>
      (try dsimp only [CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64]) <;>
      first
      | (rename_i h; have h' := mxcsr_writeRmOperand h; exact h')
      | (rename_i h; have h' := mxcsr_writePextrDst h; exact h')
      | (refine (mxcsr_writeRmOperand ‹_›).trans ?_; exact mxcsr_writeRmOperand ‹_›)
      | (split
         · rfl
         · rename_i h1
           split
           · rfl
           · rename_i h2
             have h1' := mxcsr_writeRmOperand h1
             have h2' := mxcsr_writeRmOperand h2
             exact h2'.trans h1')

private theorem evalSseFpBin_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (op : SseFpBinOp) (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm) (len : Nat)
    (s : CpuState O V) :
    ((evalSseFpBin op w dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSseFpBin
  split; · rfl
  cases w <;> dsimp only
  · cases readXmmRm32 s src len with
    | error _ => rfl
    | ok b =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      cases op
      · exact mxcsr_or_mask_eq (fpAdd_mask ..)
      · exact mxcsr_or_mask_eq (fpSub_mask ..)
      · exact mxcsr_or_mask_eq (fpMul_mask ..)
      · exact mxcsr_or_mask_eq (fpDiv_mask ..)
      · exact mxcsr_or_mask_eq (fpMin_mask ..)
      · exact mxcsr_or_mask_eq (fpMax_mask ..)
  · cases readXmmRm64 s src len with
    | error _ => rfl
    | ok b =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      cases op
      · exact mxcsr_or_mask_eq (fpAdd_mask ..)
      · exact mxcsr_or_mask_eq (fpSub_mask ..)
      · exact mxcsr_or_mask_eq (fpMul_mask ..)
      · exact mxcsr_or_mask_eq (fpDiv_mask ..)
      · exact mxcsr_or_mask_eq (fpMin_mask ..)
      · exact mxcsr_or_mask_eq (fpMax_mask ..)

private theorem evalSseFpSqrt_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm) (len : Nat) (s : CpuState O V) :
    ((evalSseFpSqrt w dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSseFpSqrt
  split; · rfl
  cases w <;> dsimp only
  · cases readXmmRm32 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpSqrt_mask ..)
  · cases readXmmRm64 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpSqrt_mask ..)

private theorem evalSseFpCmp_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (ordered : Bool) (w : SseScalarWidth) (lhs : XmmReg) (rhs : XmmRm) (len : Nat)
    (s : CpuState O V) :
    ((evalSseFpCmp ordered w lhs rhs len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSseFpCmp
  split; · rfl
  cases w <;> dsimp only
  · cases readXmmRm32 s rhs len with
    | error _ => rfl
    | ok b =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.setRFlags]
      cases ordered <;> exact mxcsr_or_mask_eq (fpCmp_mask ..)
  · cases readXmmRm64 s rhs len with
    | error _ => rfl
    | ok b =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.setRFlags]
      cases ordered <;> exact mxcsr_or_mask_eq (fpCmp_mask ..)

private theorem evalCvtSi2S_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (w : SseScalarWidth) (srcSz : OpSize) (dst : XmmReg) (src : RmOperand) (len : Nat)
    (s : CpuState O V) :
    ((evalCvtSi2S w srcSz dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalCvtSi2S
  split; · rfl
  cases readRmOperand s srcSz src len with
  | error _ => rfl
  | ok v =>
    cases w <;> dsimp only <;> split <;> exact mxcsr_or_mask_eq (cvtSi2Fp_mask ..)

private theorem evalCvtS2Si_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (trunc : Bool) (w : SseScalarWidth) (dstSz : OpSize) (dst : Reg64) (src : XmmRm) (len : Nat)
    (s : CpuState O V) :
    ((evalCvtS2Si trunc w dstSz dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalCvtS2Si
  split; · rfl
  cases w <;> dsimp only
  · cases readXmmRm32 s src len with
    | error _ => rfl
    | ok v =>
      dsimp only
      split <;> exact mxcsr_or_mask_eq (cvtFp2Si_mask ..)
  · cases readXmmRm64 s src len with
    | error _ => rfl
    | ok v =>
      dsimp only
      split <;> exact mxcsr_or_mask_eq (cvtFp2Si_mask ..)

private theorem evalSsePackedFp_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (op : SsePackedFpOp) (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm) (len : Nat)
    (s : CpuState O V) :
    ((evalSsePackedFp op w dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSsePackedFp
  split; · rfl
  cases readXmmRm128 s src len true with
  | error _ => rfl
  | ok b =>
    cases w
    · exact mxcsr_or_mask_eq (computePackedPs_mask ..)
    · exact mxcsr_or_mask_eq (computePackedPd_mask ..)

private theorem evalSsePackedFpCmp_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (len : Nat)
    (s : CpuState O V) :
    ((evalSsePackedFpCmp w dst src imm len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSsePackedFpCmp
  split; · rfl
  cases readXmmRm128 s src len true with
  | error _ => rfl
  | ok b => exact mxcsr_or_mask_eq (computePackedFpCmp_mask ..)

private theorem evalSseCvt_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (op : SseCvtOp) (dst : XmmReg) (src : XmmRm) (len : Nat) (s : CpuState O V) :
    ((evalSseCvt op dst src len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSseCvt
  split; · rfl
  cases op <;> dsimp only
  · cases readXmmRm64 s src len with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      rw [BitVec.or_assoc]; exact mxcsr_or_mask_eq (mxcsrFlag_or_zero (fpConvert_mask ..) (fpConvert_mask ..))
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      rw [BitVec.or_assoc]; exact mxcsr_or_mask_eq (mxcsrFlag_or_zero (fpConvert_mask ..) (fpConvert_mask ..))
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      simp only [BitVec.and_or_distrib_right, cvtsi2ss32_mask, BitVec.or_zero]
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      simp only [BitVec.and_or_distrib_right, cvtss2si32_mask, BitVec.or_zero]
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      simp only [BitVec.and_or_distrib_right, cvtss2si32_mask, BitVec.or_zero]
  · cases readXmmRm64 s src len with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      rw [BitVec.or_assoc]; exact mxcsr_or_mask_eq (mxcsrFlag_or_zero (cvtSi2Fp_mask ..) (cvtSi2Fp_mask ..))
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      rw [BitVec.or_assoc]; exact mxcsr_or_mask_eq (mxcsrFlag_or_zero (cvtFp2Si_mask ..) (cvtFp2Si_mask ..))
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      rw [BitVec.or_assoc]; exact mxcsr_or_mask_eq (mxcsrFlag_or_zero (cvtFp2Si_mask ..) (cvtFp2Si_mask ..))

private theorem evalSseRound_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (kind : SseRoundKind) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (len : Nat)
    (s : CpuState O V) :
    ((evalSseRound kind dst src imm len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  unfold evalSseRound
  split; · rfl
  split; · rfl
  cases kind <;> dsimp only
  · cases readXmmRm32 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpRoundToInt_mask ..)
  · cases readXmmRm64 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpRoundToInt_mask ..)
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      simp only [BitVec.and_or_distrib_right, roundss_mask, BitVec.or_zero]
  · cases readXmmRm128 s src len true with
    | error _ => rfl
    | ok _ =>
      dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeXmm]
      simp only [BitVec.and_or_distrib_right, roundsd_mask, BitVec.or_zero]

private theorem evalVexFp_mxcsrCtrl {O V : Type} [AsmCore.VmMeta V]
    (inst : Instr) (len : Nat) (s : CpuState O V)
    (h : match inst with
      | .vexScalarFp .. | .vexScalarFpCmp .. | .vexUcomi .. | .vexScalarCvt ..
      | .vexCvtFpToGp .. | .vexCvtGpToFp .. | .vexPackedFp .. | .vexPackedFpCmp ..
      | .vexCvt .. | .vexRound .. | .vcvtph2ps .. | .vcvtps2ph .. | .vexFma .. => True
      | _ => False) :
    ((execInstPure inst len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  cases inst with
  | vexScalarFp op isSd dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexScalarFp
    split; · rfl
    split; · rfl
    cases isSd <;> dsimp only
    · cases readXmmRm32 s src2 len with
      | error _ => rfl
      | ok _ =>
        dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm]
        cases op
        · exact mxcsr_or_mask_eq (fpAdd_mask ..)
        · exact mxcsr_or_mask_eq (fpSub_mask ..)
        · exact mxcsr_or_mask_eq (fpMul_mask ..)
        · exact mxcsr_or_mask_eq (fpDiv_mask ..)
        · exact mxcsr_or_mask_eq (fpSqrt_mask ..)
        · exact mxcsr_or_mask_eq (fpMin_mask ..)
        · exact mxcsr_or_mask_eq (fpMax_mask ..)
    · cases readXmmRm64 s src2 len with
      | error _ => rfl
      | ok _ =>
        dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm]
        cases op
        · exact mxcsr_or_mask_eq (fpAdd_mask ..)
        · exact mxcsr_or_mask_eq (fpSub_mask ..)
        · exact mxcsr_or_mask_eq (fpMul_mask ..)
        · exact mxcsr_or_mask_eq (fpDiv_mask ..)
        · exact mxcsr_or_mask_eq (fpSqrt_mask ..)
        · exact mxcsr_or_mask_eq (fpMin_mask ..)
        · exact mxcsr_or_mask_eq (fpMax_mask ..)
  | vexScalarFpCmp isSd dst src1 src2 imm =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexScalarFpCmp
    split; · rfl
    split; · rfl
    cases isSd <;> dsimp only
    · cases readXmmRm32 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpCmpPred5_mask ..)
    · cases readXmmRm64 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpCmpPred5_mask ..)
  | vexUcomi isSd isComi dst src =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexUcomi
    split; · rfl
    exact evalSseFpCmp_mxcsrCtrl ..
  | vexScalarCvt op dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexScalarCvt
    split; · rfl
    split; · rfl
    cases op <;> dsimp only
    · cases readXmmRm32 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpConvert_mask ..)
    · cases readXmmRm64 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpConvert_mask ..)
  | vexCvtFpToGp isSd trunc dstSz dst src =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexCvtFpToGp
    split; · rfl
    exact evalCvtS2Si_mxcsrCtrl ..
  | vexCvtGpToFp isSd srcSz dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexCvtGpToFp
    split; · rfl
    split; · rfl
    cases readRmOperand s srcSz src2 len with
    | error _ => rfl
    | ok _ =>
      cases isSd <;>
        simp only [↓reduceIte, Bool.false_eq_true, EvalResult.pure, CpuState.setRip,
          CpuState.setMxcsr, CpuState.writeVexXmm] <;>
        split <;> exact mxcsr_or_mask_eq (cvtSi2Fp_mask ..)
  | vexPackedFp w op fpW dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexPackedFp
    split; · rfl
    split; · rfl
    cases readVecRm s w.is256 false src2 len with
    | error _ => rfl
    | ok _ =>
      cases w <;> cases fpW <;>
        simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
          CpuState.writeYmm, BitVec.and_or_distrib_right, computePackedPs_mask, computePackedPd_mask,
          BitVec.or_zero]
  | vexPackedFpCmp w fpW dst src1 src2 imm =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexPackedFpCmp
    split; · rfl
    split; · rfl
    cases readVecRm s w.is256 false src2 len with
    | error _ => rfl
    | ok _ =>
      cases w <;>
        simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
          CpuState.writeYmm, BitVec.and_or_distrib_right, computeVexPackedFpCmp128_mask, BitVec.or_zero]
  | vexCvt w op dst src =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexCvt
    split; · rfl
    split; · rfl
    cases op <;> cases w <;> dsimp only <;>
      split <;>
      first
      | rfl
      | (dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
            CpuState.writeYmm]
         simp only [BitVec.and_or_distrib_right, cvtss2sd_mask, cvtsd2ss_mask, cvtsi2sd32_mask,
            cvtsi2ss32_mask, cvtss2si32_mask, cvtsd2si32_mask, BitVec.or_zero])
  | vexRound w kind dst src1 src2 imm =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexRound
    split; · rfl
    split; · rfl
    cases kind <;> dsimp only
    · cases readXmmRm32 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpRoundToInt_mask ..)
    · cases readXmmRm64 s src2 len <;> first | rfl | exact mxcsr_or_mask_eq (fpRoundToInt_mask ..)
    · cases readVecRm s w.is256 false src2 len with
      | error _ => rfl
      | ok _ =>
        cases w <;>
          simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
            CpuState.writeYmm, BitVec.and_or_distrib_right, computeRoundPacked128_mask, BitVec.or_zero]
    · cases readVecRm s w.is256 false src2 len with
      | error _ => rfl
      | ok _ =>
        cases w <;>
          simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
            CpuState.writeYmm, BitVec.and_or_distrib_right, computeRoundPacked128_mask, BitVec.or_zero]
  | vcvtph2ps w dst src =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVcvtph2ps
    split; · rfl
    split; · rfl
    cases w <;> dsimp only
    · cases readXmmRm64 s src len with
      | error _ => rfl
      | ok _ =>
        simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
          BitVec.and_or_distrib_right, f16ToF32WithFlags_mask, BitVec.or_zero]
    · cases readXmmRm128 s src len false with
      | error _ => rfl
      | ok _ =>
        simp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeYmm,
          BitVec.and_or_distrib_right, f16ToF32WithFlags_mask, BitVec.or_zero]
  | vcvtps2ph w dst src imm =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVcvtps2ph
    split; · rfl
    split; · rfl
    cases w <;> cases dst <;> dsimp only <;>
      (try split) <;>
      first
      | rfl
      | (dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
            CpuState.setMem]
         simp only [BitVec.and_or_distrib_right, f32ToF16WithFlags_mask, BitVec.or_zero])
  | vexFma kind order shape dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc]; unfold evalVexFma
    split; · rfl
    split; · rfl
    cases shape <;> dsimp only <;>
      (try cases readXmmRm32 s src2 len) <;>
      (try cases readXmmRm64 s src2 len) <;>
      (try cases readXmmRm128 s src2 len false) <;>
      (try cases readXmmRm256 s src2 len false) <;>
      first
      | rfl
      | (dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setMxcsr, CpuState.writeVexXmm,
            CpuState.writeYmm]
         simp only [BitVec.and_or_distrib_right, fmaF32WithFlags_mask, fmaF64WithFlags_mask,
            BitVec.or_zero])
  | _ => exact False.elim h

private theorem execInstPure_mxcsr_eq_vex_evex_nonfp {O V : Type} [AsmCore.VmMeta V]
    (inst : Instr) (len : Nat) (s : CpuState O V)
    (h : match inst with
      | .vzeroupper | .vzeroall | .vexMoveLoad .. | .vexMoveStore .. | .vexMovdToXmm ..
      | .vexMovqToXmm .. | .vexMovqXmm .. | .vexMovqStore .. | .vexMovScalarLoad ..
      | .vexMovScalarStore .. | .vexMovScalarReg .. | .vexHalfMemLoad .. | .vexHalfMemStore ..
      | .vexBitwise .. | .vexTest .. | .vexMovmsk .. | .vexPackedInt .. | .vexPackedIntExt ..
      | .vexShuffle .. | .vexShiftImm .. | .vexShiftReg .. | .vexVarShift .. | .vexPalignr ..
      | .vexBlendImm .. | .vexBlendVar .. | .vexPmovExt .. | .vexPinsr .. | .vexInsertps ..
      | .vexBroadcast .. | .vexInsert128 .. | .vexExtract128 .. | .vexPerm2x128 .. | .vexPerm ..
      | .vexShufFp .. | .vexFpLane .. | .vexMaskmovLoad .. | .vexMaskmovStore ..
      | .vaesRound .. | .vaesImc .. | .vaesKeygenAssist .. | .vpclmulqdq ..
      | .vgf2p8Affine .. | .vgf2p8Mul ..
      | .opmaskMov .. | .opmaskBin .. | .opmaskNot .. | .opmaskShift .. | .opmaskTest ..
      | .evexMove .. | .evexMovq .. | .evexUnary .. | .evexBin .. | .evexBinImm ..
      | .evexTernary .. | .evexCmpMask .. | .evexVecMaskCvt .. | .evexBroadcast ..
      | .evexBroadcastGpr .. | .evexLaneXfer .. | .evexCompressExpand .. => True
      | _ => False) :
    (execInstPure inst len s).state.mxcsr = s.mxcsr := by
  cases inst <;> try exact False.elim h
  all_goals
    dsimp only [execInstPure, execInstWithSvc, evalVzeroupper, evalVzeroall,
      evalVexMoveLoad, evalVexMoveStore, evalVexMovdToXmm, evalVexMovqToXmm, evalVexMovqXmm,
      evalVexMovqStore, evalVexMovScalarLoad, evalVexMovScalarStore, evalVexMovScalarReg,
      evalVexHalfMemLoad, evalVexHalfMemStore, evalVexBitwise, evalVexTest, evalVexMovmsk,
      evalVexPackedInt, evalVexPackedIntExt, evalVexShuffle, evalVexShiftImm, evalVexShiftReg,
      evalVexVarShift, evalVexPalignr, evalVexBlendImm, evalVexBlendVar, evalVexPmovExt,
      evalVexPinsr, evalVexInsertps, evalVexBroadcast, evalVexInsert128, evalVexExtract128,
      evalVexPerm2x128, evalVexPerm, evalVexShufFp, evalVexFpLane, evalVexMaskmovLoad,
      evalVexMaskmovStore, evalVaesRound, evalVaesImc, evalVaesKeygenAssist, evalVpclmulqdq,
      evalVgf2p8Affine, evalVgf2p8Mul, evalOpmaskBin, evalOpmaskNot, evalOpmaskShift,
      evalOpmaskMov, evalOpmaskTest, evalEvexMove, evalEvexMovq, evalEvexUnary, evalEvexBin,
      evalEvexBinImm, evalEvexTernary, evalEvexCmpMask, evalEvexVecMaskCvt, evalEvexBroadcast,
      evalEvexBroadcastGpr, evalEvexLaneXfer, evalEvexCompressExpand,
      writeVexWidth, writeZmmWidth, CpuState.writeRegSize, CpuState.writeZmm,
      EvalResult.pure, EvalResult.fault]
    repeat (first | rfl | split)

/-- Every non-`LDMXCSR` instruction preserves MXCSR control and reserved bits (`[31:6]`). -/
theorem execInstPure_mxcsrCtrl_preserved {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (inst : Instr) (len : Nat) (s : CpuState OsExt VmExt)
    (h : isLdmxcsr inst = false) :
    ((execInstPure inst len s).state.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
  cases inst with
  | ldmxcsr _ => cases h
  | alu op sz dst src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalAlu_mxcsr_eq op sz dst src len s)
  | lockAlu op sz addr src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalAlu_mxcsr_eq op sz (.mem addr) src len s)
  | unary op sz dst => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalUnary_mxcsr_eq op sz dst len s)
  | lockIncDec op sz addr => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalUnary_mxcsr_eq op sz (.mem addr) len s)
  | mulDiv op sz src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalMulDiv_mxcsr_eq op sz src len s)
  | shift op sz dst cnt => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalShift_mxcsr_eq op sz dst cnt len s)
  | shld sz dst src cnt => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalShldShrd_mxcsr_eq true sz dst src cnt len s)
  | shrd sz dst src cnt => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalShldShrd_mxcsr_eq false sz dst src cnt len s)
  | bitTest op sz dst bit => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalBitTest_mxcsr_eq op sz dst bit len s)
  | lockBitTest op sz addr bit => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalBitTest_mxcsr_eq op sz (.mem addr) bit len s)
  | cmpxchg sz dst src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalCmpxchg_mxcsr_eq sz dst src len s)
  | lockCmpxchg sz addr src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalCmpxchg_mxcsr_eq sz (.mem addr) src len s)
  | xadd sz dst src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalXadd_mxcsr_eq sz dst src len s)
  | lockXadd sz addr src => exact congrArg (· &&& mxcsrCtrlMaskAll) (evalXadd_mxcsr_eq sz (.mem addr) src len s)
  | sseFpBin op w dst src => exact evalSseFpBin_mxcsrCtrl op w dst src len s
  | sseFpSqrt w dst src => exact evalSseFpSqrt_mxcsrCtrl w dst src len s
  | sseFpCmp ord w lhs rhs => exact evalSseFpCmp_mxcsrCtrl ord w lhs rhs len s
  | cvtsi2s w srcSz dst src => exact evalCvtSi2S_mxcsrCtrl w srcSz dst src len s
  | cvtts2si w dstSz dst src => exact evalCvtS2Si_mxcsrCtrl true w dstSz dst src len s
  | cvts2si w dstSz dst src => exact evalCvtS2Si_mxcsrCtrl false w dstSz dst src len s
  | cvtss2sd dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    split; · rfl
    cases readXmmRm32 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpConvert_mask ..)
  | cvtsd2ss dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    split; · rfl
    cases readXmmRm64 s src len <;> first | rfl | exact mxcsr_or_mask_eq (fpConvert_mask ..)
  | ssePackedFp op w dst src => exact evalSsePackedFp_mxcsrCtrl op w dst src len s
  | ssePackedFpCmp w dst src imm => exact evalSsePackedFpCmp_mxcsrCtrl w dst src imm len s
  | sseCvt op dst src => exact evalSseCvt_mxcsrCtrl op dst src len s
  | sseRound kind dst src imm => exact evalSseRound_mxcsrCtrl kind dst src imm len s
  | _ =>
    first
    | exact evalVexFp_mxcsrCtrl _ len s trivial
    | (rw [evalSseWriteRm_mxcsr_eq _ len s trivial])
    | (rw [execInstPure_mxcsr_eq_vex_evex_nonfp _ len s trivial])
    | (apply congrArg (· &&& mxcsrCtrlMaskAll)
       dsimp only [execInstPure, execInstWithSvc, noSyscalls, evalTest, evalImul2, evalImul3,
        evalImulBin, evalBitScan, evalBitCount, evalPopcnt, evalAndn, evalBextr, evalBlsi,
        evalBlsmsk, evalBlsr, evalBzhi, evalMulx, evalPdep, evalPext, evalRorx, evalShiftX,
        evalAdcxAdox, evalCmpxchg16b, evalCpuid, evalXgetbv, evalMovbeLoad, evalMovbeStore,
        evalCrc32, evalPushf, evalPopf, evalLahf, evalSahf, evalLods, evalSseMove128,
        evalMovScalar, evalMovqXmm, evalSseHalfMem, evalSseBitwise, evalSsePackedInt,
        evalSsePackedIntExt, evalPalignr, evalSsePmovExt, evalPinsr, evalPinsrw,
        evalPtest, evalPcmpStr, evalSseBlendImm, evalSseBlendVar, evalSseShufFp,
        evalSseMovmskFp, evalInsertps, evalSseFpLane, evalMovnt128, evalMovntdqa, evalMovnti,
        evalLddqu, evalAesRound, evalAesImc, evalAesKeygenAssist, evalPclmulqdq, evalShaOp,
        evalSha1Rnds4, evalGf2p8Affine, evalGf2p8Mul, evalRdrand, evalRdseed, evalRdtsc,
        evalRdtscp, evalCacheFlush, CpuState.writeRegSize, EvalResult.pure, EvalResult.fault]
       repeat (first | rfl | (split <;> try dsimp only)))

/-- Step inversion when `prog` is hook-free at `s.rip` and fetches a non-`SYSCALL` `(inst, len)`. -/
theorem safeRun_of_fetch {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {onStop : X86.State → Prop} {s : X86.State} {inst : Instr} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len))
    (h_not_svc : inst ≠ .syscall)
    (h_det : inst.isNondetHw = false ∨ (execInstPure inst len s).state.status ≠ .Running)
    (hnext : ∀ s', (execInstPure inst len s).Agrees s' → SafeRun prog onExit oom onFault onStop s') :
    SafeRun prog onExit oom onFault onStop s := by
  refine SafeRun.step hrun ⟨(execInstPure inst len s).state,
      Step.exec hrun hfetch h_not_svc h_det (evalResult_agrees_refl _)⟩ fun s' hstep => ?_
  cases hstep with
  | exec _ hfetch' _ _ hagree =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    exact hnext s' hagree
  | exec_nondet _ hfetch' hnondet hhw =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    rcases h_det with hfalse | hnotRun
    · rw [hfalse] at hnondet; cases hnondet
    · exact absurd (nondetHwStep_execInstPure_running hrun hhw) hnotRun
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _
    exact absurd hi h_not_svc
  | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
  | extern _ hsome _ => rw [hext] at hsome; cases hsome
  | extern_fault _ hsome _ => rw [hext] at hsome; cases hsome

/-- Step inversion when `prog` is hook-free at `s.rip` and fetches `SYSCALL` (`len` bytes). -/
theorem safeRun_of_svc {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {onStop : X86.State → Prop} {s : X86.State} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
    (hprog : ∃ s', evalSvcRel prog.svc (X86.syscallPreState len s) s')
    (hnext : ∀ s', evalSvcRel prog.svc (X86.syscallPreState len s) s' →
      SafeRun prog onExit oom onFault onStop s') :
    SafeRun prog onExit oom onFault onStop s := by
  obtain ⟨s0', hs0'⟩ := hprog
  refine SafeRun.step hrun ⟨s0', Step.exec_svc hrun hfetch hs0'⟩ fun s' hstep => ?_
  cases hstep with
  | exec _ hfetch' h_not_svc _ _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _
    exact absurd hi.symm h_not_svc
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _; subst hi
    cases hnondet
  | exec_svc _ hfetch' hsvc =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with _ hl; subst hl
    exact hnext s' hsvc
  | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
  | extern _ hsome _ => rw [hext] at hsome; cases hsome
  | extern_fault _ hsome _ => rw [hext] at hsome; cases hsome

/-- Step inversion when `prog` is hook-free at `s.rip` and fetches an enabled
    hardware-nondeterministic instruction (`CPUID`, `XGETBV`, `RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`). -/
theorem safeRun_of_nondet_hw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {onStop : X86.State → Prop} {s : X86.State} {inst : Instr} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len))
    (hnondet : inst.isNondetHw = true)
    (hprog : ∃ s', NondetHwStep inst len s s')
    (hnext : ∀ s', NondetHwStep inst len s s' → SafeRun prog onExit oom onFault onStop s') :
    SafeRun prog onExit oom onFault onStop s := by
  obtain ⟨s0', hs0'⟩ := hprog
  refine SafeRun.step hrun ⟨s0', Step.exec_nondet hrun hfetch hnondet hs0'⟩ fun s' hstep => ?_
  cases hstep with
  | exec _ hfetch' _ hdet _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    rcases hdet with hfalse | hnotRun
    · rw [hnondet] at hfalse; cases hfalse
    · exact absurd (nondetHwStep_execInstPure_running hrun hs0') hnotRun
  | exec_nondet _ hfetch' _ hhw =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi hl; subst hi; subst hl
    exact hnext s' hhw
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hp; injection hp with hi _; subst hi
    cases hnondet
  | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
  | extern _ hsome _ => rw [hext] at hsome; cases hsome
  | extern_fault _ hsome _ => rw [hext] at hsome; cases hsome

/-! ## 2. Iris BI Helpers & Execution Judgments (`ExecAtRaw`, `ReachesRaw`) -/

theorem bupd_pure_elim {φ : Prop} :
    (|==> (⌜φ⌝ : UPred X86WorldUR)) ⊢ ⌜φ⌝ := by
  intro n x h
  have hv : ✓{0} (x.val • (UORA.unit : X86WorldUR)) := by
    rw [ORA.comm, UORA.unit_left_id]
    exact ORA.validN_of_le (Nat.zero_le n) x.property
  rcases h 0 UORA.unit (Nat.zero_le n) hv with ⟨_, _, hφ⟩
  exact hφ

theorem pure_sep_intro_l {φ : Prop} {P Q : UPred X86WorldUR}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  BI.sep_intro_emp_valid_left (BI.pure_intro hφ) h

theorem pure_sep_elim_l {φ : Prop} {Q R : UPred X86WorldUR}
    (h : φ → (Q ⊢ R)) : iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  (BI.sep_mono_left BI.persistently_pure.2).trans <|
    BI.persistently_and_iff_sep.2.trans <|
      (BI.and_mono_left BI.persistently_elim).trans (BI.pure_elim_left h)

theorem assert_pure_l {φ : Prop} {P : UPred X86WorldUR}
    (h : P ⊢ ⌜φ⌝) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (BI.and_intro (h.trans BI.persistently_pure.2) .rfl).trans <|
    BI.persistently_and_imp_sep.trans (BI.sep_mono_left BI.persistently_elim)

/-- Execution anchor at `pc`: given any running state `s` at `s.rip = pc`, authoritative
    `StateInterp s`, and `StopTraceEffInterp`, establishes `|==> ⌜SafeRun prog onExit oom onFault ... s⌝`. -/
@[expose] def ExecAtRaw (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop) (pc : BitVec 64) : UPred X86WorldUR :=
  iprop(∀ (box : DiscreteVal (AtomSep.StopPredCore X86.State)) (tr : List X86.State)
      (trackEff : Bool) (eff : List X86.Effect) (memCap : Option Nat) (horizon : Option Nat)
      (synced : Bool) (s : X86.State),
    ⌜s.status = .Running ∧ s.rip = pc⌝ -∗
    (StateInterp s ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) -∗
    |==> ⌜SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s⌝)

theorem bupd_execAtRaw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} :
    (|==> ExecAtRaw prog onExit oom onFault pc) ⊢ ExecAtRaw prog onExit oom onFault pc := by
  unfold ExecAtRaw
  refine BI.forall_intro fun box => BI.forall_intro fun tr => BI.forall_intro fun trackEff =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun horizon =>
    BI.forall_intro fun synced => BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine BI.sep_assoc.mp.trans ?_
  refine BIUpdate.frame_right.trans ?_
  refine (BIUpdate.mono ?_).trans BIUpdate.trans
  refine (BI.sep_mono ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
    (BI.forall_elim trackEff)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
    (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s)) .rfl).trans ?_
  refine BI.sep_assoc.mpr.trans ?_
  exact (BI.sep_mono (BI.wand_elim .rfl) .rfl).trans (BI.wand_elim .rfl)

theorem execAtRaw_mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    (hmono : ∀ out, onExit1 out → onExit2 out) :
    ExecAtRaw prog onExit1 oom onFault pc ⊢ ExecAtRaw prog onExit2 oom onFault pc := by
  unfold ExecAtRaw
  refine BI.forall_intro fun box => BI.forall_intro fun tr => BI.forall_intro fun trackEff =>
    BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun horizon =>
    BI.forall_intro fun synced => BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono_left (BI.sep_mono_left
    ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
      (BI.forall_elim trackEff)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
      (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s)))).trans ?_
  refine (BI.sep_mono_left (BI.wand_elim .rfl)).trans ?_
  refine (BI.wand_elim .rfl).trans ?_
  exact BIUpdate.mono (BI.pure_elim' fun hs => BI.pure_intro (hs.mono hmono))

/-- Continuation-passing separation-logic reachability judgment over `UPred X86WorldUR`. -/
@[expose] def ReachesRaw (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop) (pc : BitVec 64)
    (P : UPred X86WorldUR) (post : BitVec 64 → UPred X86WorldUR) : Prop :=
  P ⊢ iprop((∀ pc', post pc' -∗ ExecAtRaw prog onExit oom onFault pc') -∗
    ExecAtRaw prog onExit oom onFault pc)

namespace ReachesRaw

theorem refl (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop) (pc : BitVec 64) (P : UPred X86WorldUR) :
    ReachesRaw prog onExit oom onFault pc P (fun pc' => iprop(⌜pc' = pc⌝ ∗ P)) := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono .rfl (BI.forall_elim pc)).trans ?_
  refine (BI.sep_mono (pure_sep_intro_l (rfl : pc = pc) .rfl) .rfl).trans ?_
  exact BI.sep_symm.trans (BI.wand_elim .rfl)

theorem conseq {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P P' : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc')
    (h : ReachesRaw prog onExit oom onFault pc P' post') :
    ReachesRaw prog onExit oom onFault pc P post := by
  refine hpre.trans (h.trans ?_)
  refine BI.wand_intro ?_
  refine (BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  exact (BI.sep_mono (BI.forall_elim pc') (hpost pc')).trans (BI.wand_elim .rfl)

theorem mono_pre {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P P' : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hpre : P ⊢ P') (h : ReachesRaw prog onExit oom onFault pc P' post) :
    ReachesRaw prog onExit oom onFault pc P post :=
  conseq hpre (fun _ => .rfl) h

theorem mono_post {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P : UPred X86WorldUR} {post post' : BitVec 64 → UPred X86WorldUR}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : ReachesRaw prog onExit oom onFault pc P post') :
    ReachesRaw prog onExit oom onFault pc P post :=
  conseq .rfl hpost h

theorem trans {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P : UPred X86WorldUR} {mid post : BitVec 64 → UPred X86WorldUR}
    (h1 : ReachesRaw prog onExit oom onFault pc P mid)
    (h2 : ∀ pc1, ReachesRaw prog onExit oom onFault pc1 (mid pc1) post) :
    ReachesRaw prog onExit oom onFault pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono h1 (BI.forall_intro fun pc1 => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  exact (BI.sep_mono .rfl (h2 pc1)).trans (BI.sep_symm.trans (BI.wand_elim .rfl))

theorem frame {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (R : UPred X86WorldUR)
    (h : ReachesRaw prog onExit oom onFault pc P post) :
    ReachesRaw prog onExit oom onFault pc iprop(P ∗ R) (fun pc' => iprop(post pc' ∗ R)) := by
  refine BI.wand_intro ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono h (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.sep_mono .rfl (BI.forall_elim pc')) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  exact (BI.sep_mono .rfl BI.sep_symm).trans (BI.wand_elim .rfl)

theorem bupd_left {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P Q : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (hupd : P ⊢ |==> Q) (h : ReachesRaw prog onExit oom onFault pc Q post) :
    ReachesRaw prog onExit oom onFault pc P post := by
  refine BI.wand_intro ?_
  refine (BI.sep_mono (hupd.trans (BIUpdate.mono h)) .rfl).trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.wand_elim .rfl)).trans bupd_execAtRaw

theorem bupd_post {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ReachesRaw prog onExit oom onFault pc P (fun pc' => iprop(|==> post pc'))) :
    ReachesRaw prog onExit oom onFault pc P post := by
  refine BI.BIBase.Entails.trans h (BI.wand_intro ?_)
  refine (BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro ?_)).trans (BI.wand_elim .rfl)
  refine (BI.sep_mono (BI.forall_elim pc') .rfl).trans ?_
  refine BI.sep_symm.trans ?_
  refine BIUpdate.frame_right.trans ?_
  exact (BIUpdate.mono (BI.sep_symm.trans (BI.wand_elim .rfl))).trans bupd_execAtRaw

theorem pure_left {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {φ : Prop} {P : UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : φ → ReachesRaw prog onExit oom onFault pc P post) :
    ReachesRaw prog onExit oom onFault pc iprop(⌜φ⌝ ∗ P) post :=
  pure_sep_elim_l h

theorem exists_left {α : Sort _} {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64}
    {Φ : α → UPred X86WorldUR} {post : BitVec 64 → UPred X86WorldUR}
    (h : ∀ x, ReachesRaw prog onExit oom onFault pc (Φ x) post) :
    ReachesRaw prog onExit oom onFault pc iprop(∃ x, Φ x) post :=
  BI.exists_elim h

theorem false_left {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    {post : BitVec 64 → UPred X86WorldUR} :
    ReachesRaw prog onExit oom onFault pc iprop(⌜False⌝) post :=
  BI.pure_elim' False.elim

end ReachesRaw

/-! ## 3. Fundamental Adequacy Theorems (`reaches_safeRun_adequacy`, `reaches_adequacy`, `reaches_fault_adequacy`) -/

theorem reaches_safeRun_adequacy {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {s0 : X86.State} {f : X86MachineFrag} {P : UPred X86WorldUR}
    (hrun : s0.status = .Running)
    (hrel : X86WorldRel s0 f)
    (hP : ownFrag f ⊢ P)
    (hreach : ReachesRaw prog onExit oom onFault s0.rip P (fun _ => iprop(⌜False⌝))) :
    SafeRun prog onExit oom onFault (fun _ => False) s0 := by
  have hexec : ownFrag f ⊢ ExecAtRaw prog onExit oom onFault s0.rip := by
    have hfalse : iprop(emp) ⊢ iprop(∀ pc', ⌜False⌝ -∗ ExecAtRaw prog onExit oom onFault pc') :=
      BI.forall_intro fun _ => BI.wand_intro (BI.sep_elim_right.trans (BI.pure_elim' False.elim))
    refine (BI.sep_emp.mpr.trans (BI.sep_mono (hP.trans hreach) hfalse)).trans (BI.wand_elim .rfl)
  let onStopFalse : AtomSep.StopPredCore X86.State := fun _ _ => False
  have hsafe_u :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] false [] none none false) ∗ ownFrag f) ⊢
        |==> ⌜SafeRun prog onExit oom onFault (fun st => ∀ tr', onStopFalse tr' st) s0⌝ := by
    refine (BI.sep_mono .rfl hexec).trans ?_
    refine BI.sep_symm.trans ?_
    refine (BI.sep_mono
      ((((((((BI.forall_elim (DiscreteVal.mk onStopFalse)).trans (BI.forall_elim [s0])).trans
        (BI.forall_elim false)).trans (BI.forall_elim [])).trans (BI.forall_elim none)).trans
        (BI.forall_elim none)).trans (BI.forall_elim false)).trans (BI.forall_elim s0)) .rfl).trans ?_
    refine (BI.sep_mono (BI.sep_emp.mpr.trans (BI.sep_mono .rfl (BI.pure_intro ⟨hrun, rfl⟩)) |>.trans (BI.wand_elim .rfl)) .rfl).trans ?_
    exact BI.wand_elim .rfl
  have hsafe_p :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] false [] none none false) ∗ ownFrag f) ⊢
        ⌜SafeRun prog onExit oom onFault (fun _ => False) s0⌝ := by
    refine (hsafe_u.trans bupd_pure_elim).trans (BI.pure_mono fun h => ?_)
    have heq : (fun st => ∀ tr', onStopFalse tr' st) = (fun _ => False) :=
      funext fun _ => propext ⟨fun hf => hf [], False.elim⟩
    exact heq ▸ h
  have hop :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStopFalse [s0] false [] none none false) ∗ ownFrag f) =
        UPred.ownM (ORA.op (authState s0) (◯V f),
          (AtomSep.authStopTraceEffCore onStopFalse [s0] false [] false none none false, (UORA.unit : GhostUR))) := by
    unfold StateInterp StopTraceEffInterp ownFrag fragWorld stopTraceWorld
    rw [← (UPred.ownM_op _ _).to_eq, ← (UPred.ownM_op _ _).to_eq]
    apply congrArg UPred.ownM
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ORA.op (ORA.op (authState s0) UORA.unit) (◯V f) = ORA.op (authState s0) (◯V f)
      rw [ORA.comm (x := authState s0), UORA.unit_left_id]
    · change ORA.op (ORA.op UORA.unit (AtomSep.authStopTraceEffCore onStopFalse [s0] false [] false none none false)) UORA.unit = _
      rw [UORA.unit_left_id, ORA.comm, UORA.unit_left_id]
    · change ORA.op (ORA.op (UORA.unit : GhostUR) UORA.unit) UORA.unit = (UORA.unit : GhostUR)
      rw [UORA.unit_left_id, UORA.unit_left_id]
  rw [hop] at hsafe_p
  have hv : ✓{0} (((ORA.op (authState s0) (◯V f) : X86MachineUR),
      ((AtomSep.authStopTraceEffCore (DivW := X86.X86DivW) onStopFalse [s0] false [] false none none false : X86StopTraceUR),
       (UORA.unit : GhostUR))) : X86WorldUR) := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr hrel, ?_, UORA.unit_valid.validN⟩
    have hst : AtomSep.authStopTraceEffCore onStopFalse [s0] false [] false none none false =
        ORA.op (AtomSep.authStopTraceEffCore onStopFalse [s0] false [] false none none false)
          (◯V (UORA.unit : AtomSep.StopTraceFragURCore X86.State X86.X86DivW)) := by
      change _ = ORA.op _ UORA.unit; rw [ORA.comm, UORA.unit_left_id]
    rw [hst]
    refine (View.auth_one_op_frag_validN_iff (R := AtomSep.StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr ?_
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h),
      AtomSep.EffFragCore.isErasedOnly_unit⟩
  exact hsafe_p 0 ⟨_, hv⟩ (ORA.ordN_refl _)

/-- Fundamental adequacy theorem into `X86.Process.ProcessRunsTo` (when `onFault = False`). -/
theorem reaches_adequacy {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} {f : X86MachineFrag} {P : UPred X86WorldUR}
    (hrun : s0.status = .Running)
    (hrel : X86WorldRel s0 f)
    (hP : ownFrag f ⊢ P)
    (hreach : ReachesRaw prog onExit oom (fun _ => False) s0.rip P (fun _ => iprop(⌜False⌝))) :
    SingleProcessRunsTo prog s0 onExit oom :=
  (reaches_safeRun_adequacy hrun hrel hP hreach).to_processRunsTo

/-- Fault adequacy theorem into `X86.StepReaches` for architectural exceptions (`#DE`, `#GP`). -/
theorem reaches_fault_adequacy {prog : X86.Program}
    {onFault : String → Prop} {s0 : X86.State} {f : X86MachineFrag} {P : UPred X86WorldUR}
    (hrun : s0.status = .Running)
    (hrel : X86WorldRel s0 f)
    (hP : ownFrag f ⊢ P)
    (hreach : ReachesRaw prog (fun _ => False) (fun _ => False) onFault s0.rip P (fun _ => iprop(⌜False⌝))) :
    X86.StepReaches prog (fun sf => ∃ msg, sf.status = .Exception msg ∧ onFault msg) s0 :=
  (reaches_safeRun_adequacy hrun hrel hP hreach).to_stepReaches_fault

/-! ## 4. Primitive Instruction Fetch & Frame-Update Helpers -/

theorem codeAt_fetch_of_rel {s : X86.State} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hrel : X86MachineRel s (fragCodeAt pc bs)) :
    X86.fetchInst s.mem pc = some (inst, bs.length) := by
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  refine fetchInst_of_rx_bytes hpos hle15 hdec fun i hi => ?_
  have hi64 : i < 2 ^ 64 := by omega
  have hdiff : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
    have : (pc + BitVec.ofNat 64 i) - pc = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hIdx : ((pc + BitVec.ofNat 64 i) - pc).toNat < bs.length := by rw [hdiff]; exact hi
  have hsome : (fragCodeAt pc bs).linux.codeMem (pc + BitVec.ofNat 64 i) =
      some (toAgree ⟨bs[(pc + BitVec.ofNat 64 i - pc).toNat]'hIdx⟩) := by
    simp only [fragCodeAt, ofLinux, AtomSep.LinuxMemFrag.fragCodeAt, hlen64, ↓reduceIte, hIdx, ↓reduceDIte]
  obtain ⟨b, hag, hp, hnlf, hr8⟩ := hrel.2.2.2.2.2.2.1 _ _ hsome
  have hb : bs[(pc + BitVec.ofNat 64 i - pc).toNat]'hIdx = b :=
    congrArg DiscreteVal.val (OFE.Discrete.discrete_0 (Iris.toAgree.inj (OFE.Dist.of_eq (n := 0) hag)))
  have hget : bs[(pc + BitVec.ofNat 64 i - pc).toNat]'hIdx = bs[i]'hi := by congr 1
  exact ⟨hp, hnlf, hr8.trans (hb.symm.trans hget)⟩

/-- Helper: extract the concrete `X86Regs` from `X86WorldRel s (fragRegs rb • rest)`. -/
theorem regs_eq_of_rel {s : X86.State} {rb : X86Regs} {rest : X86MachineFrag}
    (hrel : X86WorldRel s (fragRegs rb • rest)) :
    X86Regs.ofState s = rb :=
  (x86MachineRel_mono_left hrel.2.2).1

/-- Helper: frame-preserving update when only `regs` (and `rip`/`status`) change while `mem`,
    `fsBase`, `gsBase`, and `os` remain identical. -/
theorem x86WorldRel_update_regs_only {s s' : X86.State} {rb : X86Regs}
    {preExtra frame : X86MachineFrag}
    (hmem : s'.mem = s.mem) (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase)
    (hos : s'.os = s.os)
    (hpreRegs : preExtra.regs = none)
    (hfr : X86WorldRel s ((preExtra • fragRegs rb) • frame))
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hmxcsr : (s'.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by rfl) :
    X86WorldRel s' (fragRegs (X86Regs.ofState s') • frame) := by
  have hframe : X86MachineRel s frame :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hfr; exact hfr.2.2)
  have hfrNone : frame.regs = none := by
    cases hfrr : frame.regs with
    | none => rfl
    | some _ =>
      have hbad := hfr.2.2.1
      change ExclOptRel _ ((preExtra.regs • some (Excl.excl ⟨rb⟩)) • frame.regs) at hbad
      rw [hpreRegs, hfrr] at hbad
      exact False.elim hbad
  refine ⟨hmem ▸ hfr.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hfr.2.1 with ⟨hs1, hs2⟩
    exact ⟨by simp [hos]; exact hs1, by simp [hos]; exact hs2⟩
  · show ExclOptRel (fun rb0 => X86Regs.ofState s' = rb0) (some (Excl.excl ⟨X86Regs.ofState s'⟩) • frame.regs)
    rw [hfrNone]; rfl
  · show DfracAgreeOptRel s'.fsBase (none • frame.fsBase); rw [hfs]; exact hframe.2.1
  · show ExclOptRel (fun v => s'.gsBase = v) (none • frame.gsBase); rw [hgs]; exact hframe.2.2.1
  · show CpuAgreeOptRel s'.cpu (none • frame.cpu); rw [hcpu]; exact hframe.2.2.2.1
  · show MxcsrCtrlAgreeOptRel (s'.mxcsr &&& mxcsrCtrlMaskAll) (none • frame.mxcsrCtrl)
    rw [hmxcsr]; exact hframe.2.2.2.2.1
  · show AtomSep.LinuxMemRel x86VaSlotConfig s'.mem s'.os (({} : AtomSep.LinuxMemFrag) • frame.linux)
    rw [hmem, hos, AtomSep.LinuxMemFrag.empty_op]
    exact hframe.2.2.2.2.2

/-- Helper: frame-preserving update when `regs` changes and memory is overwritten solely inside
    `[addr, addr + bsNew.length)` with `Perm.rw` non-lazy-free bytes `bsNew`. -/
theorem x86WorldRel_update_regs_and_mem {s s' : X86.State} {rb : X86Regs}
    {addr : BitVec 64} {bsNew : List (BitVec 8)}
    {codeFrag fMemOld frame : X86MachineFrag}
    (hcodeRegs : codeFrag.regs = none) (hcodeData : ∀ a, codeFrag.linux.dataMem a = none)
    (hmemRegs : fMemOld.regs = none)
    (hlen64 : bsNew.length ≤ 2 ^ 64)
    (hmemExcl : ∀ a, (a - addr).toNat < bsNew.length →
      ∀ cf : DataCellUR, ¬ DataCellRel s.mem a ((fMemOld.linux.dataMem a • some cf).getD Csum.invalid))
    (hmemPermOld : ∀ a, (a - addr).toNat < bsNew.length → s.mem.perm a = some AsmCore.Perm.rw)
    (hpermEq : ∀ a, s'.mem.perm a = s.mem.perm a)
    (hanonEq : ∀ a, s'.mem.isAnon a = s.mem.isAnon a)
    (hwriteIn : ∀ (i : Nat) (hi : i < bsNew.length),
      s'.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s'.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi)
    (hwriteOut : ∀ a, ¬ (a - addr).toNat < bsNew.length → s'.mem.cells a = s.mem.cells a)
    (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase) (hos : s'.os = s.os)
    (hfr : X86WorldRel s (((codeFrag • fragRegs rb) • fMemOld) • frame))
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hmxcsr : (s'.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by rfl) :
    X86WorldRel s' ((fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew) • frame) := by
  have hframe : X86MachineRel s frame :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hfr; exact hfr.2.2)
  have hfrRegsNone : frame.regs = none := by
    cases hfrr : frame.regs with
    | none => rfl
    | some _ =>
      have hbad := hfr.2.2.1
      change ExclOptRel _ (((codeFrag.regs • some (Excl.excl ⟨rb⟩)) • fMemOld.regs) • frame.regs) at hbad
      rw [hcodeRegs, hmemRegs, hfrr] at hbad
      exact False.elim hbad
  have hfrDataNone : ∀ a, (a - addr).toNat < bsNew.length → frame.linux.dataMem a = none := by
    intro a hIdx
    cases hfa : frame.linux.dataMem a with
    | none => rfl
    | some cf =>
      have hbad := hfr.2.2.2.2.2.2.2.1 a ((fMemOld.linux.dataMem a • some cf).getD Csum.invalid) (by
        show (((codeFrag.linux.dataMem a • none) • fMemOld.linux.dataMem a) • frame.linux.dataMem a) = _
        rw [hcodeData a, hfa]
        cases fMemOld.linux.dataMem a <;> rfl)
      exact False.elim (hmemExcl a hIdx cf hbad)
  have hcellPres : ∀ a, ¬ (a - addr).toNat < bsNew.length →
      s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧ s'.mem.read8 a = s.mem.read8 a := by
    intro a hout
    have hc := hwriteOut a hout
    exact ⟨hpermEq a, by simp [AsmCore.Mem.isLazyFree, hc], by simp [AsmCore.Mem.read8, hc]⟩
  refine ⟨fun a hm => hfr.1 a (by rw [← hpermEq a]; exact hm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hfr.2.1 with ⟨hs1, hs2⟩
    exact ⟨by simp [hos]; exact hs1, by simp [hos]; exact hs2⟩
  · show ExclOptRel _ ((some (Excl.excl ⟨X86Regs.ofState s'⟩) • none) • frame.regs)
    rw [hfrRegsNone]; rfl
  · show DfracAgreeOptRel _ ((none • none) • frame.fsBase); rw [hfs]; exact hframe.2.1
  · show ExclOptRel _ ((none • none) • frame.gsBase); rw [hgs]; exact hframe.2.2.1
  · show CpuAgreeOptRel _ ((none • none) • frame.cpu); rw [hcpu]; exact hframe.2.2.2.1
  · show MxcsrCtrlAgreeOptRel _ ((none • none) • frame.mxcsrCtrl); rw [hmxcsr]; exact hframe.2.2.2.2.1
  · rcases hframe.2.2.2.2.2 with ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a c hc
      by_cases hIdx : (a - addr).toNat < bsNew.length
      · have hfN := hfrDataNone a hIdx
        have hcEq : c = Csum.inr (DFrac.own 1, toAgree ⟨bsNew[(a - addr).toNat]'hIdx⟩) := by
          change (((none : Option DataCellUR) • (fragPtsTo addr (.own 1) bsNew).linux.dataMem a) • frame.linux.dataMem a) = some c at hc
          simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hlen64, ↓reduceIte, hIdx, ↓reduceDIte, hfN] at hc
          exact (Option.some.inj hc).symm
        subst hcEq
        have haEq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
          rw [BitVec.ofNat_toNat]; bv_omega
        obtain ⟨hnlf, hr8⟩ := hwriteIn (a - addr).toNat hIdx
        rw [haEq] at hnlf hr8
        exact ⟨ORA.valid_iff_validN.mpr (fun _ => by change (1 : Rat) ≤ 1; decide),
          bsNew[(a - addr).toNat]'hIdx, rfl, hnlf, hr8, (hpermEq a).trans (hmemPermOld a hIdx)⟩
      · have hcEq : frame.linux.dataMem a = some c := by
          change (((none : Option DataCellUR) • (fragPtsTo addr (.own 1) bsNew).linux.dataMem a) • frame.linux.dataMem a) = some c at hc
          simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hlen64, ↓reduceIte, hIdx, ↓reduceDIte] at hc
          exact hc
        have hrelA := h4 a c hcEq
        obtain ⟨hp, hnlf, hr8⟩ := hcellPres a hIdx
        rcases c with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
        · exact ⟨hp.trans hrelA.1, hnlf.trans hrelA.2⟩
        · exact ⟨hp.trans hrelA.1, hnlf.trans hrelA.2⟩
        · exact ⟨hp.trans hrelA.1, hr8.trans hrelA.2.1, hnlf.trans hrelA.2.2⟩
        · exact hp.trans hrelA
        · exact hrelA
        · obtain ⟨hdq, b, hag, hl, hr, hpm⟩ := hrelA
          refine ⟨hdq, b, hag, hnlf.trans hl, hr8.trans hr, ?_⟩
          cases dq <;> rw [hp] <;> exact hpm
        · exact hrelA
    · intro a ag hag
      have hagF : frame.linux.codeMem a = some ag := hag
      obtain ⟨b, heq, hp, hnlf, hr8⟩ := h5 a ag hagF
      have hout : ¬ (a - addr).toNat < bsNew.length := by
        intro hIdx; have hrw := hmemPermOld a hIdx; rw [hp] at hrw; cases hrw
      obtain ⟨hp', hnlf', hr8'⟩ := hcellPres a hout
      exact ⟨b, heq, hp'.trans hp, hnlf'.trans hnlf, hr8'.trans hr8⟩
    · intro a ag hag
      have hagF : frame.linux.os.anonMem a = some ag := hag
      obtain ⟨heq, hm, hns⟩ := h6 a ag hagF
      exact ⟨heq, fun hm' => (hanonEq a).trans (hm (by rw [← hpermEq a]; exact hm')), hos ▸ hns⟩
    · rw [hos]; exact h7
    · show (0 + 0 + frame.linux.os.physBudget.val) ≤ s'.os.physMemAvail; simp only [Nat.zero_add, hos]; exact h8
    · rw [hos]
      exact AtomSep.fdsRel_op_left_no_fs (by rfl) rfl rfl rfl rfl rfl h9
    · show (0 + 0 + frame.linux.os.fdCredit.val) ≤ AtomSep.freeDynamicFds s'.os.fs; simp only [Nat.zero_add, hos]; exact h10
    · rw [hos]; exact h11
    · rw [hos]; exact h12
    · rw [hos]; exact h13
    · rw [hos]; exact h14
    · show AtomSep.VaSlotsRelCore x86VaSlotConfig s'.mem ((({} : AtomSep.VaAccount) • ({} : AtomSep.VaAccount)) • frame.linux.os.vaSlots)
      simp only [AtomSep.vaAccount_zero_op]
      exact AtomSep.LinuxMem.vaSlotsRelCore_congr_perm hpermEq h15
    · rw [hos]; exact h16
    · rw [hos]; exact h17
    · rw [hos]; exact h18
    · rw [hos]; exact h19
    · exact ⟨h20.1, fun p =>
        AtomSep.mappedPageOptRel_mono_mapped (fun a hm => by rw [hpermEq a]; exact hm) (h20.2 p)⟩

/-! ## 5. Master Single-Step CPU & Fault Rules -/

/-- Master single-step rule over any hook-free `prog`, `1..15`-byte non-`SYSCALL` instruction `bs`,
    and frame-preserving state/fragment transition across every `EvalResult.Agrees` successor `s'`. -/
theorem step_raw_general {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {fPre : X86MachineFrag} {post : BitVec 64 → UPred X86WorldUR}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (h_det : ∀ (s : X86.State),
      s.status = .Running → s.rip = pc → X86WorldRel s (fragCodeAt pc bs • fPre) →
      inst.isNondetHw = false ∨ (execInstPure inst bs.length s).state.status ≠ .Running)
    (hstep : ∀ (s : X86.State),
      s.status = .Running → s.rip = pc → X86WorldRel s (fragCodeAt pc bs • fPre) →
      ∀ s', (execInstPure inst bs.length s).Agrees s' →
        (∃ out, SingleTerminatedOutcome s' out ∧ onExit out) ∨
        (s'.status = .OutOfMemory ∧ oom s') ∨
        (∃ msg, s'.status = .Exception msg ∧ onFault msg) ∨
        (s'.status = .Running ∧
          ∃ fPost : X86MachineFrag,
            (∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
              X86WorldRel s' (fPost • frame)) ∧
            (ownFrag fPost ⊢ post s'.rip))) :
    ReachesRaw prog onExit oom onFault pc iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag fPre) post := by
  rw [← ownFrag_op]
  refine BI.wand_intro (BI.forall_intro fun box => BI.forall_intro fun tr =>
    BI.forall_intro fun trackEff => BI.forall_intro fun eff => BI.forall_intro fun memCap =>
    BI.forall_intro fun horizon => BI.forall_intro fun synced => BI.forall_intro fun s =>
    BI.wand_intro (BI.wand_intro ?_))
  refine (BI.sep_mono (BI.sep_mono BI.sep_symm .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono .rfl (BI.sep_mono BI.sep_symm .rfl |>.trans BI.sep_assoc.mp)).trans ?_
  refine BI.sep_symm.trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hrip⟩ => ?_
  refine (BI.sep_mono
    (BI.sep_assoc.mpr.trans (BI.sep_mono (BI.sep_symm.trans (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre)))) .rfl))
    .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun hrel => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hfetch : prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hK⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine safeRun_of_fetch hrun (hrip ▸ hext) hfetch h_not_svc (h_det s hrun hrip hrel) fun s' hagree => ?_
  rcases hstep s hrun hrip hrel s' hagree with
    ⟨out, hterm, hok⟩ | ⟨hoom, hok⟩ | ⟨msg, hflt, hok⟩ | ⟨hrun', fPost, hupd, hpost⟩
  · exact SafeRun.exited hterm hok
  · exact SafeRun.oom_stop hoom hok
  · exact SafeRun.faulted hflt hok
  · have hstep_u :
        iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
            StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
          (∀ pc', post pc' -∗ ExecAtRaw prog onExit oom onFault pc')) ⊢
        |==> ⌜SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s'⌝ := by
      refine (BI.sep_mono (BI.sep_mono (own_state_frag_update hupd) .rfl) .rfl).trans ?_
      refine (BI.sep_mono BIUpdate.frame_right .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      refine (BI.sep_mono (BI.sep_mono (BI.sep_mono .rfl hpost) .rfl) (BI.forall_elim s'.rip)).trans ?_
      have hre :
          iprop(((StateInterp s' ∗ post s'.rip) ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
            (post s'.rip -∗ ExecAtRaw prog onExit oom onFault s'.rip)) ⊢
          iprop((StateInterp s' ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
            ((post s'.rip -∗ ExecAtRaw prog onExit oom onFault s'.rip) ∗ post s'.rip)) := by
        refine (BI.sep_mono
          ((BI.sep_mono BI.sep_symm .rfl).trans BI.sep_assoc.mp) .rfl).trans ?_
        refine BI.sep_assoc.mp.trans ?_
        exact BI.sep_symm.trans BI.sep_assoc.mp
      refine hre.trans ?_
      refine (BI.sep_mono .rfl (BI.wand_elim .rfl)).trans ?_
      refine BI.sep_symm.trans ?_
      refine (BI.sep_mono
        ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
          (BI.forall_elim trackEff)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
          (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s')) .rfl).trans ?_
      refine (BI.sep_mono (BI.sep_emp.mpr.trans (BI.sep_mono .rfl (BI.pure_intro ⟨hrun', rfl⟩)) |>.trans (BI.wand_elim .rfl)) .rfl).trans ?_
      exact BI.wand_elim .rfl
    exact (hstep_u.trans bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hK⟩

/-- Master single-step rule for `SYSCALL` over any hook-free `prog`, `1..15`-byte `SYSCALL`
    encoding `bs`, and relational post-state obligation across every `evalSvcRel prog.svc`
    successor `s'`. -/
theorem step_svc_raw_general {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {bs : List (BitVec 8)}
    {fPre : X86MachineFrag} {post : BitVec 64 → UPred X86WorldUR}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.syscall, bs.length))
    (hstep : ∀ (s : X86.State),
      s.status = .Running → s.rip = pc → X86WorldRel s (fragCodeAt pc bs • fPre) →
      (∃ s', evalSvcRel prog.svc (X86.syscallPreState bs.length s) s') ∧
      ∀ s', evalSvcRel prog.svc (X86.syscallPreState bs.length s) s' →
        (∃ out, SingleTerminatedOutcome s' out ∧ onExit out) ∨
        (s'.status = .OutOfMemory ∧ oom s') ∨
        (∃ msg, s'.status = .Exception msg ∧ onFault msg) ∨
        (s'.status = .Running ∧
          ∃ fPost : X86MachineFrag,
            (∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
              X86WorldRel s' (fPost • frame)) ∧
            (ownFrag fPost ⊢ post s'.rip))) :
    ReachesRaw prog onExit oom onFault pc iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag fPre) post := by
  rw [← ownFrag_op]
  refine BI.wand_intro (BI.forall_intro fun box => BI.forall_intro fun tr =>
    BI.forall_intro fun trackEff => BI.forall_intro fun eff => BI.forall_intro fun memCap =>
    BI.forall_intro fun horizon => BI.forall_intro fun synced => BI.forall_intro fun s =>
    BI.wand_intro (BI.wand_intro ?_))
  refine (BI.sep_mono (BI.sep_mono BI.sep_symm .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono .rfl (BI.sep_mono BI.sep_symm .rfl |>.trans BI.sep_assoc.mp)).trans ?_
  refine BI.sep_symm.trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hrip⟩ => ?_
  refine (BI.sep_mono
    (BI.sep_assoc.mpr.trans (BI.sep_mono (BI.sep_symm.trans (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre)))) .rfl))
    .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun hrel => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hfetch : prog.fetchMem s.mem s.rip = some (.syscall, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  obtain ⟨hprog, hall⟩ := hstep s hrun hrip hrel
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hK⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine safeRun_of_svc hrun (hrip ▸ hext) hfetch hprog fun s' hsvc => ?_
  rcases hall s' hsvc with
    ⟨out, hterm, hok⟩ | ⟨hoom, hok⟩ | ⟨msg, hflt, hok⟩ | ⟨hrun', fPost, hupd, hpost⟩
  · exact SafeRun.exited hterm hok
  · exact SafeRun.oom_stop hoom hok
  · exact SafeRun.faulted hflt hok
  · have hstep_u :
        iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
            StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
          (∀ pc', post pc' -∗ ExecAtRaw prog onExit oom onFault pc')) ⊢
        |==> ⌜SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s'⌝ := by
      refine (BI.sep_mono (BI.sep_mono (own_state_frag_update hupd) .rfl) .rfl).trans ?_
      refine (BI.sep_mono BIUpdate.frame_right .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      refine (BI.sep_mono (BI.sep_mono (BI.sep_mono .rfl hpost) .rfl) (BI.forall_elim s'.rip)).trans ?_
      have hre :
          iprop(((StateInterp s' ∗ post s'.rip) ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
            (post s'.rip -∗ ExecAtRaw prog onExit oom onFault s'.rip)) ⊢
          iprop((StateInterp s' ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
            ((post s'.rip -∗ ExecAtRaw prog onExit oom onFault s'.rip) ∗ post s'.rip)) := by
        refine (BI.sep_mono
          ((BI.sep_mono BI.sep_symm .rfl).trans BI.sep_assoc.mp) .rfl).trans ?_
        refine BI.sep_assoc.mp.trans ?_
        exact BI.sep_symm.trans BI.sep_assoc.mp
      refine hre.trans ?_
      refine (BI.sep_mono .rfl (BI.wand_elim .rfl)).trans ?_
      refine BI.sep_symm.trans ?_
      refine (BI.sep_mono
        ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
          (BI.forall_elim trackEff)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
          (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s')) .rfl).trans ?_
      refine (BI.sep_mono (BI.sep_emp.mpr.trans (BI.sep_mono .rfl (BI.pure_intro ⟨hrun', rfl⟩)) |>.trans (BI.wand_elim .rfl)) .rfl).trans ?_
      exact BI.wand_elim .rfl
    exact (hstep_u.trans bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hK⟩

/-- Single-step rule for enabled hardware-nondeterministic instructions (`CPUID`, `XGETBV`, `RDRAND`,
    `RDSEED`, `RDTSC`, `RDTSCP`) stepping via `Step.exec_nondet` (`NondetHwStep`), reading `cpuOwn c`
    and preserving all non-GPR/flag machine state via `nondetHwStep_preserves`. -/
theorem step_nondet_hw_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {c : CpuProfile} {Ppost : X86Regs → Prop}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnondet : inst.isNondetHw = true := by rfl)
    (hstep : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      (∃ s', NondetHwStep inst bs.length s s') ∧
      ∀ s', NondetHwStep inst bs.length s s' →
        s'.rip = nextPc ∧ Ppost (X86Regs.ofState s')) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragCpu c))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragCpu c))) := by
  let fPre : X86MachineFrag := fragRegs rb • fragCpu c
  have hpreEq : iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragCpu c)) =
      ownFrag (fragCodeAt pc bs • fPre) := by
    rw [ownFrag_op, ownFrag_op]
  rw [hpreEq]
  refine BI.wand_intro (BI.forall_intro fun box => BI.forall_intro fun tr =>
    BI.forall_intro fun trackEff => BI.forall_intro fun eff => BI.forall_intro fun memCap =>
    BI.forall_intro fun horizon => BI.forall_intro fun synced => BI.forall_intro fun s =>
    BI.wand_intro (BI.wand_intro ?_))
  refine (BI.sep_mono (BI.sep_mono BI.sep_symm .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono .rfl (BI.sep_mono BI.sep_symm .rfl |>.trans BI.sep_assoc.mp)).trans ?_
  refine BI.sep_symm.trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hrip⟩ => ?_
  refine (BI.sep_mono
    (BI.sep_assoc.mpr.trans (BI.sep_mono (BI.sep_symm.trans (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre)))) .rfl))
    .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun hrel => ?_
  have hcodeRel : X86MachineRel s (fragCodeAt pc bs) := x86MachineRel_mono_left hrel.2.2
  have hrf : X86MachineRel s (fragRegs rb • fragCpu c) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hrb : X86Regs.ofState s = rb := (x86MachineRel_mono_left hrf).1
  have hcpu : s.cpu = c :=
    x86MachineRel_cpu_eq (x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf))
  have hfetch : prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  obtain ⟨hprog, hall⟩ := hstep s hrun hrip hrb hcpu
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hK⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine safeRun_of_nondet_hw hrun (hrip ▸ hext) hfetch hnondet hprog fun s' hhw => ?_
  obtain ⟨hmem', hos', hfs', hgs', hcpu', _, _, _, hmx', hst'⟩ := nondetHwStep_preserves hhw
  obtain ⟨hrip', hpost_rb⟩ := hall s' hhw
  have hrun' : s'.status = .Running := hst'.trans hrun
  let fPost : X86MachineFrag := fragRegs (X86Regs.ofState s') • fragCpu c
  have hupd : ∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
      X86WorldRel s' (fPost • frame) := by
    intro frame hfr
    have hfr' : X86WorldRel s ((fragCodeAt pc bs • fragRegs rb) • (fragCpu c • frame)) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fragCpu c)) • frame =
        (fragCodeAt pc bs • fragRegs rb) • (fragCpu c • frame)) ▸ hfr.2.2⟩
    have h1 := x86WorldRel_update_regs_only hmem' hfs' hgs' hos' rfl hfr' hcpu' (by rw [hmx'])
    exact ⟨h1.1, h1.2.1, (by simp only [ORA.assoc] :
      fragRegs (X86Regs.ofState s') • (fragCpu c • frame) =
      (fragRegs (X86Regs.ofState s') • fragCpu c) • frame) ▸ h1.2.2⟩
  have hpost : ownFrag fPost ⊢
      iprop(⌜s'.rip = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragCpu c)) := by
    rw [show ownFrag fPost = iprop(ownFrag (fragRegs (X86Regs.ofState s')) ∗ ownFrag (fragCpu c)) from
      ownFrag_op _ _]
    exact pure_sep_intro_l hrip' (BI.sep_mono
      ((pure_sep_intro_l hpost_rb .rfl).trans
        (BI.exists_intro (Ψ := fun rbF => iprop(⌜Ppost rbF⌝ ∗ ownFrag (fragRegs rbF)))
          (X86Regs.ofState s'))) .rfl)
  have hstep_u :
      iprop(((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
          StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
        (∀ pc', (iprop(⌜pc' = nextPc⌝ ∗
          (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
          ownFrag (fragCpu c))) -∗ ExecAtRaw prog onExit oom onFault pc')) ⊢
      |==> ⌜SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s'⌝ := by
    refine (BI.sep_mono (BI.sep_mono (own_state_frag_update hupd) .rfl) .rfl).trans ?_
    refine (BI.sep_mono BIUpdate.frame_right .rfl).trans ?_
    refine BIUpdate.frame_right.trans ?_
    refine (BIUpdate.mono ?_).trans BIUpdate.trans
    refine (BI.sep_mono (BI.sep_mono (BI.sep_mono .rfl hpost) .rfl) (BI.forall_elim s'.rip)).trans ?_
    have hre :
        iprop(((StateInterp s' ∗ (⌜s'.rip = nextPc⌝ ∗
            (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
            ownFrag (fragCpu c))) ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
          ((⌜s'.rip = nextPc⌝ ∗
            (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
            ownFrag (fragCpu c)) -∗ ExecAtRaw prog onExit oom onFault s'.rip)) ⊢
        iprop((StateInterp s' ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced) ∗
          (((⌜s'.rip = nextPc⌝ ∗
            (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
            ownFrag (fragCpu c)) -∗ ExecAtRaw prog onExit oom onFault s'.rip) ∗
           (⌜s'.rip = nextPc⌝ ∗
            (∃ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
            ownFrag (fragCpu c)))) := by
      refine (BI.sep_mono
        ((BI.sep_mono BI.sep_symm .rfl).trans BI.sep_assoc.mp) .rfl).trans ?_
      refine BI.sep_assoc.mp.trans ?_
      exact BI.sep_symm.trans BI.sep_assoc.mp
    refine hre.trans ?_
    refine (BI.sep_mono .rfl (BI.wand_elim .rfl)).trans ?_
    refine BI.sep_symm.trans ?_
    refine (BI.sep_mono
      ((((((((BI.forall_elim box).trans (BI.forall_elim tr)).trans
        (BI.forall_elim trackEff)).trans (BI.forall_elim eff)).trans (BI.forall_elim memCap)).trans
        (BI.forall_elim horizon)).trans (BI.forall_elim synced)).trans (BI.forall_elim s')) .rfl).trans ?_
    refine (BI.sep_mono (BI.sep_emp.mpr.trans (BI.sep_mono .rfl (BI.pure_intro ⟨hrun', rfl⟩)) |>.trans (BI.wand_elim .rfl)) .rfl).trans ?_
    exact BI.wand_elim .rfl
  exact (hstep_u.trans bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hK⟩

theorem not_syscall_of_running_pure {inst : Instr} {len : Nat} {s : X86.State}
    (h : (execInstPure inst len s).state.status = .Running) : inst ≠ .syscall := by
  intro his; subst his; cases h

/-- Single-step rule for register-only / branching instructions (`mem`, `fsBase`, `gsBase`, `os`
    unchanged) with explicit undefined-GPR (`ug`) and undefined-flag (`uf`) masks. -/
theorem step_pure_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.undefGpr = ug ∧
      res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal))) := by
  have hsEmptyRun :
      (execInstPure inst bs.length
        { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
          mxcsr := rb.mxcsr, status := .Running, os := default }).state.status = .Running :=
    (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
             mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  have hnsvc : inst ≠ .syscall := not_syscall_of_running_pure hsEmptyRun
  have hnoLdmxcsr : isLdmxcsr inst = false := not_ldmxcsr_of_running_empty rfl hsEmptyRun
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ := heval s hrun hrip hregsRel
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hs'Run : s'.status = .Running := hagSt.trans hst'
  have hs'Rip : s'.rip = nextPc := hagRip.trans hrip'
  have hs'Mem : s'.mem = s.mem := hagMem.trans hmem'
  have hs'Fs : s'.fsBase = s.fsBase := hagFs.trans hfs'
  have hs'Gs : s'.gsBase = s.gsBase := hagGs.trans hgs'
  have hs'Os : s'.os = s.os := hagOs.trans hos'
  have hs'Cpu : s'.cpu = s.cpu := hagCpu.trans (execInstPure_cpu_eq inst bs.length s)
  have hs'Mx : (s'.mxcsr &&& mxcsrCtrlMaskAll) = (s.mxcsr &&& mxcsrCtrlMaskAll) := by
    rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg,
     by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine Or.inr (Or.inr (Or.inr ⟨hs'Run, fragRegs (X86Regs.ofState s'), ?_, ?_⟩))
  · intro frame hfr
    exact x86WorldRel_update_regs_only hs'Mem hs'Fs hs'Gs hs'Os rfl hfr hs'Cpu hs'Mx
  · rw [hs'Rip]
    exact pure_sep_intro_l rfl
      ((pure_sep_intro_l hAgreeRb .rfl).trans
        (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
          (X86Regs.ofState s')))

/-- Generalization of `step_pure_raw` where the exact intermediate `EvalResult` flags or undefined
    mask may depend on `s.cpu` (e.g. `F3 0F BC` `rep bsf` / `tzcnt`), as long as every post-state
    agreeing with `execInstPure` satisfies `X86Regs.agreeExcept ug uf rb'`. -/
theorem step_pure_agree_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      (∀ s', res.Agrees s' → X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s')))
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal))) := by
  have hsEmptyRun :
      (execInstPure inst bs.length
        { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
          mxcsr := rb.mxcsr, status := .Running, os := default }).state.status = .Running :=
    (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
             mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  have hnsvc : inst ≠ .syscall := not_syscall_of_running_pure hsEmptyRun
  have hnoLdmxcsr : isLdmxcsr inst = false := not_ldmxcsr_of_running_empty rfl hsEmptyRun
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hst', hrip', hmem', hfs', hgs', hos', hAgreeRb⟩ := heval s hrun hrip hregsRel
  have hAg : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') := hAgreeRb s' hagree
  rcases hagree with ⟨_, _, _, _, hagRip, _, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  refine Or.inr (Or.inr (Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s'), ?_, ?_⟩))
  · intro frame hfr
    exact x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
  · rw [hagRip.trans hrip']
    exact pure_sep_intro_l rfl
      ((pure_sep_intro_l hAg .rfl).trans
        (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
          (X86Regs.ofState s')))

/-- Deterministic specialization of `step_pure_raw` when `undefGpr = 0#16` and `undefFlags = .none`. -/
theorem step_pure_det_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧
      res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb'))) := by
  refine ReachesRaw.mono_post ?_ (step_pure_raw hext hpos hle15 hdec heval hdet hnoHi32)
  intro pc'
  refine BI.sep_mono .rfl (BI.exists_elim fun rbFinal => pure_sep_elim_l fun hag => ?_)
  have heq : rbFinal = rb' := X86Regs.agreeExcept_zero_iff.mp hag
  subst heq; exact .rfl

/-- Single-step rule for architecturally faulting instructions (e.g., 128/64 `div` `#DE` on zero
    divisor or quotient overflow, or unaligned 128-bit `movaps`/`movdqa` `#GP`). -/
theorem step_fault_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {msg : String} {post : BitVec 64 → UPred X86WorldUR}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      (execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : onFault msg) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb)) post := by
  refine step_raw_general hext hpos hle15 hdec h_not_svc
    (fun s hrun hrip hrel => Or.inr (by
      have hregsRel : X86Regs.ofState s = rb :=
        regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
      rw [heval s hrun hrip hregsRel]; intro h; cases h))
    fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  have hst' := heval s hrun hrip hregsRel
  rcases hagree with ⟨_, _, _, _, _, _, _, _, _, _, hagSt, _⟩
  exact Or.inr (Or.inr (Or.inl ⟨msg, hagSt.trans hst', hfault⟩))

/-- Helper: extract byte readability and contents from `X86MachineRel s (fragPtsTo addr dq bs)`. -/
theorem ptsTo_bytes_of_rel {s : X86.State} {addr : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} (hrel : X86MachineRel s (fragPtsTo addr dq bs)) :
    bs.length ≤ 2 ^ 64 ∧
    s.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length),
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      (s.mem.perm (addr + BitVec.ofNat 64 i)).r = true := by
  have hlen : bs.length ≤ 2 ^ 64 := AtomSep.linuxMemRel_ptsTo_len_le hrel.2.2.2.2.2
  have hcr : s.mem.canRead addr bs.length = true := AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2.2
  exact ⟨hlen, hcr, AtomSep.linuxMemRel_ptsTo_bytes hrel.2.2.2.2.2⟩

/-- Single-step rule for memory-reading faulting instructions (e.g., `div qword ptr [rdi]` with
    `[rdi] = 0`). -/
theorem step_mem_fault_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {dq : DFrac} {memBs : List (BitVec 8)} {msg : String}
    {post : BitVec 64 → UPred X86WorldUR}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      (execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : onFault msg) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs)) post := by
  have hpre : iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs)) =
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsTo addr dq memBs)) := by
    rw [ownFrag_op]
  rw [hpre]
  refine step_raw_general hext hpos hle15 hdec h_not_svc
    (fun s hrun hrip hrel => Or.inr (by
      have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr dq memBs) :=
        x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
      have hregsRel : X86Regs.ofState s = rb := (x86MachineRel_mono_left hrf).1
      have hmemRel : X86MachineRel s (fragPtsTo addr dq memBs) :=
        x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
      rw [heval s hrun hrip hregsRel hcr (fun i hi => (hpt i hi).2.1)]; intro h; cases h))
    fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hregsRel : X86Regs.ofState s = rb := (x86MachineRel_mono_left hrf).1
  have hmemRel : X86MachineRel s (fragPtsTo addr dq memBs) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
  have hst' := heval s hrun hrip hregsRel hcr (fun i hi => (hpt i hi).2.1)
  rcases hagree with ⟨_, _, _, _, _, _, _, _, _, _, hagSt, _⟩
  exact Or.inr (Or.inr (Or.inl ⟨msg, hagSt.trans hst', hfault⟩))

/-- Private helper: single-step rule for read-only extra fragment `fExtra` (`mem` unchanged). -/
private theorem step_ro_extra_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {fExtra : X86MachineFrag} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → X86MachineRel s fExtra →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fExtra))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag fExtra)) := by
  refine ReachesRaw.mono_pre (assert_pure_l (BI.sep_elim_right.trans (own_frag_valid _))) ?_
  refine ReachesRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrel0).1
      (x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0))).1
    cases hst
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • fExtra) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1
      (x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf))
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine Or.inr (Or.inr (Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s') • fExtra, ?_, ?_⟩))
  · intro frame hfr
    have hfr' : X86WorldRel s ((fragCodeAt pc bs • fragRegs rb) • (fExtra • frame)) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fExtra)) • frame =
        (fragCodeAt pc bs • fragRegs rb) • (fExtra • frame)) ▸ hfr.2.2⟩
    have hupd := x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr' (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
    exact ⟨hupd.1, hupd.2.1, (by simp only [ORA.assoc] :
      fragRegs (X86Regs.ofState s') • (fExtra • frame) =
      (fragRegs (X86Regs.ofState s') • fExtra) • frame) ▸ hupd.2.2⟩
  · rw [hagRip.trans hrip', ownFrag_op]
    exact pure_sep_intro_l rfl (BI.sep_mono
      ((pure_sep_intro_l hAgreeRb .rfl).trans
        (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
          (X86Regs.ofState s'))) .rfl)

/-- Private helper: single-step rule updating exclusive memory fragment `fMemOld` at `addr` to `bsNew`,
    preserving arbitrary extra fragment `fPres`. -/
private theorem step_rw_mem_extra_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {fPres fMemOld : X86MachineFrag} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hmemRegs : fMemOld.regs = none)
    (hMemOld : ∀ s, X86MachineRel s fMemOld →
      bsNew.length ≤ 2 ^ 64 ∧
      (∀ a, (a - addr).toNat < bsNew.length → s.mem.perm a = some AsmCore.Perm.rw) ∧
      (∀ a, (a - addr).toNat < bsNew.length →
        ∀ cf : DataCellUR, ¬ DataCellRel s.mem a ((fMemOld.linux.dataMem a • some cf).getD Csum.invalid)))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      X86MachineRel s fPres → X86MachineRel s fMemOld →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • (fPres • fMemOld)))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fPres • fragPtsTo addr (.own 1) bsNew))) := by
  refine ReachesRaw.mono_pre (assert_pure_l (BI.sep_elim_right.trans (own_frag_valid _))) ?_
  refine ReachesRaw.pure_left fun ⟨s0, _, _, hrel0⟩ => ?_
  have hnsvc : inst ≠ .syscall := by
    intro his; subst his
    have hpm0 : X86MachineRel s0 (fPres • fMemOld) :=
      x86MachineRel_mono_left (by rw [ORA.comm] at hrel0; exact hrel0)
    have hst := (heval { s0 with rip := pc, status := .Running } rfl rfl
      (x86MachineRel_mono_left hrel0).1 (x86MachineRel_mono_left hpm0)
      (x86MachineRel_mono_left (by rw [ORA.comm] at hpm0; exact hpm0))).1
    cases hst
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hrf : X86MachineRel s (fragRegs rb • (fPres • fMemOld)) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrel; exact hrel.2.2)
  have hpm : X86MachineRel s (fPres • fMemOld) :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hrf; exact hrf)
  have hmemRel : X86MachineRel s fMemOld :=
    x86MachineRel_mono_left (by rw [ORA.comm] at hpm; exact hpm)
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := hMemOld s hmemRel
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip (x86MachineRel_mono_left hrf).1 (x86MachineRel_mono_left hpm) hmemRel
  have hhi32 : (execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    execInstPure_undefGprHi32_zero hnoHi32
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hug', ← hrb']; exact hagGpr),
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx,
     by rw [← hrb']; exact hagVecHi⟩
  refine Or.inr (Or.inr (Or.inr ⟨hagSt.trans hst',
    fragRegs (X86Regs.ofState s') • (fPres • fragPtsTo addr (.own 1) bsNew), ?_, ?_⟩))
  · intro frame hfr
    have hfr' : X86WorldRel s (((fragCodeAt pc bs • fragRegs rb) • fMemOld) • (fPres • frame)) := by
      refine ⟨hfr.1, hfr.2.1, ?_⟩
      have heq : (fragCodeAt pc bs • (fragRegs rb • (fPres • fMemOld))) • frame =
          ((fragCodeAt pc bs • fragRegs rb) • fMemOld) • (fPres • frame) := by
        rw [ORA.comm (x := fPres) (y := fMemOld)]; simp only [ORA.assoc]
      exact heq ▸ hfr.2.2
    have hupd := x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) hmemRegs hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr'
      (hagCpu.trans (execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact execInstPure_mxcsrCtrl_preserved inst bs.length s hnoLdmxcsr)
    refine ⟨hupd.1, hupd.2.1, ?_⟩
    have heq : (fragRegs (X86Regs.ofState s') • fragPtsTo addr (.own 1) bsNew) • (fPres • frame) =
        (fragRegs (X86Regs.ofState s') • (fPres • fragPtsTo addr (.own 1) bsNew)) • frame := by
      rw [ORA.comm (x := fPres) (y := fragPtsTo addr (.own 1) bsNew)]; simp only [ORA.assoc]
    exact heq ▸ hupd.2.2
  · rw [hagRip.trans hrip', ownFrag_op]
    exact pure_sep_intro_l rfl (BI.sep_mono
      ((pure_sep_intro_l hAgreeRb .rfl).trans
        (BI.exists_intro (Ψ := fun rbF => iprop(⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ ownFrag (fragRegs rbF)))
          (X86Regs.ofState s'))) .rfl)

theorem memOld_ptsTo_ok {s : X86.State} {addr : BitVec 64} {bsOld bsNew : List (BitVec 8)}
    (hlenEq : bsNew.length = bsOld.length) (hrel : X86MachineRel s (fragPtsTo addr (.own 1) bsOld)) :
    bsNew.length ≤ 2 ^ 64 ∧
    (∀ a, (a - addr).toNat < bsNew.length → s.mem.perm a = some AsmCore.Perm.rw) ∧
    (∀ a, (a - addr).toNat < bsNew.length →
      ∀ cf : DataCellUR, ¬ DataCellRel s.mem a (((fragPtsTo addr (.own 1) bsOld).linux.dataMem a • some cf).getD Csum.invalid)) := by
  obtain ⟨hlenOld, _, _⟩ := ptsTo_bytes_of_rel hrel
  obtain ⟨hpermRwOld, _⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2.2.2
  refine ⟨hlenEq ▸ hlenOld, fun a hIdx => hpermRwOld a (hlenEq ▸ hIdx), fun a hIdx cf hbad => ?_⟩
  have hIdxOld : (a - addr).toNat < bsOld.length := hlenEq ▸ hIdx
  have hda : (fragPtsTo addr (.own 1) bsOld).linux.dataMem a =
      some (Csum.inr (.own 1, toAgree ⟨bsOld[(a - addr).toNat]'hIdxOld⟩) : DataCellUR) := by
    simp only [fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo, hlenOld, ↓reduceIte, hIdxOld, ↓reduceDIte]
  rw [hda] at hbad; rcases cf with _ | ⟨_, _⟩ | _
  · exact hbad
  · exact dfrac_own_one_op_not_valid hbad.1
  · exact hbad

theorem memOld_uninit_ok {s : X86.State} {addr : BitVec 64} {bsNew : List (BitVec 8)}
    (hrel : X86MachineRel s (fragPtsToUninit addr bsNew.length)) :
    bsNew.length ≤ 2 ^ 64 ∧
    (∀ a, (a - addr).toNat < bsNew.length → s.mem.perm a = some AsmCore.Perm.rw) ∧
    (∀ a, (a - addr).toNat < bsNew.length →
      ∀ cf : DataCellUR, ¬ DataCellRel s.mem a (((fragPtsToUninit addr bsNew.length).linux.dataMem a • some cf).getD Csum.invalid)) := by
  have hlenNew := AtomSep.linuxMemRel_ptsToUninit_len_le hrel.2.2.2.2.2
  obtain ⟨hpermRwAll, _⟩ := AtomSep.linuxMemRel_ptsToUninit_canWrite hrel.2.2.2.2.2
  refine ⟨hlenNew, fun a hIdx => (hpermRwAll a hIdx).1, fun a hIdx cf hbad => ?_⟩
  have hua : (fragPtsToUninit addr bsNew.length).linux.dataMem a =
      some (Csum.inl (Excl.excl ⟨DataExclTag.uninit⟩) : DataCellUR) := by
    simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlenNew, ↓reduceIte, hIdx]
  rw [hua] at hbad; rcases cf with _ | _ | _ <;> exact hbad

/-- Single-step rule for memory-reading instructions (`mem` unchanged, reads from `fragPtsTo addr dq bs`). -/
theorem step_mem_read_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {dq : DFrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr dq memBs))) := by
  rw [show iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs)) =
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsTo addr dq memBs)) by rw [ownFrag_op]]
  exact step_ro_extra_raw hext hpos hle15 hdec (fun s hrun hrip hrb hmemRel => by
    obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
    exact heval s hrun hrip hrb hcr (fun i hi => (hpt i hi).2.1)) hdet hnoHi32 hnoLdmxcsr

/-- Single-step rule for memory-writing instructions overwriting exclusively owned
    `fragPtsTo addr (.own 1) bsOld` with `bsNew` (`bsNew.length = bsOld.length`). -/
theorem step_mem_write_ptsTo_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr (.own 1) bsOld))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := {}) (fMemOld := fragPtsTo addr (.own 1) bsOld)
    hext hpos hle15 hdec rfl (fun _ => memOld_ptsTo_ok hlenEq) (fun s hrun hrip hrb _ hmemRel => by
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
      obtain ⟨_, hcwOld⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2.2.2
      exact heval s hrun hrip hrb (hlenEq.symm ▸ hcwOld) hcr (fun i hi => (hpt i hi).2.1)) hdet hnoHi32 hnoLdmxcsr
  simpa only [← X86MachineFrag.unit_eq, UORA.unit_left_id, ownFrag_op] using h

/-- Single-step rule for memory-writing instructions initializing `fragPtsToUninit addr bsNew.length`
    with `bsNew`. -/
theorem step_mem_write_uninit_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit addr bsNew.length))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := {}) (fMemOld := fragPtsToUninit addr bsNew.length)
    hext hpos hle15 hdec rfl (fun _ => memOld_uninit_ok) (fun s hrun hrip hrb _ hmemRel =>
      heval s hrun hrip hrb (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2.2.2).2) hdet hnoHi32 hnoLdmxcsr
  simpa only [← X86MachineFrag.unit_eq, UORA.unit_left_id, ownFrag_op] using h

/-- Single-step rule for an instruction reading `fsBase` and a `ptsTo` memory slice. -/
theorem step_fs_read_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs dq : DFrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragFsBaseAt dqFs fsVal) ∗
        ownFrag (fragPtsTo addr dq memBs))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragFsBaseAt dqFs fsVal) ∗ ownFrag (fragPtsTo addr dq memBs))) := by
  have h := step_ro_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fExtra := fragFsBaseAt dqFs fsVal • fragPtsTo addr dq memBs)
    hext hpos hle15 hdec (fun s hrun hrip hrb hfmRel => by
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel (x86MachineRel_mono_left (by rw [ORA.comm] at hfmRel; exact hfmRel))
      exact heval s hrun hrip hrb (x86MachineRel_fsBase_eq (x86MachineRel_mono_left hfmRel))
        hcr (fun i hi => (hpt i hi).2.1)) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

/-- Single-step rule for an instruction reading `fsBase` and overwriting `fragPtsTo addr (.own 1) bsOld`. -/
theorem step_fs_write_ptsTo_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs : DFrac} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canRead addr bsOld.length = true →
      s.mem.canWrite addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragFsBaseAt dqFs fsVal) ∗
        ownFrag (fragPtsTo addr (.own 1) bsOld))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragFsBaseAt dqFs fsVal) ∗ ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := fragFsBaseAt dqFs fsVal)
    (fMemOld := fragPtsTo addr (.own 1) bsOld) hext hpos hle15 hdec rfl
    (fun _ => memOld_ptsTo_ok hlenEq) (fun s hrun hrip hrb hfsRel hmemRel => by
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
      obtain ⟨_, hcw⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2.2.2
      exact heval s hrun hrip hrb (x86MachineRel_fsBase_eq hfsRel) hcr hcw (fun i hi => (hpt i hi).2.1)) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

/-- Single-step rule for an instruction reading `fsBase` and initializing `fragPtsToUninit`. -/
theorem step_fs_write_uninit_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs : DFrac} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canWrite addr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragFsBaseAt dqFs fsVal) ∗
        ownFrag (fragPtsToUninit addr bsNew.length))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragFsBaseAt dqFs fsVal) ∗ ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := fragFsBaseAt dqFs fsVal)
    (fMemOld := fragPtsToUninit addr bsNew.length) hext hpos hle15 hdec rfl
    (fun _ => memOld_uninit_ok) (fun s hrun hrip hrb hfsRel hmemRel =>
      heval s hrun hrip hrb (x86MachineRel_fsBase_eq hfsRel)
        (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2.2.2).2) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

/-- Single-step rule for 2-address read+write instructions simultaneously reading
    `fragPtsTo readAddr dq readBs` and initializing `fragPtsToUninit writeAddr bsNew.length`. -/
theorem step_mem_read_write_uninit_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc readAddr writeAddr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {dq : DFrac}
    {readBs bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canWrite writeAddr bsNew.length = true →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo readAddr dq readBs) ∗ ownFrag (fragPtsToUninit writeAddr bsNew.length))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo readAddr dq readBs) ∗ ownFrag (fragPtsTo writeAddr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := fragPtsTo readAddr dq readBs)
    (fMemOld := fragPtsToUninit writeAddr bsNew.length) hext hpos hle15 hdec rfl
    (fun _ => memOld_uninit_ok) (fun s hrun hrip hrb hreadRel hwriteRel => by
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hreadRel
      exact heval s hrun hrip hrb hcr (fun i hi => (hpt i hi).2.1)
        (AtomSep.linuxMemRel_ptsToUninit_canWrite hwriteRel.2.2.2.2.2).2) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

/-- Single-step rule for 2-address read+write instructions simultaneously reading
    `fragPtsTo readAddr dq readBs` and overwriting `fragPtsTo writeAddr (.own 1) bsOld` with
    `bsNew` (`bsNew.length = bsOld.length`, e.g. `rep movsq` across disjoint buffers). -/
theorem step_mem_read_write_ptsTo_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc readAddr writeAddr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {dq : DFrac}
    {readBs bsOld bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canWrite writeAddr bsNew.length = true →
      s.mem.canRead writeAddr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo readAddr dq readBs) ∗ ownFrag (fragPtsTo writeAddr (.own 1) bsOld))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo readAddr dq readBs) ∗ ownFrag (fragPtsTo writeAddr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := fragPtsTo readAddr dq readBs)
    (fMemOld := fragPtsTo writeAddr (.own 1) bsOld) hext hpos hle15 hdec rfl
    (fun _ => memOld_ptsTo_ok hlenEq) (fun s hrun hrip hrb hreadRel hwriteRel => by
      obtain ⟨_, hcrR, hptR⟩ := ptsTo_bytes_of_rel hreadRel
      obtain ⟨_, hcrW, hptW⟩ := ptsTo_bytes_of_rel hwriteRel
      obtain ⟨_, hcwW⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hwriteRel.2.2.2.2.2
      exact heval s hrun hrip hrb hcrR (fun i hi => (hptR i hi).2.1) (hlenEq.symm ▸ hcwW) hcrW
        (fun i hi => (hptW i hi).2.1)) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

/-- Single-step rule for register-only / branching instructions whose evaluation depends on `s.cpu`
    (reading persistent `cpuOwn c` alongside `codeAt` and `regsOwn`). -/
theorem step_pure_cpu_raw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {c : CpuProfile} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      let res := execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragCpu c))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragCpu c))) := by
  have hnoLdmxcsr : isLdmxcsr inst = false :=
    not_ldmxcsr_of_running_empty rfl
      (heval { regs := rb.regs, xmms := rb.xmms, vecHi := rb.vecHi, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, cpu := c, status := .Running, os := default } rfl rfl rfl rfl).1
  have h := step_ro_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fExtra := fragCpu c) hext hpos hle15 hdec (fun s hrun hrip hrb hcpuRel =>
      heval s hrun hrip hrb (x86MachineRel_cpu_eq hcpuRel)) hdet hnoHi32 hnoLdmxcsr
  simpa only [ownFrag_op] using h

end X86.Model
