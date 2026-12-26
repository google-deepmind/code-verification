/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.World
public import ProofLib.X86.Core.Decode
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
    terminates cleanly satisfying `onExit`, stops at `.OutOfMemory` satisfying `oom`, or faults
    with `.Exception msg` satisfying `onFault` (default `fun _ => False`). -/
inductive SafeRun (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False) : X86.State → Prop where
  | exited {s : X86.State} {out : AsmCore.Process.ProcessOutcome}
      (h : ProcessTerminatedOutcome s out) (hok : onExit out) :
      SafeRun prog onExit oom onFault s
  | oom_stop {s : X86.State}
      (h : s.status = .OutOfMemory) (hok : oom s) :
      SafeRun prog onExit oom onFault s
  | faulted {s : X86.State} {msg : String}
      (h : s.status = .Exception msg) (hok : onFault msg) :
      SafeRun prog onExit oom onFault s
  | step {s : X86.State}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → SafeRun prog onExit oom onFault s') :
      SafeRun prog onExit oom onFault s

theorem SafeRun.mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {s : X86.State}
    (hmono : ∀ out, onExit1 out → onExit2 out)
    (h : SafeRun prog onExit1 oom onFault s) :
    SafeRun prog onExit2 oom onFault s := by
  induction h with
  | exited hterm hok => exact .exited hterm (hmono _ hok)
  | oom_stop hoom hok => exact .oom_stop hoom hok
  | faulted hflt hok => exact .faulted hflt hok
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem step_requires_running {prog : X86.Program} {s s' : X86.State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

theorem SafeRun.preserved_by_steps {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {s1 s2 : X86.State}
    (hs : SafeRun prog onExit oom onFault s1) (hsteps : Steps prog s1 s2) :
    SafeRun prog onExit oom onFault s2 := by
  induction hsteps with
  | refl => exact hs
  | step h1 _ ih =>
    cases hs with
    | exited hterm _ =>
      have hrun := step_requires_running h1
      rcases hterm with ⟨_, hex, _⟩ | ⟨_, hsig, _⟩
      · dsimp only [x86Machine, x86MachineFor] at hex; rw [hrun] at hex; cases hex
      · dsimp only [x86Machine, x86MachineFor] at hsig; rw [hrun] at hsig; cases hsig
    | oom_stop hoom _ =>
      have hrun := step_requires_running h1; rw [hrun] at hoom; cases hoom
    | faulted hflt _ =>
      have hrun := step_requires_running h1; rw [hrun] at hflt; cases hflt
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
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) s0) :
    ProcessPartialRunsTo prog s0 onExit oom := by
  intro s' _ hsteps
  cases h.preserved_by_steps (stepsTrace_to_steps hsteps) with
  | exited hterm hok => exact ⟨trivial, Or.inl ⟨_, hterm, hok, trivial⟩⟩
  | oom_stop hoom hok => exact ⟨trivial, Or.inr (Or.inl ⟨hoom, hok⟩)⟩
  | faulted _ hok => exact False.elim hok
  | step hrun hprog _ => exact ⟨trivial, Or.inr (Or.inr ⟨hrun, hprog⟩)⟩

private theorem SafeRun.to_stepReachesTrace {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) s0) (tr : List X86.Effect) :
    X86.StepReachesTrace prog
      (fun sf _ =>
        (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ oom sf))
      s0 tr := by
  induction h generalizing tr with
  | exited hterm hok =>
    exact X86.StepReachesTrace.here (Or.inl ⟨_, hterm, hok, trivial⟩)
  | oom_stop hoom hok =>
    exact X86.StepReachesTrace.here (Or.inr ⟨hoom, hok⟩)
  | faulted _ hok =>
    exact False.elim hok
  | step hrun hprog _ ih =>
    exact X86.StepReachesTrace.step hrun hprog (fun s' hstep => ih s' hstep _)

theorem SafeRun.to_processRunsTo {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (h : SafeRun prog onExit oom (fun _ => False) s0) :
    ProcessRunsTo prog s0 onExit oom :=
  h.to_stepReachesTrace []

/-- Fault adequacy: when `onExit = False` and `oom = False`, `SafeRun` implies demonic
    `StepReaches` to an architectural fault satisfying `onFault`. -/
theorem SafeRun.to_stepReaches_fault {prog : X86.Program}
    {onFault : String → Prop} {s0 : X86.State}
    (h : SafeRun prog (fun _ => False) (fun _ => False) onFault s0) :
    X86.StepReaches prog (fun sf => ∃ msg, sf.status = .Exception msg ∧ onFault msg) s0 := by
  induction h with
  | exited _ hok => exact False.elim hok
  | oom_stop _ hok => exact False.elim hok
  | faulted hflt hok => exact X86.StepReaches.here ⟨_, hflt, hok⟩
  | step hrun hprog _ ih => exact X86.StepReaches.step hrun hprog ih

theorem evalResult_agrees_refl {OsExt VmExt : Type} (res : EvalResult OsExt VmExt) :
    res.Agrees res.state :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl,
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
  · exact False.elim h_hw

/-- Step inversion when `prog` is hook-free at `s.rip` and fetches a non-`SYSCALL` `(inst, len)`. -/
theorem safeRun_of_fetch {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {s : X86.State} {inst : Instr} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len))
    (h_not_svc : inst ≠ .syscall)
    (h_det : inst.isNondetHw = false ∨ (execInstPure inst len s).state.status ≠ .Running)
    (hnext : ∀ s', (execInstPure inst len s).Agrees s' → SafeRun prog onExit oom onFault s') :
    SafeRun prog onExit oom onFault s := by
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
    {onFault : String → Prop} {s : X86.State} {len : Nat}
    (hrun : s.status = .Running)
    (hext : prog.externAt? s.rip = none)
    (hfetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
    (hprog : ∃ s', evalSvcRel prog.svc (X86.syscallPreState len s) s')
    (hnext : ∀ s', evalSvcRel prog.svc (X86.syscallPreState len s) s' →
      SafeRun prog onExit oom onFault s') :
    SafeRun prog onExit oom onFault s := by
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

/-- Execution anchor at `pc`: given any running state `s` at `s.rip = pc` and authoritative
    `StateInterp s`, establishes `|==> ⌜SafeRun prog onExit oom onFault s⌝`. -/
@[expose] def ExecAtRaw (prog : X86.Program) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop) (pc : BitVec 64) : UPred X86WorldUR :=
  iprop(∀ s : X86.State,
    ⌜s.status = .Running ∧ s.rip = pc⌝ -∗
    StateInterp s -∗
    |==> ⌜SafeRun prog onExit oom onFault s⌝)

theorem bupd_execAtRaw {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} :
    (|==> ExecAtRaw prog onExit oom onFault pc) ⊢ ExecAtRaw prog onExit oom onFault pc := by
  unfold ExecAtRaw
  refine BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine BI.sep_assoc.mp.trans ?_
  refine BIUpdate.frame_right.trans ?_
  refine (BIUpdate.mono ?_).trans BIUpdate.trans
  refine (BI.sep_mono (BI.forall_elim s) .rfl).trans ?_
  refine BI.sep_assoc.mpr.trans ?_
  exact (BI.sep_mono (BI.wand_elim .rfl) .rfl).trans (BI.wand_elim .rfl)

theorem execAtRaw_mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64}
    (hmono : ∀ out, onExit1 out → onExit2 out) :
    ExecAtRaw prog onExit1 oom onFault pc ⊢ ExecAtRaw prog onExit2 oom onFault pc := by
  unfold ExecAtRaw
  refine BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_)
  refine (BI.sep_mono_left (BI.sep_mono_left (BI.forall_elim s))).trans ?_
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
    SafeRun prog onExit oom onFault s0 := by
  have hexec : ownFrag f ⊢ ExecAtRaw prog onExit oom onFault s0.rip := by
    have hfalse : iprop(emp) ⊢ iprop(∀ pc', ⌜False⌝ -∗ ExecAtRaw prog onExit oom onFault pc') :=
      BI.forall_intro fun _ => BI.wand_intro (BI.sep_elim_right.trans (BI.pure_elim' False.elim))
    refine (BI.sep_emp.mpr.trans (BI.sep_mono (hP.trans hreach) hfalse)).trans (BI.wand_elim .rfl)
  have hsafe_u : iprop(StateInterp s0 ∗ ownFrag f) ⊢ |==> ⌜SafeRun prog onExit oom onFault s0⌝ := by
    refine (BI.sep_mono .rfl hexec).trans ?_
    refine BI.sep_symm.trans ?_
    refine (BI.sep_mono (BI.forall_elim s0) .rfl).trans ?_
    refine (BI.sep_mono (BI.sep_emp.mpr.trans (BI.sep_mono .rfl (BI.pure_intro ⟨hrun, rfl⟩)) |>.trans (BI.wand_elim .rfl)) .rfl).trans ?_
    exact BI.wand_elim .rfl
  have hsafe_p : iprop(StateInterp s0 ∗ ownFrag f) ⊢ ⌜SafeRun prog onExit oom onFault s0⌝ :=
    hsafe_u.trans bupd_pure_elim
  have hop :
      iprop(StateInterp s0 ∗ ownFrag f) =
        UPred.ownM (ORA.op (authState s0) (◯V f), (UORA.unit : X86StopTraceUR × GhostUR)) := by
    unfold StateInterp ownFrag fragWorld
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl UORA.unit_left_id)
  rw [hop] at hsafe_p
  have hv : ✓{0} ((ORA.op (authState s0) (◯V f) : X86MachineUR), (UORA.unit : X86StopTraceUR × GhostUR)) :=
    ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr hrel, UORA.unit_valid.validN⟩
  exact hsafe_p 0 ⟨_, hv⟩ (ORA.ordN_refl _)

/-- Fundamental adequacy theorem into `X86.Process.ProcessRunsTo` (when `onFault = False`). -/
theorem reaches_adequacy {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} {f : X86MachineFrag} {P : UPred X86WorldUR}
    (hrun : s0.status = .Running)
    (hrel : X86WorldRel s0 f)
    (hP : ownFrag f ⊢ P)
    (hreach : ReachesRaw prog onExit oom (fun _ => False) s0.rip P (fun _ => iprop(⌜False⌝))) :
    ProcessRunsTo prog s0 onExit oom :=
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
  obtain ⟨b, hag, hp, hnlf, hr8⟩ := hrel.2.2.2.2.1 _ _ hsome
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
    (hfr : X86WorldRel s ((preExtra • fragRegs rb) • frame)) :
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
  refine ⟨hmem ▸ hfr.1, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hfr.2.1 with ⟨hs1, hs2⟩
    exact ⟨by simp [hos]; exact hs1, by simp [hos]; exact hs2⟩
  · show ExclOptRel (fun rb0 => X86Regs.ofState s' = rb0) (some (Excl.excl ⟨X86Regs.ofState s'⟩) • frame.regs)
    rw [hfrNone]; rfl
  · show DfracAgreeOptRel s'.fsBase (none • frame.fsBase); rw [hfs]; exact hframe.2.1
  · show ExclOptRel (fun v => s'.gsBase = v) (none • frame.gsBase); rw [hgs]; exact hframe.2.2.1
  · show AtomSep.LinuxMemRel x86VaSlotConfig s'.mem s'.os (({} : AtomSep.LinuxMemFrag) • frame.linux)
    rw [hmem, hos, AtomSep.LinuxMemFrag.empty_op]
    exact hframe.2.2.2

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
    (hfr : X86WorldRel s (((codeFrag • fragRegs rb) • fMemOld) • frame)) :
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
      have hbad := hfr.2.2.2.2.2.1 a ((fMemOld.linux.dataMem a • some cf).getD Csum.invalid) (by
        show (((codeFrag.linux.dataMem a • none) • fMemOld.linux.dataMem a) • frame.linux.dataMem a) = _
        rw [hcodeData a, hfa]
        cases fMemOld.linux.dataMem a <;> rfl)
      exact False.elim (hmemExcl a hIdx cf hbad)
  have hcellPres : ∀ a, ¬ (a - addr).toNat < bsNew.length →
      s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧ s'.mem.read8 a = s.mem.read8 a := by
    intro a hout
    have hc := hwriteOut a hout
    exact ⟨hpermEq a, by simp [AsmCore.Mem.isLazyFree, hc], by simp [AsmCore.Mem.read8, hc]⟩
  refine ⟨fun a hm => hfr.1 a (by rw [← hpermEq a]; exact hm), ?_, ?_, ?_, ?_, ?_⟩
  · rcases hfr.2.1 with ⟨hs1, hs2⟩
    exact ⟨by simp [hos]; exact hs1, by simp [hos]; exact hs2⟩
  · show ExclOptRel _ ((some (Excl.excl ⟨X86Regs.ofState s'⟩) • none) • frame.regs)
    rw [hfrRegsNone]; rfl
  · show DfracAgreeOptRel _ ((none • none) • frame.fsBase); rw [hfs]; exact hframe.2.1
  · show ExclOptRel _ ((none • none) • frame.gsBase); rw [hgs]; exact hframe.2.2.1
  · rcases hframe.2.2.2 with ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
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
        rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
        · exact ⟨hp.trans hrelA.1, hnlf.trans hrelA.2⟩
        · exact ⟨hp.trans hrelA.1, hnlf.trans hrelA.2⟩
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
      obtain ⟨heq, hm⟩ := h6 a ag hagF
      exact ⟨heq, fun hm' => (hanonEq a).trans (hm (by rw [← hpermEq a]; exact hm'))⟩
    · show ExclOptRel _ ((none • none) • frame.linux.os.brk); rw [hos]; exact h7
    · show (0 + 0 + frame.linux.os.physBudget.val) ≤ s'.os.physMemAvail; simp only [Nat.zero_add, hos]; exact h8
    · intro fd x hx; rw [hos]; exact h9 fd x hx
    · show (0 + 0 + frame.linux.os.fdCredit.val) ≤ AtomSep.freeDynamicFds s'.os.fs; simp only [Nat.zero_add, hos]; exact h10
    · show ExclOptRel _ ((none • none) • frame.linux.os.stdin); rw [hos]; exact h11
    · show ExclOptRel _ ((none • none) • frame.linux.os.stdout); rw [hos]; exact h12
    · show ExclOptRel _ ((none • none) • frame.linux.os.stderr); rw [hos]; exact h13
    · show AtomSep.DfracAgreePredOptRel _ ((none • none) • frame.linux.os.fsEntries); rw [hos]; exact h14
    · show AtomSep.VaSlotsRelCore x86VaSlotConfig s'.mem ((({} : AtomSep.VaAccount) • ({} : AtomSep.VaAccount)) • frame.linux.os.vaSlots)
      simp only [AtomSep.vaAccount_zero_op]
      exact AtomSep.LinuxMem.vaSlotsRelCore_congr_perm hpermEq h15
    · show ExclOptRel _ ((none • none) • frame.linux.os.sigActions); rw [hos]; exact h16
    · show ExclOptRel _ ((none • none) • frame.linux.os.sigAltStack); rw [hos]; exact h17
    · show ExclOptRel _ ((none • none) • frame.linux.os.sigMask); rw [hos]; exact h18
    · show ExclOptRel _ ((none • none) • frame.linux.os.sigPending); rw [hos]; exact h19
    · exact h20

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
        (∃ out, ProcessTerminatedOutcome s' out ∧ onExit out) ∨
        (s'.status = .OutOfMemory ∧ oom s') ∨
        (∃ msg, s'.status = .Exception msg ∧ onFault msg) ∨
        (s'.status = .Running ∧
          ∃ fPost : X86MachineFrag,
            (∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
              X86WorldRel s' (fPost • frame)) ∧
            (ownFrag fPost ⊢ post s'.rip))) :
    ReachesRaw prog onExit oom onFault pc iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag fPre) post := by
  rw [← ownFrag_op]
  refine BI.wand_intro (BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_))
  refine (BI.sep_mono (BI.sep_mono BI.sep_symm .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono .rfl (BI.sep_mono BI.sep_symm .rfl |>.trans BI.sep_assoc.mp)).trans ?_
  refine BI.sep_symm.trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hrip⟩ => ?_
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  refine (BI.sep_mono (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre))) .rfl).trans ?_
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
        iprop((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
          (∀ pc', post pc' -∗ ExecAtRaw prog onExit oom onFault pc')) ⊢
        |==> ⌜SafeRun prog onExit oom onFault s'⌝ := by
      refine (BI.sep_mono (own_state_frag_update hupd) .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      refine (BI.sep_mono (BI.sep_mono .rfl hpost) (BI.forall_elim s'.rip)).trans ?_
      refine BI.sep_assoc.mp.trans ?_
      refine (BI.sep_mono .rfl (BI.sep_symm.trans (BI.wand_elim .rfl))).trans ?_
      refine BI.sep_symm.trans ?_
      refine (BI.sep_mono (BI.forall_elim s') .rfl).trans ?_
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
        (∃ out, ProcessTerminatedOutcome s' out ∧ onExit out) ∨
        (s'.status = .OutOfMemory ∧ oom s') ∨
        (∃ msg, s'.status = .Exception msg ∧ onFault msg) ∨
        (s'.status = .Running ∧
          ∃ fPost : X86MachineFrag,
            (∀ frame, X86WorldRel s ((fragCodeAt pc bs • fPre) • frame) →
              X86WorldRel s' (fPost • frame)) ∧
            (ownFrag fPost ⊢ post s'.rip))) :
    ReachesRaw prog onExit oom onFault pc iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag fPre) post := by
  rw [← ownFrag_op]
  refine BI.wand_intro (BI.forall_intro fun s => BI.wand_intro (BI.wand_intro ?_))
  refine (BI.sep_mono (BI.sep_mono BI.sep_symm .rfl) .rfl).trans ?_
  refine (BI.sep_mono BI.sep_assoc.mp .rfl).trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine (BI.sep_mono .rfl (BI.sep_mono BI.sep_symm .rfl |>.trans BI.sep_assoc.mp)).trans ?_
  refine BI.sep_symm.trans ?_
  refine BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hrip⟩ => ?_
  refine (BI.sep_mono BI.sep_symm .rfl).trans ?_
  refine (BI.sep_mono (assert_pure_l (own_state_frag_agree s (fragCodeAt pc bs • fPre))) .rfl).trans ?_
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
        iprop((StateInterp s ∗ ownFrag (fragCodeAt pc bs • fPre)) ∗
          (∀ pc', post pc' -∗ ExecAtRaw prog onExit oom onFault pc')) ⊢
        |==> ⌜SafeRun prog onExit oom onFault s'⌝ := by
      refine (BI.sep_mono (own_state_frag_update hupd) .rfl).trans ?_
      refine BIUpdate.frame_right.trans ?_
      refine (BIUpdate.mono ?_).trans BIUpdate.trans
      refine (BI.sep_mono (BI.sep_mono .rfl hpost) (BI.forall_elim s'.rip)).trans ?_
      refine BI.sep_assoc.mp.trans ?_
      refine (BI.sep_mono .rfl (BI.sep_symm.trans (BI.wand_elim .rfl))).trans ?_
      refine BI.sep_symm.trans ?_
      refine (BI.sep_mono (BI.forall_elim s') .rfl).trans ?_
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
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        ∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal))) := by
  have hnsvc : inst ≠ .syscall :=
    not_syscall_of_running_pure
      (heval { regs := rb.regs, xmms := rb.xmms, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ := heval s hrun hrip hregsRel
  rcases hagree with ⟨hagGpr, hagXmm, _hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, _hagCpu, hagOs⟩
  have hs'Run : s'.status = .Running := hagSt.trans hst'
  have hs'Rip : s'.rip = nextPc := hagRip.trans hrip'
  have hs'Mem : s'.mem = s.mem := hagMem.trans hmem'
  have hs'Fs : s'.fsBase = s.fsBase := hagFs.trans hfs'
  have hs'Gs : s'.gsBase = s.gsBase := hagGs.trans hgs'
  have hs'Os : s'.os = s.os := hagOs.trans hos'
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨by rw [← hug', ← hrb']; exact hagGpr,
     by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg,
     by rw [← hrb']; exact hagMx⟩
  refine Or.inr (Or.inr (Or.inr ⟨hs'Run, fragRegs (X86Regs.ofState s'), ?_, ?_⟩))
  · intro frame hfr
    exact x86WorldRel_update_regs_only hs'Mem hs'Fs hs'Gs hs'Os rfl hfr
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
  have hnsvc : inst ≠ .syscall :=
    not_syscall_of_running_pure
      (heval { regs := rb.regs, xmms := rb.xmms, rip := pc, rflags := rb.rflags,
               mxcsr := rb.mxcsr, status := .Running, os := default } rfl rfl rfl).1
  refine step_raw_general hext hpos hle15 hdec hnsvc (fun _ _ _ _ => Or.inl hdet) fun s hrun hrip hrel s' hagree => ?_
  have hregsRel : X86Regs.ofState s = rb :=
    regs_eq_of_rel ⟨hrel.1, hrel.2.1, by rw [ORA.comm] at hrel; exact hrel.2.2⟩
  obtain ⟨hst', hrip', hmem', hfs', hgs', hos', hAgreeRb⟩ := heval s hrun hrip hregsRel
  have hAg : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') := hAgreeRb s' hagree
  rcases hagree with ⟨_, _, _, _, hagRip, _, _, hagFs, hagGs, hagMem, hagSt, _hagCpu, hagOs⟩
  refine Or.inr (Or.inr (Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s'), ?_, ?_⟩))
  · intro frame hfr
    exact x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr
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
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb'))) := by
  refine ReachesRaw.mono_post ?_ (step_pure_raw hext hpos hle15 hdec heval hdet)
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
  have hlen : bs.length ≤ 2 ^ 64 := AtomSep.linuxMemRel_ptsTo_len_le hrel.2.2.2
  have hcr : s.mem.canRead addr bs.length = true := AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2
  exact ⟨hlen, hcr, AtomSep.linuxMemRel_ptsTo_bytes hrel.2.2.2⟩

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
    (hdet : inst.isNondetHw = false := by rfl) :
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
  rcases hagree with ⟨hagGpr, hagXmm, _hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, _hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨by rw [← hug', ← hrb']; exact hagGpr, by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx⟩
  refine Or.inr (Or.inr (Or.inr ⟨hagSt.trans hst', fragRegs (X86Regs.ofState s') • fExtra, ?_, ?_⟩))
  · intro frame hfr
    have hfr' : X86WorldRel s ((fragCodeAt pc bs • fragRegs rb) • (fExtra • frame)) :=
      ⟨hfr.1, hfr.2.1, (by simp only [ORA.assoc] :
        (fragCodeAt pc bs • (fragRegs rb • fExtra)) • frame =
        (fragCodeAt pc bs • fragRegs rb) • (fExtra • frame)) ▸ hfr.2.2⟩
    have hupd := x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr'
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
  rcases hagree with ⟨hagGpr, hagXmm, _hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, _hagCpu, hagOs⟩
  have hAgreeRb : X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s') :=
    ⟨by rw [← hug', ← hrb']; exact hagGpr, by rw [← hrb']; exact hagXmm,
     by rw [← huf', ← hrb']; exact hagFlg, by rw [← hrb']; exact hagMx⟩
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
  obtain ⟨hpermRwOld, _⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hrel.2.2.2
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
  have hlenNew := AtomSep.linuxMemRel_ptsToUninit_len_le hrel.2.2.2
  obtain ⟨hpermRwAll, _⟩ := AtomSep.linuxMemRel_ptsToUninit_canWrite hrel.2.2.2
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
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr dq memBs))) := by
  rw [show iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr dq memBs)) =
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb • fragPtsTo addr dq memBs)) by rw [ownFrag_op]]
  exact step_ro_extra_raw hext hpos hle15 hdec (fun s hrun hrip hrb hmemRel => by
    obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
    exact heval s hrun hrip hrb hcr (fun i hi => (hpt i hi).2.1)) hdet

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
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo addr (.own 1) bsOld))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := {}) (fMemOld := fragPtsTo addr (.own 1) bsOld)
    hext hpos hle15 hdec rfl (fun _ => memOld_ptsTo_ok hlenEq) (fun s hrun hrip hrb _ hmemRel => by
      obtain ⟨_, hcr, hpt⟩ := ptsTo_bytes_of_rel hmemRel
      obtain ⟨_, hcwOld⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2
      exact heval s hrun hrip hrb (hlenEq.symm ▸ hcwOld) hcr (fun i hi => (hpt i hi).2.1)) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
    ReachesRaw prog onExit oom onFault pc
      iprop(ownFrag (fragCodeAt pc bs) ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit addr bsNew.length))
      (fun pc' => iprop(⌜pc' = nextPc⌝ ∗
        (∃ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ ownFrag (fragRegs rbFinal)) ∗
        ownFrag (fragPtsTo addr (.own 1) bsNew))) := by
  have h := step_rw_mem_extra_raw (onExit := onExit) (oom := oom) (onFault := onFault)
    (fPres := {}) (fMemOld := fragPtsToUninit addr bsNew.length)
    hext hpos hle15 hdec rfl (fun _ => memOld_uninit_ok) (fun s hrun hrip hrb _ hmemRel =>
      heval s hrun hrip hrb (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2).2) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
        hcr (fun i hi => (hpt i hi).2.1)) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
      obtain ⟨_, hcw⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2
      exact heval s hrun hrip hrb (x86MachineRel_fsBase_eq hfsRel) hcr hcw (fun i hi => (hpt i hi).2.1)) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
        (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2).2) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
        (AtomSep.linuxMemRel_ptsToUninit_canWrite hwriteRel.2.2.2).2) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
      obtain ⟨_, hcwW⟩ := AtomSep.linuxMemRel_ptsTo_canWrite_full hwriteRel.2.2.2
      exact heval s hrun hrip hrb hcrR (fun i hi => (hptR i hi).2.1) (hlenEq.symm ▸ hcwW) hcrW
        (fun i hi => (hptW i hi).2.1)) hdet
  simpa only [ownFrag_op] using h

end X86.Model
