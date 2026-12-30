/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.World
public import ProofLib.Core.ModelCore
public import ProofLib.Core.Logic.CoreGeneric
public import ProofLib.Arm64.Process.MtCompat
import ProofLib.Arm64.Core.Model
import ProofLib.Core.LinuxMemHelpers

/-!
# Generic `Arm64.Program` Operational Anchor, Lifting, & `StepReaches` Bridges (`ProofLib.Core.ModelProg`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: Instantiates the architecture-neutral `LinuxModelArch` / `ExecAtRawCore` /
  `ReachesRawCore` engine over an arbitrary `prog : Arm64.Program` sharing the exact same
  `WorldUR` (`arm64LinuxCpuView`) and exclusive-monitor tracking (`arm64ExclMonReady prog` /
  `arm64ExclMonNext prog`) as `Program.pureMem`:
  1. `arm64MachineWithProg`, `arm64ModelArchProg`, `elf_loadState_adequacy_prog_raw_at`, and
     unconditional `MtState` adequacy (`adequacy_mt_processRunsTo_prog_raw`,
     `adequacy_mt_processRunsTo_prog_oom_raw`, `elf_loadState_adequacy_mt_prog_raw_at`) for
     `prog.threading = .singleThread`.
  2. `safeRunTraceMonCore_lift_stepRel`, `safeRunOomOrMonCore_lift_stepRel`, `execAtRaw_prog_lift`,
     and `reachesRaw_prog_lift` (lifting `Reaches` / `ExecAt` across any `prog` agreeing with
     `Program.pureMem` on all non-`.Exception` states, as well as `onExit` monotonicity).
  3. `reachesRaw_prog_of_stepReaches_frag`, `reachesRaw_prog_of_stepReaches_bupd`, and
     `reachesRaw_prog_of_stepReaches_bupd_noLlsc` for lifting raw `MonStepReachesTrace prog`
     (or `StepReaches prog` + `NoLlscStore`) transitions into `ReachesProg`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process AsmCore AsmCore.Process

local infixr:65 " ⊙ " => Iris.ORA.op

local instance {M : Type} [Iris.ORA M] : Std.Associative (α := M) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
local instance {M : Type} [Iris.ORA M] : Std.Commutative (α := M) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩

private theorem validN_op_right {M : Type} [Iris.ORA M] {n : Nat} {a b : M} (h : ✓{n} (a ⊙ b)) : ✓{n} b :=
  Iris.ORA.validN_op_left (by rw [Iris.ORA.comm]; exact h)

private theorem uora_unit_right_id {M : Type} [Iris.UORA M] {x : M} : x ⊙ Iris.UORA.unit = x := by
  rw [Iris.ORA.comm]; exact Iris.UORA.unit_left_id

private theorem option_op_none_left {M : Type} [Iris.ORA M] (x : Option M) : (none : Option M) ⊙ x = x := rfl
private theorem option_op_none_right {M : Type} [Iris.ORA M] (x : Option M) : x ⊙ (none : Option M) = x := by
  cases x <;> rfl

/-! ## 1. `LinuxModelArch` Parameterized by Arbitrary `prog : Arm64.Program` -/

/-- `singleArm64Machine` with `defaultProg` overridden to an arbitrary `prog : Arm64.Program`. -/
abbrev arm64MachineWithProg (prog : Program) : AsmCore.Process.Machine :=
  { singleArm64Machine with defaultProg := prog }

/-- Operational laws for `arm64MachineWithProg prog` (identical to `arm64MachineOpLaws`). -/
def arm64MachineOpLawsProg (prog : Program) : MachineOpLaws (arm64MachineWithProg prog) where
  stepEffects := Arm64.stepEffects
  step_status_running := step_status_running
  steps_refl := fun s => .refl s
  steps_step := fun h1 h2 => .step h1 h2
  steps_to_stepsN := fun {p s1 s2} h => by
    induction h with
    | refl s => exact ⟨0, StepsNCore.zero (M := arm64MachineWithProg prog) s⟩
    | step h1 _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, StepsNCore.succ (M := arm64MachineWithProg prog) h1 hk⟩
  stepsTrace_refl := fun s => .refl s
  stepsTrace_step := fun h1 h2 => .step h1 h2
  stepsTrace_ind := @fun _ P hrefl hstep _ _ _ h =>
    Arm64.StepsTrace.rec (motive := fun a b tr _ => P a b tr)
      hrefl (fun h1 h2 ih => hstep _ _ _ _ h1 h2 ih) h
  stepReachesTrace_here := fun h => .here h
  stepReachesTrace_step := fun hr hp hn => .step hr hp hn
  stepReachesTrace_ind := @fun _ _ P hhere hstep _ _ h =>
    Arm64.StepReachesTrace.rec (motive := fun s tr _ => P s tr)
      (fun hd => hhere _ _ hd) (fun hr hp hn ih => hstep _ _ hr hp hn ih) h

/-- `LinuxModelArch` over `arm64MachineWithProg prog`, sharing `arm64LinuxCpuView` definitionally
    with `arm64ModelArch`. -/
@[expose] def arm64ModelArchProg (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') :
    LinuxModelArch (arm64MachineWithProg prog) MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  exclMonReady := arm64ExclMonReady prog
  exclMonNext := arm64ExclMonNext prog
  opLaws := arm64MachineOpLawsProg prog
  step_exists_of_running := fun h => hstep _ h

/-- Raw `ExecAt` anchor for an arbitrary `prog : Program` sharing `WorldUR`. -/
abbrev ExecAtRawProg (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : Iris.UPred WorldUR :=
  ExecAtRawCore (arm64ModelArchProg prog hstep) onExit pc

/-- ELF initial-state adequacy for an arbitrary `prog : Program` at VA granularity `g`. -/
theorem elf_loadState_adequacy_prog_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragAtCore arm64LinuxCpuView g s0) ⊢ ExecAtRawProg prog hstep onExit img.entry)
    (hmon : ExclMonOptRel false (fullStateFragAtCore arm64LinuxCpuView g s0).exclMon := by first | assumption | trivial) :
    Arm64.Process.SingleProcessRunsTo prog s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw_core (arm64ModelArchProg prog hstep)
    hrun hpc (loadState_userVaMapped htop hload) ?_ hexec (loadState_sigStateInv hrlim hload)
    ⟨loadState_fpcr hload, loadState_pendingMovprfx hload⟩ hmon
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (fun a _ => by change 5 ≤ (s0.icache a).rank; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-- Unconditional multi-threaded lifting of monitored trace safety (`SafeRunTraceMonCore`) for any
    `prog : Program` with `prog.threading = .singleThread` to
    `ProcessRunsTo prog (MtState.ofSingle s0) onExit oom`, with zero `ExclMonReady` side-condition. -/
theorem safeRunTraceMon_to_mt_processRunsTo_prog {prog : Program}
    (hallow : prog.threading = .singleThread)
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {tr0 : List State} {s0 : State}
    (h : SafeRunTraceMonCore (fun u : State => u.status) (fun u : State => u.os) (Step prog)
      (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit (fun _ _ _ => False) false tr0 s0) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit oom := by
  have hmon : ∀ (mon : Bool) (trS : List State) (s : State) (effTr : List Effect),
      SafeRunTraceMonCore (fun u : State => u.status) (fun u : State => u.os) (Step prog)
        (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit (fun _ _ _ => False) mon trS s →
      MonStepReachesTrace prog
        (fun _ sf _ => ∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out)
        mon s effTr := by
    intro mon trS s effTr hs
    induction hs generalizing effTr with
    | exited hst hout => exact .here ⟨_, Or.inl ⟨_, hst, rfl⟩, hout⟩
    | signaled hst hout => exact .here ⟨_, Or.inr ⟨_, hst, rfl⟩, hout⟩
    | stop _ hstop => exact False.elim hstop
    | step hrun hready hprog _ ih =>
      exact .step hrun hready hprog fun s' hs' => ih s' hs' _
  exact mon_to_mt_stepReachesTrace_prog hallow (hmon false tr0 s0 [] h)
    (fun _ s ms _ his ⟨out, hterm, hout⟩ =>
      Or.inl ⟨out, (terminatedOutcome_of_isSingle his.1).mpr hterm, hout, trivial⟩)

/-- Unconditional multi-threaded lifting of monitored OOM-tolerant safety (`SafeRunOomOrMonCore`)
    for any `prog : Program` with `prog.threading = .singleThread` to
    `ProcessRunsTo prog (MtState.ofSingle s0) onExit (fun _ => True)`, with zero `ExclMonReady`
    side-condition. -/
theorem safeRunOomOrMon_to_mt_processRunsTo_oom_prog {prog : Program}
    (hallow : prog.threading = .singleThread)
    {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRunOomOrMonCore (fun u : State => u.status) (fun u : State => u.os) (Step prog)
      (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit (fun _ _ => False) false s0) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit (fun _ => True) := by
  have hmon : ∀ (mon : Bool) (s : State) (effTr : List Effect),
      SafeRunOomOrMonCore (fun u : State => u.status) (fun u : State => u.os) (Step prog)
        (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit (fun _ _ => False) mon s →
      MonStepReachesTrace prog
        (fun _ sf _ => (∃ out, SingleProcessTerminatedOutcome sf out ∧ onExit out) ∨
          sf.status = .OutOfMemory)
        mon s effTr := by
    intro mon s effTr hs
    induction hs generalizing effTr with
    | exited hst hout => exact .here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout⟩)
    | signaled hst hout => exact .here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout⟩)
    | oom hst => exact .here (Or.inr hst)
    | stop _ hstop => exact False.elim hstop
    | step hrun hready hprog _ ih =>
      exact .step hrun hready hprog fun s' hs' => ih s' hs' _
  exact mon_to_mt_stepReachesTrace_prog hallow (hmon false s0 [] h)
    (fun _ s ms _ his hd => by
      rcases hd with ⟨out, hterm, hout⟩ | hoom
      · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his.1).mpr hterm, hout, trivial⟩
      · exact Or.inr ⟨(procStatus_of_isSingle his.1).trans hoom, trivial⟩)

/-- Unconditional multi-threaded adequacy (`ProcessRunsTo prog (MtState.ofSingle s0) onExit oom`)
    for any `prog : Program` with `prog.threading = .singleThread`, with zero `ExclMonReady`
    side-condition. -/
theorem adequacy_mt_processRunsTo_prog_raw (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hallow : prog.threading = .singleThread)
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRawProg prog hstep onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit oom :=
  safeRunTraceMon_to_mt_processRunsTo_prog hallow
    (adequacy_safeRunTraceMon_raw_core (arm64ModelArchProg prog hstep) (onStop := fun _ => False)
      hrun hpc hva hrel (Iris.BI.sep_elim_left.trans hexec) hsig ⟨hinv, hmov⟩ hmon hhw)

/-- Unconditional multi-threaded OOM-tolerant adequacy
    (`ProcessRunsTo prog (MtState.ofSingle s0) onExit (fun _ => True)`) for any `prog : Program`
    with `prog.threading = .singleThread`, with zero `ExclMonReady` side-condition. -/
theorem adequacy_mt_processRunsTo_prog_oom_raw (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hallow : prog.threading = .singleThread)
    {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRawProg prog hstep onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hmov : s0.sve.pendingMovprfx = none := by rfl)
    (hhw : HwMonRel arm64LinuxCpuView s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit (fun _ => True) :=
  safeRunOomOrMon_to_mt_processRunsTo_oom_prog hallow
    (adequacy_safeRunOomOrMon_raw_core (arm64ModelArchProg prog hstep)
      hrun hpc hva hrel hexec hsig ⟨hinv, hmov⟩ hmon hhw)

/-- ELF initial-state unconditional multi-threaded adequacy for any `prog : Program` with
    `prog.threading = .singleThread` at VA granularity `g`, with zero `ExclMonReady` side-condition. -/
theorem elf_loadState_adequacy_mt_prog_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hallow : prog.threading = .singleThread)
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragAtCore arm64LinuxCpuView g s0) ⊢ ExecAtRawProg prog hstep onExit img.entry)
    (hmon : ExclMonOptRel false (fullStateFragAtCore arm64LinuxCpuView g s0).exclMon := by first | assumption | trivial) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_mt_processRunsTo_prog_raw prog hstep hallow
    hrun hpc (loadState_userVaMapped htop hload) ?_ hexec (loadState_sigStateInv hrlim hload)
    (loadState_fpcr hload) hmon (loadState_pendingMovprfx hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (fun a _ => by change 5 ≤ (s0.icache a).rank; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-- ELF initial-state adequacy for an arbitrary `prog : Program` at VA granularity `g`,
    initializing the inode-backed filesystem tree (`fragFsTreeCore`). -/
theorem elf_loadState_adequacy_prog_fsTree_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragTreeAtCore arm64LinuxCpuView g s0) ⊢
      ExecAtRawProg prog hstep onExit img.entry)
    (hmon : ExclMonOptRel false (fullStateFragTreeAtCore arm64LinuxCpuView g s0).exclMon := by
      first | assumption | (rw [fullStateFragTreeAtCore_eq_struct]; trivial) | trivial) :
    Arm64.Process.SingleProcessRunsTo prog s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw_core (arm64ModelArchProg prog hstep)
    hrun hpc (loadState_userVaMapped htop hload) ?_ hexec (loadState_sigStateInv hrlim hload)
    ⟨loadState_fpcr hload, loadState_pendingMovprfx hload⟩ hmon
    (hhw := by rw [fullStateFragTreeAtCore_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  refine machineRelProp_fullStateFragTreeAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (fun a _ => by change 5 ≤ (s0.icache a).rank; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-- ELF initial-state unconditional multi-threaded adequacy for any `prog : Program` with
    `prog.threading = .singleThread` at VA granularity `g`, initializing the inode-backed
    filesystem tree (`fragFsTreeCore`), with zero `ExclMonReady` side-condition. -/
theorem elf_loadState_adequacy_mt_prog_fsTree_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hallow : prog.threading = .singleThread)
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (hexec : ownFrag (fullStateFragTreeAtCore arm64LinuxCpuView g s0) ⊢
      ExecAtRawProg prog hstep onExit img.entry)
    (hmon : ExclMonOptRel false (fullStateFragTreeAtCore arm64LinuxCpuView g s0).exclMon := by
      first | assumption | (rw [fullStateFragTreeAtCore_eq_struct]; trivial) | trivial) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_mt_processRunsTo_prog_raw prog hstep hallow
    hrun hpc (loadState_userVaMapped htop hload) ?_ hexec (loadState_sigStateInv hrlim hload)
    (loadState_fpcr hload) hmon (loadState_pendingMovprfx hload)
    (hhw := by rw [fullStateFragTreeAtCore_eq_struct]; exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  refine machineRelProp_fullStateFragTreeAt g ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hfs]; exact initFsState_cwd inputs)
    (by rw [hfs]; exact initFsState_umask inputs)
    (fun a _ => by change 5 ≤ (s0.icache a).rank; rw [loadState_icache hload]; exact Nat.le_refl 5)
    (by rw [hfs]; exact fsOfdInv_initFsState inputs)
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-! ## 2. Lifting `ExecAt` and `Reaches` Across Compatible `Program`s & Exit Predicates -/

private theorem dfrac_not_validN_own_one_op_prog (dq : Iris.DFrac) :
    ¬ ✓{0} (Iris.DFrac.own 1 • dq) := by
  intro hv
  have hv' : ✓ (Iris.DFrac.own 1 • dq) := Iris.ORA.Discrete.discrete_valid hv
  cases dq with
  | own q =>
    have hle : (1 : Iris.Qp).val + q.val ≤ 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | discard =>
    have hlt : (1 : Iris.Qp).val < 1 := hv'
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    have hlt : (1 : Iris.Qp).val + q.val < 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind

private theorem stepRel_noExc_of_safeRunTrace
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {onExit : ProcessOutcome → Prop}
    {onStop : StopPredCore State} {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  intro msg hmsg
  cases h with
  | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ =>
    rw [hmsg] at hst; cases hst

/-- Lift a `SafeRunTraceCore` derivation from `step1` to `step2` whenever `step2` is total on
    `.Running` states and agrees with `step1` whenever all `step1`-successors are non-`.Exception`. -/
theorem safeRunTraceCore_lift_stepRel
    {step1 step2 : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {tr : List State} {s : State}
    (h : SafeRunTraceCore (fun u => u.status) (fun u => u.os) step1 onExit1 onStop tr s) :
    SafeRunTraceCore (fun u => u.status) (fun u => u.os) step2 onExit2 onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | @step tr s hrun _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTrace (hnext s1 hs1)
    exact .step hrun (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunOomOr {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {s : State}
    (h : SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ => intro msg heq; rw [hrun] at heq; cases heq

/-- Lift `SafeRunOomOrCore` across any `step2` that agrees with `step1` on all non-`.Exception`
    states, simultaneously weakening `onExit1` to `onExit2`. -/
theorem safeRunOomOrCore_lift_stepRel {step1 step2 : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onOomStop : State → Prop}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {s : State}
    (h : SafeRunOomOrCore (fun u => u.status) (fun u => u.os) step1 onExit1 onOomStop s) :
    SafeRunOomOrCore (fun u => u.status) (fun u => u.os) step2 onExit2 onOomStop s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | @step s hrun _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunOomOr (hnext s1 hs1)
    exact .step hrun (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunTraceMon
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  intro msg hmsg
  cases h with
  | exited hst _ | signaled hst _ | stop hst _ | step hst _ _ _ =>
    rw [hmsg] at hst; cases hst

/-- Lift a monitored `SafeRunTraceMonCore` derivation from `step1` to `step2` whenever `step2` is
    total on `.Running` states and agrees with `step1` whenever all `step1`-successors are
    non-`.Exception`. -/
theorem safeRunTraceMonCore_lift_stepRel
    {step1 step2 : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1 onStop mon tr s) :
    SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2 onStop mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | @step mon tr s hrun hmon _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTraceMon (hnext s1 hs1)
    exact .step hrun hmon (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunOomOrMon {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {mon : Bool} {s : State}
    (h : SafeRunOomOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop mon s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ _ => intro msg heq; rw [hrun] at heq; cases heq

/-- Lift monitored `SafeRunOomOrMonCore` across any `step2` that agrees with `step1` on all
    non-`.Exception` states, simultaneously weakening `onExit1` to `onExit2`. -/
theorem safeRunOomOrMonCore_lift_stepRel {step1 step2 : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {mon : Bool} {s : State}
    (h : SafeRunOomOrMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1 onOomStop mon s) :
    SafeRunOomOrMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2 onOomStop mon s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | @step mon s hrun hmon _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunOomOrMon (hnext s1 hs1)
    exact .step hrun hmon (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunOomInvOr {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onOomStop onOom : State → Prop} {s : State}
    (h : SafeRunOomInvOrCore statusOf osOf stepRel onExit onOomStop onOom s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst _ => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ => intro msg heq; rw [hrun] at heq; cases heq

/-- Lift `SafeRunOomInvOrCore` across any `step2` that agrees with `step1` on all non-`.Exception`
    states, simultaneously weakening `onExit1` to `onExit2`. -/
theorem safeRunOomInvOrCore_lift_stepRel {step1 step2 : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onOomStop onOom : State → Prop}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {s : State}
    (h : SafeRunOomInvOrCore (fun u => u.status) (fun u => u.os) step1 onExit1 onOomStop onOom s) :
    SafeRunOomInvOrCore (fun u => u.status) (fun u => u.os) step2 onExit2 onOomStop onOom s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | @step s hrun _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunOomInvOr (hnext s1 hs1)
    exact .step hrun (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunOomInvOrMon {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop} {mon : Bool} {s : State}
    (h : SafeRunOomInvOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop onOom mon s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst _ => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ _ => intro msg heq; rw [hrun] at heq; cases heq

/-- Lift monitored `SafeRunOomInvOrMonCore` across any `step2` that agrees with `step1` on all
    non-`.Exception` states, simultaneously weakening `onExit1` to `onExit2`. -/
theorem safeRunOomInvOrMonCore_lift_stepRel {step1 step2 : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {mon : Bool} {s : State}
    (h : SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1 onOomStop onOom mon s) :
    SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2 onOomStop onOom mon s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | @step mon s hrun hmon _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunOomInvOrMon (hnext s1 hs1)
    exact .step hrun hmon (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunTraceOom {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State} {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ => intro msg heq; rw [hrun] at heq; cases heq

private theorem safeRunTraceOomCore_lift_stepRel_plain {step1 step2 : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {tr : List State} {s : State}
    (h : SafeRunTraceOomCore (fun u => u.status) (fun u => u.os) step1 onExit1 onStop tr s) :
    SafeRunTraceOomCore (fun u => u.status) (fun u => u.os) step2 onExit2 onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | @step tr s hrun _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTraceOom (hnext s1 hs1)
    exact .step hrun (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

/-- Lift `SafeRunTraceOomCore` with `oomRelaxStopCore` across any `step2` that agrees with `step1`
    on all non-`.Exception` states, simultaneously weakening `onExit1` to `onExit2`. -/
theorem safeRunTraceOomCore_lift_stepRel {step1 step2 : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    {horizon : Option Nat}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {tr : List State} {s : State}
    (h : SafeRunTraceOomCore (fun u => u.status) (fun u => u.os) step1 onExit1
      (addHorizonCore (oomRelaxStopCore (fun u => u.status) (fun u => u.os) step1 onExit1 onStop) horizon) tr s) :
    SafeRunTraceOomCore (fun u => u.status) (fun u => u.os) step2 onExit2
      (addHorizonCore (oomRelaxStopCore (fun u => u.status) (fun u => u.os) step2 onExit2 onStop) horizon) tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hrel | hhor
    · rcases hrel with hst | hpart
      · exact Or.inl (Or.inl hst)
      · exact Or.inl (Or.inr fun H => safeRunTraceOomCore_lift_stepRel_plain hstep2 hexit hagree (hpart H))
    · exact Or.inr hhor
  | @step tr s hrun _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTraceOom (hnext s1 hs1)
    exact .step hrun (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

private theorem stepRel_noExc_of_safeRunTraceOomMon {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceOomMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s) :
    ∀ msg, statusOf s ≠ .Exception msg := by
  cases h with
  | exited hst _ => intro msg heq; rw [hst] at heq; cases heq
  | signaled hst _ => intro msg heq; rw [hst] at heq; cases heq
  | oom hst => intro msg heq; rw [hst] at heq; cases heq
  | stop hrun _ => intro msg heq; rw [hrun] at heq; cases heq
  | step hrun _ _ _ => intro msg heq; rw [hrun] at heq; cases heq

private theorem safeRunTraceOomMonCore_lift_stepRel_plain {step1 step2 : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1 onStop mon tr s) :
    SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2 onStop mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | @step mon tr s hrun hmon _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTraceOomMon (hnext s1 hs1)
    exact .step hrun hmon (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

/-- Lift monitored `SafeRunTraceOomMonCore` with `oomRelaxStopMonCore` across any `step2` that
    agrees with `step1` on all non-`.Exception` states, simultaneously weakening `onExit1` to
    `onExit2`. -/
theorem safeRunTraceOomMonCore_lift_stepRel {step1 step2 : State → State → Prop}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {horizon : Option Nat}
    (hstep2 : ∀ s, s.status = .Running → ∃ s', step2 s s')
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', step2 s s' → step1 s s')
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1
      (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) step1 monReady monNext onExit1 onStop) horizon) mon tr s) :
    SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2
      (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) step2 monReady monNext onExit2 onStop) horizon) mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hrel | hhor
    · rcases hrel with hst | hpart
      · exact Or.inl (Or.inl hst)
      · exact Or.inl (Or.inr fun H => safeRunTraceOomMonCore_lift_stepRel_plain hstep2 hexit hagree (hpart H))
    · exact Or.inr hhor
  | @step mon tr s hrun hmon _ hnext ih =>
    have hnoexc : ∀ s1, step1 s s1 → ∀ msg, s1.status ≠ .Exception msg :=
      fun s1 hs1 => stepRel_noExc_of_safeRunTraceOomMon (hnext s1 hs1)
    exact .step hrun hmon (hstep2 s hrun) fun s' hs' => ih s' (hagree s hnoexc s' hs')

/-- Lift `ExecAtRawCore` from `prog1` to `prog2` and weaken `onExit1` to `onExit2`. -/
theorem execAtRaw_prog_lift {prog1 prog2 : Program}
    {hstep1 : ∀ s, s.status = .Running → ∃ s', Step prog1 s s'}
    {hstep2 : ∀ s, s.status = .Running → ∃ s', Step prog2 s s'}
    {onExit1 onExit2 : ProcessOutcome → Prop}
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, Step prog1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step prog2 s s' → Step prog1 s s')
    (pc : BitVec 64) :
    ExecAtRawProg prog1 hstep1 onExit1 pc ⊢ ExecAtRawProg prog2 hstep2 onExit2 pc := by
  let Body1 := ExecAtRawProg prog1 hstep1 onExit1 pc
  change Body1 ⊢ ExecAtRawProg prog2 hstep2 onExit2 pc
  unfold ExecAtRawProg ExecAtRawCore
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
          StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
          |==> ⌜SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
            (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
            onExit1 (addHorizonMonCore box.val horizon) mon tr s⌝) := by
      have hs : Body1 ⊢ ExecAtStrictRawCore (arm64ModelArchProg prog1 hstep1) onExit1 pc :=
        Iris.BI.and_elim_l
      unfold ExecAtStrictRawCore at hs
      exact ((((hs.trans (Iris.BI.forall_elim box)).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    have h1 :=
      ((Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans
        (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans (Iris.BI.wand_elim .rfl)
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (safeRunTraceMonCore_lift_stepRel hstep2 hexit hagree)))
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
      Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc⌝ -∗
          StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s -∗
          (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) -∗
          |==> ⌜SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
            (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
            onExit1 oomBox.val (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s⌝) := by
      have hs : Body1 ⊢ ExecAtOomRawCore (arm64ModelArchProg prog1 hstep1) onExit1 pc :=
        Iris.BI.and_elim_r.trans Iris.BI.and_elim_l
      unfold ExecAtOomRawCore at hs
      exact (((hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim dmBox)).trans
        (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    have h1 :=
      (((Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl) .rfl).trans
        (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl)).trans
        (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans (Iris.BI.wand_elim .rfl)
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (safeRunOomInvOrMonCore_lift_stepRel hstep2 hexit hagree)))
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
          StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
          |==> ⌜SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
            (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
            onExit1 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
              (arm64ExclMonReady prog1) (arm64ExclMonNext prog1) onExit1 box.val) horizon) mon tr s⌝) := by
      have hs : Body1 ⊢ ExecAtOomPartialRawCore (arm64ModelArchProg prog1 hstep1) onExit1 pc :=
        Iris.BI.and_elim_r.trans Iris.BI.and_elim_r
      unfold ExecAtOomPartialRawCore at hs
      exact ((((hs.trans (Iris.BI.forall_elim box)).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    have h1 :=
      ((Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans
        (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)).trans (Iris.BI.wand_elim .rfl)
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (safeRunTraceOomMonCore_lift_stepRel hstep2 hexit hagree)))

private theorem list_getLast?_append_cons {α : Type} (xs : List α) (b : α) (rest : List α) :
    (xs ++ b :: rest).getLast? = (b :: rest).getLast? := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

private theorem list_getLast?_append_tail {α : Type} {tr tr' : List α} {s s' : α}
    (hlast : tr.getLast? = some s) (hhead' : tr'[0]? = some s) (hlast' : tr'.getLast? = some s') :
    (tr ++ tr'.tail).getLast? = some s' := by
  cases tr' with
  | nil => simp at hhead'
  | cons a tl =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead'
    subst hhead'
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
      subst hlast'
      simpa using hlast
    | cons b rest =>
      simp only [List.tail_cons, list_getLast?_append_cons]
      have hlast_b : (a :: b :: rest).getLast? = (b :: rest).getLast? := rfl
      rw [← hlast_b]
      exact hlast'

private theorem list_tail_append_singleton_of_ne_nil {α : Type} {xs : List α} (hne : xs ≠ []) (x : α) :
    (xs ++ [x]).tail = xs.tail ++ [x] := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

private theorem stopTrace_validN_extend_trace {onStop : StopPredMonCore State} {horizon : Option Nat}
    {tr suffix : List State} {wSt : StopTraceURCore State RegWidth}
    (hv : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) onStop horizon tr • wSt)) :
    ✓{0} (authStopTraceHMonCore (DivW := RegWidth) onStop horizon (tr ++ suffix) • wSt) := by
  rcases hw : wSt with ⟨stAuth, stFrag⟩
  subst hw
  have hstAuth_none : stAuth = none := by
    cases stAuth with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
        authStopTraceHMonCore, authStopTraceEffMonCore, Iris.optionOp] at hv
      exact False.elim (dfrac_not_validN_own_one_op_prog dq hv.1)
  subst hstAuth_none
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv
  refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr ?_
  refine ⟨hrel.1, hrel.2.1, ?_, hrel.2.2.2⟩
  intro idx ag hag
  obtain ⟨st, hdist, hidx⟩ := hrel.2.2.1 idx ag hag
  have hlt : idx < tr.length := Classical.byContradiction fun hge => by
    have hnone : tr[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hidx; cases hidx
  refine ⟨st, hdist, ?_⟩
  rw [List.getElem?_append_left hlt]
  exact hidx

private theorem machine_validN_op_oomMode {allowOom mon : Bool} {s : State} {wM : MachineUR}
    (hv : ✓{0} (authStateOomMonCore arm64LinuxCpuView allowOom mon s ⊙ wM)) :
    ✓{0} (authStateOomMonCore arm64LinuxCpuView allowOom mon s ⊙
      ((◯V (if allowOom then fragOomAllowedCore else fragStrictModeCore : MachineFrag)) ⊙ wM)) := by
  rcases hw : wM with ⟨mAuth, mFrag⟩
  subst hw
  have hmAuth_none : mAuth = none := by
    cases mAuth with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
        authStateOomMonCore, Iris.optionOp] at hv
      exact False.elim (dfrac_not_validN_own_one_op_prog dq hv.1)
  subst hmAuth_none
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mp hv
  refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr ?_
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_, ?_⟩
  · have hlin := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s mFrag).mp hrel.2.2.2.1
    rw [machineRelPropOomCore_iff_linux]
    rcases hlin with ⟨hr, htp, hex, hic, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    cases allowOom with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h5 h12
      refine ⟨hr, htp, hex, hic, h1, h2, h3, h4,
        by show 0 + (toLinuxCore mFrag).os.physBudget.val ≤ _; exact Nat.zero_add _ ▸ h5,
        fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h6,
        by show 0 + (toLinuxCore mFrag).os.fdCredit.val ≤ _; exact Nat.zero_add _ ▸ h7, h8, h9, h10, h11,
        by show VaSlotsRelCore arm64LinuxCpuView.vaCfg (arm64LinuxCpuView.stateMem s)
             (({} : VaAccount) • (toLinuxCore mFrag).os.vaSlots)
           rw [show ({} : VaAccount) • (toLinuxCore mFrag).os.vaSlots = (toLinuxCore mFrag).os.vaSlots from
             Iris.UORA.unit_left_id]
           exact h12,
        h13, h14, h15, h16, ?_, h18⟩
      intro ag hag
      change some (Iris.toAgree (DiscreteVal.mk false)) • (toLinuxCore mFrag).os.oomMode = some ag at hag
      cases hm : (toLinuxCore mFrag).os.oomMode with
      | none => rw [hm] at hag; exact (Option.some.inj hag).symm
      | some ag2 =>
        rw [hm] at hag
        have h2eq := h17 ag2 hm; subst h2eq
        have heq : Iris.toAgree (DiscreteVal.mk false) • Iris.toAgree (DiscreteVal.mk false) = ag :=
          Option.some.inj hag
        rw [Iris.Agree.idemp] at heq; exact heq.symm
    | true =>
      simp only [↓reduceIte] at h12
      refine ⟨hr, htp, hex, hic, h1, h2, h3, h4, trivial,
        fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h6,
        by show 0 + (toLinuxCore mFrag).os.fdCredit.val ≤ _; exact Nat.zero_add _ ▸ h7, h8, h9, h10, h11,
        by show VaSlotsRelOomCore arm64LinuxCpuView.vaCfg (arm64LinuxCpuView.stateMem s)
             (({} : VaAccount) • (toLinuxCore mFrag).os.vaSlots)
           rw [show ({} : VaAccount) • (toLinuxCore mFrag).os.vaSlots = (toLinuxCore mFrag).os.vaSlots from
             Iris.UORA.unit_left_id]
           exact h12,
        h13, h14, h15, h16, ?_, h18⟩
      intro ag hag
      change some (Iris.toAgree (DiscreteVal.mk true)) • (toLinuxCore mFrag).os.oomMode = some ag at hag
      cases hm : (toLinuxCore mFrag).os.oomMode with
      | none => rw [hm] at hag; exact (Option.some.inj hag).symm
      | some ag2 =>
        rw [hm] at hag
        have h2eq := h17 ag2 hm; subst h2eq
        have heq : Iris.toAgree (DiscreteVal.mk true) • Iris.toAgree (DiscreteVal.mk true) = ag :=
          Option.some.inj hag
        rw [Iris.Agree.idemp] at heq; exact heq.symm
  · cases allowOom <;> exact hrel.2.2.2.2

private theorem machine_validN_oomMode_contra {allowOom1 allowOom2 mon : Bool} (hne : allowOom1 ≠ allowOom2)
    {s : State} {wRest : MachineUR}
    (hv : ✓{0} ((authStateOomMonCore arm64LinuxCpuView allowOom1 mon s ⊙
      (◯V (if allowOom2 then fragOomAllowedCore else fragStrictModeCore : MachineFrag))) ⊙ wRest)) :
    False := by
  have hv1 := Iris.ORA.validN_op_left hv
  have hrel := ((Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mp hv1).2.2.2.1
  cases allowOom2 with
  | false =>
    have hag := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Iris.toAgree (DiscreteVal.mk false)) rfl
    have hval : (⟨false⟩ : DiscreteVal Bool) = ⟨allowOom1⟩ :=
      Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag)
    exact hne (congrArg DiscreteVal.val hval).symm
  | true =>
    have hag := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Iris.toAgree (DiscreteVal.mk true)) rfl
    have hval : (⟨true⟩ : DiscreteVal Bool) = ⟨allowOom1⟩ :=
      Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag)
    exact hne (congrArg DiscreteVal.val hval).symm

/-- General `ReachesRawCore` lifting across compatible `Program`s (`prog1 → prog2`) and monotone
    exit predicates (`onExit1 → onExit2`), requiring `[NoStopUPredCore]` on `P` and `post`. -/
theorem reachesRaw_prog_lift {prog1 prog2 : Program}
    {hstep1 : ∀ s, s.status = .Running → ∃ s', Step prog1 s s'}
    {hstep2 : ∀ s, s.status = .Running → ∃ s', Step prog2 s s'}
    {onExit1 onExit2 : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {post : BitVec 64 → Iris.UPred WorldUR}
    (hnoStopP : NoStopUPred P)
    (hnoStopPost : ∀ pc', NoStopUPred (post pc'))
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hagree : ∀ s,
      (∀ s1, Step prog1 s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step prog2 s s' → Step prog1 s s')
    (hreach : ReachesRawCore (arm64ModelArchProg prog1 hstep1) onExit1 pc P post) :
    ReachesRawCore (arm64ModelArchProg prog2 hstep2) onExit2 pc P post := by
  let K2 : Iris.UPred WorldUR :=
    iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawProg prog2 hstep2 onExit2 pc')
  change iprop(P ∗ K2) ⊢ ExecAtRawProg prog2 hstep2 onExit2 pc
  unfold ExecAtRawProg ExecAtRawCore
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop(((P ∗ K2) ∗ ⌜(arm64MachineWithProg prog2).statusOf s = .Running ∧
          (arm64ModelArchProg prog2 hstep2).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHMonCore (arm64ModelArchProg prog2 hstep2).view RegWidth box.val horizon tr mon s) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPure, wSIST, hdw, hPKPure, hSIST⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc, hlast⟩
    rcases hPK with ⟨wP, wK, hdwPK, hP, hK⟩
    rcases hSIST with ⟨wSI, wST, hdwSIST, hSI, hST⟩
    have hord_all : ((wP • wK) • (wSI • wST)) ≼ₒ{0} w := by
      have h1 : (wP • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure) |>.trans hdw1)
      exact (Iris.ORA.op_monoN_ord h1 hdwSIST).trans hdw
    have hv_all : ✓{0} ((wP • wK) • (wSI • wST)) := Iris.ORA.validN_of_ordN hord_all hv0
    have hvP : ✓{0} wP := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_all)
    have hvK : ✓{0} wK := Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP) ▸ Iris.ORA.validN_op_left hv_all)
    have hvSI : ✓{0} wSI := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP • wK) ▸ hv_all))
    have hvST : ✓{0} wST :=
      Iris.ORA.validN_op_left (Iris.ORA.comm (x := wSI) ▸ Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP • wK) ▸ hv_all))
    -- Extract authStopTraceHMonCore from wST
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon tr) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    have hv_stK : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) := by
      have hst_all : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) := by
        have h : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ wST.2.1)) := hv_all.2.1
        rw [hwST_eq] at h
        exact h
      have hperm : ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) =
          (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) ⊙ (wP.2.1 ⊙ wSI.2.1 ⊙ rST.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
    -- Inner stop predicate: outer SafeRunTraceMonCore on `prog2` starting from `(mon', tr ++ tr_in.tail, s')`.
    let onStopIn : StopPredMonCore State := fun mon' tr_in s' =>
      SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
        (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
        onExit2 (addHorizonMonCore box.val horizon) mon' ((tr : List State) ++ tr_in.tail) s'
    let stFragIn : StopTraceURCore State RegWidth :=
      fragStopTraceMonCore onStopIn ⊙ fragTraceAtCore 0 s
    let wP_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wP
    let wSI_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI
    let wK_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wK
    let wStrictM : WorldUR := machineFragWorldCore arm64LinuxCpuView RegWidth fragStrictModeCore
    let wKin : WorldUR := (wStrictM ⊙ stopTraceWorldCore arm64LinuxCpuView RegWidth stFragIn) ⊙ wK_c
    let wST_in : WorldUR := stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore onStopIn none [s])
    let wIn : WorldUR := (wP_c ⊙ wKin) ⊙ (wSI_c ⊙ wST_in)
    have hv_stIn_tot : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s] ⊙ stFragIn) := by
      refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr ?_
      refine ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_op EffFragCore.isErasedOnly_unit EffFragCore.isErasedOnly_unit⟩
      · intro ag hag
        change some (Iris.toAgree (DiscreteVal.mk (Sum.inl onStopIn))) = some ag at hag
        injection hag with heq; subst heq; exact .rfl
      · intro ag hag; nomatch hag
      · intro idx ag hag
        change (if idx == 0 then some (Iris.toAgree (DiscreteVal.mk s)) else none) = some ag at hag
        by_cases h0 : idx = 0
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hag
          injection hag with heq; subst heq; exact ⟨s, .rfl, rfl⟩
        · have hne : (idx == 0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hag; nomatch hag
    have hvIn_m : ✓{0} wIn.1 := by
      obtain ⟨rSI, hrSI⟩ := Iris.OrdIncN.ordN_incN hSI
      have hwSI_eq : wSI = (authStateOomMonCore arm64LinuxCpuView false mon s, Iris.UORA.unit) ⊙ rSI :=
        Iris.OFE.Discrete.discrete_0 hrSI
      have hm : wIn.1 = authStateOomMonCore arm64LinuxCpuView false mon s ⊙
          ((◯V (fragStrictModeCore : MachineFrag)) ⊙ ((wP.1 ⊙ wK.1) ⊙ rSI.1)) := by
        calc wIn.1
            = (wP.1 ⊙ (((◯V (fragStrictModeCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1)) ⊙
                (wSI.1 ⊙ (Iris.UORA.unit : MachineUR)) := rfl
          _ = (wP.1 ⊙ ((◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1)) ⊙ wSI.1 := by
                congr 1; congr 1; congr 1; exact uora_unit_right_id
          _ = (wP.1 ⊙ ((◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1)) ⊙
                (authStateOomMonCore arm64LinuxCpuView false mon s ⊙ rSI.1) := by rw [hwSI_eq]; rfl
          _ = _ := by ac_rfl
      rw [hm]
      apply machine_validN_op_oomMode (allowOom := false) (mon := mon)
      have h : ✓{0} ((wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wST.1)) := hv_all.1
      rw [hwSI_eq] at h
      have h' : ✓{0} ((wP.1 ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView false mon s ⊙ rSI.1) ⊙ wST.1)) := h
      have hperm : ((wP.1 ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView false mon s ⊙ rSI.1) ⊙ wST.1)) =
          (authStateOomMonCore arm64LinuxCpuView false mon s ⊙ ((wP.1 ⊙ wK.1) ⊙ rSI.1)) ⊙ wST.1 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h')
    have hvIn_g : ✓{0} wIn.2.2 := by
      have hg : wIn.2.2 = (wP.2.2 ⊙ wK.2.2) ⊙ wSI.2.2 := by
        change (wP.2.2 ⊙ (((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) ⊙ wK.2.2)) ⊙
          (wSI.2.2 ⊙ (Iris.UORA.unit : GhostUR)) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id (x := (wSI.2.2 : GhostUR))]
      rw [hg]
      have h : ✓{0} ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wST.2.2)) := hv_all.2.2
      have hperm : ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wST.2.2)) = ((wP.2.2 ⊙ wK.2.2) ⊙ wSI.2.2) ⊙ wST.2.2 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h)
    have hvIn_st : ✓{0} wIn.2.1 := by
      have hst : wIn.2.1 = authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s] ⊙ stFragIn := by
        change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
          (((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth))) ⊙
          ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
            authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s]) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
      rw [hst]; exact hv_stIn_tot
    have hvIn : ✓{0} wIn := ⟨hvIn_m, ⟨hvIn_st, hvIn_g⟩⟩
    have hvP_c : ✓{0} wP_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvP
    have hvSI_c : ✓{0} wSI_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvSI
    have hvKin : ✓{0} wKin := validN_op_right (Iris.ORA.validN_op_left hvIn)
    have hvST_in : ✓{0} wST_in := validN_op_right (validN_op_right hvIn)
    have hP_c : P 0 ⟨wP_c, hvP_c⟩ := hnoStopP 0 wP hvP hP
    have hSI_c : StateInterpMonCore arm64LinuxCpuView RegWidth mon s 0 ⟨wSI_c, hvSI_c⟩ :=
      noStopUPredCore_stateInterpMon arm64LinuxCpuView RegWidth mon s 0 wSI hvSI hSI
    -- Build inner continuation at `(0, wKin)`
    have hKin : (iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawProg prog1 hstep1 onExit1 pc') :
        Iris.UPred WorldUR) 0 ⟨wKin, hvKin⟩ := by
      rintro _ ⟨pc', rfl⟩
      intro k1 wPost hle1 hv1 hPost
      have hk1 : k1 = 0 := Nat.eq_zero_of_le_zero hle1
      subst hk1
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 hPure'
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2
        subst hk2
        rcases hPure' with ⟨hrun', hpc', hlast'⟩
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3
        subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', hSI', hST'⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box'.val horizon' tr') ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          rw [Iris.UORA.unit_left_id]; exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) := by
          have hst : ✓{0} ((wKin.2.1 ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := hv_comb.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) := hst
          have hperm : ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) =
              (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) ⊙ (wPost.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hbox'_eq : box'.val = onStopIn := by
          have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inl onStopIn⟩) rfl
          exact Sum.inl.inj (congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)).symm
        have hhead' : tr'[0]? = some s := by
          have h0 := hrel_in.2.2.1 0 (Iris.toAgree ⟨s⟩) rfl
          obtain ⟨st0, hdist0, hidx0⟩ := h0
          have heq0 : s = st0 := congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hdist0)
          rw [← heq0] at hidx0; exact hidx0
        have hvPost : ✓{0} wPost := validN_op_right (Iris.ORA.validN_op_left hv_comb)
        have hvSI' : ✓{0} wSI' := Iris.ORA.validN_op_left (validN_op_right hv_comb)
        let wPost_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wPost
        let wSI'_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI'
        let wST_out : WorldUR :=
          stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon (tr ++ tr'.tail))
        have hPost_c : post pc' 0 ⟨wPost_c, stripStopCore_validN _ _ hvPost⟩ :=
          hnoStopPost pc' 0 wPost hvPost hPost
        have hSI'_c : StateInterpMonCore arm64LinuxCpuView RegWidth mon' s' 0 ⟨wSI'_c, stripStopCore_validN _ _ hvSI'⟩ :=
          noStopUPredCore_stateInterpMon arm64LinuxCpuView RegWidth mon' s' 0 wSI' hvSI' hSI'
        have hlast_out : (tr ++ tr'.tail).getLast? = some s' :=
          list_getLast?_append_tail hlast hhead' hlast'
        have hwKin_m : wKin.1 = (◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1 := by
          change ((◯V (fragStrictModeCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1 = _
          rw [uora_unit_right_id]
        have hwKin_g : wKin.2.2 = wK.2.2 := by
          change ((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) ⊙ wK.2.2 = wK.2.2
          rw [Iris.UORA.unit_left_id]; exact Iris.UORA.unit_left_id
        have hvOut_m : ✓{0} ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ wST_out.1)) := by
          have hm : ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ wST_out.1)) = (wK.1 ⊙ wPost.1) ⊙ wSI'.1 := by
            change (wK.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ (Iris.UORA.unit : MachineUR)) = _
            exact congrArg ((wK.1 ⊙ wPost.1) ⊙ ·) (uora_unit_right_id (x := (wSI'.1 : MachineUR)))
          rw [hm]
          have h : ✓{0} ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) := hv_comb.1
          rw [hwKin_m] at h
          have hperm : ((((◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) =
              ((wK.1 ⊙ wPost.1) ⊙ wSI'.1) ⊙ ((◯V (fragStrictModeCore : MachineFrag)) ⊙ wST'.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_g : ✓{0} ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ wST_out.2.2)) := by
          have hg : ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ wST_out.2.2)) = (wKin.2.2 ⊙ wPost.2.2) ⊙ wSI'.2.2 := by
            rw [hwKin_g]
            change (wK.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ (Iris.UORA.unit : GhostUR)) = _
            rw [uora_unit_right_id]
          rw [hg]
          have h : ✓{0} ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) := hv_comb.2.2
          have hperm : ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) = ((wKin.2.2 ⊙ wPost.2.2) ⊙ wSI'.2.2) ⊙ wST'.2.2 := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_st : ✓{0} ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ wST_out.2.1)) := by
          have hst : ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ wST_out.2.1)) =
              authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ tr'.tail) ⊙ wK.2.1 := by
            change (wK.2.1 ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth)) ⊙
              ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
                authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ tr'.tail)) = _
            rw [uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
          rw [hst]
          exact stopTrace_validN_extend_trace hv_stK
        have hvOut_comb : ✓{0} ((wK ⊙ wPost_c) ⊙ (wSI'_c ⊙ wST_out)) := ⟨hvOut_m, ⟨hvOut_st, hvOut_g⟩⟩
        have hvOut1 : ✓{0} (wK ⊙ wPost_c) := Iris.ORA.validN_op_left hvOut_comb
        have hvOut2 : ✓{0} ((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) := by
          rwa [uora_unit_right_id]
        have hvOut3 : ✓{0} (((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ (wSI'_c ⊙ wST_out)) := by
          rwa [uora_unit_right_id]
        have hST_out : StopTraceInterpHMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ tr'.tail) 0
            ⟨wST_out, validN_op_right (validN_op_right hvOut_comb)⟩ :=
          Iris.ORA.ordN_refl wST_out
        have hSIST_out : StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ tr'.tail) mon' s' 0
            ⟨wSI'_c ⊙ wST_out, validN_op_right hvOut_comb⟩ :=
          ⟨wSI'_c, wST_out, .rfl, hSI'_c, hST_out⟩
        have hbupd_out :
            (iprop(|==> ⌜SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
              (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
              onExit2 (addHorizonMonCore box.val horizon) mon' (tr ++ tr'.tail) s'⌝) : Iris.UPred WorldUR)
              0 ⟨((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ (wSI'_c ⊙ wST_out), hvOut3⟩ := by
          have hK1 : ExecAtRawProg prog2 hstep2 onExit2 pc' 0 ⟨wK ⊙ wPost_c, hvOut1⟩ :=
            hK _ ⟨pc', rfl⟩ 0 wPost_c (Nat.le_refl 0) hvOut1 hPost_c
          exact hK1.1 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr ++ tr'.tail, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
            0 Iris.UORA.unit (Nat.le_refl 0) hvOut2 ⟨hrun', hpc', hlast_out⟩
            0 (wSI'_c ⊙ wST_out) (Nat.le_refl 0) hvOut3 hSIST_out
        have hsafe_out : SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
            (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
            onExit2 (addHorizonMonCore box.val horizon) mon' (tr ++ tr'.tail) s' :=
          bupd_pure_elim_core 0 ⟨_, hvOut3⟩ hbupd_out
        intro _ _ _ hvyf
        exact ⟨_, hvyf, SafeRunTraceMonCore.stop hrun' (Or.inl (hbox'_eq ▸ hsafe_out))⟩
      · -- OOM conjunct of `hKin`: vacuous because `stFragIn` holds strict `Sum.inl onStopIn`
        rintro _ ⟨oomBox', rfl⟩ _ ⟨dmBox', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSI' hle3 hv3 _
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        intro k4 wSTDm' hle4 hv4 hSTDm'
        have hk4 : k4 = 0 := Nat.eq_zero_of_le_zero hle4; subst hk4
        rcases hSTDm' with ⟨wST', wDm', hdwSTDm', hST', _⟩
        have hv4' : ✓{0} ((((wKin ⊙ wPost) ⊙ wPure') ⊙ wSI') ⊙ (wST' ⊙ wDm')) :=
          Iris.ORA.validN_of_ordN (Iris.ORA.op_monoN_right_ord _ hdwSTDm') hv4
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox'.val dmBox'.val) ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          rw [Iris.UORA.unit_left_id]; exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) := by
          have hst : ✓{0} ((((wKin.2.1 ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙ (wST'.2.1 ⊙ wDm'.2.1)) := hv4'.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((((stFragIn ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙
              ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1)) := hst
          have hperm : ((((stFragIn ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙
                ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1)) =
              (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) ⊙
                (wPost.2.1 ⊙ wPure'.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1 ⊙ wDm'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inl onStopIn⟩) rfl
        have hsum : Sum.inl onStopIn = Sum.inr oomBox'.val :=
          congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)
        cases hsum
      · -- OOM-partial conjunct of `hKin`: vacuous because `wKin` holds `fragStrictModeCore` while `wSI'` has `allowOom = true`
        rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', hSI', _⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rSI', hrSI'⟩ := Iris.OrdIncN.ordN_incN hSI'
        have hwSI'_eq : wSI' = (authStateOomMonCore arm64LinuxCpuView true mon' s', Iris.UORA.unit) ⊙ rSI' :=
          Iris.OFE.Discrete.discrete_0 hrSI'
        have hwKin_m : wKin.1 = (◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1 := by
          change ((◯V (fragStrictModeCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1 = _
          rw [uora_unit_right_id]
        have hm : ✓{0} ((authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (◯V (fragStrictModeCore : MachineFrag))) ⊙
            ((wK.1 ⊙ wPost.1) ⊙ (rSI'.1 ⊙ wST'.1))) := by
          have h : ✓{0} ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) := hv_comb.1
          rw [hwKin_m, hwSI'_eq] at h
          have h' : ✓{0} ((((◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙
              ((authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ rSI'.1) ⊙ wST'.1)) := h
          have hperm : ((((◯V (fragStrictModeCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙
                ((authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ rSI'.1) ⊙ wST'.1)) =
              (authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (◯V (fragStrictModeCore : MachineFrag))) ⊙
                ((wK.1 ⊙ wPost.1) ⊙ (rSI'.1 ⊙ wST'.1)) := by ac_rfl
          exact hperm ▸ h'
        exact False.elim (machine_validN_oomMode_contra (allowOom1 := true) (allowOom2 := false) (mon := mon') (by decide) hm)
    -- Apply `hreach` at `(0, wIn)`!
    have hExecIn : ExecAtRawProg prog1 hstep1 onExit1 pc 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ :=
      hreach 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ ⟨wP_c, wKin, .rfl, hP_c, hKin⟩
    have hST_in : StopTraceInterpHMonCore arm64LinuxCpuView RegWidth onStopIn none [s] 0 ⟨wST_in, hvST_in⟩ :=
      Iris.ORA.ordN_refl wST_in
    have hSIST_in : StateInterpTraceHMonCore arm64LinuxCpuView RegWidth onStopIn none [s] mon s 0
        ⟨wSI_c ⊙ wST_in, validN_op_right hvIn⟩ :=
      ⟨wSI_c, wST_in, .rfl, hSI_c, hST_in⟩
    have hvIn_u : ✓{0} ((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) := by
      rw [uora_unit_right_id]; exact Iris.ORA.validN_op_left hvIn
    have hvIn_full : ✓{0} (((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ (wSI_c ⊙ wST_in)) := by
      rwa [uora_unit_right_id]
    have hbupd_in :
        (iprop(|==> ⌜SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 (addHorizonMonCore onStopIn none) mon [s] s⌝) : Iris.UPred WorldUR)
          0 ⟨((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ (wSI_c ⊙ wST_in), hvIn_full⟩ :=
      hExecIn.1 _ ⟨DiscreteVal.mk onStopIn, rfl⟩ _ ⟨none, rfl⟩ _ ⟨[s], rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        0 Iris.UORA.unit (Nat.le_refl 0) hvIn_u
        ⟨hrun, hpc, rfl⟩ 0 (wSI_c ⊙ wST_in) (Nat.le_refl 0) hvIn_full hSIST_in
    have hsafe_in : SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
        (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
        onExit1 (addHorizonMonCore onStopIn none) mon [s] s :=
      bupd_pure_elim_core 0 ⟨_, hvIn_full⟩ hbupd_in
    suffices ∀ mon_cur tr_in s_cur, tr_in ≠ [] →
        SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 (addHorizonMonCore onStopIn none) mon_cur tr_in s_cur →
        SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
          (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
          onExit2 (addHorizonMonCore box.val horizon) mon_cur (tr ++ tr_in.tail) s_cur by
      have hfin := this mon [s] s (List.cons_ne_nil s []) hsafe_in
      rw [List.tail_cons, List.append_nil] at hfin
      exact hfin
    intro mon_cur tr_in s_cur hne hcur
    induction hcur with
    | exited hst hout => exact .exited hst (hexit _ hout)
    | signaled hst hout => exact .signaled hst (hexit _ hout)
    | stop _ hstop =>
      rcases hstop with hst | ⟨_, hsome, _⟩
      · exact hst
      · nomatch hsome
    | @step mon_c tr_c s_c hrun_c hmon_c _ hnext_c ih =>
      have hnoexc : ∀ s1, Step prog1 s_c s1 → ∀ msg, s1.status ≠ .Exception msg :=
        fun s1 hs1 => stepRel_noExc_of_safeRunTraceMon (hnext_c s1 hs1)
      refine .step hrun_c hmon_c (hstep2 s_c hrun_c) fun s' hs' => ?_
      have hnext2 := ih s' (hagree s_c hnoexc s' hs') (by simp)
      rw [list_tail_append_singleton_of_ne_nil hne s', ← List.append_assoc] at hnext2
      exact hnext2
  · -- OOM conjunct (`ExecAtOomRawCore`) using `fragOomStopMonCore onOomStopIn ⊙ fragOomDmCore dmBox.val`
    unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
      Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop((((P ∗ K2) ∗ ⌜(arm64MachineWithProg prog2).statusOf s = .Running ∧
          (arm64ModelArchProg prog2 hstep2).statePc s = pc⌝) ∗
          StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s) ∗
          (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val))) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPSI, wSTDm, hdw, hPKPSI, hSTDm⟩
    rcases hSTDm with ⟨wST, wDm, hdwSTDm, hST, hDm⟩
    rcases hPKPSI with ⟨wPKPure, wSI, hdwSI, hPKPure, hSI⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc⟩
    rcases hPK with ⟨wP, wK, hdwPK, hP, hK⟩
    have hord_all : ((wP • wK) • (wSI • (wST • wDm))) ≼ₒ{0} w := by
      have h1 : (wP • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure)).trans hdw1)
      have h2 : ((wP • wK) • wSI) ≼ₒ{0} wPKPSI :=
        (Iris.ORA.op_monoN_ord h1 (Iris.ORA.ordN_refl wSI)).trans hdwSI
      have h3 : (((wP • wK) • wSI) • (wST • wDm)) ≼ₒ{0} w :=
        (Iris.ORA.op_monoN_ord h2 hdwSTDm).trans hdw
      have heq : ((wP • wK) • (wSI • (wST • wDm))) = (((wP • wK) • wSI) • (wST • wDm)) := by ac_rfl
      rw [heq]; exact h3
    have hv_all : ✓{0} ((wP • wK) • (wSI • (wST • wDm))) := Iris.ORA.validN_of_ordN hord_all hv0
    have hvP : ✓{0} wP := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_all)
    have hvK : ✓{0} wK := Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP) ▸ Iris.ORA.validN_op_left hv_all)
    have hvSI : ✓{0} wSI := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP • wK) ▸ hv_all))
    have hvDm : ✓{0} wDm := validN_op_right (validN_op_right (validN_op_right hv_all))
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox.val dmBox.val) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    have hv_stK : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1) := by
      have hst_all : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ rST.2.1) ⊙ wDm.2.1))) := by
        have h : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (wST.2.1 ⊙ wDm.2.1))) := hv_all.2.1
        rw [hwST_eq] at h
        exact h
      have hperm : ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ rST.2.1) ⊙ wDm.2.1))) =
          (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1) ⊙ (wP.2.1 ⊙ wSI.2.1 ⊙ rST.2.1 ⊙ wDm.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
    let onOomStopIn : Bool → State → Prop := fun mon' s' =>
      SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
        (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 oomBox.val
        (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon' s'
    let stFragIn : StopTraceURCore State RegWidth :=
      fragOomStopMonCore onOomStopIn ⊙ fragOomDmCore dmBox.val
    let wP_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wP
    let wSI_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI
    let wDm_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wDm
    let wK_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wK
    let wKin : WorldUR := stopTraceWorldCore arm64LinuxCpuView RegWidth stFragIn ⊙ wK_c
    let wST_in : WorldUR := stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore onOomStopIn dmBox.val)
    let wIn : WorldUR := (wP_c ⊙ wKin) ⊙ (wSI_c ⊙ (wST_in ⊙ wDm_c))
    have hv_stIn_tot : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) onOomStopIn dmBox.val ⊙ stFragIn) := by
      refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr ?_
      refine ⟨?_, ?_, (fun _ _ h => nomatch h), EffFragCore.isErasedOnly_unit⟩
      · intro ag hag
        change (some (Iris.toAgree (DiscreteVal.mk (Sum.inr onOomStopIn))) • none) = some ag at hag
        injection hag with heq; subst heq; exact .rfl
      · intro ag hag
        change (none • some (Iris.toAgree (DiscreteVal.mk (Sum.inr dmBox.val)))) = some ag at hag
        injection hag with heq; subst heq; exact ⟨Sum.inr dmBox.val, rfl, .rfl⟩
    have hvIn_m : ✓{0} wIn.1 := by
      have hm : wIn.1 = (wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wDm.1) := by
        change (wP.1 ⊙ ((Iris.UORA.unit : MachineUR) ⊙ wK.1)) ⊙ (wSI.1 ⊙ ((Iris.UORA.unit : MachineUR) ⊙ wDm.1)) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
      rw [hm]
      have h : ✓{0} ((wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ (wST.1 ⊙ wDm.1))) := hv_all.1
      have hperm : ((wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ (wST.1 ⊙ wDm.1))) = ((wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wDm.1)) ⊙ wST.1 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h)
    have hvIn_g : ✓{0} wIn.2.2 := by
      have hg : wIn.2.2 = (wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wDm.2.2) := by
        change (wP.2.2 ⊙ ((Iris.UORA.unit : GhostUR) ⊙ wK.2.2)) ⊙ (wSI.2.2 ⊙ ((Iris.UORA.unit : GhostUR) ⊙ wDm.2.2)) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
      rw [hg]
      have h : ✓{0} ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ (wST.2.2 ⊙ wDm.2.2))) := hv_all.2.2
      have hperm : ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ (wST.2.2 ⊙ wDm.2.2))) = ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wDm.2.2)) ⊙ wST.2.2 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h)
    have hvIn_st : ✓{0} wIn.2.1 := by
      have hst : wIn.2.1 = authStopTraceOomMonCore (DivW := RegWidth) onOomStopIn dmBox.val ⊙ stFragIn := by
        change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
          (stFragIn ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth))) ⊙
          ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
            (authStopTraceOomMonCore (DivW := RegWidth) onOomStopIn dmBox.val ⊙
              (Iris.UORA.unit : StopTraceURCore State RegWidth))) = _
        rw [Iris.UORA.unit_left_id, uora_unit_right_id, uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
      rw [hst]; exact hv_stIn_tot
    have hvIn : ✓{0} wIn := ⟨hvIn_m, ⟨hvIn_st, hvIn_g⟩⟩
    have hvP_c : ✓{0} wP_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvP
    have hvSI_c : ✓{0} wSI_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvSI
    have hvDm_c : ✓{0} wDm_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvDm
    have hvKin : ✓{0} wKin := validN_op_right (Iris.ORA.validN_op_left hvIn)
    have hvST_in : ✓{0} wST_in := Iris.ORA.validN_op_left (validN_op_right (validN_op_right hvIn))
    have hP_c : P 0 ⟨wP_c, hvP_c⟩ := hnoStopP 0 wP hvP hP
    have hSI_c : StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s 0 ⟨wSI_c, hvSI_c⟩ :=
      noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wSI hvSI hSI
    have hDm_c : ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val) 0 ⟨wDm_c, hvDm_c⟩ :=
      noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wDm hvDm hDm
    have hKin : (iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawProg prog1 hstep1 onExit1 pc') :
        Iris.UPred WorldUR) 0 ⟨wKin, hvKin⟩ := by
      rintro _ ⟨pc', rfl⟩
      intro k1 wPost hle1 hv1 hPost
      have hk1 : k1 = 0 := Nat.eq_zero_of_le_zero hle1
      subst hk1
      refine ⟨?_, ?_, ?_⟩
      · -- Strict conjunct of `hKin`: vacuous because `stFragIn` holds OOM `Sum.inr onOomStopIn`
        rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', _, hST'⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box'.val horizon' tr') ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change stFragIn ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) := by
          have hst : ✓{0} ((wKin.2.1 ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := hv_comb.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) := hst
          have hperm : ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) =
              (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) ⊙ (wPost.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inr onOomStopIn⟩) rfl
        have hsum : Sum.inr onOomStopIn = Sum.inl box'.val :=
          congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)
        cases hsum
      · -- OOM conjunct of `hKin`: invoke outer `K2` in OOM mode and stop via `SafeRunOomInvOrMonCore.stop`
        rintro _ ⟨oomBox', rfl⟩ _ ⟨dmBox', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 hPure'
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        rcases hPure' with ⟨hrun', hpc'⟩
        intro k3 wSI' hle3 hv3 hSI'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        intro k4 wSTDm' hle4 hv4 hSTDm'
        have hk4 : k4 = 0 := Nat.eq_zero_of_le_zero hle4; subst hk4
        rcases hSTDm' with ⟨wST', wDm', hdwSTDm', hST', hDm'⟩
        have hv4' : ✓{0} ((((wKin ⊙ wPost) ⊙ wPure') ⊙ wSI') ⊙ (wST' ⊙ wDm')) :=
          Iris.ORA.validN_of_ordN (Iris.ORA.op_monoN_right_ord _ hdwSTDm') hv4
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ (wST' ⊙ wDm'))) := by
          have hperm : ((((wKin ⊙ wPost) ⊙ wPure') ⊙ wSI') ⊙ (wST' ⊙ wDm')) =
              ((wKin ⊙ wPost) ⊙ (wSI' ⊙ (wST' ⊙ wDm'))) ⊙ wPure' := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hv4')
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox'.val dmBox'.val) ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change stFragIn ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) := by
          have hst : ✓{0} ((wKin.2.1 ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (wST'.2.1 ⊙ wDm'.2.1))) := hv_comb.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1))) := hst
          have hperm : ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1))) =
              (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) ⊙ (wPost.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1 ⊙ wDm'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hoomBox'_eq : oomBox'.val = onOomStopIn := by
          have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inr onOomStopIn⟩) rfl
          exact Sum.inr.inj (congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)).symm
        have hdmBox'_eq : dmBox'.val = dmBox.val := by
          obtain ⟨v, hsome, hdist⟩ := hrel_in.2.1 (Iris.toAgree ⟨Sum.inr dmBox.val⟩) rfl
          change some (Sum.inr dmBox'.val) = some v at hsome
          injection hsome with hv; subst hv
          exact Sum.inr.inj (congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hdist)).symm
        have hvPost : ✓{0} wPost := validN_op_right (Iris.ORA.validN_op_left hv_comb)
        have hvSI' : ✓{0} wSI' := Iris.ORA.validN_op_left (validN_op_right hv_comb)
        have hvDm' : ✓{0} wDm' := validN_op_right (validN_op_right (validN_op_right hv_comb))
        let wPost_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wPost
        let wSI'_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI'
        let wDm'_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wDm'
        let wST_out : WorldUR :=
          stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox.val dmBox.val)
        have hPost_c : post pc' 0 ⟨wPost_c, stripStopCore_validN _ _ hvPost⟩ :=
          hnoStopPost pc' 0 wPost hvPost hPost
        have hSI'_c : StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon' s' 0 ⟨wSI'_c, stripStopCore_validN _ _ hvSI'⟩ :=
          noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wSI' hvSI' hSI'
        have hDm'_c : ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val) 0 ⟨wDm'_c, stripStopCore_validN _ _ hvDm'⟩ := by
          have h := noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wDm' hvDm' hDm'
          rwa [hdmBox'_eq] at h
        have hwKin_m : wKin.1 = wK.1 := by
          change (Iris.UORA.unit : MachineUR) ⊙ wK.1 = wK.1; exact Iris.UORA.unit_left_id
        have hwKin_g : wKin.2.2 = wK.2.2 := by
          change (Iris.UORA.unit : GhostUR) ⊙ wK.2.2 = wK.2.2; exact Iris.UORA.unit_left_id
        have hvOut_m : ✓{0} ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ (wST_out.1 ⊙ wDm'_c.1))) := by
          have hm : ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ (wST_out.1 ⊙ wDm'_c.1))) = (wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wDm'.1) := by
            rw [hwKin_m]
            have hu : (Iris.UORA.unit : MachineUR) ⊙ wDm'.1 = wDm'.1 := Iris.UORA.unit_left_id
            change (wK.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ ((Iris.UORA.unit : MachineUR) ⊙ wDm'.1)) = _
            rw [hu]
          rw [hm]
          have h : ✓{0} ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ (wST'.1 ⊙ wDm'.1))) := hv_comb.1
          have hperm : ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ (wST'.1 ⊙ wDm'.1))) = ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wDm'.1)) ⊙ wST'.1 := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_g : ✓{0} ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ (wST_out.2.2 ⊙ wDm'_c.2.2))) := by
          have hg : ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ (wST_out.2.2 ⊙ wDm'_c.2.2))) = (wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wDm'.2.2) := by
            rw [hwKin_g]
            have hu : (Iris.UORA.unit : GhostUR) ⊙ wDm'.2.2 = wDm'.2.2 := Iris.UORA.unit_left_id
            change (wK.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ ((Iris.UORA.unit : GhostUR) ⊙ wDm'.2.2)) = _
            rw [hu]
          rw [hg]
          have h : ✓{0} ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ (wST'.2.2 ⊙ wDm'.2.2))) := hv_comb.2.2
          have hperm : ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ (wST'.2.2 ⊙ wDm'.2.2))) = ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wDm'.2.2)) ⊙ wST'.2.2 := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_st : ✓{0} ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ (wST_out.2.1 ⊙ wDm'_c.2.1))) := by
          have hst : ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ (wST_out.2.1 ⊙ wDm'_c.2.1))) =
              authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1 := by
            change (wK.2.1 ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth)) ⊙
              ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
                (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙
                  (Iris.UORA.unit : StopTraceURCore State RegWidth))) = _
            rw [uora_unit_right_id, uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
          rw [hst]
          exact hv_stK
        have hvOut_comb : ✓{0} ((wK ⊙ wPost_c) ⊙ (wSI'_c ⊙ (wST_out ⊙ wDm'_c))) := ⟨hvOut_m, ⟨hvOut_st, hvOut_g⟩⟩
        have hvOut1 : ✓{0} (wK ⊙ wPost_c) := Iris.ORA.validN_op_left hvOut_comb
        have hvOut2 : ✓{0} ((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) := by
          rwa [uora_unit_right_id]
        have hvOut3 : ✓{0} (((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ wSI'_c) := by
          rw [uora_unit_right_id]
          have hperm : ((wK ⊙ wPost_c) ⊙ (wSI'_c ⊙ (wST_out ⊙ wDm'_c))) = ((wK ⊙ wPost_c) ⊙ wSI'_c) ⊙ (wST_out ⊙ wDm'_c) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hvOut_comb)
        have hvOut4 : ✓{0} ((((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ wSI'_c) ⊙ (wST_out ⊙ wDm'_c)) := by
          rw [uora_unit_right_id]
          have hperm : ((wK ⊙ wPost_c) ⊙ (wSI'_c ⊙ (wST_out ⊙ wDm'_c))) = ((wK ⊙ wPost_c) ⊙ wSI'_c) ⊙ (wST_out ⊙ wDm'_c) := by ac_rfl
          exact hperm ▸ hvOut_comb
        have hSTDm_out :
            iprop(StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
              ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) 0
            ⟨wST_out ⊙ wDm'_c, validN_op_right (validN_op_right hvOut_comb)⟩ :=
          ⟨wST_out, wDm'_c, Iris.ORA.ordN_refl _, Iris.ORA.ordN_refl wST_out, hDm'_c⟩
        have hbupd_out :
            (iprop(|==> ⌜SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
              (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
              onExit2 oomBox.val (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon' s'⌝) : Iris.UPred WorldUR)
              0 ⟨((((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ wSI'_c) ⊙ (wST_out ⊙ wDm'_c)), hvOut4⟩ := by
          have hK1 : ExecAtRawProg prog2 hstep2 onExit2 pc' 0 ⟨wK ⊙ wPost_c, hvOut1⟩ :=
            hK _ ⟨pc', rfl⟩ 0 wPost_c (Nat.le_refl 0) hvOut1 hPost_c
          exact hK1.2.1 _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
            0 Iris.UORA.unit (Nat.le_refl 0) hvOut2 ⟨hrun', hpc'⟩
            0 wSI'_c (Nat.le_refl 0) hvOut3 hSI'_c
            0 (wST_out ⊙ wDm'_c) (Nat.le_refl 0) hvOut4 hSTDm_out
        have hsafe_out : SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
            (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
            onExit2 oomBox.val (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon' s' :=
          bupd_pure_elim_core 0 ⟨_, hvOut4⟩ hbupd_out
        intro _ _ _ hvyf
        exact ⟨_, hvyf, SafeRunOomInvOrMonCore.stop hrun' (hoomBox'_eq ▸ hsafe_out)⟩
      · -- OOM-partial conjunct of `hKin`: vacuous because `stFragIn` holds OOM `Sum.inr onOomStopIn`
        rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', _, hST'⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box'.val horizon' tr') ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change stFragIn ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) := by
          have hst : ✓{0} ((wKin.2.1 ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := hv_comb.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) := hst
          have hperm : ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) =
              (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) ⊙ (wPost.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inr onOomStopIn⟩) rfl
        have hsum : Sum.inr onOomStopIn = Sum.inl box'.val :=
          congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)
        cases hsum
    have hExecIn : ExecAtRawProg prog1 hstep1 onExit1 pc 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ :=
      hreach 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ ⟨wP_c, wKin, .rfl, hP_c, hKin⟩
    have hSTDm_in :
        iprop(StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth onOomStopIn dmBox.val ∗
          ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) 0
        ⟨wST_in ⊙ wDm_c, validN_op_right (validN_op_right hvIn)⟩ :=
      ⟨wST_in, wDm_c, Iris.ORA.ordN_refl _, Iris.ORA.ordN_refl wST_in, hDm_c⟩
    have hvIn_u : ✓{0} ((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) := by
      rw [uora_unit_right_id]; exact Iris.ORA.validN_op_left hvIn
    have hvIn_si : ✓{0} (((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ wSI_c) := by
      rw [uora_unit_right_id]
      have hvIn' : ✓{0} ((wP_c ⊙ wKin) ⊙ (wSI_c ⊙ (wST_in ⊙ wDm_c))) := hvIn
      have hperm : ((wP_c ⊙ wKin) ⊙ (wSI_c ⊙ (wST_in ⊙ wDm_c))) = ((wP_c ⊙ wKin) ⊙ wSI_c) ⊙ (wST_in ⊙ wDm_c) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hvIn')
    have hvIn_full : ✓{0} ((((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ wSI_c) ⊙ (wST_in ⊙ wDm_c)) := by
      rw [uora_unit_right_id]
      have hvIn' : ✓{0} ((wP_c ⊙ wKin) ⊙ (wSI_c ⊙ (wST_in ⊙ wDm_c))) := hvIn
      have hperm : ((wP_c ⊙ wKin) ⊙ (wSI_c ⊙ (wST_in ⊙ wDm_c))) = ((wP_c ⊙ wKin) ⊙ wSI_c) ⊙ (wST_in ⊙ wDm_c) := by ac_rfl
      exact hperm ▸ hvIn'
    have hbupd_in :
        (iprop(|==> ⌜SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 onOomStopIn (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s⌝) : Iris.UPred WorldUR)
          0 ⟨((((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ wSI_c) ⊙ (wST_in ⊙ wDm_c)), hvIn_full⟩ :=
      hExecIn.2.1 _ ⟨DiscreteVal.mk onOomStopIn, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        0 Iris.UORA.unit (Nat.le_refl 0) hvIn_u ⟨hrun, hpc⟩
        0 wSI_c (Nat.le_refl 0) hvIn_si hSI_c
        0 (wST_in ⊙ wDm_c) (Nat.le_refl 0) hvIn_full hSTDm_in
    have hsafe_in : SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
        (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
        onExit1 onOomStopIn (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s :=
      bupd_pure_elim_core 0 ⟨_, hvIn_full⟩ hbupd_in
    suffices ∀ mon_cur s_cur,
        SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1) onExit1 onOomStopIn
          (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon_cur s_cur →
        SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
          (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 oomBox.val
          (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon_cur s_cur by
      exact this mon s hsafe_in
    intro mon_cur s_cur hcur
    induction hcur with
    | exited hst hout => exact .exited hst (hexit _ hout)
    | signaled hst hout => exact .signaled hst (hexit _ hout)
    | oom hst hoom => exact .oom hst hoom
    | stop _ hstop => exact hstop
    | @step mon_c s_c hrun_c hmon_c _ hnext_c ih =>
      have hnoexc : ∀ s1, Step prog1 s_c s1 → ∀ msg, s1.status ≠ .Exception msg :=
        fun s1 hs1 => stepRel_noExc_of_safeRunOomInvOrMon (hnext_c s1 hs1)
      exact .step hrun_c hmon_c (hstep2 s_c hrun_c) fun s' hs' => ih s' (hagree s_c hnoexc s' hs')
  · -- OOM-partial conjunct (`ExecAtOomPartialRawCore`) using `fragOomAllowedCore` + `fragStopTraceMonCore onStopIn`
    unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop(((P ∗ K2) ∗ ⌜(arm64MachineWithProg prog2).statusOf s = .Running ∧
          (arm64ModelArchProg prog2 hstep2).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomMonCore (arm64ModelArchProg prog2 hstep2).view RegWidth box.val horizon tr mon s) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPure, wSIST, hdw, hPKPure, hSIST⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc, hlast⟩
    rcases hPK with ⟨wP, wK, hdwPK, hP, hK⟩
    rcases hSIST with ⟨wSI, wST, hdwSIST, hSI, hST⟩
    have hord_all : ((wP • wK) • (wSI • wST)) ≼ₒ{0} w := by
      have h1 : (wP • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure)).trans hdw1)
      exact (Iris.ORA.op_monoN_ord h1 hdwSIST).trans hdw
    have hv_all : ✓{0} ((wP • wK) • (wSI • wST)) := Iris.ORA.validN_of_ordN hord_all hv0
    have hvP : ✓{0} wP := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_all)
    have hvK : ✓{0} wK := Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP) ▸ Iris.ORA.validN_op_left hv_all)
    have hvSI : ✓{0} wSI := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left (Iris.ORA.comm (x := wP • wK) ▸ hv_all))
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon tr) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    have hv_stK : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) := by
      have hst_all : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) := by
        have h : ✓{0} ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ wST.2.1)) := hv_all.2.1
        rw [hwST_eq] at h
        exact h
      have hperm : ((wP.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) =
          (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) ⊙ (wP.2.1 ⊙ wSI.2.1 ⊙ rST.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
    let onStopIn : StopPredMonCore State := fun mon' tr_in s' =>
      SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
        (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
        onExit2 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
          (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 box.val) horizon)
        mon' ((tr : List State) ++ tr_in.tail) s'
    let stFragIn : StopTraceURCore State RegWidth :=
      fragStopTraceMonCore onStopIn ⊙ fragTraceAtCore 0 s
    let wP_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wP
    let wSI_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI
    let wK_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wK
    let wOomM : WorldUR := machineFragWorldCore arm64LinuxCpuView RegWidth fragOomAllowedCore
    let wKin : WorldUR := (wOomM ⊙ stopTraceWorldCore arm64LinuxCpuView RegWidth stFragIn) ⊙ wK_c
    let wST_in : WorldUR := stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore onStopIn none [s])
    let wIn : WorldUR := (wP_c ⊙ wKin) ⊙ (wSI_c ⊙ wST_in)
    have hv_stIn_tot : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s] ⊙ stFragIn) := by
      refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr ?_
      refine ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_op EffFragCore.isErasedOnly_unit EffFragCore.isErasedOnly_unit⟩
      · intro ag hag
        change some (Iris.toAgree (DiscreteVal.mk (Sum.inl onStopIn))) = some ag at hag
        injection hag with heq; subst heq; exact .rfl
      · intro ag hag; nomatch hag
      · intro idx ag hag
        change (if idx == 0 then some (Iris.toAgree (DiscreteVal.mk s)) else none) = some ag at hag
        by_cases h0 : idx = 0
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hag
          injection hag with heq; subst heq; exact ⟨s, .rfl, rfl⟩
        · have hne : (idx == 0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hag; nomatch hag
    have hvIn_m : ✓{0} wIn.1 := by
      obtain ⟨rSI, hrSI⟩ := Iris.OrdIncN.ordN_incN hSI
      have hwSI_eq : wSI = (authStateOomMonCore arm64LinuxCpuView true mon s, Iris.UORA.unit) ⊙ rSI :=
        Iris.OFE.Discrete.discrete_0 hrSI
      have hm : wIn.1 = authStateOomMonCore arm64LinuxCpuView true mon s ⊙
          ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ ((wP.1 ⊙ wK.1) ⊙ rSI.1)) := by
        calc wIn.1
            = (wP.1 ⊙ (((◯V (fragOomAllowedCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1)) ⊙
                (wSI.1 ⊙ (Iris.UORA.unit : MachineUR)) := rfl
          _ = (wP.1 ⊙ ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1)) ⊙ wSI.1 := by
                congr 1; congr 1; congr 1; exact uora_unit_right_id
          _ = (wP.1 ⊙ ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1)) ⊙
                (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) := by rw [hwSI_eq]; rfl
          _ = _ := by ac_rfl
      rw [hm]
      apply machine_validN_op_oomMode (allowOom := true) (mon := mon)
      have h : ✓{0} ((wP.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wST.1)) := hv_all.1
      rw [hwSI_eq] at h
      have h' : ✓{0} ((wP.1 ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙ wST.1)) := h
      have hperm : ((wP.1 ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙ wST.1)) =
          (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ ((wP.1 ⊙ wK.1) ⊙ rSI.1)) ⊙ wST.1 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h')
    have hvIn_g : ✓{0} wIn.2.2 := by
      have hg : wIn.2.2 = (wP.2.2 ⊙ wK.2.2) ⊙ wSI.2.2 := by
        change (wP.2.2 ⊙ (((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) ⊙ wK.2.2)) ⊙
          (wSI.2.2 ⊙ (Iris.UORA.unit : GhostUR)) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id (x := (wSI.2.2 : GhostUR))]
      rw [hg]
      have h : ✓{0} ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wST.2.2)) := hv_all.2.2
      have hperm : ((wP.2.2 ⊙ wK.2.2) ⊙ (wSI.2.2 ⊙ wST.2.2)) = ((wP.2.2 ⊙ wK.2.2) ⊙ wSI.2.2) ⊙ wST.2.2 := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ h)
    have hvIn_st : ✓{0} wIn.2.1 := by
      have hst : wIn.2.1 = authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s] ⊙ stFragIn := by
        change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
          (((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth))) ⊙
          ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
            authStopTraceHMonCore (DivW := RegWidth) onStopIn none [s]) = _
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
      rw [hst]; exact hv_stIn_tot
    have hvIn : ✓{0} wIn := ⟨hvIn_m, ⟨hvIn_st, hvIn_g⟩⟩
    have hvP_c : ✓{0} wP_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvP
    have hvSI_c : ✓{0} wSI_c := stripStopCore_validN arm64LinuxCpuView RegWidth hvSI
    have hvKin : ✓{0} wKin := validN_op_right (Iris.ORA.validN_op_left hvIn)
    have hvST_in : ✓{0} wST_in := validN_op_right (validN_op_right hvIn)
    have hP_c : P 0 ⟨wP_c, hvP_c⟩ := hnoStopP 0 wP hvP hP
    have hSI_c : StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s 0 ⟨wSI_c, hvSI_c⟩ :=
      noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wSI hvSI hSI
    have hKin : (iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawProg prog1 hstep1 onExit1 pc') :
        Iris.UPred WorldUR) 0 ⟨wKin, hvKin⟩ := by
      rintro _ ⟨pc', rfl⟩
      intro k1 wPost hle1 hv1 hPost
      have hk1 : k1 = 0 := Nat.eq_zero_of_le_zero hle1
      subst hk1
      refine ⟨?_, ?_, ?_⟩
      · -- Strict conjunct of `hKin`: vacuous because `wKin` holds `fragOomAllowedCore` while `wSI'` has `allowOom = false`
        rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', hSI', _⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rSI', hrSI'⟩ := Iris.OrdIncN.ordN_incN hSI'
        have hwSI'_eq : wSI' = (authStateOomMonCore arm64LinuxCpuView false mon' s', Iris.UORA.unit) ⊙ rSI' :=
          Iris.OFE.Discrete.discrete_0 hrSI'
        have hwKin_m : wKin.1 = (◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1 := by
          change ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1 = _
          rw [uora_unit_right_id]
        have hm : ✓{0} ((authStateOomMonCore arm64LinuxCpuView false mon' s' ⊙ (◯V (fragOomAllowedCore : MachineFrag))) ⊙
            ((wK.1 ⊙ wPost.1) ⊙ (rSI'.1 ⊙ wST'.1))) := by
          have h : ✓{0} ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) := hv_comb.1
          rw [hwKin_m, hwSI'_eq] at h
          have h' : ✓{0} ((((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙
              ((authStateOomMonCore arm64LinuxCpuView false mon' s' ⊙ rSI'.1) ⊙ wST'.1)) := h
          have hperm : ((((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙
                ((authStateOomMonCore arm64LinuxCpuView false mon' s' ⊙ rSI'.1) ⊙ wST'.1)) =
              (authStateOomMonCore arm64LinuxCpuView false mon' s' ⊙ (◯V (fragOomAllowedCore : MachineFrag))) ⊙
                ((wK.1 ⊙ wPost.1) ⊙ (rSI'.1 ⊙ wST'.1)) := by ac_rfl
          exact hperm ▸ h'
        exact False.elim (machine_validN_oomMode_contra (allowOom1 := false) (allowOom2 := true) (mon := mon') (by decide) hm)
      · -- OOM-total conjunct of `hKin`: vacuous because `stFragIn` holds `Sum.inl onStopIn`
        rintro _ ⟨oomBox', rfl⟩ _ ⟨dmBox', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 _
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2; subst hk2
        intro k3 wSI' hle3 hv3 _
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3; subst hk3
        intro k4 wSTDm' hle4 hv4 hSTDm'
        have hk4 : k4 = 0 := Nat.eq_zero_of_le_zero hle4; subst hk4
        rcases hSTDm' with ⟨wST', wDm', hdwSTDm', hST', _⟩
        have hv4' : ✓{0} ((((wKin ⊙ wPost) ⊙ wPure') ⊙ wSI') ⊙ (wST' ⊙ wDm')) :=
          Iris.ORA.validN_of_ordN (Iris.ORA.op_monoN_right_ord _ hdwSTDm') hv4
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox'.val dmBox'.val) ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          rw [Iris.UORA.unit_left_id]; exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) := by
          have hst : ✓{0} ((((wKin.2.1 ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙ (wST'.2.1 ⊙ wDm'.2.1)) := hv4'.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((((stFragIn ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙
              ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1)) := hst
          have hperm : ((((stFragIn ⊙ wPost.2.1) ⊙ wPure'.2.1) ⊙ wSI'.2.1) ⊙
                ((authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ rST'.2.1) ⊙ wDm'.2.1)) =
              (authStopTraceOomMonCore (DivW := RegWidth) oomBox'.val dmBox'.val ⊙ stFragIn) ⊙
                (wPost.2.1 ⊙ wPure'.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1 ⊙ wDm'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inl onStopIn⟩) rfl
        have hsum : Sum.inl onStopIn = Sum.inr oomBox'.val :=
          congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)
        cases hsum
      · -- OOM-partial conjunct of `hKin`: invoke outer `K2` in OOM-partial mode and stop via `SafeRunTraceOomMonCore.stop`
        rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
        intro k2 wPure' hle2 hv2 hPure'
        have hk2 : k2 = 0 := Nat.eq_zero_of_le_zero hle2
        subst hk2
        rcases hPure' with ⟨hrun', hpc', hlast'⟩
        intro k3 wSIST' hle3 hv3 hSIST'
        have hk3 : k3 = 0 := Nat.eq_zero_of_le_zero hle3
        subst hk3
        rcases hSIST' with ⟨wSI', wST', hdwSIST', hSI', hST'⟩
        have hv_comb : ✓{0} ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) := by
          have hord : ((wKin ⊙ wPost) ⊙ (wSI' ⊙ wST')) ≼ₒ{0} (((wKin ⊙ wPost) ⊙ wPure') ⊙ wSIST') :=
            Iris.ORA.op_monoN_ord
              (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 (wKin ⊙ wPost) wPure'))
              hdwSIST'
          exact Iris.ORA.validN_of_ordN hord hv3
        obtain ⟨rST', hrST'⟩ := Iris.OrdIncN.ordN_incN hST'
        have hwST'_eq : wST' = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box'.val horizon' tr') ⊙ rST' :=
          Iris.OFE.Discrete.discrete_0 hrST'
        have hwKin_st : wKin.2.1 = stFragIn := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ stFragIn) ⊙
            (Iris.UORA.unit : StopTraceURCore State RegWidth) = stFragIn
          rw [Iris.UORA.unit_left_id]; exact uora_unit_right_id
        have hv_st'_in : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) := by
          have hst : ✓{0} ((wKin.2.1 ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := hv_comb.2.1
          rw [hwST'_eq, hwKin_st] at hst
          have hst' : ✓{0} ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) := hst
          have hperm : ((stFragIn ⊙ wPost.2.1) ⊙ (wSI'.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ rST'.2.1))) =
              (authStopTraceHMonCore (DivW := RegWidth) box'.val horizon' tr' ⊙ stFragIn) ⊙ (wPost.2.1 ⊙ wSI'.2.1 ⊙ rST'.2.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ hst')
        have hrel_in :=
          (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp hv_st'_in
        have hbox'_eq : box'.val = onStopIn := by
          have hag := hrel_in.1 (Iris.toAgree ⟨Sum.inl onStopIn⟩) rfl
          exact Sum.inl.inj (congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hag)).symm
        have hhead' : tr'[0]? = some s := by
          have h0 := hrel_in.2.2.1 0 (Iris.toAgree ⟨s⟩) rfl
          obtain ⟨st0, hdist0, hidx0⟩ := h0
          have heq0 : s = st0 := congrArg DiscreteVal.val (Iris.Agree.toAgree_injN hdist0)
          rw [← heq0] at hidx0; exact hidx0
        have hvPost : ✓{0} wPost := validN_op_right (Iris.ORA.validN_op_left hv_comb)
        have hvSI' : ✓{0} wSI' := Iris.ORA.validN_op_left (validN_op_right hv_comb)
        let wPost_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wPost
        let wSI'_c : WorldUR := stripStopCore arm64LinuxCpuView RegWidth wSI'
        let wST_out : WorldUR :=
          stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon (tr ++ tr'.tail))
        have hPost_c : post pc' 0 ⟨wPost_c, stripStopCore_validN _ _ hvPost⟩ :=
          hnoStopPost pc' 0 wPost hvPost hPost
        have hSI'_c : StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon' s' 0 ⟨wSI'_c, stripStopCore_validN _ _ hvSI'⟩ :=
          noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth rfl 0 wSI' hvSI' hSI'
        have hlast_out : (tr ++ tr'.tail).getLast? = some s' :=
          list_getLast?_append_tail hlast hhead' hlast'
        have hwKin_m : wKin.1 = (◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1 := by
          change ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ (Iris.UORA.unit : MachineUR)) ⊙ wK.1 = _
          rw [uora_unit_right_id]
        have hwKin_g : wKin.2.2 = wK.2.2 := by
          change ((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) ⊙ wK.2.2 = wK.2.2
          rw [Iris.UORA.unit_left_id]; exact Iris.UORA.unit_left_id
        have hvOut_m : ✓{0} ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ wST_out.1)) := by
          have hm : ((wK.1 ⊙ wPost_c.1) ⊙ (wSI'_c.1 ⊙ wST_out.1)) = (wK.1 ⊙ wPost.1) ⊙ wSI'.1 := by
            change (wK.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ (Iris.UORA.unit : MachineUR)) = _
            exact congrArg ((wK.1 ⊙ wPost.1) ⊙ ·) (uora_unit_right_id (x := (wSI'.1 : MachineUR)))
          rw [hm]
          have h : ✓{0} ((wKin.1 ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) := hv_comb.1
          rw [hwKin_m] at h
          have hperm : ((((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wK.1) ⊙ wPost.1) ⊙ (wSI'.1 ⊙ wST'.1)) =
              ((wK.1 ⊙ wPost.1) ⊙ wSI'.1) ⊙ ((◯V (fragOomAllowedCore : MachineFrag)) ⊙ wST'.1) := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_g : ✓{0} ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ wST_out.2.2)) := by
          have hg : ((wK.2.2 ⊙ wPost_c.2.2) ⊙ (wSI'_c.2.2 ⊙ wST_out.2.2)) = (wKin.2.2 ⊙ wPost.2.2) ⊙ wSI'.2.2 := by
            rw [hwKin_g]
            change (wK.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ (Iris.UORA.unit : GhostUR)) = _
            rw [uora_unit_right_id]
          rw [hg]
          have h : ✓{0} ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) := hv_comb.2.2
          have hperm : ((wKin.2.2 ⊙ wPost.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) = ((wKin.2.2 ⊙ wPost.2.2) ⊙ wSI'.2.2) ⊙ wST'.2.2 := by ac_rfl
          exact Iris.ORA.validN_op_left (hperm ▸ h)
        have hvOut_st : ✓{0} ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ wST_out.2.1)) := by
          have hst : ((wK.2.1 ⊙ wPost_c.2.1) ⊙ (wSI'_c.2.1 ⊙ wST_out.2.1)) =
              authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ tr'.tail) ⊙ wK.2.1 := by
            change (wK.2.1 ⊙ (Iris.UORA.unit : StopTraceURCore State RegWidth)) ⊙
              ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
                authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ tr'.tail)) = _
            rw [uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
          rw [hst]
          exact stopTrace_validN_extend_trace hv_stK
        have hvOut_comb : ✓{0} ((wK ⊙ wPost_c) ⊙ (wSI'_c ⊙ wST_out)) := ⟨hvOut_m, ⟨hvOut_st, hvOut_g⟩⟩
        have hvOut1 : ✓{0} (wK ⊙ wPost_c) := Iris.ORA.validN_op_left hvOut_comb
        have hvOut2 : ✓{0} ((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) := by
          rwa [uora_unit_right_id]
        have hvOut3 : ✓{0} (((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ (wSI'_c ⊙ wST_out)) := by
          rwa [uora_unit_right_id]
        have hST_out : StopTraceInterpHMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ tr'.tail) 0
            ⟨wST_out, validN_op_right (validN_op_right hvOut_comb)⟩ :=
          Iris.ORA.ordN_refl wST_out
        have hSIST_out : StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ tr'.tail) mon' s' 0
            ⟨wSI'_c ⊙ wST_out, validN_op_right hvOut_comb⟩ :=
          ⟨wSI'_c, wST_out, .rfl, hSI'_c, hST_out⟩
        have hbupd_out :
            (iprop(|==> ⌜SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
              (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
              onExit2 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
                (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 box.val) horizon)
              mon' (tr ++ tr'.tail) s'⌝) : Iris.UPred WorldUR)
              0 ⟨((wK ⊙ wPost_c) ⊙ Iris.UORA.unit) ⊙ (wSI'_c ⊙ wST_out), hvOut3⟩ := by
          have hK1 : ExecAtRawProg prog2 hstep2 onExit2 pc' 0 ⟨wK ⊙ wPost_c, hvOut1⟩ :=
            hK _ ⟨pc', rfl⟩ 0 wPost_c (Nat.le_refl 0) hvOut1 hPost_c
          exact hK1.2.2 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr ++ tr'.tail, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
            0 Iris.UORA.unit (Nat.le_refl 0) hvOut2 ⟨hrun', hpc', hlast_out⟩
            0 (wSI'_c ⊙ wST_out) (Nat.le_refl 0) hvOut3 hSIST_out
        have hsafe_out : SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
            (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
            onExit2 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
              (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 box.val) horizon)
            mon' (tr ++ tr'.tail) s' :=
          bupd_pure_elim_core 0 ⟨_, hvOut3⟩ hbupd_out
        intro _ _ _ hvyf
        exact ⟨_, hvyf, SafeRunTraceOomMonCore.stop hrun' (Or.inl (Or.inl (hbox'_eq ▸ hsafe_out)))⟩
    have hExecIn : ExecAtRawProg prog1 hstep1 onExit1 pc 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ :=
      hreach 0 ⟨wP_c ⊙ wKin, Iris.ORA.validN_op_left hvIn⟩ ⟨wP_c, wKin, .rfl, hP_c, hKin⟩
    have hST_in : StopTraceInterpHMonCore arm64LinuxCpuView RegWidth onStopIn none [s] 0 ⟨wST_in, hvST_in⟩ :=
      Iris.ORA.ordN_refl wST_in
    have hSIST_in : StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth onStopIn none [s] mon s 0
        ⟨wSI_c ⊙ wST_in, validN_op_right hvIn⟩ :=
      ⟨wSI_c, wST_in, .rfl, hSI_c, hST_in⟩
    have hvIn_u : ✓{0} ((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) := by
      rw [uora_unit_right_id]; exact Iris.ORA.validN_op_left hvIn
    have hvIn_full : ✓{0} (((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ (wSI_c ⊙ wST_in)) := by
      rwa [uora_unit_right_id]
    have hbupd_in :
        (iprop(|==> ⌜SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
            (arm64ExclMonReady prog1) (arm64ExclMonNext prog1) onExit1 onStopIn) none) mon [s] s⌝) : Iris.UPred WorldUR)
          0 ⟨((wP_c ⊙ wKin) ⊙ Iris.UORA.unit) ⊙ (wSI_c ⊙ wST_in), hvIn_full⟩ :=
      hExecIn.2.2 _ ⟨DiscreteVal.mk onStopIn, rfl⟩ _ ⟨none, rfl⟩ _ ⟨[s], rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        0 Iris.UORA.unit (Nat.le_refl 0) hvIn_u
        ⟨hrun, hpc, rfl⟩ 0 (wSI_c ⊙ wST_in) (Nat.le_refl 0) hvIn_full hSIST_in
    have hsafe_in : SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
        (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
        onExit1 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1) onExit1 onStopIn) none) mon [s] s :=
      bupd_pure_elim_core 0 ⟨_, hvIn_full⟩ hbupd_in
    have hlift_part : ∀ (H_out : Nat),
        (horizon = some H_out ∨ horizon = none) →
        ∀ (mon_cur : Bool) (tr_in : List State) (s_cur : State),
        tr_in ≠ [] →
        SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 (addHorizonMonCore onStopIn (some (H_out + 1)))
          mon_cur tr_in s_cur →
        SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
          (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
          onExit2 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
            (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 box.val) (some H_out))
          mon_cur (tr ++ tr_in.tail) s_cur := by
      intro H_out hhor mon_cur tr_in s_cur hne hcur
      induction hcur with
      | exited hst hout => exact .exited hst (hexit _ hout)
      | signaled hst hout => exact .signaled hst (hexit _ hout)
      | oom hst => exact .oom hst
      | @stop mon_c tr_c s_c hrun_c hstop =>
        rcases hstop with hon | ⟨H', hHeq, hHle⟩
        · dsimp only [onStopIn] at hon
          rcases hhor with heq | heq
          · rw [heq] at hon; exact hon
          · rw [heq] at hon
            exact hon.mono_stop fun _ _ _ hs => hs.elim Or.inl fun ⟨_, hsome, _⟩ => nomatch hsome
        · injection hHeq with hH'; subst hH'
          refine .stop hrun_c (Or.inr ⟨H_out, rfl, ?_⟩)
          have hne_len : 1 ≤ tr_c.length := List.length_pos_iff.mpr hne
          have htail : tr_c.tail.length = tr_c.length - 1 := List.length_tail
          simp only [List.length_append, htail]
          omega
      | @step mon_c tr_c s_c hrun_c hmon_c _ hnext_c ih =>
        have hnoexc : ∀ s1, Step prog1 s_c s1 → ∀ msg, s1.status ≠ .Exception msg :=
          fun s1 hs1 => stepRel_noExc_of_safeRunTraceOomMon (hnext_c s1 hs1)
        refine .step hrun_c hmon_c (hstep2 s_c hrun_c) fun s' hs' => ?_
        have hnext2 := ih s' (hagree s_c hnoexc s' hs') (by simp)
        rw [list_tail_append_singleton_of_ne_nil hne s', ← List.append_assoc] at hnext2
        exact hnext2
    suffices ∀ mon_cur tr_in s_cur, tr_in ≠ [] →
        SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
          (arm64ExclMonReady prog1) (arm64ExclMonNext prog1)
          onExit1 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog1)
            (arm64ExclMonReady prog1) (arm64ExclMonNext prog1) onExit1 onStopIn) none) mon_cur tr_in s_cur →
        SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
          (arm64ExclMonReady prog2) (arm64ExclMonNext prog2)
          onExit2 (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog2)
            (arm64ExclMonReady prog2) (arm64ExclMonNext prog2) onExit2 box.val) horizon) mon_cur (tr ++ tr_in.tail) s_cur by
      have hfin := this mon [s] s (List.cons_ne_nil s []) hsafe_in
      rw [List.tail_cons, List.append_nil] at hfin
      exact hfin
    intro mon_cur tr_in s_cur hne hcur
    induction hcur with
    | exited hst hout => exact .exited hst (hexit _ hout)
    | signaled hst hout => exact .signaled hst (hexit _ hout)
    | oom hst => exact .oom hst
    | @stop mon_c tr_c s_c hrun_c hstop =>
      rcases hstop with hrel | ⟨_, hsome, _⟩
      · rcases hrel with hst | hpart
        · exact hst
        · cases hhor_eq : horizon with
          | some H0 =>
            exact hlift_part H0 (Or.inl hhor_eq) mon_c tr_c s_c hne (hpart (H0 + 1))
          | none =>
            exact .stop hrun_c (Or.inl (Or.inr fun H_tgt =>
              (hlift_part H_tgt (Or.inr hhor_eq) mon_c tr_c s_c hne (hpart (H_tgt + 1))).elim_oomRelax))
      · nomatch hsome
    | @step mon_c tr_c s_c hrun_c hmon_c _ hnext_c ih =>
      have hnoexc : ∀ s1, Step prog1 s_c s1 → ∀ msg, s1.status ≠ .Exception msg :=
        fun s1 hs1 => stepRel_noExc_of_safeRunTraceOomMon (hnext_c s1 hs1)
      refine .step hrun_c hmon_c (hstep2 s_c hrun_c) fun s' hs' => ?_
      have hnext2 := ih s' (hagree s_c hnoexc s' hs') (by simp)
      rw [list_tail_append_singleton_of_ne_nil hne s', ← List.append_assoc] at hnext2
      exact hnext2

/-! ## 3. Lifting Raw `MonStepReachesTrace prog` Transitions into `ReachesProg` -/

private theorem machine_view_validN_decompose {allowOom mon : Bool} {s : State} {wM : MachineUR}
    (hv : ✓{0} (authStateOomMonCore arm64LinuxCpuView allowOom mon s • wM)) :
    ∃ fM : MachineFrag,
      wM = (◯V fM) ∧
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem ∧
      SigStateInvCore s.os ∧
      arm64LinuxCpuView.stateInv s ∧
      MachineRelPropOomCore arm64LinuxCpuView allowOom s fM ∧
      ExclMonOptRel mon fM.exclMon ∧
      HwMonRel arm64LinuxCpuView s fM.hwMon := by
  rcases hw : wM with ⟨mAuth, mFrag⟩
  subst hw
  have hmAuth_none : mAuth = none := by
    cases mAuth with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
        authStateOomMonCore, Iris.optionOp] at hv
      exact False.elim (dfrac_not_validN_own_one_op_prog dq hv.1)
  subst hmAuth_none
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mp hv
  exact ⟨mFrag, rfl, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

/-- Upgrade any `StepReaches prog done s0` whose reachable running states satisfy `NoLlscStore`
    into `MonStepReachesTrace prog (fun _ s' _ => done s') mon0 s0 tr0`. -/
theorem monStepReachesTrace_of_stepReaches_noLlsc {prog : Program} {done : State → Prop}
    {mon0 : Bool} {s0 : State} {tr0 : List Effect}
    (hreach : StepReaches prog done s0)
    (hnoLlsc : ∀ u, Steps prog s0 u → u.status = .Running → NoLlscStore u) :
    MonStepReachesTrace prog (fun _ s' _ => done s') mon0 s0 tr0 := by
  induction hreach generalizing mon0 tr0 with
  | here hd => exact .here hd
  | step hrun hprog _ ih =>
    exact .step hrun (arm64ExclMonReady_of_noLlscStore (hnoLlsc _ (.refl _) hrun)) hprog
      fun s' hs' => ih s' hs' (fun u hu => hnoLlsc u (.step hs' hu))

/-- Core `MonStepReachesTrace prog` → `ReachesRawCore` lifting rule exposing `HwMonRel` on `fPre`. -/
theorem reachesRaw_prog_of_stepReaches_frag_hw {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {fPre : MachineFrag} {done : Bool → State → Prop} {fPost : Bool → State → MachineFrag}
    {post : BitVec 64 → Iris.UPred WorldUR}
    [hPreNeut : FragOomNeutral fPre]
    [hPostNeut : ∀ mon' s', FragOomNeutral (fPost mon' s')]
    (hstepReaches : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = pc →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      arm64LinuxCpuView.stateInv s →
      MachineRelPropCore arm64LinuxCpuView s fPre →
      ExclMonOptRel mon fPre.exclMon →
      HwMonRel arm64LinuxCpuView s fPre.hwMon →
      MonStepReachesTrace prog (fun mon' s' _ =>
        done mon' s' ∧
        s'.status = .Running ∧
        UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
        SigStateInvCore s'.os ∧
        arm64LinuxCpuView.stateInv s' ∧
        (∀ fFrame : MachineFrag,
          MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame) →
          MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame)) ∧
        (∀ fFrame : MachineFrag,
          ExclMonOptRel mon (fPre.exclMon • fFrame.exclMon) →
          ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame.exclMon)) ∧
        (∀ fFrame : MachineFrag,
          HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame.hwMon) →
          HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame.hwMon))) mon s [])
    (hpost : ∀ mon' s', done mon' s' → ownFrag (fPost mon' s') ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc (ownFrag fPre) post := by
  let K : Iris.UPred WorldUR :=
    iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawProg prog hstep onExit pc')
  change iprop(ownFrag fPre ∗ K) ⊢ ExecAtRawProg prog hstep onExit pc
  unfold ExecAtRawProg ExecAtRawCore
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop(((ownFrag fPre ∗ K) ∗ ⌜(arm64MachineWithProg prog).statusOf s = .Running ∧
          (arm64ModelArchProg prog hstep).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHMonCore (arm64ModelArchProg prog hstep).view RegWidth box.val horizon tr mon s) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPure, wSIST, hdw, hPKPure, hSIST⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc, hlast⟩
    rcases hPK with ⟨wPre, wK, hdwPK, hPre, hK⟩
    rcases hSIST with ⟨wSI, wST, hdwSIST, hSI, hST⟩
    have hord_all : ((wPre • wK) • (wSI • wST)) ≼ₒ{0} w := by
      have h1 : (wPre • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure)).trans hdw1)
      exact (Iris.ORA.op_monoN_ord h1 hdwSIST).trans hdw
    have hv_all : ✓{0} ((wPre • wK) • (wSI • wST)) := Iris.ORA.validN_of_ordN hord_all hv0
    obtain ⟨rPre, hrPre⟩ := Iris.OrdIncN.ordN_incN hPre
    have hwPre_eq : wPre = machineFragWorld fPre ⊙ rPre := Iris.OFE.Discrete.discrete_0 hrPre
    obtain ⟨rSI, hrSI⟩ := Iris.OrdIncN.ordN_incN hSI
    have hwSI_eq : wSI = (authStateMonCore arm64LinuxCpuView mon s, Iris.UORA.unit) • rSI :=
      Iris.OFE.Discrete.discrete_0 hrSI
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon tr) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    have hv_mK : ✓{0} (authStateMonCore arm64LinuxCpuView mon s ⊙ ((◯V fPre) ⊙ wK.1)) := by
      have hm : ✓{0} ((wPre.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wST.1)) := hv_all.1
      rw [hwPre_eq, hwSI_eq] at hm
      have hm' : ✓{0} ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙ ((authStateMonCore arm64LinuxCpuView mon s ⊙ rSI.1) ⊙ wST.1)) := hm
      have hperm : ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙ ((authStateMonCore arm64LinuxCpuView mon s ⊙ rSI.1) ⊙ wST.1)) =
          (authStateMonCore arm64LinuxCpuView mon s ⊙ ((◯V fPre) ⊙ wK.1)) ⊙ (rPre.1 ⊙ rSI.1 ⊙ wST.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hm')
    obtain ⟨fTot, hfTot_eq, hva, hsig, hinv, hrelTot, hmonTot, hhwTot⟩ :=
      machine_view_validN_decompose (allowOom := false) (mon := mon) hv_mK
    have hv_mKonly : ✓{0} (authStateMonCore arm64LinuxCpuView mon s ⊙ wK.1) := by
      have hperm : (authStateMonCore arm64LinuxCpuView mon s ⊙ ((◯V fPre) ⊙ wK.1)) =
          (authStateMonCore arm64LinuxCpuView mon s ⊙ wK.1) ⊙ (◯V fPre) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hv_mK)
    obtain ⟨fFrame, hwK_m_eq, _, _, _, _, _, _⟩ :=
      machine_view_validN_decompose (allowOom := false) (mon := mon) hv_mKonly
    have hfTot_decomp : fTot = fPre ⊙ fFrame := by
      rw [hwK_m_eq] at hfTot_eq
      injection hfTot_eq with _ hfrag
      exact hfrag.symm
    subst hfTot_decomp
    have hrelPre : MachineRelPropCore arm64LinuxCpuView s fPre :=
      machineRelPropCore_mono arm64LinuxCpuView hrelTot ⟨fFrame, rfl⟩
    have hmonPre : ExclMonOptRel mon fPre.exclMon := exclMonOptRel_mono_left hmonTot
    have hv_stK : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) := by
      have hst : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ wST.2.1)) := hv_all.2.1
      rw [hwST_eq] at hst
      have hst' : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) := hst
      have hperm : ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) =
          (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) ⊙ (wPre.2.1 ⊙ wSI.2.1 ⊙ rST.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst')
    have hvK_g : ✓{0} wK.2.2 :=
      validN_op_right (Iris.ORA.validN_op_left hv_all.2.2)
    have hsr := hstepReaches mon s hrun hpc hva hsig hinv hrelPre hmonPre
      (hwMonRel_mono_left arm64LinuxCpuView hhwTot)
    suffices ∀ mon_cur s_cur effTr (suffix : List State), (tr ++ suffix).getLast? = some s_cur →
        MonStepReachesTrace prog (fun mon' s' _ =>
          done mon' s' ∧ s'.status = .Running ∧
          UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
          SigStateInvCore s'.os ∧
          arm64LinuxCpuView.stateInv s' ∧
          (∀ fFrame' : MachineFrag,
            MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame') →
            MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame')) ∧
          (∀ fFrame' : MachineFrag,
            ExclMonOptRel mon (fPre.exclMon • fFrame'.exclMon) →
            ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame'.exclMon)) ∧
          (∀ fFrame' : MachineFrag,
            HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame'.hwMon) →
            HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame'.hwMon))) mon_cur s_cur effTr →
        SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog)
          (arm64ExclMonReady prog) (arm64ExclMonNext prog)
          onExit (addHorizonMonCore box.val horizon) mon_cur (tr ++ suffix) s_cur by
      have hfin := this mon s [] [] (by simpa using hlast) hsr
      rw [List.append_nil] at hfin
      exact hfin
    intro mon_cur s_cur effTr suffix hlast_cur hsr_cur
    induction hsr_cur generalizing suffix with
    | @step mon_c s_c _ hrun_c hready_c hprog_c _ ih =>
      refine .step hrun_c hready_c hprog_c fun s1 hs1 => ?_
      have h1 := ih s1 hs1 (suffix ++ [s1]) (by rw [← List.append_assoc]; exact getLast?_concat_core _ _)
      rwa [← List.append_assoc] at h1
    | @here mon' s' _ hdone =>
      rcases hdone with ⟨hd, hrun', hva', hsig', hinv', hupd, hmonUpd, hhwUpd⟩
      have hrel' : MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame) := hupd fFrame hrelTot
      have hmon' : ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame.exclMon) := hmonUpd fFrame hmonTot
      have hhw' : HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame.hwMon) := hhwUpd fFrame hhwTot
      let wPostFrag : WorldUR := (◯V (fPost mon' s'), Iris.UORA.unit)
      let wSI' : WorldUR := (authStateMonCore arm64LinuxCpuView mon' s', Iris.UORA.unit)
      let wST' : WorldUR :=
        stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon (tr ++ suffix))
      have hv_m' : ✓{0} ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ wST'.1)) := by
        have hm : ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ wST'.1)) =
            authStateMonCore arm64LinuxCpuView mon' s' ⊙ (◯V (fPost mon' s' ⊙ fFrame)) := by
          rw [hwK_m_eq]
          change (((◯V (fPost mon' s')) ⊙ (◯V fFrame)) ⊙ (authStateMonCore arm64LinuxCpuView mon' s' ⊙ (Iris.UORA.unit : MachineUR))) = _
          rw [uora_unit_right_id, Iris.ORA.comm]
          rfl
        rw [hm]
        exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
          ⟨hva', hsig', hinv', hrel', hmon', hhw'⟩
      have hv_st' : ✓{0} ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := by
        have hst : ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) =
            authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ suffix) ⊙ wK.2.1 := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ wK.2.1) ⊙
            ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
              authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ suffix)) = _
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
        rw [hst]
        exact stopTrace_validN_extend_trace hv_stK
      have hv_g' : ✓{0} ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) := by
        have hg : ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) = wK.2.2 := by
          change ((Iris.UORA.unit : GhostUR) ⊙ wK.2.2) ⊙ ((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) = _
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id]
        rw [hg]; exact hvK_g
      have hv_tot' : ✓{0} ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ wST')) := ⟨hv_m', ⟨hv_st', hv_g'⟩⟩
      have hv_pf : ✓{0} wPostFrag := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_tot')
      have hbupd_post : (iprop(|==> post s'.pc) : Iris.UPred WorldUR) 0 ⟨wPostFrag, hv_pf⟩ :=
        hpost mon' s' hd 0 ⟨wPostFrag, hv_pf⟩ (Iris.ORA.ordN_refl wPostFrag)
      have hv_pf_frame : ✓{0} (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ wST'))) := by
        have hperm : ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ wST')) = (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ wST'))) := by ac_rfl
        exact hperm ▸ hv_tot'
      rcases hbupd_post 0 (wK ⊙ (wSI' ⊙ wST')) (Nat.le_refl 0) hv_pf_frame with ⟨wPost', hv_post'_frame, hPost'⟩
      have hv_kpost'_sist : ✓{0} ((wK ⊙ wPost') ⊙ (wSI' ⊙ wST')) := by
        have hperm : (wPost' ⊙ (wK ⊙ (wSI' ⊙ wST'))) = ((wK ⊙ wPost') ⊙ (wSI' ⊙ wST')) := by ac_rfl
        exact hperm ▸ hv_post'_frame
      have hv_kpost' : ✓{0} (wK ⊙ wPost') := Iris.ORA.validN_op_left hv_kpost'_sist
      have hv_kpost'_u : ✓{0} ((wK ⊙ wPost') ⊙ Iris.UORA.unit) := by
        rwa [uora_unit_right_id]
      have hv_kpost'_full : ✓{0} (((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ (wSI' ⊙ wST')) := by
        rwa [uora_unit_right_id]
      have hv_sist' : ✓{0} (wSI' ⊙ wST') := validN_op_right hv_tot'
      have hSIST' : StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ suffix) mon' s' 0
          ⟨wSI' ⊙ wST', hv_sist'⟩ :=
        ⟨wSI', wST', .rfl, Iris.ORA.ordN_refl wSI', Iris.ORA.ordN_refl wST'⟩
      have hbupd_final :
          (iprop(|==> ⌜SafeRunTraceMonCore (fun u => u.status) (fun u => u.os) (Step prog)
            (arm64ExclMonReady prog) (arm64ExclMonNext prog)
            onExit (addHorizonMonCore box.val horizon) mon' (tr ++ suffix) s'⌝) : Iris.UPred WorldUR)
            0 ⟨((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ (wSI' ⊙ wST'), hv_kpost'_full⟩ := by
        have hK1 : ExecAtRawProg prog hstep onExit s'.pc 0 ⟨wK ⊙ wPost', hv_kpost'⟩ :=
          hK _ ⟨s'.pc, rfl⟩ 0 wPost' (Nat.le_refl 0) hv_kpost' hPost'
        exact hK1.1 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr ++ suffix, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
          0 Iris.UORA.unit (Nat.le_refl 0) hv_kpost'_u
          ⟨hrun', rfl, hlast_cur⟩ 0 (wSI' ⊙ wST') (Nat.le_refl 0) hv_kpost'_full hSIST'
      exact bupd_pure_elim_core 0 ⟨_, hv_kpost'_full⟩ hbupd_final
  · -- OOM conjunct (`ExecAtOomRawCore`) lifting `hupd` via `machineRelPropOomCore_of_strict_upd`
    unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
      Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop((((ownFrag fPre ∗ K) ∗ ⌜(arm64MachineWithProg prog).statusOf s = .Running ∧
          (arm64ModelArchProg prog hstep).statePc s = pc⌝) ∗
          StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s) ∗
          (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val))) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPSI, wSTDm, hdw, hPKPSI, hSTDm⟩
    rcases hSTDm with ⟨wST, wDm, hdwSTDm, hST, hDm⟩
    rcases hPKPSI with ⟨wPKPure, wSI, hdwSI, hPKPure, hSI⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc⟩
    rcases hPK with ⟨wPre, wK, hdwPK, hPre, hK⟩
    have hord_all : ((wPre • wK) • (wSI • (wST • wDm))) ≼ₒ{0} w := by
      have h1 : (wPre • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure)).trans hdw1)
      have h2 : ((wPre • wK) • wSI) ≼ₒ{0} wPKPSI :=
        (Iris.ORA.op_monoN_ord h1 (Iris.ORA.ordN_refl wSI)).trans hdwSI
      have h3 : (((wPre • wK) • wSI) • (wST • wDm)) ≼ₒ{0} w :=
        (Iris.ORA.op_monoN_ord h2 hdwSTDm).trans hdw
      have heq : ((wPre • wK) • (wSI • (wST • wDm))) = (((wPre • wK) • wSI) • (wST • wDm)) := by ac_rfl
      rw [heq]; exact h3
    have hv_all : ✓{0} ((wPre • wK) • (wSI • (wST • wDm))) := Iris.ORA.validN_of_ordN hord_all hv0
    obtain ⟨rPre, hrPre⟩ := Iris.OrdIncN.ordN_incN hPre
    have hwPre_eq : wPre = machineFragWorld fPre ⊙ rPre := Iris.OFE.Discrete.discrete_0 hrPre
    obtain ⟨rSI, hrSI⟩ := Iris.OrdIncN.ordN_incN hSI
    have hwSI_eq : wSI = ((authStateOomMonCore arm64LinuxCpuView true mon s, Iris.UORA.unit) : WorldUR) • rSI :=
      Iris.OFE.Discrete.discrete_0 hrSI
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox.val dmBox.val) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    obtain ⟨rDm, hrDm⟩ := Iris.OrdIncN.ordN_incN hDm
    have hwDm_eq : wDm = (◯V (fragDataMemCore dmBox.val : MachineFrag), Iris.UORA.unit) • rDm :=
      Iris.OFE.Discrete.discrete_0 hrDm
    have hv_mK : ✓{0} (authStateOomMonCore arm64LinuxCpuView true mon s ⊙
        ((◯V fPre) ⊙ (wK.1 ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag))))) := by
      have hm : ✓{0} ((wPre.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ (wST.1 ⊙ wDm.1))) := hv_all.1
      rw [hwPre_eq, hwSI_eq, hwDm_eq] at hm
      have hm' : ✓{0} ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙
          ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙
            (wST.1 ⊙ ((◯V (fragDataMemCore dmBox.val : MachineFrag)) ⊙ rDm.1)))) := hm
      have hperm : ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙
            ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙
              (wST.1 ⊙ ((◯V (fragDataMemCore dmBox.val : MachineFrag)) ⊙ rDm.1)))) =
          (authStateOomMonCore arm64LinuxCpuView true mon s ⊙
            ((◯V fPre) ⊙ (wK.1 ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag))))) ⊙
          (rPre.1 ⊙ rSI.1 ⊙ wST.1 ⊙ rDm.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hm')
    obtain ⟨fTot, hfTot_eq, hva, hsig, hinv, hrelTot, hmonTot, hhwTot⟩ :=
      machine_view_validN_decompose (allowOom := true) (mon := mon) hv_mK
    have hv_mKonly : ✓{0} (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ wK.1) := by
      have hperm : (authStateOomMonCore arm64LinuxCpuView true mon s ⊙
            ((◯V fPre) ⊙ (wK.1 ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag))))) =
          (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ wK.1) ⊙
            ((◯V fPre) ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag))) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hv_mK)
    obtain ⟨fFrameK, hwK_m_eq, _, _, _, _, _, _⟩ :=
      machine_view_validN_decompose (allowOom := true) (mon := mon) hv_mKonly
    let fFrame : MachineFrag := fFrameK ⊙ fragDataMemCore dmBox.val
    have hfTot_decomp : fTot = fPre ⊙ fFrame := by
      rw [hwK_m_eq] at hfTot_eq
      injection hfTot_eq with _ hfrag
      exact hfrag.symm
    subst hfTot_decomp
    have hrelPre : MachineRelPropCore arm64LinuxCpuView s fPre := by
      have h := machineRelPropOomCore_stripOom arm64LinuxCpuView
        (machineRelPropOomCore_mono arm64LinuxCpuView hrelTot ⟨fFrame, rfl⟩)
      rwa [stripOom_of_neutral] at h
    have hmonPre : ExclMonOptRel mon fPre.exclMon := exclMonOptRel_mono_left hmonTot
    have hv_stK : ✓{0} (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1) := by
      have hst : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (wST.2.1 ⊙ wDm.2.1))) := hv_all.2.1
      rw [hwST_eq] at hst
      have hst' : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ rST.2.1) ⊙ wDm.2.1))) := hst
      have hperm : ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ ((authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ rST.2.1) ⊙ wDm.2.1))) =
          (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1) ⊙ (wPre.2.1 ⊙ wSI.2.1 ⊙ rST.2.1 ⊙ wDm.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst')
    have hvK_g : ✓{0} wK.2.2 :=
      validN_op_right (Iris.ORA.validN_op_left hv_all.2.2)
    have hsr := hstepReaches mon s hrun hpc hva hsig hinv hrelPre hmonPre
      (hwMonRel_mono_left arm64LinuxCpuView hhwTot)
    suffices ∀ mon_cur s_cur effTr,
        MonStepReachesTrace prog (fun mon' s' _ =>
          done mon' s' ∧ s'.status = .Running ∧
          UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
          SigStateInvCore s'.os ∧
          arm64LinuxCpuView.stateInv s' ∧
          (∀ fFrame' : MachineFrag,
            MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame') →
            MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame')) ∧
          (∀ fFrame' : MachineFrag,
            ExclMonOptRel mon (fPre.exclMon • fFrame'.exclMon) →
            ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame'.exclMon)) ∧
          (∀ fFrame' : MachineFrag,
            HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame'.hwMon) →
            HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame'.hwMon))) mon_cur s_cur effTr →
        SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog)
          (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit oomBox.val
          (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon_cur s_cur by
      exact this mon s [] hsr
    intro mon_cur s_cur effTr hsr_cur
    induction hsr_cur with
    | @step mon_c s_c _ hrun_c hready_c hprog_c _ ih =>
      exact .step hrun_c hready_c hprog_c fun s1 hs1 => ih s1 hs1
    | @here mon' s' _ hdone =>
      rcases hdone with ⟨hd, hrun', hva', hsig', hinv', hupd, hmonUpd, hhwUpd⟩
      have hperm : ∀ a : BitVec 64, s.mem.perm a = none → s'.mem.perm a = none := by
        intro a hnone
        by_cases hlt : a.toNat < arm64LinuxCpuView.vaCfg.vaLimit
        · have hrel_brk : MachineRelPropCore arm64LinuxCpuView s
              (fPre • fragBrkUnmapped a.toNat (a.toNat + 1)) := by
            rw [Iris.ORA.comm]
            rw [machineRelPropCore_iff_linux] at hrelPre ⊢
            rcases hrelPre with ⟨hr, htp, hex, hic, hd_, hc_, ha_, hbk, hp_, hfd, hfc, hsi_, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom, hmp⟩
            refine ⟨hr, htp, hex, hic, hd_, hc_, ha_, hbk,
              by show 0 + fPre.physBudget.val ≤ _; rw [hPreNeut.physBudget_eq]; exact Nat.zero_le _,
              fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfd,
              by show 0 + (toLinuxCore fPre).os.fdCredit.val ≤ _; exact Nat.zero_add _ ▸ hfc,
              hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, hoom, hmp⟩
            change VaSlotsRelCore arm64LinuxCpuView.vaCfg s.mem ((fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots • fPre.vaSlots)
            rw [hPreNeut.vaSlots_eq, Iris.ORA.comm,
              show ({} : VaAccount) • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots =
                (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots from Iris.UORA.unit_left_id]
            exact ⟨fun g => by cases g <;> exact ⟨rfl, fun _ _ => rfl⟩, Nat.le_succ _, Nat.succ_le_of_lt hlt, fun x hx1 hx2 => by
              have hx : x = a := BitVec.eq_of_toNat_eq (by omega)
              rwa [hx]⟩
          have hrel_brk' := hupd (fragBrkUnmapped a.toNat (a.toNat + 1)) hrel_brk
          rw [machineRelPropCore_iff_linux] at hrel_brk'
          have hva_brk' := hrel_brk'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          change VaSlotsRelCore arm64LinuxCpuView.vaCfg s'.mem ((fPost mon' s').vaSlots • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots) at hva_brk'
          rw [(hPostNeut mon' s').vaSlots_eq,
            show ({} : VaAccount) • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots =
              (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots from Iris.UORA.unit_left_id] at hva_brk'
          exact hva_brk'.2.2.2 a (Nat.le_refl _) (Nat.lt_succ_self _)
        · cases hp' : s'.mem.perm a with
          | none => rfl
          | some p =>
            have hm : (s'.mem.perm a).mapped = true := by rw [hp']; rfl
            exact absurd (hva' a hm) hlt
      have hrel' : MachineRelPropOomCore arm64LinuxCpuView true s' (fPost mon' s' • fFrame) :=
        machineRelPropOomCore_of_strict_upd arm64LinuxCpuView
          hPreNeut.physBudget_eq hPreNeut.vaSlots_eq hPreNeut.oomMode_eq
          (hPostNeut mon' s').vaSlots_eq (hPostNeut mon' s').oomMode_eq
          hperm hupd hrelTot
      have hmon' : ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame.exclMon) := hmonUpd fFrame hmonTot
      have hhw' : HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame.hwMon) := hhwUpd fFrame hhwTot
      let wPostFrag : WorldUR := (◯V (fPost mon' s'), Iris.UORA.unit)
      let wSI' : WorldUR := (authStateOomMonCore arm64LinuxCpuView true mon' s', Iris.UORA.unit)
      let wST' : WorldUR :=
        stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceOomMonCore oomBox.val dmBox.val)
      let wDmFrag : WorldUR := (◯V (fragDataMemCore dmBox.val : MachineFrag), Iris.UORA.unit)
      have hv_m' : ✓{0} ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ (wST'.1 ⊙ wDmFrag.1))) := by
        have hm : ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ (wST'.1 ⊙ wDmFrag.1))) =
            authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (◯V (fPost mon' s' ⊙ fFrame)) := by
          rw [hwK_m_eq]
          change (((◯V (fPost mon' s')) ⊙ (◯V fFrameK)) ⊙
            (authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙
              ((Iris.UORA.unit : MachineUR) ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag))))) = _
          rw [Iris.UORA.unit_left_id]
          have h1 : (((◯V (fPost mon' s')) ⊙ (◯V fFrameK)) ⊙
              (authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag)))) =
            authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙
              ((◯V (fPost mon' s')) ⊙ ((◯V fFrameK) ⊙ (◯V (fragDataMemCore dmBox.val : MachineFrag)))) := by ac_rfl
          rw [h1]; rfl
        rw [hm]
        exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
          ⟨hva', hsig', hinv', hrel', hmon', hhw'⟩
      have hv_st' : ✓{0} ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ (wST'.2.1 ⊙ wDmFrag.2.1))) := by
        have hst : ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ (wST'.2.1 ⊙ wDmFrag.2.1))) =
            authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙ wK.2.1 := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ wK.2.1) ⊙
            ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
              (authStopTraceOomMonCore (DivW := RegWidth) oomBox.val dmBox.val ⊙
                (Iris.UORA.unit : StopTraceURCore State RegWidth))) = _
          rw [Iris.UORA.unit_left_id, uora_unit_right_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
        rw [hst]
        exact hv_stK
      have hv_g' : ✓{0} ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ (wST'.2.2 ⊙ wDmFrag.2.2))) := by
        have hg : ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ (wST'.2.2 ⊙ wDmFrag.2.2))) = wK.2.2 := by
          change ((Iris.UORA.unit : GhostUR) ⊙ wK.2.2) ⊙
            ((Iris.UORA.unit : GhostUR) ⊙ ((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR))) = _
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id]
        rw [hg]; exact hvK_g
      have hv_tot' : ✓{0} ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) := ⟨hv_m', ⟨hv_st', hv_g'⟩⟩
      have hv_pf : ✓{0} wPostFrag := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_tot')
      have hbupd_post : (iprop(|==> post s'.pc) : Iris.UPred WorldUR) 0 ⟨wPostFrag, hv_pf⟩ :=
        hpost mon' s' hd 0 ⟨wPostFrag, hv_pf⟩ (Iris.ORA.ordN_refl wPostFrag)
      have hv_pf_frame : ✓{0} (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag)))) := by
        have hperm : ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) =
            (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag)))) := by ac_rfl
        exact hperm ▸ hv_tot'
      rcases hbupd_post 0 (wK ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) (Nat.le_refl 0) hv_pf_frame with ⟨wPost', hv_post'_frame, hPost'⟩
      have hv_kpost'_sist : ✓{0} ((wK ⊙ wPost') ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) := by
        have hperm : (wPost' ⊙ (wK ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag)))) =
            ((wK ⊙ wPost') ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) := by ac_rfl
        exact hperm ▸ hv_post'_frame
      have hv_kpost' : ✓{0} (wK ⊙ wPost') := Iris.ORA.validN_op_left hv_kpost'_sist
      have hv_kpost'_u : ✓{0} ((wK ⊙ wPost') ⊙ Iris.UORA.unit) := by
        rwa [uora_unit_right_id]
      have hv_kpost'_si : ✓{0} (((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ wSI') := by
        rw [uora_unit_right_id]
        have hperm : ((wK ⊙ wPost') ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) =
            ((wK ⊙ wPost') ⊙ wSI') ⊙ (wST' ⊙ wDmFrag) := by ac_rfl
        exact Iris.ORA.validN_op_left (hperm ▸ hv_kpost'_sist)
      have hv_kpost'_full : ✓{0} ((((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ wSI') ⊙ (wST' ⊙ wDmFrag)) := by
        rw [uora_unit_right_id]
        have hperm : ((wK ⊙ wPost') ⊙ (wSI' ⊙ (wST' ⊙ wDmFrag))) =
            ((wK ⊙ wPost') ⊙ wSI') ⊙ (wST' ⊙ wDmFrag) := by ac_rfl
        exact hperm ▸ hv_kpost'_sist
      have hSI' : StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon' s' 0
          ⟨wSI', Iris.ORA.validN_op_left (validN_op_right hv_tot')⟩ :=
        Iris.ORA.ordN_refl wSI'
      have hSTDm' :
          iprop(StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) 0
          ⟨wST' ⊙ wDmFrag, validN_op_right (validN_op_right hv_tot')⟩ :=
        ⟨wST', wDmFrag, Iris.ORA.ordN_refl _, Iris.ORA.ordN_refl wST', Iris.ORA.ordN_refl wDmFrag⟩
      have hbupd_final :
          (iprop(|==> ⌜SafeRunOomInvOrMonCore (fun u => u.status) (fun u => u.os) (Step prog)
            (arm64ExclMonReady prog) (arm64ExclMonNext prog)
            onExit oomBox.val (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon' s'⌝) : Iris.UPred WorldUR)
            0 ⟨((((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ wSI') ⊙ (wST' ⊙ wDmFrag)), hv_kpost'_full⟩ := by
        have hK1 : ExecAtRawProg prog hstep onExit s'.pc 0 ⟨wK ⊙ wPost', hv_kpost'⟩ :=
          hK _ ⟨s'.pc, rfl⟩ 0 wPost' (Nat.le_refl 0) hv_kpost' hPost'
        exact hK1.2.1 _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
          0 Iris.UORA.unit (Nat.le_refl 0) hv_kpost'_u ⟨hrun', rfl⟩
          0 wSI' (Nat.le_refl 0) hv_kpost'_si hSI'
          0 (wST' ⊙ wDmFrag) (Nat.le_refl 0) hv_kpost'_full hSTDm'
      exact bupd_pure_elim_core 0 ⟨_, hv_kpost'_full⟩ hbupd_final
  · -- OOM-partial conjunct (`ExecAtOomPartialRawCore`) lifting `hupd` via `machineRelPropOomCore_of_strict_upd`
    unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n ⟨w, hv⟩ hsat
    have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
    have hsat0 :
        iprop(((ownFrag fPre ∗ K) ∗ ⌜(arm64MachineWithProg prog).statusOf s = .Running ∧
          (arm64ModelArchProg prog hstep).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomMonCore (arm64ModelArchProg prog hstep).view RegWidth box.val horizon tr mon s) 0 ⟨w, hv0⟩ :=
      Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wPKPure, wSIST, hdw, hPKPure, hSIST⟩
    rcases hPKPure with ⟨wPK, wPure, hdw1, hPK, hPure⟩
    rcases hPure with ⟨hrun, hpc, hlast⟩
    rcases hPK with ⟨wPre, wK, hdwPK, hPre, hK⟩
    rcases hSIST with ⟨wSI, wST, hdwSIST, hSI, hST⟩
    have hord_all : ((wPre • wK) • (wSI • wST)) ≼ₒ{0} w := by
      have h1 : (wPre • wK) ≼ₒ{0} wPKPure :=
        hdwPK.trans ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left 0 wPK wPure)).trans hdw1)
      exact (Iris.ORA.op_monoN_ord h1 hdwSIST).trans hdw
    have hv_all : ✓{0} ((wPre • wK) • (wSI • wST)) := Iris.ORA.validN_of_ordN hord_all hv0
    obtain ⟨rPre, hrPre⟩ := Iris.OrdIncN.ordN_incN hPre
    have hwPre_eq : wPre = machineFragWorld fPre ⊙ rPre := Iris.OFE.Discrete.discrete_0 hrPre
    obtain ⟨rSI, hrSI⟩ := Iris.OrdIncN.ordN_incN hSI
    have hwSI_eq : wSI = ((authStateOomMonCore arm64LinuxCpuView true mon s, Iris.UORA.unit) : WorldUR) • rSI :=
      Iris.OFE.Discrete.discrete_0 hrSI
    obtain ⟨rST, hrST⟩ := Iris.OrdIncN.ordN_incN hST
    have hwST_eq : wST = stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon tr) • rST :=
      Iris.OFE.Discrete.discrete_0 hrST
    have hv_mK : ✓{0} (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ ((◯V fPre) ⊙ wK.1)) := by
      have hm : ✓{0} ((wPre.1 ⊙ wK.1) ⊙ (wSI.1 ⊙ wST.1)) := hv_all.1
      rw [hwPre_eq, hwSI_eq] at hm
      have hm' : ✓{0} ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙ wST.1)) := hm
      have hperm : ((((◯V fPre) ⊙ rPre.1) ⊙ wK.1) ⊙ ((authStateOomMonCore arm64LinuxCpuView true mon s ⊙ rSI.1) ⊙ wST.1)) =
          (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ ((◯V fPre) ⊙ wK.1)) ⊙ (rPre.1 ⊙ rSI.1 ⊙ wST.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hm')
    obtain ⟨fTot, hfTot_eq, hva, hsig, hinv, hrelTot, hmonTot, hhwTot⟩ :=
      machine_view_validN_decompose (allowOom := true) (mon := mon) hv_mK
    have hv_mKonly : ✓{0} (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ wK.1) := by
      have hperm : (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ ((◯V fPre) ⊙ wK.1)) =
          (authStateOomMonCore arm64LinuxCpuView true mon s ⊙ wK.1) ⊙ (◯V fPre) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hv_mK)
    obtain ⟨fFrame, hwK_m_eq, _, _, _, _, _, _⟩ :=
      machine_view_validN_decompose (allowOom := true) (mon := mon) hv_mKonly
    have hfTot_decomp : fTot = fPre ⊙ fFrame := by
      rw [hwK_m_eq] at hfTot_eq
      injection hfTot_eq with _ hfrag
      exact hfrag.symm
    subst hfTot_decomp
    have hrelPre : MachineRelPropCore arm64LinuxCpuView s fPre := by
      have h := machineRelPropOomCore_stripOom arm64LinuxCpuView
        (machineRelPropOomCore_mono arm64LinuxCpuView hrelTot ⟨fFrame, rfl⟩)
      rwa [stripOom_of_neutral] at h
    have hmonPre : ExclMonOptRel mon fPre.exclMon := exclMonOptRel_mono_left hmonTot
    have hv_stK : ✓{0} (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) := by
      have hst : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ wST.2.1)) := hv_all.2.1
      rw [hwST_eq] at hst
      have hst' : ✓{0} ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) := hst
      have hperm : ((wPre.2.1 ⊙ wK.2.1) ⊙ (wSI.2.1 ⊙ (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ rST.2.1))) =
          (authStopTraceHMonCore (DivW := RegWidth) box.val horizon tr ⊙ wK.2.1) ⊙ (wPre.2.1 ⊙ wSI.2.1 ⊙ rST.2.1) := by ac_rfl
      exact Iris.ORA.validN_op_left (hperm ▸ hst')
    have hvK_g : ✓{0} wK.2.2 :=
      validN_op_right (Iris.ORA.validN_op_left hv_all.2.2)
    have hsr := hstepReaches mon s hrun hpc hva hsig hinv hrelPre hmonPre
      (hwMonRel_mono_left arm64LinuxCpuView hhwTot)
    suffices ∀ mon_cur s_cur effTr,
        MonStepReachesTrace prog (fun mon' s' _ =>
          done mon' s' ∧ s'.status = .Running ∧
          UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
          SigStateInvCore s'.os ∧
          arm64LinuxCpuView.stateInv s' ∧
          (∀ fFrame' : MachineFrag,
            MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame') →
            MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame')) ∧
          (∀ fFrame' : MachineFrag,
            ExclMonOptRel mon (fPre.exclMon • fFrame'.exclMon) →
            ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame'.exclMon)) ∧
          (∀ fFrame' : MachineFrag,
            HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame'.hwMon) →
            HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame'.hwMon))) mon_cur s_cur effTr →
        ∀ suffix : List State, (tr ++ suffix).getLast? = some s_cur →
        SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog)
          (arm64ExclMonReady prog) (arm64ExclMonNext prog)
          onExit (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog)
            (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit box.val) horizon) mon_cur (tr ++ suffix) s_cur by
      have hfin := this mon s [] hsr [] (by rw [List.append_nil]; exact hlast)
      rwa [List.append_nil] at hfin
    intro mon_cur s_cur effTr hsr_cur
    induction hsr_cur with
    | @step mon_c s_c _ hrun_c hready_c hprog_c _ ih =>
      intro suffix _
      refine .step hrun_c hready_c hprog_c fun s1 hs1 => ?_
      have h1 := ih s1 hs1 (suffix ++ [s1]) (by rw [← List.append_assoc]; exact getLast?_concat_core _ _)
      rwa [← List.append_assoc] at h1
    | @here mon' s' _ hdone =>
      intro suffix hlast_cur
      rcases hdone with ⟨hd, hrun', hva', hsig', hinv', hupd, hmonUpd, hhwUpd⟩
      have hperm : ∀ a : BitVec 64, s.mem.perm a = none → s'.mem.perm a = none := by
        intro a hnone
        by_cases hlt : a.toNat < arm64LinuxCpuView.vaCfg.vaLimit
        · have hrel_brk : MachineRelPropCore arm64LinuxCpuView s
              (fPre • fragBrkUnmapped a.toNat (a.toNat + 1)) := by
            rw [Iris.ORA.comm]
            rw [machineRelPropCore_iff_linux] at hrelPre ⊢
            rcases hrelPre with ⟨hr, htp, hex, hic, hd_, hc_, ha_, hbk, hp_, hfd, hfc, hsi_, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom, hmp⟩
            refine ⟨hr, htp, hex, hic, hd_, hc_, ha_, hbk,
              by show 0 + fPre.physBudget.val ≤ _; rw [hPreNeut.physBudget_eq]; exact Nat.zero_le _,
              fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfd,
              by show 0 + (toLinuxCore fPre).os.fdCredit.val ≤ _; exact Nat.zero_add _ ▸ hfc,
              hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, hoom, hmp⟩
            change VaSlotsRelCore arm64LinuxCpuView.vaCfg s.mem ((fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots • fPre.vaSlots)
            rw [hPreNeut.vaSlots_eq, Iris.ORA.comm,
              show ({} : VaAccount) • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots =
                (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots from Iris.UORA.unit_left_id]
            exact ⟨fun g => by cases g <;> exact ⟨rfl, fun _ _ => rfl⟩, Nat.le_succ _, Nat.succ_le_of_lt hlt, fun x hx1 hx2 => by
              have hx : x = a := BitVec.eq_of_toNat_eq (by omega)
              rwa [hx]⟩
          have hrel_brk' := hupd (fragBrkUnmapped a.toNat (a.toNat + 1)) hrel_brk
          rw [machineRelPropCore_iff_linux] at hrel_brk'
          have hva_brk' := hrel_brk'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          change VaSlotsRelCore arm64LinuxCpuView.vaCfg s'.mem ((fPost mon' s').vaSlots • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots) at hva_brk'
          rw [(hPostNeut mon' s').vaSlots_eq,
            show ({} : VaAccount) • (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots =
              (fragBrkUnmapped a.toNat (a.toNat + 1)).vaSlots from Iris.UORA.unit_left_id] at hva_brk'
          exact hva_brk'.2.2.2 a (Nat.le_refl _) (Nat.lt_succ_self _)
        · cases hp' : s'.mem.perm a with
          | none => rfl
          | some p =>
            have hm : (s'.mem.perm a).mapped = true := by rw [hp']; rfl
            exact absurd (hva' a hm) hlt
      have hrel' : MachineRelPropOomCore arm64LinuxCpuView true s' (fPost mon' s' • fFrame) :=
        machineRelPropOomCore_of_strict_upd arm64LinuxCpuView
          hPreNeut.physBudget_eq hPreNeut.vaSlots_eq hPreNeut.oomMode_eq
          (hPostNeut mon' s').vaSlots_eq (hPostNeut mon' s').oomMode_eq hperm hupd hrelTot
      have hmon' : ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame.exclMon) := hmonUpd fFrame hmonTot
      have hhw' : HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame.hwMon) := hhwUpd fFrame hhwTot
      let wPostFrag : WorldUR := (◯V (fPost mon' s'), Iris.UORA.unit)
      let wSI' : WorldUR := (authStateOomMonCore arm64LinuxCpuView true mon' s', Iris.UORA.unit)
      let wST' : WorldUR :=
        stopTraceWorldCore arm64LinuxCpuView RegWidth (authStopTraceHMonCore box.val horizon (tr ++ suffix))
      have hv_m' : ✓{0} ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ wST'.1)) := by
        have hm : ((wPostFrag.1 ⊙ wK.1) ⊙ (wSI'.1 ⊙ wST'.1)) =
            authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (◯V (fPost mon' s' ⊙ fFrame)) := by
          rw [hwK_m_eq]
          change (((◯V (fPost mon' s')) ⊙ (◯V fFrame)) ⊙ (authStateOomMonCore arm64LinuxCpuView true mon' s' ⊙ (Iris.UORA.unit : MachineUR))) = _
          rw [uora_unit_right_id, Iris.ORA.comm]
          rfl
        rw [hm]
        exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
          ⟨hva', hsig', hinv', hrel', hmon', hhw'⟩
      have hv_st' : ✓{0} ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) := by
        have hst : ((wPostFrag.2.1 ⊙ wK.2.1) ⊙ (wSI'.2.1 ⊙ wST'.2.1)) =
            authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ suffix) ⊙ wK.2.1 := by
          change ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙ wK.2.1) ⊙
            ((Iris.UORA.unit : StopTraceURCore State RegWidth) ⊙
              authStopTraceHMonCore (DivW := RegWidth) box.val horizon (tr ++ suffix)) = _
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
        rw [hst]
        exact stopTrace_validN_extend_trace hv_stK
      have hv_g' : ✓{0} ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) := by
        have hg : ((wPostFrag.2.2 ⊙ wK.2.2) ⊙ (wSI'.2.2 ⊙ wST'.2.2)) = wK.2.2 := by
          change ((Iris.UORA.unit : GhostUR) ⊙ wK.2.2) ⊙ ((Iris.UORA.unit : GhostUR) ⊙ (Iris.UORA.unit : GhostUR)) = _
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, uora_unit_right_id]
        rw [hg]; exact hvK_g
      have hv_tot' : ✓{0} ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ wST')) := ⟨hv_m', ⟨hv_st', hv_g'⟩⟩
      have hv_pf : ✓{0} wPostFrag := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_tot')
      have hbupd_post : (iprop(|==> post s'.pc) : Iris.UPred WorldUR) 0 ⟨wPostFrag, hv_pf⟩ :=
        hpost mon' s' hd 0 ⟨wPostFrag, hv_pf⟩ (Iris.ORA.ordN_refl wPostFrag)
      have hv_pf_frame : ✓{0} (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ wST'))) := by
        have hperm : ((wPostFrag ⊙ wK) ⊙ (wSI' ⊙ wST')) = (wPostFrag ⊙ (wK ⊙ (wSI' ⊙ wST'))) := by ac_rfl
        exact hperm ▸ hv_tot'
      rcases hbupd_post 0 (wK ⊙ (wSI' ⊙ wST')) (Nat.le_refl 0) hv_pf_frame with ⟨wPost', hv_post'_frame, hPost'⟩
      have hv_kpost'_sist : ✓{0} ((wK ⊙ wPost') ⊙ (wSI' ⊙ wST')) := by
        have hperm : (wPost' ⊙ (wK ⊙ (wSI' ⊙ wST'))) = ((wK ⊙ wPost') ⊙ (wSI' ⊙ wST')) := by ac_rfl
        exact hperm ▸ hv_post'_frame
      have hv_kpost' : ✓{0} (wK ⊙ wPost') := Iris.ORA.validN_op_left hv_kpost'_sist
      have hv_kpost'_u : ✓{0} ((wK ⊙ wPost') ⊙ Iris.UORA.unit) := by
        rwa [uora_unit_right_id]
      have hv_kpost'_full : ✓{0} (((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ (wSI' ⊙ wST')) := by
        rwa [uora_unit_right_id]
      have hv_sist' : ✓{0} (wSI' ⊙ wST') := validN_op_right hv_tot'
      have hSIST' : StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon (tr ++ suffix) mon' s' 0
          ⟨wSI' ⊙ wST', hv_sist'⟩ :=
        ⟨wSI', wST', .rfl, Iris.ORA.ordN_refl wSI', Iris.ORA.ordN_refl wST'⟩
      have hbupd_final :
          (iprop(|==> ⌜SafeRunTraceOomMonCore (fun u => u.status) (fun u => u.os) (Step prog)
            (arm64ExclMonReady prog) (arm64ExclMonNext prog)
            onExit (addHorizonMonCore (oomRelaxStopMonCore (fun u => u.status) (fun u => u.os) (Step prog)
              (arm64ExclMonReady prog) (arm64ExclMonNext prog) onExit box.val) horizon) mon' (tr ++ suffix) s'⌝) : Iris.UPred WorldUR)
            0 ⟨((wK ⊙ wPost') ⊙ Iris.UORA.unit) ⊙ (wSI' ⊙ wST'), hv_kpost'_full⟩ := by
        have hK1 : ExecAtRawProg prog hstep onExit s'.pc 0 ⟨wK ⊙ wPost', hv_kpost'⟩ :=
          hK _ ⟨s'.pc, rfl⟩ 0 wPost' (Nat.le_refl 0) hv_kpost' hPost'
        exact hK1.2.2 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr ++ suffix, rfl⟩ _ ⟨mon', rfl⟩ _ ⟨s', rfl⟩
          0 Iris.UORA.unit (Nat.le_refl 0) hv_kpost'_u
          ⟨hrun', rfl, hlast_cur⟩ 0 (wSI' ⊙ wST') (Nat.le_refl 0) hv_kpost'_full hSIST'
      exact bupd_pure_elim_core 0 ⟨_, hv_kpost'_full⟩ hbupd_final

/-! ## 4. Concrete Range-Footprint Helpers for `StepReaches prog` Bridges -/

/-- `MachineFrag` for a list of executable code ranges (`codeAt`). -/
@[expose] def fragCodeRanges : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (addr, bs) :: rest => fragCodeAt addr bs ⊙ fragCodeRanges rest

/-- `MachineFrag` for a list of read-only/fractional data ranges (`ptsTo`). -/
@[expose] def fragRoRanges : List (BitVec 64 × Dfrac × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (addr, dq, bs) :: rest => fragPtsTo addr (CoreGeneric.dfracToIris dq) bs ⊙ fragRoRanges rest

/-- `MachineFrag` for a list of exclusive writable data ranges (`ptsTo .full`). -/
@[expose] def fragRwRanges : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (addr, bs) :: rest => fragPtsTo addr (.own 1) bs ⊙ fragRwRanges rest

/-- `MachineFrag` for a list of newly-frozen RX code + discarded-read ranges. -/
@[expose] def fragFrozenCodeRanges : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (addr, bs) :: rest => (fragCodeAt addr bs ⊙ fragPtsTo addr .discard bs) ⊙ fragFrozenCodeRanges rest

private instance instFragOomNeutral_fragCodeRanges :
    ∀ l, FragOomNeutral (fragCodeRanges l)
  | [] => instFragOomNeutral_unit
  | (addr, bs) :: rest =>
    letI := instFragOomNeutral_fragCodeRanges rest
    instFragOomNeutral_op (fragCodeAt addr bs) (fragCodeRanges rest)

private instance instFragOomNeutral_fragRoRanges :
    ∀ l, FragOomNeutral (fragRoRanges l)
  | [] => instFragOomNeutral_unit
  | (addr, dq, bs) :: rest =>
    letI := instFragOomNeutral_fragRoRanges rest
    instFragOomNeutral_op (fragPtsTo addr (CoreGeneric.dfracToIris dq) bs) (fragRoRanges rest)

private instance instFragOomNeutral_fragRwRanges :
    ∀ l, FragOomNeutral (fragRwRanges l)
  | [] => instFragOomNeutral_unit
  | (addr, bs) :: rest =>
    letI := instFragOomNeutral_fragRwRanges rest
    instFragOomNeutral_op (fragPtsTo addr (.own 1) bs) (fragRwRanges rest)

private instance instFragOomNeutral_fragFrozenCodeRanges :
    ∀ l, FragOomNeutral (fragFrozenCodeRanges l)
  | [] => instFragOomNeutral_unit
  | (addr, bs) :: rest =>
    letI := instFragOomNeutral_fragFrozenCodeRanges rest
    instFragOomNeutral_op (fragCodeAt addr bs ⊙ fragPtsTo addr .discard bs) (fragFrozenCodeRanges rest)

/-- Address `a` lies inside one of the ranges in `rws`. -/
@[expose] def inByteRangesRaw (rws : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) : Prop :=
  ∃ r ∈ rws, (a - r.1).toNat < r.2.length

/-- Every code slice in `codes` matches executable memory `m`. -/
@[expose] def memMatchesCodeRangesRaw (m : Memory) (codes : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ r ∈ codes, ∀ i (hi : i < r.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.perm a = some Perm.rx ∧ m.isLazyFree a = false ∧ m.read8 a = r.2[i]

/-- Every code slice in `codes` has a coherent (`.synced`) instruction cache in `ic`. -/
@[expose] def icacheMatchesCodeRangesRaw (ic : BitVec 64 → ICacheState)
    (codes : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ r ∈ codes, ∀ i (_ : i < r.2.length),
    ic (r.1 + BitVec.ofNat 64 i) = .synced

/-- Every data slice in `ros` matches readable memory `m`. -/
@[expose] def memMatchesRoRangesRaw (m : Memory) (ros : List (BitVec 64 × Dfrac × List (BitVec 8))) : Prop :=
  ∀ r ∈ ros, ∀ i (hi : i < r.2.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.isLazyFree a = false ∧ m.read8 a = r.2.2[i] ∧ (m.perm a).r = true

/-- Every writable slice in `rws` matches writable memory `m`. -/
@[expose] def memMatchesRwRangesRaw (m : Memory) (rws : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ r ∈ rws, ∀ i (hi : i < r.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = r.2[i]

private theorem vaPoolRelAtCore_congr_unmapped {cfg : VaSlotConfig} {g : VaGranularity}
    {m m' : Memory} {p : VaPool}
    (hun : ∀ a, m.perm a = none → m'.perm a = none)
    (h : VaPoolRelAtCore cfg g m p) : VaPoolRelAtCore cfg g m' p := by
  rcases h with hemp | ⟨es, obs, slo, ssz, hst, hcnt, hbnd, hunmap, hobs, hbud⟩
  · exact Or.inl hemp
  · exact Or.inr ⟨es, obs, slo, ssz, hst, hcnt, hbnd,
      fun a hlo hhi hs he ho => hun a (hunmap a hlo hhi hs he ho), hobs, hbud⟩

private theorem vaSlotsRelCore_congr_unmapped {cfg : VaSlotConfig} {m m' : Memory} {va : VaAccount}
    (hun : ∀ a, m.perm a = none → m'.perm a = none)
    (h : VaSlotsRelCore cfg m va) : VaSlotsRelCore cfg m' va := by
  unfold VaSlotsRelCore at h ⊢
  cases hbw : va.brkWin with
  | none =>
    rw [hbw] at h; obtain ⟨g, hemp, hrg⟩ := h
    exact ⟨g, hemp, vaPoolRelAtCore_congr_unmapped hun hrg⟩
  | some z =>
    rw [hbw] at h; cases z with
    | invalid => exact False.elim h
    | excl p =>
      rcases p with ⟨⟨lo, hi⟩⟩
      obtain ⟨hemp, hlo, hhi, hunmap⟩ := h
      exact ⟨hemp, hlo, hhi, fun a ha1 ha2 => hun a (hunmap a ha1 ha2)⟩

private theorem fragCodeAt_rel_extract {s : State} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragCodeAt addr bs)) :
    bs.length ≤ 2 ^ 64 ∧
      (∀ i (hi : i < bs.length),
        let a := addr + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i]) ∧
      (∀ i (_ : i < bs.length), s.icache (addr + BitVec.ofNat 64 i) = .synced) := by
  have hle : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hc0 : (fragCodeAt addr bs).codeMem 0#64 = some badAgreeByte := by
      dsimp only [fragCodeAt, fragCodeAtCore]; simp [hgt]
    obtain ⟨b0, hb0, _⟩ := hrel.2.2.2.1 0#64 badAgreeByte hc0
    exact badAgreeByte_not_valid (hb0 ▸ Iris.Agree.toAgree_valid)
  have hmem_ic : ∀ i (hi : i < bs.length),
      let a := addr + BitVec.ofNat 64 i
      (s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i]) ∧
      s.icache a = .synced := fun i hi => by
    let a := addr + BitVec.ofNat 64 i
    have hsub : (a - addr).toNat = i := by
      have : a - addr = BitVec.ofNat 64 i := by dsimp [a]; bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hle)]
    have hlt : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
    have hc : (fragCodeAt addr bs).codeMem a = some (Iris.toAgree ⟨bs[i]⟩) := by
      dsimp only [fragCodeAt, fragCodeAtCore]
      simp only [hle, ↓reduceIte, hlt, ↓reduceDIte]
      have hidx_eq : bs[(a - addr).toNat]'hlt = bs[i]'hi := by congr 1
      rw [hidx_eq]
    obtain ⟨b, hb, hperm, hnlf, hr8⟩ := hrel.2.2.2.1 a _ hc
    have hbeq : bs[i] = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hb)
    have hlin := (machineRelPropCore_iff_linux arm64LinuxCpuView s (fragCodeAt addr bs)).mp hrel
    have hrank : 5 ≤ (s.icache a).rank := hlin.2.2.2.1.1 a _ hc
    have hsync : s.icache a = .synced := by
      cases hs : s.icache a <;> simp [hs, ICacheState.rank] at hrank ⊢
    exact ⟨⟨hperm, hnlf, hr8.trans hbeq.symm⟩, hsync⟩
  exact ⟨hle, fun i hi => (hmem_ic i hi).1, fun i hi => (hmem_ic i hi).2⟩

private theorem mem_readBytes_length (m : Memory) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp [Mem.readBytes, ih]

private theorem mem_readBytes_getElem (m : Memory) (addr : BitVec 64) (n i : Nat) (hi : i < n) :
    (m.readBytes addr n)[i]'(by rw [mem_readBytes_length]; exact hi) = m.read8 (addr + BitVec.ofNat 64 i) := by
  induction n generalizing addr i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [Mem.readBytes]
    | succ j =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1#64) j (by omega)]
      congr 1; bv_omega

private theorem fragPtsTo_rel_extract_raw {s : State} {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragPtsTo addr dq bs)) :
    bs.length ≤ 2 ^ 64 ∧
      ∀ i (hi : i < bs.length),
        let a := addr + BitVec.ofNat 64 i
        s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i] ∧
          match dq with
          | .discard => (s.mem.perm a).r = true
          | .own _ | .ownDiscard _ => s.mem.perm a = some Perm.rw := by
  have hle : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hc0 : (fragPtsTo addr dq bs).dataMem 0#64 =
        some (.inr (.discard, badAgreeByte)) := by
      dsimp only [fragPtsTo, fragPtsToCore]; simp [hgt]
    obtain ⟨_, _, hb0, _⟩ := hrel.2.2.1 0#64 _ hc0
    exact badAgreeByte_not_valid (hb0 ▸ Iris.Agree.toAgree_valid)
  refine ⟨hle, fun i hi => ?_⟩
  let a := addr + BitVec.ofNat 64 i
  have hsub : (a - addr).toNat = i := by
    have : a - addr = BitVec.ofNat 64 i := by dsimp [a]; bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hle)]
  have hlt : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
  have hc : (fragPtsTo addr dq bs).dataMem a =
      some (.inr (dq, Iris.toAgree ⟨bs[i]⟩)) := by
    dsimp only [fragPtsTo, fragPtsToCore]
    simp only [hle, ↓reduceIte, hlt, ↓reduceDIte]
    have hidx_eq : bs[(a - addr).toNat]'hlt = bs[i]'hi := by congr 1
    rw [hidx_eq]
  obtain ⟨_, b, hb, hnlf, hr8, hperm⟩ := hrel.2.2.1 a _ hc
  have hbeq : bs[i] = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hb)
  cases dq <;> exact ⟨hnlf, hr8.trans hbeq.symm, hperm⟩

private theorem fragPtsTo_rel_extract_readable {s : State} {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragPtsTo addr dq bs)) :
    bs.length ≤ 2 ^ 64 ∧
      ∀ i (hi : i < bs.length),
        let a := addr + BitVec.ofNat 64 i
        s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i] ∧ (s.mem.perm a).r = true := by
  obtain ⟨hle, h⟩ := fragPtsTo_rel_extract_raw hrel
  refine ⟨hle, fun i hi => ?_⟩
  obtain ⟨hnlf, hr8, hperm⟩ := h i hi
  refine ⟨hnlf, hr8, ?_⟩
  cases dq with
  | discard => exact hperm
  | own _ | ownDiscard _ =>
    change s.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw at hperm
    rw [hperm]; rfl

private theorem fragCodeRanges_extract {s : State} {codes : List (BitVec 64 × List (BitVec 8))}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragCodeRanges codes)) :
    (∀ r ∈ codes, r.2.length ≤ 2 ^ 64) ∧ memMatchesCodeRangesRaw s.mem codes ∧
      icacheMatchesCodeRangesRaw s.icache codes := by
  induction codes with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd := fragCodeAt_rel_extract (machineRelPropCore_mono arm64LinuxCpuView hrel ⟨fragCodeRanges tl, rfl⟩)
    have htl := ih (machineRelPropCore_mono arm64LinuxCpuView hrel ⟨fragCodeAt addr bs, Iris.ORA.comm⟩)
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.1
      · exact htl.1 r hmem
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.2.1
      · exact htl.2.1 r hmem
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.2.2
      · exact htl.2.2 r hmem

private theorem fragRoRanges_extract {s : State} {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragRoRanges ros)) :
    (∀ r ∈ ros, r.2.2.length ≤ 2 ^ 64) ∧ memMatchesRoRangesRaw s.mem ros := by
  induction ros with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, dq, bs⟩
    have hhd := fragPtsTo_rel_extract_readable
      (machineRelPropCore_mono arm64LinuxCpuView hrel ⟨fragRoRanges tl, rfl⟩)
    have htl := ih (machineRelPropCore_mono arm64LinuxCpuView hrel
      ⟨fragPtsTo addr (CoreGeneric.dfracToIris dq) bs, Iris.ORA.comm⟩)
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.1
      · exact htl.1 r hmem
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.2
      · exact htl.2 r hmem

private theorem fragRwRanges_extract {s : State} {rws : List (BitVec 64 × List (BitVec 8))}
    (hrel : MachineRelPropCore arm64LinuxCpuView s (fragRwRanges rws)) :
    (∀ r ∈ rws, r.2.length ≤ 2 ^ 64) ∧ memMatchesRwRangesRaw s.mem rws := by
  induction rws with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd := fragPtsTo_rel_extract_raw (dq := .own 1)
      (machineRelPropCore_mono arm64LinuxCpuView hrel ⟨fragRwRanges tl, rfl⟩)
    have htl := ih (machineRelPropCore_mono arm64LinuxCpuView hrel
      ⟨fragPtsTo addr (.own 1) bs, Iris.ORA.comm⟩)
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd.1
      · exact htl.1 r hmem
    · rcases List.mem_cons.mp hr with rfl | hmem
      · intro i hi
        obtain ⟨hnlf, hr8, hperm⟩ := hhd.2 i hi
        exact ⟨hperm, hnlf, hr8⟩
      · exact htl.2 r hmem

private theorem fragRwRanges_dataMem_some_of_in {rws : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ r ∈ rws, r.2.length ≤ 2 ^ 64)
    {a : BitVec 64} (hin : inByteRangesRaw rws a)
    {fRest : MachineFrag} (hv : ✓ ((fragRwRanges rws ⊙ fRest).dataMem a)) :
    fRest.dataMem a = none := by
  induction rws generalizing fRest with
  | nil => rcases hin with ⟨_, hm, _⟩; exact nomatch hm
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd_le : bs.length ≤ 2 ^ 64 := hle (addr, bs) (List.mem_cons_self ..)
    have htl_le : ∀ r ∈ tl, r.2.length ≤ 2 ^ 64 := fun r hr => hle r (List.mem_cons_of_mem _ hr)
    rcases hin with ⟨r, hmem, hlt⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · have h1 : (fragPtsTo addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hlt⟩)) := by
        dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hlt, ↓reduceDIte]
      have hcell : ✓ (some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hlt⟩) : DataCellUR) •
          ((fragRwRanges tl).dataMem a • fRest.dataMem a)) := by
        have hv' : ✓ ((fragPtsTo addr (.own 1) bs).dataMem a • ((fragRwRanges tl).dataMem a • fRest.dataMem a)) := by
          change ✓ (((fragPtsTo addr (.own 1) bs).dataMem a • (fragRwRanges tl).dataMem a) • fRest.dataMem a) at hv
          rwa [← Iris.ORA.assoc] at hv
        rwa [h1] at hv'
      have hnone_both : (fragRwRanges tl).dataMem a • fRest.dataMem a = none := by
        cases ho : (fragRwRanges tl).dataMem a • fRest.dataMem a with
        | none => rfl
        | some c =>
          rw [ho] at hcell
          cases c with
          | inl _ => exact False.elim hcell
          | invalid => exact False.elim hcell
          | inr p =>
            exact False.elim (dfrac_not_validN_own_one_op_prog p.1 (Iris.ORA.Valid.validN hcell.1))
      cases hf : fRest.dataMem a with
      | none => rfl
      | some c =>
        cases htl_a : (fragRwRanges tl).dataMem a <;> rw [hf, htl_a] at hnone_both <;> cases hnone_both
    · have hv_tl : ✓ ((fragRwRanges tl ⊙ (fragPtsTo addr (.own 1) bs ⊙ fRest)).dataMem a) := by
        have hperm : fragRwRanges tl ⊙ (fragPtsTo addr (.own 1) bs ⊙ fRest) =
            (fragPtsTo addr (.own 1) bs ⊙ fragRwRanges tl) ⊙ fRest := by
          rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRwRanges tl) (y := fragPtsTo addr (.own 1) bs)]
        rw [hperm]; exact hv
      have hnone := ih htl_le ⟨r, hmem_tl, hlt⟩ hv_tl
      cases hf : fRest.dataMem a with
      | none => rfl
      | some _ =>
        cases hhd_a : (fragPtsTo addr (.own 1) bs).dataMem a <;>
          change (fragPtsTo addr (.own 1) bs).dataMem a • fRest.dataMem a = none at hnone <;>
          rw [hf, hhd_a] at hnone <;> cases hnone

private theorem fragRwRanges_dataMem_none_of_not_in {rws : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ r ∈ rws, r.2.length ≤ 2 ^ 64) {a : BitVec 64} (hout : ¬ inByteRangesRaw rws a) :
    (fragRwRanges rws).dataMem a = none := by
  induction rws with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd_le : bs.length ≤ 2 ^ 64 := hle (addr, bs) (List.mem_cons_self ..)
    have hhd_out : ¬ (a - addr).toNat < bs.length := fun h => hout ⟨(addr, bs), List.mem_cons_self .., h⟩
    have htl_out : ¬ inByteRangesRaw tl a := fun ⟨r, hr, hlt⟩ => hout ⟨r, List.mem_cons_of_mem _ hr, hlt⟩
    have h1 : (fragPtsTo addr (.own 1) bs).dataMem a = none := by
      dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hhd_out, ↓reduceDIte]
    have h2 : (fragRwRanges tl).dataMem a = none := ih (fun r hr => hle r (List.mem_cons_of_mem _ hr)) htl_out
    change (fragPtsTo addr (.own 1) bs).dataMem a • (fragRwRanges tl).dataMem a = none
    rw [h1, h2]; rfl

private theorem fragRwRanges_nonData (rws : List (BitVec 64 × List (BitVec 8))) :
    (fragRwRanges rws).regs = none ∧
    (fragRwRanges rws).tpidr = none ∧
    (fragRwRanges rws).codeMem = (fun _ => none) ∧
    (fragRwRanges rws).exclBound = ⟨none⟩ ∧
    (fragRwRanges rws).os = {} := by
  induction rws with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (fragPtsTo addr (.own 1) bs).regs ⊙ (fragRwRanges tl).regs = none; rw [h1]; rfl
    · change (fragPtsTo addr (.own 1) bs).tpidr ⊙ (fragRwRanges tl).tpidr = none; rw [h2]; rfl
    · funext a; change (fragPtsTo addr (.own 1) bs).codeMem a ⊙ (fragRwRanges tl).codeMem a = none; rw [h3]; rfl
    · change (fragPtsTo addr (.own 1) bs).exclBound ⊙ (fragRwRanges tl).exclBound = ⟨none⟩; rw [h4]; rfl
    · change (fragPtsTo addr (.own 1) bs).os ⊙ (fragRwRanges tl).os = {}; rw [h5]; exact Iris.UORA.unit_left_id

private theorem fragFrozenCodeRanges_nonMem (rws : List (BitVec 64 × List (BitVec 8))) :
    (fragFrozenCodeRanges rws).regs = none ∧
    (fragFrozenCodeRanges rws).tpidr = none ∧
    (fragFrozenCodeRanges rws).exclBound = ⟨none⟩ ∧
    (fragFrozenCodeRanges rws).os = {} := by
  induction rws with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    obtain ⟨h1, h2, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((fragCodeAt addr bs).regs ⊙ (fragPtsTo addr .discard bs).regs) ⊙ (fragFrozenCodeRanges tl).regs = none; rw [h1]; rfl
    · change ((fragCodeAt addr bs).tpidr ⊙ (fragPtsTo addr .discard bs).tpidr) ⊙ (fragFrozenCodeRanges tl).tpidr = none; rw [h2]; rfl
    · change ((fragCodeAt addr bs).exclBound ⊙ (fragPtsTo addr .discard bs).exclBound) ⊙ (fragFrozenCodeRanges tl).exclBound = ⟨none⟩; rw [h4]; rfl
    · change ((fragCodeAt addr bs).os ⊙ (fragPtsTo addr .discard bs).os) ⊙ (fragFrozenCodeRanges tl).os = {}
      rw [h5]
      show ((Iris.UORA.unit : LinuxUR) ⊙ Iris.UORA.unit) ⊙ Iris.UORA.unit = Iris.UORA.unit
      rw [Iris.UORA.unit_left_id]; exact Iris.UORA.unit_left_id

private theorem fragFrozenCodeRanges_none_of_not_in {rws : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ r ∈ rws, r.2.length ≤ 2 ^ 64) {a : BitVec 64} (hout : ¬ inByteRangesRaw rws a) :
    (fragFrozenCodeRanges rws).dataMem a = none ∧ (fragFrozenCodeRanges rws).codeMem a = none := by
  induction rws with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd_le : bs.length ≤ 2 ^ 64 := hle (addr, bs) (List.mem_cons_self ..)
    have hhd_out : ¬ (a - addr).toNat < bs.length := fun h => hout ⟨(addr, bs), List.mem_cons_self .., h⟩
    have htl_out : ¬ inByteRangesRaw tl a := fun ⟨r, hr, hlt⟩ => hout ⟨r, List.mem_cons_of_mem _ hr, hlt⟩
    obtain ⟨hd_tl, hc_tl⟩ := ih (fun r hr => hle r (List.mem_cons_of_mem _ hr)) htl_out
    constructor
    · change ((fragCodeAt addr bs).dataMem a ⊙ (fragPtsTo addr .discard bs).dataMem a) ⊙
        (fragFrozenCodeRanges tl).dataMem a = none
      have h1 : (fragPtsTo addr .discard bs).dataMem a = none := by
        dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hhd_out, ↓reduceDIte]
      rw [h1, hd_tl]; rfl
    · change ((fragCodeAt addr bs).codeMem a ⊙ (fragPtsTo addr .discard bs).codeMem a) ⊙
        (fragFrozenCodeRanges tl).codeMem a = none
      have h1 : (fragCodeAt addr bs).codeMem a = none := by
        dsimp only [fragCodeAt, fragCodeAtCore]; simp only [hhd_le, ↓reduceIte, hhd_out, ↓reduceDIte]
      rw [h1, hc_tl]; rfl

private theorem fragRwRanges_updated_dataRel {m' : Memory} {rws : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ r ∈ rws, r.2.length ≤ 2 ^ 64)
    (hdisj : ∀ a, ✓ ((fragRwRanges rws).dataMem a))
    (hrw' : ∀ a, inByteRangesRaw rws a → m'.perm a = some Perm.rw ∧ m'.isLazyFree a = false) :
    ∀ a c, (fragRwRanges (rws.map fun r => (r.1, m'.readBytes r.1 r.2.length))).dataMem a = some c →
      DataCellRel m' a c := by
  induction rws with
  | nil => intro a c hc; cases hc
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd_le : bs.length ≤ 2 ^ 64 := hle (addr, bs) (List.mem_cons_self ..)
    have htl_le : ∀ r ∈ tl, r.2.length ≤ 2 ^ 64 := fun r hr => hle r (List.mem_cons_of_mem _ hr)
    have htl_disj : ∀ a, ✓ ((fragRwRanges tl).dataMem a) := fun a => by
      have hv : ✓ ((fragPtsTo addr (.own 1) bs).dataMem a ⊙ (fragRwRanges tl).dataMem a) := hdisj a
      rw [Iris.ORA.comm] at hv
      exact Iris.ORA.valid_op_left hv
    have htl_rw' : ∀ a, inByteRangesRaw tl a → m'.perm a = some Perm.rw ∧ m'.isLazyFree a = false :=
      fun a ⟨r, hr, hlt⟩ => hrw' a ⟨r, List.mem_cons_of_mem _ hr, hlt⟩
    intro a c hc
    change (fragPtsTo addr (.own 1) (m'.readBytes addr bs.length)).dataMem a •
      (fragRwRanges (tl.map fun r => (r.1, m'.readBytes r.1 r.2.length))).dataMem a = some c at hc
    by_cases hin : (a - addr).toNat < bs.length
    · have htl_none_old : (fragRwRanges tl).dataMem a = none := by
        have hv := hdisj a
        have h1 : (fragPtsTo addr (.own 1) bs).dataMem a =
            some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hin⟩)) := by
          dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        change ✓ ((fragPtsTo addr (.own 1) bs).dataMem a ⊙ (fragRwRanges tl).dataMem a) at hv
        rw [h1] at hv
        cases ho : (fragRwRanges tl).dataMem a with
        | none => rfl
        | some c' =>
          rw [ho] at hv
          cases c' with
          | inl _ => exact False.elim hv
          | invalid => exact False.elim hv
          | inr p => exact False.elim (dfrac_not_validN_own_one_op_prog p.1 (Iris.ORA.Valid.validN hv.1))
      have htl_not_in : ¬ inByteRangesRaw tl a := by
        intro hin_tl
        have hv : ✓ ((fragRwRanges tl ⊙ fragPtsTo addr (.own 1) bs).dataMem a) := by
          rw [Iris.ORA.comm]; exact hdisj a
        have hnone := fragRwRanges_dataMem_some_of_in htl_le hin_tl hv
        have h1 : (fragPtsTo addr (.own 1) bs).dataMem a =
            some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hin⟩)) := by
          dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        rw [h1] at hnone; cases hnone
      have htl_map_le : ∀ r ∈ tl.map (fun r => (r.1, m'.readBytes r.1 r.2.length)), r.2.length ≤ 2 ^ 64 := by
        intro r hr; rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        simpa only [mem_readBytes_length] using htl_le r0 hr0
      have htl_map_not_in : ¬ inByteRangesRaw (tl.map fun r => (r.1, m'.readBytes r.1 r.2.length)) a := by
        intro ⟨r, hr, hlt⟩; rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        simp only [mem_readBytes_length] at hlt
        exact htl_not_in ⟨r0, hr0, hlt⟩
      have htl_none := fragRwRanges_dataMem_none_of_not_in htl_map_le htl_map_not_in
      rw [htl_none] at hc
      have hlen_rb : (m'.readBytes addr bs.length).length = bs.length := mem_readBytes_length m' addr bs.length
      have hlen_le' : (m'.readBytes addr bs.length).length ≤ 2 ^ 64 := by rw [hlen_rb]; exact hhd_le
      have hin' : (a - addr).toNat < (m'.readBytes addr bs.length).length := by rw [hlen_rb]; exact hin
      have hhd_eq : (fragPtsTo addr (.own 1) (m'.readBytes addr bs.length)).dataMem a =
          some (.inr (.own 1, Iris.toAgree ⟨(m'.readBytes addr bs.length)[(a - addr).toNat]'hin'⟩)) := by
        dsimp only [fragPtsTo, fragPtsToCore]; simp only [hlen_le', ↓reduceIte, hin', ↓reduceDIte]
      rw [hhd_eq] at hc
      change some _ = some c at hc
      injection hc with hc; subst hc
      obtain ⟨hperm, hnlf⟩ := hrw' a ⟨(addr, bs), List.mem_cons_self .., hin⟩
      have hread : (m'.readBytes addr bs.length)[(a - addr).toNat]'hin' = m'.read8 a := by
        rw [mem_readBytes_getElem m' addr bs.length (a - addr).toNat hin]
        have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
          rw [BitVec.ofNat_toNat]; bv_omega
        rw [ha_eq]
      refine ⟨by show (1 : Iris.Qp).val ≤ 1; exact Rat.le_refl, m'.read8 a, by rw [hread], hnlf, rfl, hperm⟩
    · have hlen_rb : (m'.readBytes addr bs.length).length = bs.length := mem_readBytes_length m' addr bs.length
      have hlen_le' : (m'.readBytes addr bs.length).length ≤ 2 ^ 64 := by rw [hlen_rb]; exact hhd_le
      have hin' : ¬ (a - addr).toNat < (m'.readBytes addr bs.length).length := by rw [hlen_rb]; exact hin
      have hhd_none : (fragPtsTo addr (.own 1) (m'.readBytes addr bs.length)).dataMem a = none := by
        dsimp only [fragPtsTo, fragPtsToCore]; simp only [hlen_le', ↓reduceIte, hin', ↓reduceDIte]
      rw [hhd_none] at hc
      exact ih htl_le htl_disj htl_rw' a c hc

private theorem fragFrozenCodeRanges_rel {m' : Memory} {fzs : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ r ∈ fzs, r.2.length ≤ 2 ^ 64)
    (hdisj : ∀ a, ✓ ((fragRwRanges fzs).dataMem a))
    (hmatch : ∀ r ∈ fzs, ∀ i (hi : i < r.2.length),
      let a := r.1 + BitVec.ofNat 64 i
      m'.perm a = some Perm.rx ∧ m'.isLazyFree a = false ∧ m'.read8 a = r.2[i]) :
    (∀ a c, (fragFrozenCodeRanges fzs).dataMem a = some c → DataCellRel m' a c) ∧
    (∀ a ag, (fragFrozenCodeRanges fzs).codeMem a = some ag →
      ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧
        m'.perm a = some Perm.rx ∧ m'.isLazyFree a = false ∧ m'.read8 a = b) := by
  induction fzs with
  | nil => exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    have hhd_le : bs.length ≤ 2 ^ 64 := hle (addr, bs) (List.mem_cons_self ..)
    have htl_le : ∀ r ∈ tl, r.2.length ≤ 2 ^ 64 := fun r hr => hle r (List.mem_cons_of_mem _ hr)
    have htl_disj : ∀ a, ✓ ((fragRwRanges tl).dataMem a) := fun a => by
      have hv : ✓ ((fragPtsTo addr (.own 1) bs).dataMem a ⊙ (fragRwRanges tl).dataMem a) := hdisj a
      rw [Iris.ORA.comm] at hv
      exact Iris.ORA.valid_op_left hv
    have htl_match : ∀ r ∈ tl, ∀ i (hi : i < r.2.length),
        let a := r.1 + BitVec.ofNat 64 i
        m'.perm a = some Perm.rx ∧ m'.isLazyFree a = false ∧ m'.read8 a = r.2[i] :=
      fun r hr => hmatch r (List.mem_cons_of_mem _ hr)
    obtain ⟨ih_d, ih_c⟩ := ih htl_le htl_disj htl_match
    have hdisj_in : ∀ a, (a - addr).toNat < bs.length → ¬ inByteRangesRaw tl a := by
      intro a hin hin_tl
      have hv : ✓ ((fragRwRanges tl ⊙ fragPtsTo addr (.own 1) bs).dataMem a) := by
        rw [Iris.ORA.comm]; exact hdisj a
      have hnone := fragRwRanges_dataMem_some_of_in htl_le hin_tl hv
      have h1 : (fragPtsTo addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hin⟩)) := by
        dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
      rw [h1] at hnone; cases hnone
    constructor
    · intro a c hc
      change ((fragCodeAt addr bs).dataMem a ⊙ (fragPtsTo addr .discard bs).dataMem a) ⊙
        (fragFrozenCodeRanges tl).dataMem a = some c at hc
      by_cases hin : (a - addr).toNat < bs.length
      · have htl_none := (fragFrozenCodeRanges_none_of_not_in htl_le (hdisj_in a hin)).1
        rw [htl_none] at hc
        have h1 : (fragPtsTo addr .discard bs).dataMem a =
            some (.inr (.discard, Iris.toAgree ⟨bs[(a - addr).toNat]'hin⟩)) := by
          dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        rw [h1] at hc
        change some _ = some c at hc
        injection hc with hc; subst hc
        have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
          rw [BitVec.ofNat_toNat]; bv_omega
        obtain ⟨hperm, hnlf, hr8⟩ := hmatch (addr, bs) (List.mem_cons_self ..) (a - addr).toNat hin
        rw [ha_eq] at hperm hnlf hr8
        refine ⟨trivial, bs[(a - addr).toNat]'hin, rfl, hnlf, hr8, ?_⟩
        rw [hperm]; rfl
      · have h1 : (fragPtsTo addr .discard bs).dataMem a = none := by
          dsimp only [fragPtsTo, fragPtsToCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        rw [h1] at hc
        exact ih_d a c hc
    · intro a ag hag
      change ((fragCodeAt addr bs).codeMem a ⊙ (fragPtsTo addr .discard bs).codeMem a) ⊙
        (fragFrozenCodeRanges tl).codeMem a = some ag at hag
      by_cases hin : (a - addr).toNat < bs.length
      · have htl_none := (fragFrozenCodeRanges_none_of_not_in htl_le (hdisj_in a hin)).2
        rw [htl_none] at hag
        have h1 : (fragCodeAt addr bs).codeMem a = some (Iris.toAgree ⟨bs[(a - addr).toNat]'hin⟩) := by
          dsimp only [fragCodeAt, fragCodeAtCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        rw [h1] at hag
        change some _ = some ag at hag
        injection hag with hag; subst hag
        have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
          rw [BitVec.ofNat_toNat]; bv_omega
        obtain ⟨hperm, hnlf, hr8⟩ := hmatch (addr, bs) (List.mem_cons_self ..) (a - addr).toNat hin
        rw [ha_eq] at hperm hnlf hr8
        exact ⟨bs[(a - addr).toNat]'hin, rfl, hperm, hnlf, hr8⟩
      · have h1 : (fragCodeAt addr bs).codeMem a = none := by
          dsimp only [fragCodeAt, fragCodeAtCore]; simp only [hhd_le, ↓reduceIte, hin, ↓reduceDIte]
        rw [h1] at hag
        exact ih_c a ag hag

private theorem fragCodeRanges_exclMon_none (codes : List (BitVec 64 × List (BitVec 8))) :
    (fragCodeRanges codes).exclMon = none := by
  induction codes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change (fragCodeAt addr bs).exclMon ⊙ (fragCodeRanges tl).exclMon = none
    rw [ih]; rfl

private theorem fragRoRanges_exclMon_none (ros : List (BitVec 64 × Dfrac × List (BitVec 8))) :
    (fragRoRanges ros).exclMon = none := by
  induction ros with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, dq, bs⟩
    change (fragPtsTo addr (CoreGeneric.dfracToIris dq) bs).exclMon ⊙ (fragRoRanges tl).exclMon = none
    rw [ih]; rfl

private theorem fragRwRanges_exclMon_none (rws : List (BitVec 64 × List (BitVec 8))) :
    (fragRwRanges rws).exclMon = none := by
  induction rws with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change (fragPtsTo addr (.own 1) bs).exclMon ⊙ (fragRwRanges tl).exclMon = none
    rw [ih]; rfl

private theorem fragFrozenCodeRanges_exclMon_none (fzs : List (BitVec 64 × List (BitVec 8))) :
    (fragFrozenCodeRanges fzs).exclMon = none := by
  induction fzs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change ((fragCodeAt addr bs).exclMon ⊙ (fragPtsTo addr .discard bs).exclMon) ⊙
      (fragFrozenCodeRanges tl).exclMon = none
    rw [ih]; rfl

private theorem fragCodeRanges_hwMon_empty (codes : List (BitVec 64 × List (BitVec 8))) :
    (fragCodeRanges codes).hwMon = {} := by
  induction codes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change (fragCodeAt addr bs).hwMon ⊙ (fragCodeRanges tl).hwMon = {}
    rw [ih]; rfl

private theorem fragRoRanges_hwMon_empty (ros : List (BitVec 64 × Dfrac × List (BitVec 8))) :
    (fragRoRanges ros).hwMon = {} := by
  induction ros with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, dq, bs⟩
    change (fragPtsTo addr (CoreGeneric.dfracToIris dq) bs).hwMon ⊙ (fragRoRanges tl).hwMon = {}
    rw [ih]; rfl

private theorem fragRwRanges_hwMon_empty (rws : List (BitVec 64 × List (BitVec 8))) :
    (fragRwRanges rws).hwMon = {} := by
  induction rws with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change (fragPtsTo addr (.own 1) bs).hwMon ⊙ (fragRwRanges tl).hwMon = {}
    rw [ih]; rfl

private theorem fragFrozenCodeRanges_hwMon_empty (fzs : List (BitVec 64 × List (BitVec 8))) :
    (fragFrozenCodeRanges fzs).hwMon = {} := by
  induction fzs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    change ((fragCodeAt addr bs).hwMon ⊙ (fragPtsTo addr .discard bs).hwMon) ⊙
      (fragFrozenCodeRanges tl).hwMon = {}
    rw [ih]; rfl

private theorem step_preserves_cpu {prog : Program} {s s' : State}
    (hstep : Step prog s s') :
    s'.cpu = s.cpu := by
  have hcore : ∀ (inst : Instr) (u u' : State), (execInstCore inst u).Rel u' →
      u'.cpu = u.cpu := by
    intro inst u u' hr
    unfold execInstCore at hr
    split at hr
    · dsimp only [] at hr
      split at hr
      · dsimp only [ExecResult.Rel] at hr; rw [hr]; rfl
      · split at hr
        · dsimp only [ExecResult.Rel] at hr; rw [hr]; rfl
        · dsimp only [ExecResult.Rel] at hr; rcases hr with ⟨_, rfl⟩; rfl
    · dsimp only [ExecResult.Rel] at hr
      rw [hr]; exact execInstPure_cpu _ _
  cases hstep with
  | @exec _ inst _ _ _ hr =>
    unfold execInst at hr
    cases hmp : s.sve.pendingMovprfx with
    | none =>
      rw [hmp] at hr
      exact hcore inst s s' hr
    | some mp =>
      rw [hmp] at hr
      dsimp only [] at hr
      by_cases hv : Sve.isValidMovprfxTarget mp inst = true
      · simp only [hv, ↓reduceIte] at hr
        exact hcore inst { s with sve := { s.sve with pendingMovprfx := none } } s' hr
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at hr
        rw [hr]; rfl
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, _, rfl⟩
    rfl
  | exec_svc_movprfx _ _ _ => rfl
  | halt_unmapped _ _ => rfl

/-- Raw range-footprint `MonStepReachesTrace prog` → `ReachesRawCore` lifting rule (wrapper
    dropping `HwMonRel` from `reachesRaw_prog_of_stepReaches_frag_hw`). -/
theorem reachesRaw_prog_of_stepReaches_frag {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {fPre : MachineFrag} {done : Bool → State → Prop} {fPost : Bool → State → MachineFrag}
    {post : BitVec 64 → Iris.UPred WorldUR}
    [hPreNeut : FragOomNeutral fPre]
    [hPostNeut : ∀ mon' s', FragOomNeutral (fPost mon' s')]
    (hstepReaches : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = pc →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      arm64LinuxCpuView.stateInv s →
      MachineRelPropCore arm64LinuxCpuView s fPre →
      ExclMonOptRel mon fPre.exclMon →
      MonStepReachesTrace prog (fun mon' s' _ =>
        done mon' s' ∧
        s'.status = .Running ∧
        UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
        SigStateInvCore s'.os ∧
        arm64LinuxCpuView.stateInv s' ∧
        (∀ fFrame : MachineFrag,
          MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame) →
          MachineRelPropCore arm64LinuxCpuView s' (fPost mon' s' • fFrame)) ∧
        (∀ fFrame : MachineFrag,
          ExclMonOptRel mon (fPre.exclMon • fFrame.exclMon) →
          ExclMonOptRel mon' ((fPost mon' s').exclMon • fFrame.exclMon)) ∧
        (∀ fFrame : MachineFrag,
          HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame.hwMon) →
          HwMonRel arm64LinuxCpuView s' ((fPost mon' s').hwMon • fFrame.hwMon))) mon s [])
    (hpost : ∀ mon' s', done mon' s' → ownFrag (fPost mon' s') ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc (ownFrag fPre) post :=
  reachesRaw_prog_of_stepReaches_frag_hw
    (fun mon s h1 h2 h3 h4 h5 h6 h7 _ => hstepReaches mon s h1 h2 h3 h4 h5 h6 h7) hpost

private def fragOptCpuProfile : Option CpuProfile → MachineFrag
  | none => {}
  | some c => fragCpuProfile c

private instance instFragOomNeutral_fragOptCpuProfile (co : Option CpuProfile) :
    FragOomNeutral (fragOptCpuProfile co) := by
  cases co with
  | none => unfold fragOptCpuProfile; infer_instance
  | some c => unfold fragOptCpuProfile; infer_instance

private theorem reachesRaw_prog_of_stepReaches_bupd_gen {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (cpuOpt : Option CpuProfile)
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws freezeRws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hstepReaches : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      s.sve.pendingMovprfx = none →
      (∀ c, cpuOpt = some c → s.cpu = c) →
      memMatchesCodeRangesRaw s.mem codes →
      icacheMatchesCodeRangesRaw s.icache codes →
      memMatchesRoRangesRaw s.mem ros →
      memMatchesRwRangesRaw s.mem rws →
      memMatchesRwRangesRaw s.mem freezeRws →
      MonStepReachesTrace prog (fun _ s' _ =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRangesRaw rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRangesRaw freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
          5 ≤ (s'.icache a).rank) ∧
        (∀ a, ¬ inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) mon s [])
    (hbupd : ∀ s', done s' →
      ownFrag (fragOptCpuProfile cpuOpt ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs (MachineRegs.ofState s') ⊙
        fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
        fragFrozenCodeRanges freezeRws) ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc
      (ownFrag (fragOptCpuProfile cpuOpt ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws))
      post := by
  let fCpu : MachineFrag := fragOptCpuProfile cpuOpt
  let fStatic : MachineFrag := fCpu ⊙ (fragCodeRanges codes ⊙ fragRoRanges ros)
  let fMut : MachineFrag := fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws
  let fPre : MachineFrag := fStatic ⊙ fMut
  have hfPre_eq : fragOptCpuProfile cpuOpt ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
      fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws = fPre := by
    dsimp only [fPre, fStatic, fMut, fCpu]; ac_rfl
  rw [hfPre_eq]
  have hfCpu_exclMon : fCpu.exclMon = none := by cases cpuOpt <;> rfl
  have hfCpu_hwMon : fCpu.hwMon =
      { cpuBits := cpuOpt.map (fun c => Iris.toAgree (DiscreteVal.mk (cpuProfileToBits c))) } := by
    cases cpuOpt <;> rfl
  have hfPre_exclMon : fPre.exclMon = some (.excl ⟨none⟩) := by
    change (fCpu.exclMon ⊙ ((fragCodeRanges codes).exclMon ⊙ (fragRoRanges ros).exclMon)) ⊙
      ((fragRegs rb).exclMon ⊙ ((fragRwRanges rws).exclMon ⊙ (fragRwRanges freezeRws).exclMon)) = _
    rw [hfCpu_exclMon, fragCodeRanges_exclMon_none, fragRoRanges_exclMon_none,
      fragRwRanges_exclMon_none, fragRwRanges_exclMon_none]
    rfl
  have hfPre_hwMon : fPre.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩),
        cpuBits := cpuOpt.map (fun c => Iris.toAgree (DiscreteVal.mk (cpuProfileToBits c))) } := by
    change (fCpu.hwMon ⊙ ((fragCodeRanges codes).hwMon ⊙ (fragRoRanges ros).hwMon)) ⊙
      ((fragRegs rb).hwMon ⊙ ((fragRwRanges rws).hwMon ⊙ (fragRwRanges freezeRws).hwMon)) = _
    rw [hfCpu_hwMon, fragCodeRanges_hwMon_empty, fragRoRanges_hwMon_empty,
      fragRwRanges_hwMon_empty, fragRwRanges_hwMon_empty]
    cases cpuOpt <;> rfl
  refine reachesRaw_prog_of_stepReaches_frag_hw (done := fun _ s' => done s')
    (fPost := fun _ s' => fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
      fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
      fragFrozenCodeRanges freezeRws)
    ?_ ?_
  · intro mon s hrun hpc hva hsig hinv hrelPre _ hhwPre
    have hcpuPre : ∀ c, cpuOpt = some c → s.cpu = c := by
      intro c hc
      rw [hfPre_hwMon, hc] at hhwPre
      have hag := hhwPre.2.2.2 (Iris.toAgree (DiscreteVal.mk (cpuProfileToBits c))) rfl
      have h2 : (DiscreteVal.mk (cpuProfileToBits c)) = DiscreteVal.mk (cpuProfileToBits s.cpu) :=
        Iris.Agree.toAgree_inj hag
      exact (cpuProfileToBits_injective (DiscreteVal.mk.inj h2)).symm
    have hrelCodes : MachineRelPropCore arm64LinuxCpuView s (fragCodeRanges codes) :=
      machineRelPropCore_mono arm64LinuxCpuView hrelPre
        ⟨fCpu ⊙ fragRoRanges ros ⊙ fMut, by dsimp only [fPre, fStatic]; ac_rfl⟩
    have hrelRos : MachineRelPropCore arm64LinuxCpuView s (fragRoRanges ros) :=
      machineRelPropCore_mono arm64LinuxCpuView hrelPre
        ⟨fCpu ⊙ fragCodeRanges codes ⊙ fMut, by dsimp only [fPre, fStatic]; ac_rfl⟩
    have hrelRegs : MachineRelPropCore arm64LinuxCpuView s (fragRegs rb) :=
      machineRelPropCore_mono arm64LinuxCpuView hrelPre
        ⟨fStatic ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws), by dsimp only [fPre, fMut]; ac_rfl⟩
    have hrelRws : MachineRelPropCore arm64LinuxCpuView s (fragRwRanges rws) :=
      machineRelPropCore_mono arm64LinuxCpuView hrelPre
        ⟨fStatic ⊙ (fragRegs rb ⊙ fragRwRanges freezeRws), by
          dsimp only [fPre, fMut]; ac_rfl⟩
    have hrelFzs : MachineRelPropCore arm64LinuxCpuView s (fragRwRanges freezeRws) :=
      machineRelPropCore_mono arm64LinuxCpuView hrelPre
        ⟨fStatic ⊙ (fragRegs rb ⊙ fragRwRanges rws), by
          dsimp only [fPre, fMut]; ac_rfl⟩
    have hrb : MachineRegs.ofState s = rb := hrelRegs.1
    obtain ⟨_, hcodes, hicCodes⟩ := fragCodeRanges_extract hrelCodes
    obtain ⟨_, hros⟩ := fragRoRanges_extract hrelRos
    obtain ⟨hrws_le, hrws⟩ := fragRwRanges_extract hrelRws
    obtain ⟨hfzs_le, hfzs⟩ := fragRwRanges_extract hrelFzs
    have hsr := hstepReaches mon s hrun hpc hrb hva hsig hinv.2 hcpuPre hcodes hicCodes hros hrws hfzs
    -- Strengthen `MonStepReachesTrace` postcondition to include `hva'`, `hsig'`, `hinv'`, and frame preservation!
    have hmono : ∀ mon_u u eff_u, u.cpu = s.cpu →
      MonStepReachesTrace prog (fun _ s' _ =>
        done s' ∧ s'.status = .Running ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧ s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRangesRaw rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRangesRaw freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
          5 ≤ (s'.icache a).rank) ∧
        (∀ a, ¬ inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) mon_u u eff_u →
      MonStepReachesTrace prog (fun mon' s' _ =>
        done s' ∧ s'.status = .Running ∧
        UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem ∧
        SigStateInvCore s'.os ∧
        arm64LinuxCpuView.stateInv s' ∧
        (∀ fFrame : MachineFrag,
          MachineRelPropCore arm64LinuxCpuView s (fPre • fFrame) →
          MachineRelPropCore arm64LinuxCpuView s'
            ((fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
              fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
              fragFrozenCodeRanges freezeRws) • fFrame)) ∧
        (∀ fFrame : MachineFrag,
          ExclMonOptRel mon (fPre.exclMon • fFrame.exclMon) →
          ExclMonOptRel mon'
            ((fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
              fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
              fragFrozenCodeRanges freezeRws).exclMon • fFrame.exclMon)) ∧
        (∀ fFrame : MachineFrag,
          HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame.hwMon) →
          HwMonRel arm64LinuxCpuView s'
            ((fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
              fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
              fragFrozenCodeRanges freezeRws).hwMon • fFrame.hwMon))) mon_u u eff_u := by
      intro mon_u u eff_u hcpu_u hu
      induction hu with
      | step hr hready hp _ ih =>
        exact .step hr hready hp fun s1 hs1 =>
          ih s1 hs1 ((step_preserves_cpu hs1).trans hcpu_u)
      | @here mon' s' _ h =>
        rcases h with ⟨hd, hrun', htpidr, hos, hexcl, hfpcr, hmp, hrw', hfz', hout', hicMono⟩
        -- Both `rws` and `freezeRws` were mapped `.rw` in `s.mem`, so mapped set is unchanged!
        have hperm_rw_in_rws : ∀ a, inByteRangesRaw rws a → s.mem.perm a = some Perm.rw := by
          intro a ⟨r, hr, hlt⟩
          have ha_eq : r.1 + BitVec.ofNat 64 (a - r.1).toNat = a := by rw [BitVec.ofNat_toNat]; bv_omega
          have := (hrws r hr (a - r.1).toNat hlt).1
          rwa [ha_eq] at this
        have hperm_rw_in_fzs : ∀ a, inByteRangesRaw freezeRws a → s.mem.perm a = some Perm.rw := by
          intro a ⟨r, hr, hlt⟩
          have ha_eq : r.1 + BitVec.ofNat 64 (a - r.1).toNat = a := by rw [BitVec.ofNat_toNat]; bv_omega
          have := (hfzs r hr (a - r.1).toNat hlt).1
          rwa [ha_eq] at this
        have hmapped_eq : ∀ a, (s'.mem.perm a).mapped = (s.mem.perm a).mapped := by
          intro a
          by_cases h1 : inByteRangesRaw rws a
          · rw [(hrw' a h1).1, hperm_rw_in_rws a h1]
          · by_cases h2 : inByteRangesRaw freezeRws a
            · rw [(hfz' a h2).1, hperm_rw_in_fzs a h2]; rfl
            · rw [(hout' a h1 h2).1]
        have hunmap : ∀ a, s.mem.perm a = none → s'.mem.perm a = none := by
          intro a hnone
          have hm := hmapped_eq a
          rw [hnone] at hm
          cases hp' : s'.mem.perm a with
          | none => rfl
          | some p => rw [hp'] at hm; cases hm
        have hanon_eq : ∀ a, s'.mem.isAnon a = s.mem.isAnon a := by
          intro a
          by_cases h1 : inByteRangesRaw rws a
          · exact (hrw' a h1).2.2
          · by_cases h2 : inByteRangesRaw freezeRws a
            · exact (hfz' a h2).2.2.2.1
            · exact (hout' a h1 h2).2.2.2
        have hva' : UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s'.mem := fun a hm =>
          hva a (hmapped_eq a ▸ hm)
        have hsig' : SigStateInvCore s'.os := hos ▸ hsig
        have hinv' : arm64LinuxCpuView.stateInv s' := ⟨hfpcr.trans hinv.1, hmp.trans hinv.2⟩
        have hmonUpd : ∀ fFrame : MachineFrag,
            ExclMonOptRel mon (fPre.exclMon • fFrame.exclMon) →
            ExclMonOptRel mon'
              ((fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
                fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
                fragFrozenCodeRanges freezeRws).exclMon • fFrame.exclMon) := by
          intro fFrame hmonFrame
          rw [hfPre_exclMon] at hmonFrame
          have hfFrame_none : fFrame.exclMon = none := (exclMonOptRel_op_some_frame_none hmonFrame).1
          have hpost_excl :
              (fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
                fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
                fragFrozenCodeRanges freezeRws).exclMon = some (.excl ⟨none⟩) := by
            change (fCpu.exclMon ⊙ ((fragCodeRanges codes).exclMon ⊙ (fragRoRanges ros).exclMon)) ⊙
              ((fragRegs (MachineRegs.ofState s')).exclMon ⊙
                ((fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length))).exclMon ⊙
                  (fragFrozenCodeRanges freezeRws).exclMon)) = _
            rw [hfCpu_exclMon, fragCodeRanges_exclMon_none, fragRoRanges_exclMon_none,
              fragRwRanges_exclMon_none, fragFrozenCodeRanges_exclMon_none]
            rfl
          rw [hpost_excl, hfFrame_none]
          trivial
        have hhwUpd : ∀ fFrame : MachineFrag,
            HwMonRel arm64LinuxCpuView s (fPre.hwMon • fFrame.hwMon) →
            HwMonRel arm64LinuxCpuView s'
              ((fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
                fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
                fragFrozenCodeRanges freezeRws).hwMon • fFrame.hwMon) := by
          intro fFrame hhwFrame
          have hpost_hw :
              (fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
                fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
                fragFrozenCodeRanges freezeRws).hwMon =
              { exclMonAddr := some (.excl ⟨none⟩),
                cpuBits := cpuOpt.map (fun c => Iris.toAgree (DiscreteVal.mk (cpuProfileToBits c))) } := by
            change (fCpu.hwMon ⊙ ((fragCodeRanges codes).hwMon ⊙ (fragRoRanges ros).hwMon)) ⊙
              ((fragRegs (MachineRegs.ofState s')).hwMon ⊙
                ((fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length))).hwMon ⊙
                  (fragFrozenCodeRanges freezeRws).hwMon)) = _
            rw [hfCpu_hwMon, fragCodeRanges_hwMon_empty, fragRoRanges_hwMon_empty,
              fragRwRanges_hwMon_empty, fragFrozenCodeRanges_hwMon_empty]
            cases cpuOpt <;> rfl
          rw [hfPre_hwMon] at hhwFrame
          rw [hpost_hw]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have hfFrame_none : fFrame.hwMon.exclMonAddr = none :=
              (exclMonAddrRel_op_some_frame_none hhwFrame.1).1
            change ExclMonAddrRel (arm64LinuxCpuView.stateExclMon s')
              ((some (Iris.Excl.excl ⟨none⟩) : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))) ⊙ fFrame.hwMon.exclMonAddr)
            rw [hfFrame_none]; trivial
          · intro ag hag
            have h1 := hhwFrame.2.1 ag hag
            simpa [arm64LinuxCpuView, CpuState.zvaGranule, hcpu_u] using h1
          · intro ag hag
            have h1 := hhwFrame.2.2.1 ag hag
            simpa [arm64LinuxCpuView, CpuState.cacheLine, hcpu_u] using h1
          · intro ag hag
            have h1 := hhwFrame.2.2.2 ag hag
            simpa [arm64LinuxCpuView, hcpu_u] using h1
        refine .here ⟨hd, hrun', hva', hsig', hinv', fun fFrame hrelTot => ?_, hmonUpd, hhwUpd⟩
        -- Let `fRest := fStatic ⊙ fFrame`. Note `fPre • fFrame = fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws ⊙ fRest`.
        let fRest : MachineFrag := fStatic ⊙ fFrame
        have hrelRest_eq : fPre • fFrame = (fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws)) ⊙ fRest := by
          dsimp only [fPre, fMut, fRest]; ac_rfl
        have hrelPost_eq :
            (fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
              fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
              fragFrozenCodeRanges freezeRws) • fFrame =
            (fragRegs (MachineRegs.ofState s') ⊙
              (fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
                fragFrozenCodeRanges freezeRws)) ⊙ fRest := by
          dsimp only [fRest]; ac_rfl
        rw [hrelRest_eq] at hrelTot
        rw [hrelPost_eq]
        have hvTot := machineRelPropOomCore_valid_parts arm64LinuxCpuView hrelTot
        have hrelRest : MachineRelPropCore arm64LinuxCpuView s fRest :=
          machineRelPropCore_mono arm64LinuxCpuView hrelTot
            ⟨fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws), Iris.ORA.comm⟩
        -- Extract `fRest.regs = none`
        have hfRest_regs : fRest.regs = none := by
          have hr := hrelTot.1
          change ExclOptRel _ (((fragRegs rb).regs ⊙ ((fragRwRanges rws).regs ⊙ (fragRwRanges freezeRws).regs)) ⊙ fRest.regs) at hr
          rw [(fragRwRanges_nonData rws).1, (fragRwRanges_nonData freezeRws).1] at hr
          cases hfr : fRest.regs with
          | none => rfl
          | some _ => rw [hfr] at hr; exact False.elim hr
        -- Extract `fRest.dataMem a = none` inside `rws` or `freezeRws`, and `fRest.codeMem a = none` inside `rws` or `freezeRws`
        have hfRest_data_none_rws : ∀ a, inByteRangesRaw rws a → fRest.dataMem a = none := by
          intro a hin
          have hv_a : ✓ ((fragRwRanges rws ⊙ (fragRegs rb ⊙ fragRwRanges freezeRws ⊙ fRest)).dataMem a) := by
            have hperm : fragRwRanges rws ⊙ (fragRegs rb ⊙ fragRwRanges freezeRws ⊙ fRest) =
                (fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws)) ⊙ fRest := by ac_rfl
            rw [hperm]; exact hvTot.2.2.1 a
          have hnone := fragRwRanges_dataMem_some_of_in hrws_le hin hv_a
          change ((none : Option DataCellUR) • (fragRwRanges freezeRws).dataMem a) • fRest.dataMem a = none at hnone
          cases hf : fRest.dataMem a with
          | none => rfl
          | some _ =>
            cases hfz : (fragRwRanges freezeRws).dataMem a <;> rw [hf, hfz] at hnone <;> cases hnone
        have hfRest_data_none_fzs : ∀ a, inByteRangesRaw freezeRws a → fRest.dataMem a = none := by
          intro a hin
          have hv_a : ✓ ((fragRwRanges freezeRws ⊙ (fragRegs rb ⊙ fragRwRanges rws ⊙ fRest)).dataMem a) := by
            have hperm : fragRwRanges freezeRws ⊙ (fragRegs rb ⊙ fragRwRanges rws ⊙ fRest) =
                (fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws)) ⊙ fRest := by ac_rfl
            rw [hperm]; exact hvTot.2.2.1 a
          have hnone := fragRwRanges_dataMem_some_of_in hfzs_le hin hv_a
          change ((none : Option DataCellUR) • (fragRwRanges rws).dataMem a) • fRest.dataMem a = none at hnone
          cases hf : fRest.dataMem a with
          | none => rfl
          | some _ =>
            cases hrw : (fragRwRanges rws).dataMem a <;> rw [hf, hrw] at hnone <;> cases hnone
        have hdisj_rws_fzs : ∀ a, inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a := by
          intro a hin1 hin2
          have hv_a : ✓ ((fragRwRanges rws ⊙ (fragRegs rb ⊙ fragRwRanges freezeRws ⊙ fRest)).dataMem a) := by
            have hperm : fragRwRanges rws ⊙ (fragRegs rb ⊙ fragRwRanges freezeRws ⊙ fRest) =
                (fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws)) ⊙ fRest := by ac_rfl
            rw [hperm]; exact hvTot.2.2.1 a
          have hnone := fragRwRanges_dataMem_some_of_in hrws_le hin1 hv_a
          change ((none : Option DataCellUR) • (fragRwRanges freezeRws).dataMem a) • fRest.dataMem a = none at hnone
          have hfz_some : (fragRwRanges freezeRws).dataMem a ≠ none := by
            intro hfz_none
            -- Wait: derive directly from `fragRwRanges_dataMem_some_of_in` on `freezeRws`!
            have hv_b : ✓ ((fragRwRanges freezeRws ⊙ (fragRegs rb ⊙ fragRwRanges rws ⊙ fRest)).dataMem a) := by
              have hperm : fragRwRanges freezeRws ⊙ (fragRegs rb ⊙ fragRwRanges rws ⊙ fRest) =
                  (fragRegs rb ⊙ (fragRwRanges rws ⊙ fragRwRanges freezeRws)) ⊙ fRest := by ac_rfl
              rw [hperm]; exact hvTot.2.2.1 a
            have hnone2 := fragRwRanges_dataMem_some_of_in hfzs_le hin2 hv_b
            -- Both `rws` and `freezeRws` have `some` at `a`!
            rcases hin2 with ⟨r2, hr2, hlt2⟩
            have hrel_r2 := fragRwRanges_extract hrelFzs
            have h2_le := hfzs_le r2 hr2
            -- Simply use `hvTot`: `rws` has `.own 1` at `a`, so `freezeRws` is `none` at `a`, contradicting `hin2`!
            have : ∀ l : List (BitVec 64 × List (BitVec 8)), (∀ r ∈ l, r.2.length ≤ 2 ^ 64) →
                inByteRangesRaw l a → (fragRwRanges l).dataMem a ≠ none := by
              intro l hl h_in
              induction l with
              | nil => rcases h_in with ⟨_, hm, _⟩; exact nomatch hm
              | cons x xs ihx =>
                rcases x with ⟨xa, xbs⟩
                rcases h_in with ⟨r, hm, hlt⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · have h1 : (fragPtsTo xa (.own 1) xbs).dataMem a =
                      some (.inr (.own 1, Iris.toAgree ⟨xbs[(a - xa).toNat]'hlt⟩)) := by
                    dsimp only [fragPtsTo, fragPtsToCore]; simp only [hl (xa, xbs) (List.mem_cons_self ..), ↓reduceIte, hlt, ↓reduceDIte]
                  change (fragPtsTo xa (.own 1) xbs).dataMem a ⊙ (fragRwRanges xs).dataMem a ≠ none
                  rw [h1]; cases (fragRwRanges xs).dataMem a <;> simp [Iris.ORA.op, Iris.optionOp]
                · have hne := ihx (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')) ⟨r, hm', hlt⟩
                  change (fragPtsTo xa (.own 1) xbs).dataMem a ⊙ (fragRwRanges xs).dataMem a ≠ none
                  cases (fragPtsTo xa (.own 1) xbs).dataMem a <;> cases hxs : (fragRwRanges xs).dataMem a <;>
                    simp_all [Iris.ORA.op, Iris.optionOp]
            exact this freezeRws hfzs_le ⟨r2, hr2, hlt2⟩ hfz_none
          cases hfz_a : (fragRwRanges freezeRws).dataMem a with
          | none => exact hfz_some hfz_a
          | some _ =>
            cases hf : fRest.dataMem a <;> rw [hfz_a, hf] at hnone <;> cases hnone
        have hfRest_code_none_rws : ∀ a, inByteRangesRaw rws a → fRest.codeMem a = none := by
          intro a hin
          cases hc : fRest.codeMem a with
          | none => rfl
          | some ag =>
            obtain ⟨_, _, hperm, _, _⟩ := hrelRest.2.2.2.1 a ag hc
            change s.mem.perm a = some Perm.rx at hperm
            rw [hperm_rw_in_rws a hin] at hperm; cases hperm
        have hfRest_code_none_fzs : ∀ a, inByteRangesRaw freezeRws a → fRest.codeMem a = none := by
          intro a hin
          cases hc : fRest.codeMem a with
          | none => rfl
          | some ag =>
            obtain ⟨_, _, hperm, _, _⟩ := hrelRest.2.2.2.1 a ag hc
            change s.mem.perm a = some Perm.rx at hperm
            rw [hperm_rw_in_fzs a hin] at hperm; cases hperm
        -- Now prove `MachineRelPropCore` on `s'` via `machineRelPropCore_iff_linux`!
        let rws' := rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)
        have hrws'_le : ∀ r ∈ rws', r.2.length ≤ 2 ^ 64 := by
          intro r hr; rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          simpa only [mem_readBytes_length] using hrws_le r0 hr0
        have hrws'_in_iff : ∀ a, inByteRangesRaw rws' a ↔ inByteRangesRaw rws a := by
          intro a; constructor
          · rintro ⟨r, hr, hlt⟩; rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
            exact ⟨r0, hr0, by simpa only [mem_readBytes_length] using hlt⟩
          · rintro ⟨r0, hr0, hlt⟩
            exact ⟨(r0.1, s'.mem.readBytes r0.1 r0.2.length), List.mem_map.mpr ⟨r0, hr0, rfl⟩,
              by simpa only [mem_readBytes_length] using hlt⟩
        have hdisj_rws : ∀ a, ✓ ((fragRwRanges rws).dataMem a) := fun a =>
          (machineRelPropOomCore_valid_parts arm64LinuxCpuView hrelRws).2.2.1 a
        have hdisj_fzs : ∀ a, ✓ ((fragRwRanges freezeRws).dataMem a) := fun a =>
          (machineRelPropOomCore_valid_parts arm64LinuxCpuView hrelFzs).2.2.1 a
        have hrel_rws' := fragRwRanges_updated_dataRel hrws_le hdisj_rws (fun a h => ⟨(hrw' a h).1, (hrw' a h).2.1⟩)
        have hrel_fzs' := fragFrozenCodeRanges_rel (m' := s'.mem) hfzs_le hdisj_fzs (fun r hr i hi => by
          let a := r.1 + BitVec.ofNat 64 i
          have hsub : (a - r.1).toNat = i := by
            have : a - r.1 = BitVec.ofNat 64 i := by dsimp [a]; bv_omega
            rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (hfzs_le r hr))]
          have hin : inByteRangesRaw freezeRws a := ⟨r, hr, by rw [hsub]; exact hi⟩
          obtain ⟨hp', hnlf', hr8', _⟩ := hfz' a hin
          obtain ⟨_, _, hr8⟩ := hfzs r hr i hi
          exact ⟨hp', hnlf', hr8'.trans hr8⟩)
        have hrws'_non := fragRwRanges_nonData rws'
        have hfzs'_non := fragFrozenCodeRanges_nonMem freezeRws
        rw [machineRelPropCore_iff_linux] at hrelRest ⊢
        rcases hrelRest with ⟨_, hRestTpidr, hRestExcl, hRestIc, hRestLin⟩
        rcases hRestLin with ⟨hRData, hRCode, hRAnon, hRBrk, hRPhys, hRFds, hRFdCr, hRIn, hROut, hRErr, hRFs, hRVa, hRSa, hRSas, hRSm, hRSp, hROom, hRMp⟩
        have hos_eq_frag :
            ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os = fRest.os := by
          change ((fragRegs (MachineRegs.ofState s')).os ⊙ ((fragRwRanges rws').os ⊙ (fragFrozenCodeRanges freezeRws).os)) ⊙ fRest.os = fRest.os
          rw [hrws'_non.2.2.2.2, hfzs'_non.2.2.2]
          show ((Iris.UORA.unit : LinuxUR) ⊙ (Iris.UORA.unit ⊙ Iris.UORA.unit)) ⊙ fRest.os = fRest.os
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        -- 1. regs
        · change ExclOptRel _ (((fragRegs (MachineRegs.ofState s')).regs ⊙ ((fragRwRanges rws').regs ⊙ (fragFrozenCodeRanges freezeRws).regs)) ⊙ fRest.regs)
          rw [hrws'_non.1, hfzs'_non.1, hfRest_regs]; exact rfl
        -- 2. tpidr
        · change DfracAgreeOptRel s'.tpidrEl0 (((fragRegs (MachineRegs.ofState s')).tpidr ⊙ ((fragRwRanges rws').tpidr ⊙ (fragFrozenCodeRanges freezeRws).tpidr)) ⊙ fRest.tpidr)
          rw [hrws'_non.2.1, hfzs'_non.2.1, htpidr]; exact hRestTpidr
        -- 3. exclBound
        · intro k hk
          change (((fragRegs (MachineRegs.ofState s')).exclBound ⊙ ((fragRwRanges rws').exclBound ⊙ (fragFrozenCodeRanges freezeRws).exclBound)) ⊙ fRest.exclBound).bound = some k at hk
          rw [hrws'_non.2.2.2.1, hfzs'_non.2.2.1] at hk
          change ((Iris.UORA.unit ⊙ (Iris.UORA.unit ⊙ Iris.UORA.unit)) ⊙ fRest.exclBound).bound = some k at hk
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hk
          dsimp only [arm64LinuxCpuView]
          rw [hexcl]; exact hRestExcl k hk
        -- 3b. icache
        · refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
          · change (((none : Option CodeCellUR) ⊙ ((fragRwRanges rws').codeMem a ⊙ (fragFrozenCodeRanges freezeRws).codeMem a)) ⊙
              fRest.codeMem a) = some ag at hag
            rw [hrws'_non.2.2.1] at hag
            by_cases h1 : inByteRangesRaw rws a
            · have h2 : ¬ inByteRangesRaw freezeRws a := hdisj_rws_fzs a h1
              rw [(fragFrozenCodeRanges_none_of_not_in hfzs_le h2).2, hfRest_code_none_rws a h1] at hag
              cases hag
            · by_cases h2 : inByteRangesRaw freezeRws a
              · exact (hfz' a h2).2.2.2.2
              · rw [(fragFrozenCodeRanges_none_of_not_in hfzs_le h2).2] at hag
                rw [option_op_none_left, option_op_none_left, option_op_none_left] at hag
                exact Nat.le_trans (hRestIc.1 a ag hag) (hicMono a)
          · have hr_rest : fRest.rxStage a = some r := by
              have hrws_rx : ∀ rs, (fragRwRanges rs).rxStage = fun _ => none := by
                intro rs; induction rs with
                | nil => rfl
                | cons _ _ ih => funext b; change Iris.ORA.op (none : Option RxStageUR) _ = none; rw [ih]; rfl
              have hfzs_rx : ∀ fs, (fragFrozenCodeRanges fs).rxStage = fun _ => none := by
                intro fs; induction fs with
                | nil => rfl
                | cons _ _ ih =>
                  funext b
                  change Iris.ORA.op (Iris.ORA.op (none : Option RxStageUR) none) _ = none
                  rw [ih]; rfl
              change (((none : Option RxStageUR) ⊙ ((fragRwRanges rws').rxStage a ⊙ (fragFrozenCodeRanges freezeRws).rxStage a)) ⊙
                fRest.rxStage a) = some r at hr
              rw [hrws_rx rws', hfzs_rx freezeRws, option_op_none_left, option_op_none_left, option_op_none_left] at hr
              exact hr
            obtain ⟨b, hag, hp0, hnlf0, hr80, hrank0⟩ := hRestIc.2 a r hr_rest
            have hnot1 : ¬ inByteRangesRaw rws a := fun h1 => by
              have hpw := hperm_rw_in_rws a h1
              change s.mem.perm a = some Perm.rx at hp0
              rw [hpw] at hp0; cases hp0
            have hnot2 : ¬ inByteRangesRaw freezeRws a := fun h2 => by
              have hpw := hperm_rw_in_fzs a h2
              change s.mem.perm a = some Perm.rx at hp0
              rw [hpw] at hp0; cases hp0
            obtain ⟨hp, hnlf, hr8, _⟩ := hout' a hnot1 hnot2
            exact ⟨b, hag, hp.trans hp0, hnlf.trans hnlf0, hr8.trans hr80, Nat.le_trans hrank0 (hicMono a)⟩
        -- 4. dataMem
        · intro a c hc
          change (((none : Option DataCellUR) ⊙ ((fragRwRanges rws').dataMem a ⊙ (fragFrozenCodeRanges freezeRws).dataMem a)) ⊙
            fRest.dataMem a) = some c at hc
          by_cases h1 : inByteRangesRaw rws a
          · have h2 : ¬ inByteRangesRaw freezeRws a := hdisj_rws_fzs a h1
            rw [(fragFrozenCodeRanges_none_of_not_in hfzs_le h2).1, hfRest_data_none_rws a h1] at hc
            rw [option_op_none_left, option_op_none_right, option_op_none_right] at hc
            exact hrel_rws' a c hc
          · by_cases h2 : inByteRangesRaw freezeRws a
            · have h1' : ¬ inByteRangesRaw rws' a := fun h => h1 ((hrws'_in_iff a).mp h)
              rw [fragRwRanges_dataMem_none_of_not_in hrws'_le h1', hfRest_data_none_fzs a h2] at hc
              rw [option_op_none_left, option_op_none_left, option_op_none_right] at hc
              exact hrel_fzs'.1 a c hc
            · have h1' : ¬ inByteRangesRaw rws' a := fun h => h1 ((hrws'_in_iff a).mp h)
              rw [fragRwRanges_dataMem_none_of_not_in hrws'_le h1',
                  (fragFrozenCodeRanges_none_of_not_in hfzs_le h2).1] at hc
              rw [option_op_none_left, option_op_none_left, option_op_none_left] at hc
              obtain ⟨hp, hnlf, hr8, _⟩ := hout' a h1 h2
              have hd0 := hRData a c hc
              dsimp only [arm64LinuxCpuView] at hd0 ⊢
              rcases c with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
              · exact ⟨hp.trans hd0.1, hnlf.trans hd0.2⟩
              · exact ⟨hp.trans hd0.1, hnlf.trans hd0.2⟩
              · exact ⟨hp.trans hd0.1, hr8.trans hd0.2.1, hnlf.trans hd0.2.2⟩
              · exact hp.trans hd0
              · exact hd0
              · obtain ⟨hdq, b, hag, hnlf0, hr80, hperm0⟩ := hd0
                refine ⟨hdq, b, hag, hnlf.trans hnlf0, hr8.trans hr80, ?_⟩
                cases dq <;> rwa [hp]
              · exact hd0
        -- 5. codeMem
        · intro a ag hag
          change (((none : Option (Iris.Agree (DiscreteVal (BitVec 8)))) ⊙ ((fragRwRanges rws').codeMem a ⊙ (fragFrozenCodeRanges freezeRws).codeMem a)) ⊙
            fRest.codeMem a) = some ag at hag
          rw [hrws'_non.2.2.1] at hag
          by_cases h1 : inByteRangesRaw rws a
          · have h2 : ¬ inByteRangesRaw freezeRws a := hdisj_rws_fzs a h1
            rw [(fragFrozenCodeRanges_none_of_not_in hfzs_le h2).2, hfRest_code_none_rws a h1] at hag
            cases hag
          · by_cases h2 : inByteRangesRaw freezeRws a
            · rw [hfRest_code_none_fzs a h2] at hag
              rw [option_op_none_left, option_op_none_left, option_op_none_right] at hag
              exact hrel_fzs'.2 a ag hag
            · rw [(fragFrozenCodeRanges_none_of_not_in hfzs_le h2).2] at hag
              rw [option_op_none_left, option_op_none_left, option_op_none_left] at hag
              obtain ⟨hp, hnlf, hr8, _⟩ := hout' a h1 h2
              obtain ⟨b, hb, hp0, hnlf0, hr80⟩ := hRCode a ag hag
              dsimp only [arm64LinuxCpuView] at hp0 hnlf0 hr80 ⊢
              exact ⟨b, hb, hp.trans hp0, hnlf.trans hnlf0, hr8.trans hr80⟩
        -- 6..19. os fields (all untouched, `s'.os = s.os`, `hmapped_eq`, `hanon_eq`, `hunmap`)
        · intro a ag hag
          change ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.anonMem a = some ag at hag
          rw [hos_eq_frag] at hag
          obtain ⟨hb, ha, hns⟩ := hRAnon a ag hag
          dsimp only [arm64LinuxCpuView] at ha hns ⊢
          exact ⟨hb, fun hm => (hanon_eq a).trans (ha (hmapped_eq a ▸ hm)), hos ▸ hns⟩
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.brk
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRBrk
        · change ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.physBudget.val ≤ _
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRPhys
        · change FdsRel s'.os.fs ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os
          rw [hos_eq_frag, hos]; exact hRFds
        · change ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.fdCredit.val ≤ _
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRFdCr
        · show ExclOptRel (StdinViewRel s'.os
              (((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.stdout))
            (((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.stdin)
          rw [hos_eq_frag, hos]; exact hRIn
        · show ExclOptRel (StdoutViewRel s'.os
              (((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.stderr))
            (((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.stdout)
          rw [hos_eq_frag, hos]; exact hROut
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.stderr
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRErr
        · change DfracAgreePredOptRel (FsViewRel s'.os) ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.fsEntries
          rw [hos_eq_frag, hos]; exact hRFs
        · change VaSlotsRelCore _ _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.vaSlots
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag]; exact vaSlotsRelCore_congr_unmapped hunmap hRVa
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.sigActions
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRSa
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.sigAltStack
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRSas
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.sigMask
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRSm
        · change ExclOptRel _ ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.sigPending
          dsimp only [arm64LinuxCpuView]; rw [hos_eq_frag, hos]; exact hRSp
        · intro ag hag
          change ((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.oomMode = some ag at hag
          rw [hos_eq_frag] at hag; exact hROom ag hag
        · intro p
          change MappedPageOptRel s'.mem p (((fragRegs (MachineRegs.ofState s') ⊙ (fragRwRanges rws' ⊙ fragFrozenCodeRanges freezeRws)) ⊙ fRest).os.mappedPages p)
          rw [hos_eq_frag]
          exact mappedPageOptRel_mono_mapped (fun a hm => by
            by_cases h1 : inByteRangesRaw rws a
            · have hp' := (hrw' a h1).1; change s'.mem.perm a = some Perm.rw at hp'
              show (s'.mem.perm a).mapped = true; rw [hp']; rfl
            · by_cases h2 : inByteRangesRaw freezeRws a
              · have hp' := (hfz' a h2).1; change s'.mem.perm a = some Perm.rx at hp'
                show (s'.mem.perm a).mapped = true; rw [hp']; rfl
              · have hp' := (hout' a h1 h2).1
                show (s'.mem.perm a).mapped = true; rw [hp']; exact hm) (hRMp p)
    exact hmono mon s [] rfl hsr
  · intro _ s' hd
    have hpost_eq :
        fStatic ⊙ fragRegs (MachineRegs.ofState s') ⊙
          fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
          fragFrozenCodeRanges freezeRws =
        fragOptCpuProfile cpuOpt ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
          fragRegs (MachineRegs.ofState s') ⊙
          fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
          fragFrozenCodeRanges freezeRws := by
      dsimp only [fStatic, fCpu]; ac_rfl
    rw [hpost_eq]
    exact hbupd s' hd

/-- Raw range-footprint `MonStepReachesTrace prog` → `ReachesRawCore` lifting rule supporting:
    - read-only executable code slices `codes` (`codeAt`),
    - read-only/fractional data slices `ros` (`ptsTo`),
    - exclusive writable slices `rws` updated in-place (`ptsTo .full`),
    - exclusive writable slices `freezeRws` frozen to RX (`ptsTo .full` → `codeAt ∗ ptsTo .discarded`),
    followed by an arbitrary frame-preserving `|==>` post-update `hbupd`. -/
theorem reachesRaw_prog_of_stepReaches_bupd {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws freezeRws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hstepReaches : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      s.sve.pendingMovprfx = none →
      memMatchesCodeRangesRaw s.mem codes →
      icacheMatchesCodeRangesRaw s.icache codes →
      memMatchesRoRangesRaw s.mem ros →
      memMatchesRwRangesRaw s.mem rws →
      memMatchesRwRangesRaw s.mem freezeRws →
      MonStepReachesTrace prog (fun _ s' _ =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRangesRaw rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRangesRaw freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
          5 ≤ (s'.icache a).rank) ∧
        (∀ a, ¬ inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) mon s [])
    (hbupd : ∀ s', done s' →
      ownFrag (fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs (MachineRegs.ofState s') ⊙
        fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
        fragFrozenCodeRanges freezeRws) ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc
      (ownFrag (fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws))
      post := by
  have h := reachesRaw_prog_of_stepReaches_bupd_gen (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb) none
    (codes := codes) (ros := ros) (rws := rws) (freezeRws := freezeRws)
    (done := done) (post := post)
    (fun mon s h1 h2 h3 h4 h5 h6 _ h7 h8 h9 h10 h11 =>
      hstepReaches mon s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
    (fun s' hd => by
      have heq : fragOptCpuProfile none ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
          fragRegs (MachineRegs.ofState s') ⊙
          fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
          fragFrozenCodeRanges freezeRws =
          fragCodeRanges codes ⊙ fragRoRanges ros ⊙
          fragRegs (MachineRegs.ofState s') ⊙
          fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
          fragFrozenCodeRanges freezeRws := by
        change Iris.UORA.unit ⊙ _ ⊙ _ ⊙ _ ⊙ _ ⊙ _ = _
        rw [Iris.UORA.unit_left_id]
      rw [heq]; exact hbupd s' hd)
  have heq_pre : fragOptCpuProfile none ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
      fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws =
      fragCodeRanges codes ⊙ fragRoRanges ros ⊙
      fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws := by
    change Iris.UORA.unit ⊙ _ ⊙ _ ⊙ _ ⊙ _ ⊙ _ = _
    rw [Iris.UORA.unit_left_id]
  rwa [heq_pre] at h

/-- `CpuProfile`-aware variant of `reachesRaw_prog_of_stepReaches_bupd`: carries
    `fragCpuProfile c` in the precondition and exposes `s.cpu = c` in `hstepReaches`. -/
theorem reachesRaw_prog_of_stepReaches_bupd_cpu {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (c : CpuProfile)
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws freezeRws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hstepReaches : ∀ (mon : Bool) (s : State),
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      s.sve.pendingMovprfx = none →
      s.cpu = c →
      memMatchesCodeRangesRaw s.mem codes →
      icacheMatchesCodeRangesRaw s.icache codes →
      memMatchesRoRangesRaw s.mem ros →
      memMatchesRwRangesRaw s.mem rws →
      memMatchesRwRangesRaw s.mem freezeRws →
      MonStepReachesTrace prog (fun _ s' _ =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRangesRaw rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRangesRaw freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
          5 ≤ (s'.icache a).rank) ∧
        (∀ a, ¬ inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) mon s [])
    (hbupd : ∀ s', done s' →
      ownFrag (fragCpuProfile c ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs (MachineRegs.ofState s') ⊙
        fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
        fragFrozenCodeRanges freezeRws) ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc
      (ownFrag (fragCpuProfile c ⊙ fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws))
      post :=
  reachesRaw_prog_of_stepReaches_bupd_gen (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb) (some c)
    (codes := codes) (ros := ros) (rws := rws) (freezeRws := freezeRws)
    (done := done) (post := post)
    (fun mon s h1 h2 h3 h4 h5 h6 hcpu h7 h8 h9 h10 h11 =>
      hstepReaches mon s h1 h2 h3 h4 h5 h6 (hcpu c rfl) h7 h8 h9 h10 h11)
    hbupd

/-- Convenience wrapper for `reachesRaw_prog_of_stepReaches_bupd` taking a plain
    `StepReaches prog` together with a `NoLlscStore` proof on reachable running states. -/
theorem reachesRaw_prog_of_stepReaches_bupd_noLlsc {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws freezeRws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hstepReaches : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedCore arm64LinuxCpuView.vaCfg.vaLimit s.mem →
      SigStateInvCore s.os →
      s.sve.pendingMovprfx = none →
      memMatchesCodeRangesRaw s.mem codes →
      icacheMatchesCodeRangesRaw s.icache codes →
      memMatchesRoRangesRaw s.mem ros →
      memMatchesRwRangesRaw s.mem rws →
      memMatchesRwRangesRaw s.mem freezeRws →
      (∀ u, Steps prog s u → u.status = .Running → NoLlscStore u) ∧
      StepReaches prog (fun s' =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        s'.fpcr = s.fpcr ∧
        s'.sve.pendingMovprfx = s.sve.pendingMovprfx ∧
        (∀ a, inByteRangesRaw rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRangesRaw freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a ∧
          5 ≤ (s'.icache a).rank) ∧
        (∀ a, ¬ inByteRangesRaw rws a → ¬ inByteRangesRaw freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, (s.icache a).rank ≤ (s'.icache a).rank)) s)
    (hbupd : ∀ s', done s' →
      ownFrag (fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs (MachineRegs.ofState s') ⊙
        fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ⊙
        fragFrozenCodeRanges freezeRws) ⊢ |==> post s'.pc) :
    ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc
      (ownFrag (fragCodeRanges codes ⊙ fragRoRanges ros ⊙
        fragRegs rb ⊙ fragRwRanges rws ⊙ fragRwRanges freezeRws))
      post :=
  reachesRaw_prog_of_stepReaches_bupd
    (fun mon s hrun hpc hrb hva hsig hmov hcodes hicCodes hros hrws hfzs =>
      let ⟨hnoLlsc, hsr⟩ := hstepReaches s hrun hpc hrb hva hsig hmov hcodes hicCodes hros hrws hfzs
      monStepReachesTrace_of_stepReaches_noLlsc (mon0 := mon) (tr0 := []) hsr hnoLlsc)
    hbupd

end AtomSep
