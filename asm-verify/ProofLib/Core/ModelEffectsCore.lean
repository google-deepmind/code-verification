/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.WorldCore
public import ProofLib.Core.ModelCore
public import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Effect-Trace Operational Model & Adequacy (`ProofLib.Core.ModelEffectsCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Factors the architecture-independent effect-traced operational model over
  `AsmCore.Effect DivW` and `WorldURCore V DivW` so concrete ISA backends supply only their
  `LinuxEffArch` witness and ISA-specific instruction/syscall effect rules:
  1. Inductive traced total-safety witness `SafeRunEffCore` and projections to
     `ProcessExitsWith`, `ProcessPartialRunsTo`, and `ProcessRunsTo`.
  2. Continuation-passing traced execution anchor `ExecAtEffRawCore`, `bupd_execAtEffRawCore`,
     and `execAtEffRawCore_mono`.
  3. Composable orthogonal channel specifications (`EffFragStepCore`, `RawSlotSpecCore`,
     `CtSlotSpecCore`, `SyscSlotSpecCore`, `MemSlotSpecCore`, `DitSlotSpecCore`,
     `EffFragStepCore.of_channels`) and exit observations (`EffExitObsRawCore`).
  4. Generic traced single-step transition rules `step_exec_eff_frag_mon_raw_core` /
     `step_exec_eff_frag_oom_mon_raw_core` / `step_exec_eff_frag_if_mon_core` and fixed-PC
     continuation helper `cont_fixed_pc_eff_core`.
  5. Initial effect-channel fragment (`initEffFragCore`, `ownEffFragCore_initEffFragCore`) and
     budgeted / OOM traced adequacy (`adequacy_safeRunTraceEffMon_raw_core`,
     `adequacy_safeRunEff_raw_budget_core`, `adequacy_safeRunEffOomOrMon_raw_core`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Traced Inductive Total Safety (`SafeRunEffCore`) -/

/-- Inductive total-correctness witness over a small-step relation `stepRel` accumulating
    `stepEffects s s'` along every execution branch. -/
inductive SafeRunEffCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) :
    List Eff → State → Prop where
  | exited {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s
  | signaled {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s
  | step {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunEffCore statusOf osOf stepRel stepEffects onExit (eff ++ stepEffects s s') s') :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s

namespace SafeRunEffCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Eff} {s : State}
    (h : SafeRunEffCore statusOf osOf stepRel stepEffects onExit1 eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_exits {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → List M.Effect → Prop} {eff : List M.Effect} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit eff s0) :
    ∃ out tr, ProcessExitsWith M M.defaultProg s0 out tr ∧ onExit out (eff ++ tr) := by
  induction h with
  | exited hst hout =>
    exact ⟨ProcessOutcome.ofOsState _ (M.osOf _), [],
      ⟨_, L.stepsTrace_refl _, Or.inl ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | signaled hst hout =>
    exact ⟨ProcessOutcome.ofOsSignal _ (M.osOf _), [],
      ⟨_, L.stepsTrace_refl _, Or.inr ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨out, tr, ⟨sf, hsteps, hterm⟩, hout⟩ := ih s' hstep
    refine ⟨out, _, ⟨sf, L.stepsTrace_step hstep hsteps, hterm⟩, ?_⟩
    simpa [List.append_assoc] using hout

theorem stepsTrace_inv {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → List M.Effect → Prop}
    {eff tr : List M.Effect} {s0 s' : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit eff s0)
    (hsteps : M.StepsTrace M.defaultProg s0 s' tr) :
    SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit (eff ++ tr) s' := by
  refine L.stepsTrace_ind
    (P := fun a b tr' => ∀ eff0,
      SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
        (L.stepEffects M.defaultProg) onExit eff0 a →
      SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
        (L.stepEffects M.defaultProg) onExit (eff0 ++ tr') b)
    (fun _ eff0 ha => by simpa using ha)
    (fun s1 s2 _ _ h1 _ ih eff0 ha => by
      cases ha with
      | exited hst _ =>
        have hr := L.step_status_running h1; rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := L.step_status_running h1; rw [hst] at hr; cases hr
      | step _ _ hnext =>
        have hres := ih (eff0 ++ L.stepEffects M.defaultProg s1 s2) (hnext _ h1)
        simpa [List.append_assoc] using hres)
    hsteps eff h

theorem to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => False) tracePost := by
  intro s' tr hsteps
  refine ⟨trivial, ?_⟩
  have hinv := stepsTrace_inv L h hsteps
  simp only [List.nil_append] at hinv
  cases hinv with
  | exited hst hout =>
    exact Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | signaled hst hout =>
    exact Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- `SafeRunEffCore` implies trusted `ProcessRunsTo M M.defaultProg` with `tracePost`. -/
theorem to_processRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => False) tracePost := by
  unfold ProcessRunsTo
  generalize heff : ([] : List M.Effect) = eff at h ⊢
  clear heff
  induction h with
  | exited hst hout =>
    exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | signaled hst hout =>
    exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | step hrun hprog _ ih =>
    exact L.stepReachesTrace_step hrun hprog ih

end SafeRunEffCore

/-- Stop-predicate-aware inductive traced total-safety witness over `stepRel` accumulating both
    the state trace `tr` (for stop/horizon checks) and the effect trace `eff`. -/
inductive SafeRunTraceEffCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop)
    (onStop : StopPredCore State) :
    List State → List Eff → State → Prop where
  | exited {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | signaled {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | stop {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr s) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | step {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop
          (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s

namespace SafeRunTraceEffCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop : StopPredCore State}
    (himp : ∀ out eff, onExit1 out eff → onExit2 out eff)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit1 onStop tr eff s) :
    SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit2 onStop tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunEff {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : StopPredCore State}
    (hnoStop : ∀ tr s, ¬ onStop tr s)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop _ hstop => exact False.elim (hnoStop _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTrace {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State}
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop tr eff s) :
    SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTrace {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State}
    {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s) (eff : List Eff) :
    SafeRunTraceEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffCore

/-- OOM-tolerant traced inductive safety predicate: like `SafeRunEffCore` without a stop
    predicate, additionally permitting `.OutOfMemory` termination. -/
inductive SafeRunEffOomCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) : List Eff → State → Prop where
  | exited {eff : List Eff} {s : State} {code : BitVec 64} :
      statusOf s = .Exited code →
      onExit (ProcessOutcome.ofOsState code (osOf s)) eff →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | signaled {eff : List Eff} {s : State} {sig : BitVec 7} :
      statusOf s = .Signaled sig →
      onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | oom {eff : List Eff} {s : State} :
      statusOf s = .OutOfMemory →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | step {eff : List Eff} {s : State} :
      statusOf s = .Running →
      (∃ s', stepRel s s') →
      (∀ s', stepRel s s' →
        SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit (eff ++ stepEffects s s') s') →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s

namespace SafeRunEffOomCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit1 eff s) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) eff s) :
    SafeRunOomCore statusOf osOf stepRel onExit s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {s : State}
    (h : SafeRunOomCore statusOf osOf stepRel onExit s) (eff : List Eff) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunEffOomCore

/-- OOM-tolerant traced demonic safety witness parameterized by an OOM-mode stop predicate
    `onOomStop` (mirroring `SafeRunOomOrCore`). -/
inductive SafeRunEffOomOrCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onOomStop : State → Prop) :
    List Eff → State → Prop where
  | exited {s : State} {code : BitVec 64} {eff : List Eff} :
      statusOf s = .Exited code →
      onExit (ProcessOutcome.ofOsState code (osOf s)) eff →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | signaled {s : State} {sig : BitVec 7} {eff : List Eff} :
      statusOf s = .Signaled sig →
      onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | oom {s : State} {eff : List Eff} :
      statusOf s = .OutOfMemory →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | stop {s : State} {eff : List Eff} :
      statusOf s = .Running →
      onOomStop s →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | step {s : State} {eff : List Eff} :
      statusOf s = .Running →
      (∃ s', stepRel s s') →
      (∀ s', stepRel s s' →
        SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop (eff ++ stepEffects s s') s') →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s

namespace SafeRunEffOomOrCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop} {onOomStop : State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit1 onOomStop eff s) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit2 onOomStop eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop eff s) :
    SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {s : State}
    (h : SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s) (eff : List Eff) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

theorem to_safeRunEffOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit (fun _ => False) eff s) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop _ hstop => exact False.elim hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

end SafeRunEffOomOrCore

/-- Exclusive-monitor-tracked stop-predicate-aware inductive traced total-safety witness over
    `stepRel` accumulating both the state trace `tr` and the effect trace `eff`. -/
inductive SafeRunTraceEffMonCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop)
    (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop)
    (onStop : StopPredMonCore State) :
    Bool → List State → List Eff → State → Prop where
  | exited {mon : Bool} {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | signaled {mon : Bool} {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | stop {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop mon tr s) :
      SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | step {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hmon : monReady s mon)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop
          (monNext s s' mon) (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s

namespace SafeRunTraceEffMonCore

theorem mono_exit {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop : StopPredMonCore State}
    (himp : ∀ out eff, onExit1 out eff → onExit2 out eff)
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit1 onStop mon tr eff s) :
    SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit2 onStop mon tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem mono_stop {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop}
    {onStop1 onStop2 : StopPredMonCore State}
    (himp : ∀ mon tr s, onStop1 mon tr s → onStop2 mon tr s)
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop1 mon tr eff s) :
    SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop2 mon tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun (himp _ _ _ hstop)
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem to_safeRunTraceEff {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : StopPredCore State}
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit (fun _ => onStop) mon tr eff s) :
    SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s := by
  generalize hpred : (fun (_ : Bool) => onStop) = pred at h
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => subst hpred; exact .stop hrun hstop
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTraceMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onStop mon tr eff s) :
    SafeRunTraceMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem of_safeRunTraceMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s)
    (eff : List Eff) :
    SafeRunTraceEffMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onStop mon tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffMonCore

/-- Exclusive-monitor-tracked OOM-tolerant traced demonic safety witness parameterized by an
    OOM-mode stop predicate `onOomStop` (mirroring `SafeRunOomOrMonCore`). -/
inductive SafeRunEffOomOrMonCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop) (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop) (onOomStop : Bool → State → Prop) :
    Bool → List Eff → State → Prop where
  | exited {mon : Bool} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s
  | signaled {mon : Bool} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s
  | oom {mon : Bool} {eff : List Eff} {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s
  | stop {mon : Bool} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onOomStop mon s) :
      SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s
  | step {mon : Bool} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hmon : monReady s mon)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop
          (monNext s s' mon) (eff ++ stepEffects s s') s') :
      SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s

namespace SafeRunEffOomOrMonCore

theorem mono_exit {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop} {onOomStop : Bool → State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit1 onOomStop mon eff s) :
    SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit2 onOomStop mon eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem mono_stop {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop1 onOomStop2 : Bool → State → Prop}
    (himp : ∀ mon s, onOomStop1 mon s → onOomStop2 mon s)
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop1 mon eff s) :
    SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop2 mon eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun (himp _ _ hstop)
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem to_safeRunEffOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop : State → Prop}
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit (fun _ => onOomStop) mon eff s) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s := by
  generalize hpred : (fun (_ : Bool) => onOomStop) = pred at h
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => subst hpred; exact .stop hrun hstop
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOomOrMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onOomStop mon eff s) :
    SafeRunOomOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop mon s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem of_safeRunOomOrMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {mon : Bool} {s : State}
    (h : SafeRunOomOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop mon s)
    (eff : List Eff) :
    SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onOomStop mon eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog fun s' hs' => ih s' hs' _

end SafeRunEffOomOrMonCore

/-- Inductive demonic safety witness for traced `stepRel` execution from `(eff, s)` allowing
    termination satisfying `onExit`, `ExecStatus.OutOfMemory` satisfying `onOom`, or an OOM-mode
    stop predicate `onOomStop`. -/
inductive SafeRunEffOomInvOrCore {State Eff : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onOomStop : State → Prop)
    (onOom : State → Prop) : List Eff → State → Prop where
  | exited {s : State} {code : BitVec 64} {eff : List Eff} :
      statusOf s = .Exited code →
      onExit (ProcessOutcome.ofOsState code (osOf s)) eff →
      SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s
  | signaled {s : State} {sig : BitVec 7} {eff : List Eff} :
      statusOf s = .Signaled sig →
      onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff →
      SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s
  | oom {s : State} {eff : List Eff} :
      statusOf s = .OutOfMemory →
      onOom s →
      SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s
  | stop {s : State} {eff : List Eff} :
      statusOf s = .Running →
      onOomStop s →
      SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s
  | step {s : State} {eff : List Eff} :
      statusOf s = .Running →
      (∃ s', stepRel s s') →
      (∀ s', stepRel s s' →
        SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom
          (eff ++ stepEffects s s') s') →
      SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s

namespace SafeRunEffOomInvOrCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop} {onOomStop onOom : State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit1 onOomStop onOom eff s) :
    SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit2 onOomStop onOom eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOomInvOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop onOom : State → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop onOom eff s) :
    SafeRunOomInvOrCore statusOf osOf stepRel onExit onOomStop onOom s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunOomInvOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop onOom : State → Prop} {s : State}
    (h : SafeRunOomInvOrCore statusOf osOf stepRel onExit onOomStop onOom s) (eff : List Eff) :
    SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop onOom eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

theorem to_safeRunEffOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop onOom : State → Prop}
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst _ => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

end SafeRunEffOomInvOrCore

/-- Exclusive-monitor-tracked OOM-tolerant traced demonic safety witness combining `onOom`
    invariant preservation and `monReady`/`monNext` tracking (mirroring `SafeRunOomInvOrMonCore`). -/
inductive SafeRunEffOomInvOrMonCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop) (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop) (onOomStop : Bool → State → Prop)
    (onOom : State → Prop) : Bool → List Eff → State → Prop where
  | exited {mon : Bool} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s
  | signaled {mon : Bool} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s
  | oom {mon : Bool} {eff : List Eff} {s : State}
      (hst : statusOf s = .OutOfMemory)
      (hoom : onOom s) :
      SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s
  | stop {mon : Bool} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onOomStop mon s) :
      SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s
  | step {mon : Bool} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hmon : monReady s mon)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom
          (monNext s s' mon) (eff ++ stepEffects s s') s') :
      SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s

namespace SafeRunEffOomInvOrMonCore

theorem mono_exit {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit1 onOomStop onOom mon eff s) :
    SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit2 onOomStop onOom mon eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem mono_stop {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop1 onOomStop2 : Bool → State → Prop}
    {onOom : State → Prop}
    (himp : ∀ mon s, onOomStop1 mon s → onOomStop2 mon s)
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop1 onOom mon eff s) :
    SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop2 onOom mon eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun (himp _ _ hstop)
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem to_safeRunEffOomOrMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop} {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop onOom mon eff s) :
    SafeRunEffOomOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onOomStop mon eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst _ => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem to_safeRunEffOomInvOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop onOom : State → Prop}
    {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit (fun _ => onOomStop) onOom mon eff s) :
    SafeRunEffOomInvOrCore statusOf osOf stepRel stepEffects onExit onOomStop onOom eff s := by
  generalize hpred : (fun (_ : Bool) => onOomStop) = pred at h
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => subst hpred; exact .stop hrun hstop
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunEffOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onOomStop : State → Prop}
    {onOom : State → Prop} {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext onExit (fun _ => onOomStop) onOom mon eff s) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s :=
  (to_safeRunEffOomInvOr h).to_safeRunEffOomOr

theorem to_safeRunOomInvOrMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop} {mon : Bool} {eff : List Eff} {s : State}
    (h : SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onOomStop onOom mon eff s) :
    SafeRunOomInvOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop onOom mon s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem of_safeRunOomInvOrMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onOomStop : Bool → State → Prop}
    {onOom : State → Prop} {mon : Bool} {s : State}
    (h : SafeRunOomInvOrMonCore statusOf osOf stepRel monReady monNext onExit onOomStop onOom mon s)
    (eff : List Eff) :
    SafeRunEffOomInvOrMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) onOomStop onOom mon eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst hoom => exact .oom hst hoom
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog fun s' hs' => ih s' hs' _

end SafeRunEffOomInvOrMonCore

/-- Reflexive-transitive closure of `stepRel` accumulating per-step effects. -/
inductive StepsTraceRelCore {State Eff : Type} (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff) : State → State → List Eff → Prop where
  | refl (s : State) : StepsTraceRelCore stepRel stepEffects s s []
  | step {s1 s2 s3 : State} {tr : List Eff} :
      stepRel s1 s2 →
      StepsTraceRelCore stepRel stepEffects s2 s3 tr →
      StepsTraceRelCore stepRel stepEffects s1 s3 (stepEffects s1 s2 ++ tr)

theorem stepsTraceRelCore_to_stepsRelCore {State Eff : Type} {stepRel : State → State → Prop}
    {stepEffects : State → State → List Eff} {s1 s2 : State} {tr : List Eff}
    (h : StepsTraceRelCore stepRel stepEffects s1 s2 tr) :
    StepsRelCore stepRel s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step h1 ih

theorem stepsRelCore_to_stepsTraceRelCore {State Eff : Type} {stepRel : State → State → Prop}
    (stepEffects : State → State → List Eff) {s1 s2 : State}
    (h : StepsRelCore stepRel s1 s2) :
    ∃ tr, StepsTraceRelCore stepRel stepEffects s1 s2 tr := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, .step h1 htr⟩

/-- Partial + OOM traced safety over `stepRel` starting from accumulated effects `eff`. -/
def PartialOomRunEffCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (eff : List Eff) (s : State) : Prop :=
  ∀ sf tr, StepsTraceRelCore stepRel stepEffects s sf tr →
    (∃ code, statusOf sf = .Exited code ∧
      onExit (ProcessOutcome.ofOsState code (osOf sf)) (eff ++ tr)) ∨
    (∃ sig, statusOf sf = .Signaled sig ∧
      onExit (ProcessOutcome.ofOsSignal sig (osOf sf)) (eff ++ tr)) ∨
    statusOf sf = .OutOfMemory ∨
    (statusOf sf = .Running ∧ ∃ sf', stepRel sf sf')

/-- OOM-tolerant traced safety witness parameterized by an explicit history-and-effect stop
    predicate `onStop` (mirroring `SafeRunTraceOomCore`). -/
inductive SafeRunTraceEffOomCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : List State → List Eff → State → Prop) :
    List State → List Eff → State → Prop where
  | exited {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | signaled {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | oom {tr : List State} {eff : List Eff} {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | stop {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr eff s) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | step {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop
          (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s

/-- Trace-relative OOM-tolerant traced partial safety: for every finite horizon `H`,
    `SafeRunTraceEffOomCore` holds with exit postcondition `onExit` and stop predicate
    `addHorizonCore onStop (some H)`. -/
def PartialOomRunEffRelCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : List State → State → Prop)
    (tr : List State) (eff : List Eff) (s : State) : Prop :=
  ∀ H : Nat, SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit
    (fun tr' _ u => addHorizonCore onStop (some H) tr' u) tr eff s

/-- Relaxed traced stop predicate for OOM-partial mode. -/
def oomRelaxStopEffCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : List State → State → Prop) :
    List State → List Eff → State → Prop :=
  fun tr eff u =>
    onStop tr u ∨ PartialOomRunEffRelCore statusOf osOf stepRel stepEffects onExit onStop tr eff u

namespace SafeRunTraceEffOomCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop1 onStop2 : List State → List Eff → State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    (hstopImp : ∀ tr eff u, onStop1 tr eff u → onStop2 tr eff u)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit1 onStop1 tr eff s) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit2 onStop2 tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun (hstopImp _ _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTraceOom_plain {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (fun tr' _ u => onStop tr' u) tr eff s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTraceOom_plain {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s) (eff : List Eff) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (fun tr' _ u => onStop tr' u) tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

theorem to_safeRunTraceOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (oomRelaxStopEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop)
      tr eff s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit
      (oomRelaxStopCore statusOf osOf stepRel onExit onStop) tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · exact Or.inr fun H => to_safeRunTraceOom_plain (hpart H)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTraceOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit
      (oomRelaxStopCore statusOf osOf stepRel onExit onStop) tr s) (eff : List Eff) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (oomRelaxStopEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop)
      tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · exact Or.inr fun H => of_safeRunTraceOom_plain (hpart H) eff
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffOomCore

/-- Exclusive-monitor-tracked OOM-tolerant traced safety witness parameterized by an explicit
    monitor-and-history-and-effect stop predicate `onStop`. -/
inductive SafeRunTraceEffOomMonCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop) (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop)
    (onStop : Bool → List State → List Eff → State → Prop) :
    Bool → List State → List Eff → State → Prop where
  | exited {mon : Bool} {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | signaled {mon : Bool} {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | oom {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | stop {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop mon tr eff s) :
      SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s
  | step {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hmon : monReady s mon)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop
          (monNext s s' mon) (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff s

/-- Exclusive-monitor-tracked OOM-tolerant traced partial safety relative to `onStop`. -/
def PartialOomRunEffMonCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop) (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : StopPredMonCore State)
    (mon : Bool) (tr : List State) (eff : List Eff) (s : State) : Prop :=
  ∀ H : Nat, SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext
    onExit (fun m tr' _ u => addHorizonMonCore onStop (some H) m tr' u) mon tr eff s

/-- Exclusive-monitor-tracked relaxed traced stop predicate for OOM-partial mode. -/
def oomRelaxStopEffMonCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (monReady : State → Bool → Prop) (monNext : State → State → Bool → Bool)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : StopPredMonCore State) :
    Bool → List State → List Eff → State → Prop :=
  fun mon tr eff u =>
    onStop mon tr u ∨
    PartialOomRunEffMonCore statusOf osOf stepRel stepEffects monReady monNext onExit onStop mon tr eff u

namespace SafeRunTraceEffOomMonCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop1 onStop2 : Bool → List State → List Eff → State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    (hstopImp : ∀ mon tr eff u, onStop1 mon tr eff u → onStop2 mon tr eff u)
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit1 onStop1 mon tr eff s) :
    SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit2 onStop2 mon tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun (hstopImp _ _ _ _ hstop)
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem to_safeRunTraceEffOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : List State → List Eff → State → Prop}
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext onExit
      (fun _ => onStop) mon tr eff s) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTraceOomMon_plain {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) (fun m tr' _ u => onStop m tr' u) mon tr eff s) :
    SafeRunTraceOomMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem of_safeRunTraceOomMon_plain {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceOomMonCore statusOf osOf stepRel monReady monNext onExit onStop mon tr s)
    (eff : List Eff) :
    SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out) (fun m tr' _ u => onStop m tr' u) mon tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog fun s' hs' => ih s' hs' _

theorem to_safeRunTraceOomMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out)
      (oomRelaxStopEffMonCore statusOf osOf stepRel stepEffects monReady monNext (fun out _ => onExit out) onStop)
      mon tr eff s) :
    SafeRunTraceOomMonCore statusOf osOf stepRel monReady monNext onExit
      (oomRelaxStopMonCore statusOf osOf stepRel monReady monNext onExit onStop) mon tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · exact Or.inr fun H => to_safeRunTraceOomMon_plain (hpart H)
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog ih

theorem of_safeRunTraceOomMon {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {monReady : State → Bool → Prop} {monNext : State → State → Bool → Bool}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredMonCore State}
    {mon : Bool} {tr : List State} {s : State}
    (h : SafeRunTraceOomMonCore statusOf osOf stepRel monReady monNext onExit
      (oomRelaxStopMonCore statusOf osOf stepRel monReady monNext onExit onStop) mon tr s) (eff : List Eff) :
    SafeRunTraceEffOomMonCore statusOf osOf stepRel stepEffects monReady monNext
      (fun out _ => onExit out)
      (oomRelaxStopEffMonCore statusOf osOf stepRel stepEffects monReady monNext (fun out _ => onExit out) onStop)
      mon tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · exact Or.inr fun H => of_safeRunTraceOomMon_plain (hpart H) eff
  | step hrun hmon hprog _ ih => exact .step hrun hmon hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffOomMonCore

/-! ## 2. Traced Execution Anchor `ExecAtEffRawCore`, `EffFragStepCore`, & Generic Step Rule -/

/-- ISA-agnostic traced operational + resource-view architecture bundle over
    `AsmCore.Effect DivW` and `WorldURCore view DivW`. -/
structure LinuxEffArch (State Regs DivW : Type) where
  view : LinuxCpuView State Regs
  statePc : State → BitVec 64
  stateDit : State → Bool
  exclMonReady : State → Bool → Prop := fun _ _ => True
  exclMonNext : State → State → Bool → Bool := fun _ _ m => m
  stepRel : State → State → Prop
  stepEffects : State → State → List (AsmCore.Effect DivW)

/-- Accumulated step effects along a state trace `[s₀, s₁, ..., sₙ]`. -/
@[expose] def traceEffectsCore {State Eff : Type} (stepEffects : State → State → List Eff) :
    List State → List Eff
  | [] => []
  | [_] => []
  | s1 :: s2 :: rest => stepEffects s1 s2 ++ traceEffectsCore stepEffects (s2 :: rest)

theorem traceEffectsCore_append_singleton {State Eff : Type}
    (stepEffects : State → State → List Eff) :
    ∀ (tr : List State) (s s' : State),
      tr.getLast? = some s →
      traceEffectsCore stepEffects (tr ++ [s']) =
        traceEffectsCore stepEffects tr ++ stepEffects s s'
  | [], _, _, h => by simp at h
  | [x], s, s', h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [traceEffectsCore]
  | x :: y :: rest, s, s', h => by
    have hlast : (y :: rest).getLast? = some s := by
      simpa [List.getLast?_cons_cons] using h
    have ih := traceEffectsCore_append_singleton stepEffects (y :: rest) s s' hlast
    change stepEffects x y ++ traceEffectsCore stepEffects ((y :: rest) ++ [s']) =
      (stepEffects x y ++ traceEffectsCore stepEffects (y :: rest)) ++ stepEffects s s'
    rw [ih, List.append_assoc]

theorem traceEffectsCore_concat {State Eff : Type}
    (stepEffects : State → State → List Eff) :
    ∀ (tr1 : List State) (s : State) (tr2 : List State),
      traceEffectsCore stepEffects (tr1 ++ s :: tr2) =
        traceEffectsCore stepEffects (tr1 ++ [s]) ++ traceEffectsCore stepEffects (s :: tr2)
  | [], _, _ => by simp [traceEffectsCore]
  | [_], _, _ => by simp [traceEffectsCore]
  | x :: y :: rest, s, tr2 => by
    have ih := traceEffectsCore_concat stepEffects (y :: rest) s tr2
    change stepEffects x y ++ traceEffectsCore stepEffects ((y :: rest) ++ s :: tr2) =
      (stepEffects x y ++ traceEffectsCore stepEffects ((y :: rest) ++ [s])) ++
        traceEffectsCore stepEffects (s :: tr2)
    rw [ih, List.append_assoc]

/-- Strict (budgeted, `oom := False`) traced continuation-passing execution anchor at `pc`,
    tracking both state-trace synchronization (`synced : Bool`) and the single-thread exclusive
    monitor flag (`mon : Bool`) through `A.exclMonReady` / `A.exclMonNext`. -/
@[expose] def ExecAtEffStrictRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List (AsmCore.Effect DivW)) (memCap : Option Nat) (synced : Bool) (mon : Bool)
      (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
    (StateInterpMonCore A.view DivW mon s ∗
      StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
    |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      A.exclMonReady A.exclMonNext onExit (addHorizonMonCore box.val horizon) mon tr eff s⌝)

/-- OOM-tolerant (`oom := True`) traced continuation-passing execution anchor at `pc`,
    tracking the single-thread exclusive monitor flag `mon : Bool` through
    `A.exclMonReady` / `A.exclMonNext` and preserving a framed data-memory map `dmBox.val`
    prior to any `.OutOfMemory` transition. -/
@[expose] def ExecAtEffOomRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (oomBox : DiscreteVal (Bool → State → Prop))
      (dmBox : DiscreteVal (BitVec 64 → Option DataCellUR))
      (eff : List (AsmCore.Effect DivW))
      (memCap : Option Nat) (mon : Bool) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
    (StateInterpOomMonCore A.view DivW true mon s ∗
      (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
        ownFragCore A.view DivW (fragDataMemCore dmBox.val))) -∗
    |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      A.exclMonReady A.exclMonNext onExit oomBox.val
      (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff s⌝)

/-- OOM-tolerant trace-stop traced continuation-passing execution anchor at `pc`: combines
    `StateInterpOomMonCore true mon` with `StopTraceEffInterpMonCore` so `oomAllowed` and
    `stopAllowed` can be used simultaneously while tracking `mon : Bool`. -/
@[expose] def ExecAtEffOomPartialRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List (AsmCore.Effect DivW)) (memCap : Option Nat) (mon : Bool) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
    (StateInterpOomMonCore A.view DivW true mon s ∗
      StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
    |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      A.exclMonReady A.exclMonNext onExit
      (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit
        (addHorizonMonCore box.val horizon))
      mon tr eff s⌝)

/-- Continuation-passing traced execution anchor at `pc` in `UPred (WorldURCore A.view DivW)`:
    conjunction of the strict budgeted anchor, the OOM-tolerant total anchor, and the
    OOM-tolerant trace-stop partial anchor. -/
@[expose] def ExecAtEffRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(ExecAtEffStrictRawCore A onExit pc ∧
    (ExecAtEffOomRawCore A onExit pc ∧ ExecAtEffOomPartialRawCore A onExit pc))

/-- `ExecAtEffRawCore` absorbs leading basic updates. -/
theorem bupd_execAtEffRawCore {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRawCore A onExit pc) ⊢ ExecAtEffRawCore A onExit pc := by
  let Body := ExecAtEffRawCore A onExit pc
  change (|==> Body) ⊢ ExecAtEffRawCore A onExit pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have h1 :
        iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)) ⊢
        iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced))) :=
      (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    refine h1.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
        (StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
        |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit (addHorizonMonCore box.val horizon) mon tr eff s⌝) := by
      dsimp only [Body]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtEffStrictRawCore
      exact (((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans
        (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
            ownFragCore A.view DivW (fragDataMemCore dmBox.val)))
      have h1 :
          iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗ SInterp) ⊢
          iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗ SInterp)) :=
        (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
      refine h1.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
          SInterp -∗
          |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit oomBox.val
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have h1 :
          iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon))) :=
        (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
      refine h1.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit
            (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit
              (addHorizonMonCore box.val horizon))
            mon tr eff s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem execAtEffRawCore_mono {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit1 onExit2 : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffRawCore A onExit1 pc ⊢ ExecAtEffRawCore A onExit2 pc := by
  let Body1 := ExecAtEffRawCore A onExit1 pc
  change Body1 ⊢ ExecAtEffRawCore A onExit2 pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
        (StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
        |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit1 (addHorizonMonCore box.val horizon) mon tr eff s⌝) := by
      dsimp only [Body1]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtEffStrictRawCore
      exact (((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans
        (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    have h1 :
        iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)) ⊢
        iprop(|==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit1 (addHorizonMonCore box.val horizon) mon tr eff s⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine h1.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.pure_mono (SafeRunTraceEffMonCore.mono_exit himp)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
            ownFragCore A.view DivW (fragDataMemCore dmBox.val)))
      have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
          SInterp -∗
          |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit1 oomBox.val
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff s⌝) := by
        dsimp only [Body1]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      have h1 :
          iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗ SInterp) ⊢
          iprop(|==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit1 oomBox.val
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff s⌝) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      refine h1.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.pure_mono (SafeRunEffOomInvOrMonCore.mono_exit himp)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit1
            (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit1
              (addHorizonMonCore box.val horizon))
            mon tr eff s⌝) := by
        dsimp only [Body1]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      have h1 :
          iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop(|==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit1
            (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit1
              (addHorizonMonCore box.val horizon))
            mon tr eff s⌝) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      refine h1.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.pure_mono (SafeRunTraceEffOomMonCore.mono himp ?_)
      intro mon' tr' eff' u hst
      rcases hst with h1 | hpart
      · exact Or.inl h1
      · exact Or.inr fun H => (hpart H).mono himp fun _ _ _ _ h => h

private theorem stateInterpOomMonCore_materialize_uninit {State Regs DivW : Type}
    (V : LinuxCpuView State Regs) (allowOom mon : Bool) (s : State) (addr : BitVec 64) (len : Nat) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW (fragPtsToUninitCore addr len)) ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragPtsToCore addr (.own 1)
          (List.ofFn fun i : Fin len => (V.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)))) := by
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => (V.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  refine stateInterpOomMonCore_ownFragCore_bupd_update V DivW (allowOom := allowOom) (mon := mon) fun bf hrel => ?_
  by_cases hlen : len ≤ 2 ^ 64
  · have hbs64 : bs.length ≤ 2 ^ 64 := by omega
    rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
                      hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
    refine ⟨hr_r, hr_tp, ?_, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
            hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
    intro a c hc
    change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · have hidx_len : (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_d a c0 (by
          change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      obtain ⟨hbf_none, hperm_rw, hnlf⟩ := hframe
      have hfp : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hget : bs[(a - addr).toNat]'hidx = (V.stateMem s).read8 a := by
        dsimp only [bs]; rw [List.getElem_ofFn]; dsimp only; rw [ha_eq]
      exact ⟨Iris.DFrac.valid_own_one, bs[(a - addr).toNat]'hidx, rfl, hnlf, hget.symm, hperm_rw⟩
    · have hidx_len : ¬ (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hfp : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp] at hc
      apply hr_d a c
      change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c
      rw [hfu]; exact hc
  · exfalso
    have hr1 : MachineRelPropOomCore V allowOom s (fragPtsToUninitCore addr len) :=
      machineRelPropOomCore_mono V hrel ⟨bf, rfl⟩
    have hd0 : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem 0#64 = some .invalid := by
      simp [fragPtsToUninitCore, hlen]
    exact hr1.2.2.1 0#64 .invalid hd0

/-- Materialize `ownFragCore (fragPtsToUninitCore addr len)` into
    `ownFragCore (fragPtsToCore addr (.own 1) bs)` on demand from `StateInterpCore`
    under traced execution (`ExecAtEffRawCore`). -/
theorem execAtEffRawCore_materialize_uninit {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ⊢
        ExecAtEffRawCore A onExit pc) :
    iprop(ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    have hupd0 := stateInterpOomMonCore_materialize_uninit (DivW := DivW) A.view false mon s addr len
    let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(StateInterpMonCore A.view DivW mon s ∗
        StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)
    have hupd :
        iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
      dsimp only [SInterp]
      have hin :
          iprop((StateInterpMonCore A.view DivW mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ∗
            ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          iprop((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      have hout :
          iprop((StateInterpMonCore A.view DivW mon s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ⊢
          iprop((StateInterpMonCore A.view DivW mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
        (Iris.BIUpdate.mono hout))
    let R0 : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
        (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝)
    have hpre :
        iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
          SInterp) ⊢
        iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
      exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    have hpost :
        iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
        iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
          SInterp) := by
      refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
    refine hpre.trans ?_
    refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
    have hs := (h bs hbs_len).trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hs
    have hs1 := (((((((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
      (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim mon)).trans
      (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let bs : List (BitVec 8) :=
        List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      have hupd0 := stateInterpOomMonCore_materialize_uninit (DivW := DivW) A.view true mon s addr len
      let STDm : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
          ownFragCore A.view DivW (fragDataMemCore dmBox.val))
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗ STDm)
      have hupd :
          iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
        dsimp only [SInterp]
        have hin :
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ STDm) ∗
              ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
              STDm) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        have hout :
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
              STDm) ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ STDm) ∗
              ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
          (Iris.BIUpdate.mono hout))
      let R0 : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝)
      have hpre :
          iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            SInterp) ⊢
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
        exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
      have hpost :
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
          iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            SInterp) := by
        refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
        exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      refine hpre.trans ?_
      refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
      refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
      have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
      unfold ExecAtEffOomRawCore at hs
      have hs1 := (((((hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim dmBox)).trans
        (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
        (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let bs : List (BitVec 8) :=
        List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      have hupd0 := stateInterpOomMonCore_materialize_uninit (DivW := DivW) A.view true mon s addr len
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)
      have hupd :
          iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
        dsimp only [SInterp]
        have hin :
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗
                StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
              ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        have hout :
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗
                StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
              ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
          (Iris.BIUpdate.mono hout))
      let R0 : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)
      have hpre :
          iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            SInterp) ⊢
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
        exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
      have hpost :
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
          iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            SInterp) := by
        refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
        exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      refine hpre.trans ?_
      refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
      refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
      have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
      unfold ExecAtEffOomPartialRawCore at hs
      have hs1 := ((((((hs.trans (Iris.BI.forall_elim box)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
        (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

/-! ### Composable Channel Specifications (`EffFragStepCore` & `EffExitObsRawCore`) -/

/-- Frame-preserving channel transition specification for one traced step emitting `delta`
    satisfying `Pdelta`, with timing-mode flag constrained by `Pdit` and updated by `ditNext`. -/
structure EffFragStepCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop)
    (Pdit : Bool → Prop) (ditNext : Bool → Bool) (fPre fPost : EffFragCore DivW) : Prop where
  dit_ok : ∀ a : EffAuthCore DivW, EffFragRelCore a fPre → Pdit a.dit
  upd : ∀ (eff delta : List (AsmCore.Effect DivW)) (d : Bool) (memCap : Option Nat) (synced : Bool)
      (bf : EffFragCore DivW),
    Pdelta delta →
    EffFragRelCore ⟨eff, d, memCap, synced⟩ (fPre • bf) →
    EffFragRelCore ⟨eff ++ delta, ditNext d, memCap, synced⟩ (fPost • bf)

/-- Per-channel raw-effect slot transition. -/
inductive RawSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List (AsmCore.Effect DivW)) → TrackSlot (List (AsmCore.Effect DivW)) → Prop where
  | own (eff delta : List (AsmCore.Effect DivW)) (h : ∀ d, Pdelta d → d = delta) :
      RawSlotSpecCore Pdelta (.own eff) (.own (eff ++ delta))
  | ignored : RawSlotSpecCore Pdelta .ignored .ignored

/-- Per-channel constant-time trace slot transition. -/
inductive CtSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List (AsmCore.Effect DivW)) → TrackSlot (List (AsmCore.Effect DivW)) → Prop where
  | own (ct ctD : List (AsmCore.Effect DivW)) (h : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtSlotSpecCore Pdelta (.own ct) (.own (ct ++ ctD))
  | ignored : CtSlotSpecCore Pdelta .ignored .ignored

/-- Per-channel external syscall-trace slot transition. -/
inductive SyscSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List SyscallEvent) → TrackSlot (List SyscallEvent) → Prop where
  | own (st stD : List SyscallEvent) (h : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscSlotSpecCore Pdelta (.own st) (.own (st ++ stD))
  | ignored : SyscSlotSpecCore Pdelta .ignored .ignored
  | unchanged (h : ∀ d, Pdelta d → syscallTrace d = []) :
      SyscSlotSpecCore Pdelta .none .none

/-- Per-channel memory-access credit/spent transition. -/
inductive MemSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    MemCredit → NatAdd → MemCredit → NatAdd → Prop where
  | spend (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d = k) :
      MemSlotSpecCore Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨k⟩
  | spendLe (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d ≤ k) :
      MemSlotSpecCore Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨0⟩
  | unbounded :
      MemSlotSpecCore Pdelta .unbounded ⟨0⟩ .unbounded ⟨0⟩
  | zero (h : ∀ d, Pdelta d → memAccessBytes d = 0) :
      MemSlotSpecCore Pdelta (.finite 0) ⟨0⟩ (.finite 0) ⟨0⟩

/-- Per-channel data-independent-timing flag transition. -/
inductive DitSlotSpecCore :
    (Bool → Prop) → (Bool → Bool) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) → Prop where
  | any : DitSlotSpecCore (fun _ => True) id none none
  | read (dq : Iris.DFrac) (d : Bool) :
      DitSlotSpecCore (fun x => x = d) id
        (some (dq, Iris.toAgree ⟨d⟩)) (some (dq, Iris.toAgree ⟨d⟩))
  | write (oldDit newDit : Bool) :
      DitSlotSpecCore (fun x => x = oldDit) (fun _ => newDit)
        (some (.own 1, Iris.toAgree ⟨oldDit⟩)) (some (.own 1, Iris.toAgree ⟨newDit⟩))

/-- Assemble an `EffFragStepCore` from five orthogonal per-channel specifications. -/
theorem EffFragStepCore.of_channels {DivW : Type} {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {r1 r2 : TrackSlot (List (AsmCore.Effect DivW))}
    {c1 c2 : TrackSlot (List (AsmCore.Effect DivW))}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    {mc1 mc2 : MemCredit} {ms1 ms2 : NatAdd}
    {d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool))}
    (hr : RawSlotSpecCore Pdelta r1 r2)
    (hc : CtSlotSpecCore Pdelta c1 c2)
    (hs : SyscSlotSpecCore Pdelta s1 s2)
    (hm : MemSlotSpecCore Pdelta mc1 ms1 mc2 ms2)
    (hd : DitSlotSpecCore Pdit ditNext d1 d2) :
    EffFragStepCore Pdelta Pdit ditNext
      { eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 }
      { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } where
  dit_ok := fun a hrel => by
    cases hd with
    | any => trivial
    | read dq d =>
      have heq : (⟨d⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
    | write oldDit _ =>
      have heq : (⟨oldDit⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
  upd := fun eff delta d memCap synced bf hpd hrel => by
    rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hr with
      | own eff0 d0 heq =>
        obtain ⟨hbf, heff_eq⟩ := TrackSlot.op_own_frame_none h1
        change eff = eff0 at heff_eq
        change TrackSlot.Rel (fun e => eff ++ delta = e) (TrackSlot.own (eff0 ++ d0) • bf.eff)
        rw [hbf, heq delta hpd, heff_eq]
        exact rfl
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h1)
    · cases hc with
      | own ct0 ctD hct =>
        obtain ⟨hbf, hct_eq⟩ := TrackSlot.op_own_frame_none h2
        change TrackSlot.Rel (fun ct => ctTrace? (eff ++ delta) = some ct)
          (TrackSlot.own (ct0 ++ ctD) • bf.ct)
        rw [hbf]
        exact ctTrace?_append_some_world hct_eq (hct delta hpd)
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h2)
    · cases hs with
      | own st0 stD hsy =>
        obtain ⟨hbf, hst_eq⟩ := TrackSlot.op_own_frame_none h3
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          (TrackSlot.own (st0 ++ stD) • bf.sysc)
        rw [hbf]
        change syscallTrace (eff ++ delta) = st0 ++ stD
        rw [syscallTrace_append_world, hst_eq, hsy delta hpd]
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h3)
      | unchanged hnil =>
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          ((TrackSlot.none : TrackSlot (List SyscallEvent)) • bf.sysc)
        rw [syscallTrace_append_world, hnil delta hpd, List.append_nil]
        exact h3
    · cases hd with
      | any => exact h4
      | read _ _ => exact h4
      | write oldDit newDit =>
        obtain ⟨hbf, _⟩ := dfracAgreeOptRel_op_own_one_frame_none h4
        change DfracAgreeOptRel newDit
          (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk newDit)) • bf.dit)
        rw [hbf]
        exact ⟨Iris.DFrac.valid_own_one, rfl⟩
    · exact h5
    · change MemCredit.Rel (memAccessBytes (eff ++ delta)) memCap (mc2 • bf.memCred)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        exact MemCredit.rel_spend h6
      | spendLe k hle =>
        have hmle := hle delta hpd
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.finite k • bf.memCred) at h6
          cases hbfc : bf.memCred with
          | finite f =>
            rw [hbfc] at h6
            change memAccessBytes eff + (k + f) ≤ B at h6
            change (memAccessBytes eff + memAccessBytes delta) + (0 + f) ≤ B
            omega
          | unbounded =>
            rw [hbfc] at h6
            exact False.elim h6
      | unbounded =>
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.unbounded • bf.memCred) at h6
          cases hbfc : bf.memCred <;> (rw [hbfc] at h6; exact False.elim h6)
      | zero hz =>
        rw [hz delta hpd, Nat.add_zero]
        exact h6
    · change (ms2 • bf.memSpent).val ≤ memAccessBytes (eff ++ delta)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change k + bf.memSpent.val ≤ memAccessBytes eff + k
        omega
      | spendLe _ _ | unbounded | zero _ =>
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change 0 + bf.memSpent.val ≤ memAccessBytes eff + memAccessBytes delta
        omega
    · intro hlock
      have her := h8 hlock
      have hpre := EffFragCore.isErasedOnly_op_left her
      have hbf := EffFragCore.isErasedOnly_op_left (by rw [Iris.ORA.comm] at her; exact her)
      have hpost : ({ eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } :
          EffFragCore DivW).isErasedOnly := by
        refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
        · cases hr with
          | own _ _ _ => rcases hpre.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
        · cases hc with
          | own _ _ _ => rcases hpre.2.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
        · cases hs with
          | own _ _ _ => rcases hpre.2.2.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
          | unchanged _ => exact Or.inl rfl
        · cases hd with
          | any => rfl
          | read _ _ => exact nomatch hpre.2.2.2.1
          | write _ _ => exact nomatch hpre.2.2.2.1
      exact EffFragCore.isErasedOnly_op hpost hbf
    · exact h9

/-- Frame-compatible exit observation `EffExitObsRawCore fObs Pobs`: owning `ownEffFragCore fObs`
    at termination guarantees `Pobs eff` for the accumulated effect trace `eff` prior to exit. -/
structure EffExitObsRawCore {DivW : Type} (fObs : EffFragCore DivW)
    (Pobs : List (AsmCore.Effect DivW) → Prop) : Prop where
  extract : ∀ (eff : List (AsmCore.Effect DivW)) (d : Bool) (memCap : Option Nat) (synced : Bool),
    EffFragRelCore ⟨eff, d, memCap, synced⟩ fObs → Pobs eff

namespace EffExitObsRawCore

theorem emp {DivW : Type} : EffExitObsRawCore ({} : EffFragCore DivW) (fun _ => True) :=
  ⟨fun _ _ _ _ _ => trivial⟩

theorem raw {DivW : Type} (eff : List (AsmCore.Effect DivW)) :
    EffExitObsRawCore { eff := .own eff } (fun e => e = eff) :=
  ⟨fun _ _ _ _ hr => hr.1⟩

theorem ct {DivW : Type} (ct : List (AsmCore.Effect DivW)) :
    EffExitObsRawCore { ct := .own ct } (fun e => ctTrace? e = some ct) :=
  ⟨fun _ _ _ _ hr => hr.2.1⟩

theorem sysc {DivW : Type} (st : List SyscallEvent) :
    EffExitObsRawCore (DivW := DivW) { sysc := .own st } (fun e => syscallTrace e = st) :=
  ⟨fun _ _ _ _ hr => hr.2.2.1⟩

theorem memBound {DivW : Type} (B : Nat) :
    EffExitObsRawCore (DivW := DivW) { memCap := some (Iris.toAgree ⟨some B⟩) }
      (fun e => memAccessBytes e ≤ B) :=
  ⟨fun e _ memCap _ hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    have hle : memAccessBytes e + 0 ≤ B := hr.2.2.2.2.2.1
    omega⟩

theorem memBoundCredits {DivW : Type} (B r : Nat) :
    EffExitObsRawCore (DivW := DivW) { memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }
      (fun e => memAccessBytes e + r ≤ B) :=
  ⟨fun e _ memCap _ hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    exact hr.2.2.2.2.2.1⟩

theorem memSpent {DivW : Type} (k : Nat) :
    EffExitObsRawCore (DivW := DivW) { memSpent := ⟨k⟩ } (fun e => k ≤ memAccessBytes e) :=
  ⟨fun _ _ _ _ hr => hr.2.2.2.2.2.2.1⟩

theorem sep {DivW : Type} {f1 f2 : EffFragCore DivW}
    {P1 P2 : List (AsmCore.Effect DivW) → Prop}
    (h1 : EffExitObsRawCore f1 P1) (h2 : EffExitObsRawCore f2 P2) :
    EffExitObsRawCore (f1 • f2) (fun e => P1 e ∧ P2 e) :=
  ⟨fun e d cap synced hr =>
    ⟨h1.extract e d cap synced (effFragRelCore_mono hr),
     h2.extract e d cap synced (effFragRelCore_mono (by rw [Iris.ORA.comm]; exact hr))⟩⟩

end EffExitObsRawCore

/-- Helper lifting a fixed-`nextPc` continuation into the universal `∀ pc'` continuation form. -/
theorem cont_fixed_pc_eff_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {nextPc : BitVec 64} {R Q : Iris.UPred (WorldURCore A.view DivW)} :
    iprop((R ∗ Q) -∗ ExecAtEffRawCore A onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (R ∗ (⌜pc' = nextPc⌝ ∗ Q)) -∗ ExecAtEffRawCore A onExit pc') := by
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  have h1 : iprop(R ∗ (⌜pc' = nextPc⌝ ∗ Q)) ⊢ iprop(⌜pc' = nextPc⌝ ∗ (R ∗ Q)) :=
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
  refine ((Iris.BI.sep_mono .rfl h1).trans
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      Iris.BI.sep_assoc.mp))).trans (pure_sep_elim_l_core fun hpc' => ?_)
  subst hpc'
  exact Iris.BI.wand_elim .rfl

/-- Per-state core of `step_exec_eff_frag_mon_raw_core`, allowing callers whose effect-channel step
    depends on a property of the current state `s` (e.g. `STXR` commit vs spurious failure) to
    select different `EffFragStepCore` transitions per branch. -/
theorem step_exec_eff_frag_mon_raw_core_at {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat) (tr : List State)
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (synced : Bool) (mon : Bool)
    (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hready : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢ |==> ⌜A.exclMonReady s mon⌝)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗ Q nextPc)) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
        (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
      (StateInterpMonCore A.view DivW mon s ∗
        StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
      iprop(|==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit (addHorizonMonCore box.val horizon) mon tr eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  let onStop := box.val
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
        (StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝ ∗
        (((StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpMonCore A.view DivW mon s ∗
              StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast, hsync⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpMonCore_ownEffFrag_extract A.view DivW onStop tr eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap, synced⟩ hr) horizon)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  have hmonReady : A.exclMonReady s mon :=
    ((sep_elim_l_core.trans (sep_elim_l_core.trans (hready hrun hpc hdit_ok))).trans
      bupd_pure_elim_core) n x hA
  refine SafeRunTraceEffMonCore.step hrun hmonReady (hprog hrun) fun s' hmstep => ?_
  have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat_core tr s'
  let delta := A.stepEffects s s'
  let mon' := A.exclMonNext s s' mon
  have hsync' : synced = true → eff0 ++ delta = traceEffectsCore A.stepEffects (tr ++ [s']) := by
    intro hs
    rw [hsync hs, traceEffectsCore_append_singleton A.stepEffects tr s s' hlast]
  have hbranch :
      iprop(((StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStop horizon) mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop(((StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((∃ nextPc : BitVec 64,
            ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
             A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
          (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpMonCore_step_update_general A.view DivW onStop tr eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap s' fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap synced bf hpd hr) horizon
    have h2 :
        iprop(((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpMonCore A.view DivW mon' s' ∗
            StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced)) := by
      have ha1 :
          iprop((StateInterpMonCore A.view DivW mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpMonCore A.view DivW mon' s' ∗
              StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon synced) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpMonCore A.view DivW mon' s' ∗
            StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced) -∗
          |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStop horizon) mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              (tr ++ [s']).getLast? = some s' ∧
              (synced = true → eff0 ++ delta = traceEffectsCore A.stepEffects (tr ++ [s']))⌝ -∗
            (StateInterpMonCore A.view DivW mon' s' ∗
              StopTraceEffInterpMonCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon synced) -∗
            |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStop horizon) mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_l.trans ?_
        unfold ExecAtEffStrictRawCore
        exact (((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim mon')).trans
          (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc', hlast', hsync'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- OOM-mode per-state core for traced single-step transitions with exclusive-monitor tracking. -/
theorem step_exec_eff_frag_oom_mon_core_at {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (oomBox : DiscreteVal (Bool → State → Prop))
    (dmBox : DiscreteVal (BitVec 64 → Option DataCellUR))
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (mon : Bool) (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hready : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ⊢ |==> ⌜A.exclMonReady s mon⌝)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ⊢
          |==> (⌜A.view.stateStatus s' = .OutOfMemory ∧ A.view.stateMem s' = A.view.stateMem s⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomMonCore A.view DivW true (A.exclMonNext s s' mon) s' ∗ Q nextPc))) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
      (StateInterpOomMonCore A.view DivW true mon s ∗
        (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
          ownFragCore A.view DivW (fragDataMemCore dmBox.val)))) ⊢
      iprop(|==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit oomBox.val
        (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  let DmF : Iris.UPred (WorldURCore A.view DivW) :=
    ownFragCore A.view DivW (fragDataMemCore dmBox.val)
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
        (StateInterpOomMonCore A.view DivW true mon s ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗ DmF))) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ ∗
        ((((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF)) := by
    have hpullDm :
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗ DmF)) ⊢
        iprop((StateInterpOomMonCore A.view DivW true mon s ∗
          StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val) ∗ DmF) :=
      Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono .rfl hpullDm).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    have hcore :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ ∗
          (((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
      have h1 :
          iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val)) ⊢
          iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ ∗
            ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
              (StateInterpOomMonCore A.view DivW true mon s ∗
                StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      have hsplit :
          iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
        have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
            iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
          Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
        refine (Iris.BI.sep_mono .rfl ha).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        exact Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
    exact (Iris.BI.sep_mono hcore .rfl).trans Iris.BI.sep_assoc.mp
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpOomMonCore_ownEffFrag_extract A.view DivW oomBox.val eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap, false⟩ hr) dmBox.val)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_))
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
  have hdm_ext :
      iprop((((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF) ⊢
      ⌜DataMemRel (A.view.stateMem s) dmBox.val⌝ := by
    refine (Iris.BI.sep_mono (sep_elim_l_core.trans (sep_elim_l_core.trans sep_elim_l_core)) .rfl).trans ?_
    exact (stateInterpOomMonCore_ownFragCore_rel A.view DivW true mon s (fragDataMemCore dmBox.val)).trans
      (Iris.BI.pure_mono fun hrel => hrel.2.2.1)
  refine (assert_pure_l_core hdm_ext).trans (pure_sep_elim_l_core fun hdm_pre => ?_)
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  have hmonReady : A.exclMonReady s mon :=
    ((sep_elim_l_core.trans (sep_elim_l_core.trans (sep_elim_l_core.trans (hready hrun hpc hdit_ok)))).trans
      bupd_pure_elim_core) n x hA
  refine SafeRunEffOomInvOrMonCore.step hrun hmonReady (hprog hrun) fun s' hmstep => ?_
  let delta := A.stepEffects s s'
  let mon' := A.exclMonNext s s' mon
  have hbranch :
      iprop((((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF) ⊢
      iprop(|==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit oomBox.val
        (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon' (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop((((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF) ⊢
        iprop(|==> ((((⌜A.view.stateStatus s' = .OutOfMemory ∧ A.view.stateMem s' = A.view.stateMem s⌝ ∨
            ∃ nextPc : BitVec 64,
              ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
               A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
              StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF)) :=
      (Iris.BI.sep_mono
        ((Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
          Iris.BIUpdate.frame_right) .rfl).trans Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans Iris.BI.sep_or_right.mp) .rfl).trans ?_
    refine Iris.BI.sep_or_right.mp.trans ?_
    refine Iris.BI.or_elim ?_ ?_
    · refine sep_elim_l_core.trans ((Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_))
      exact (Iris.BI.pure_mono fun ⟨hst, hmem_eq⟩ =>
        SafeRunEffOomInvOrMonCore.oom hst (hmem_eq ▸ hdm_pre)).trans Iris.BIUpdate.intro
    refine (Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans Iris.BI.sep_exists_right.mp) .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop((((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          ((((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp) .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
          (A.stateDit s') memCap dmBox.val ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpOomMonCore_step_update_general A.view DivW oomBox.val eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap false bf hpd hr) dmBox.val
    have h2 :
        iprop((((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ∗ DmF) ⊢
        iprop(|==> ((((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
            (A.stateDit s') memCap dmBox.val ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont) ∗ DmF)) := by
      have ha :
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap dmBox.val ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap dmBox.val ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ((Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hc1) .rfl).trans ?_
    have hre :
        iprop((((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
            (A.stateDit s') memCap dmBox.val ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗ DmF) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpOomMonCore A.view DivW true mon' s' ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap dmBox.val ∗ DmF))) := by
      have ha1 :
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap dmBox.val ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗
              StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap dmBox.val) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      have ha2 :
          iprop((((StateInterpOomMonCore A.view DivW true mon' s' ∗
              StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap dmBox.val) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗ DmF) ⊢
          iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
              ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
            ((StateInterpOomMonCore A.view DivW true mon' s' ∗
              StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap dmBox.val) ∗ DmF)) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm) .rfl).trans ?_
        exact Iris.BI.sep_assoc.mp
      exact ((Iris.BI.sep_mono (Iris.BI.sep_mono ha1 .rfl) .rfl).trans ha2).trans
        (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap dmBox.val ∗ DmF)) -∗
          |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit oomBox.val
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon' (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc⌝ -∗
            (StateInterpOomMonCore A.view DivW true mon' s' ∗
              (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap dmBox.val ∗ DmF)) -∗
            |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit oomBox.val
              (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon' (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim mon')).trans (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- OOM-partial per-state core for traced single-step transitions with exclusive-monitor tracking. -/
theorem step_exec_eff_frag_oom_partial_mon_core_at {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat) (tr : List State)
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (mon : Bool) (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hready : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ⊢
        |==> ⌜A.exclMonReady s mon⌝)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ⊢
          |==> (⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomMonCore A.view DivW true (A.exclMonNext s s' mon) s' ∗ Q nextPc))) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
      (StateInterpOomMonCore A.view DivW true mon s ∗
        StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(|==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit
        (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit
          (addHorizonMonCore box.val horizon))
        mon tr eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterpOomMonCore A.view DivW true mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
        (((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpMonCore_ownEffFrag_extract A.view DivW box.val tr eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap, false⟩ hr) horizon)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  have hmonReady : A.exclMonReady s mon :=
    ((sep_elim_l_core.trans (sep_elim_l_core.trans (hready hrun hpc hdit_ok))).trans
      bupd_pure_elim_core) n x hA
  refine SafeRunTraceEffOomMonCore.step hrun hmonReady (hprog hrun) fun s' hmstep => ?_
  let delta := A.stepEffects s s'
  let mon' := A.exclMonNext s s' mon
  have hlast' : (tr ++ [s']).getLast? = some s' := by simp
  have hbranch :
      iprop(((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        A.exclMonReady A.exclMonNext onExit
        (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit
          (addHorizonMonCore box.val horizon))
        mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop(((StateInterpOomMonCore A.view DivW true mon s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
               A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
              StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans ?_
    refine Iris.BI.sep_or_right.mp.trans ?_
    refine Iris.BI.or_elim ?_ ?_
    · refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_)
      exact (Iris.BI.pure_mono SafeRunTraceEffOomMonCore.oom).trans Iris.BIUpdate.intro
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
          (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpMonCore_step_update_general A.view DivW box.val tr eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap s' fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap false bf hpd hr) horizon
    have h2 :
        iprop(((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
          (StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpOomMonCore A.view DivW true mon' s' ∗
            StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon)) := by
      have ha1 :
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗ Q nextPc) ∗
            (StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗
              StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpOomMonCore A.view DivW true mon' s' ∗
            StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit
            (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit
              (addHorizonMonCore box.val horizon))
            mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              (tr ++ [s']).getLast? = some s'⌝ -∗
            (StateInterpOomMonCore A.view DivW true mon' s' ∗
              StopTraceEffInterpMonCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) -∗
            |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              A.exclMonReady A.exclMonNext onExit
              (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
                A.exclMonReady A.exclMonNext onExit
                (addHorizonMonCore box.val horizon))
              mon' (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim mon')).trans (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc', hlast'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- Unified ISA-neutral relational single-step traced transition rule over any
    `EffFragStepCore Pdelta Pdit ditNext fPre fPost` and arbitrary code assertion `Pcode`,
    tracking the exclusive monitor flag `mon : Bool` through `A.exclMonReady` / `A.exclMonNext`. -/
theorem step_exec_eff_frag_mon_raw_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW Pcode]
    [NoOomUPredCore A.view DivW P]
    [∀ pc', NoOomUPredCore A.view DivW (Q pc')]
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hready : ∀ (mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢ |==> ⌜A.exclMonReady s mon⌝)
    (hstep : ∀ (mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗ Q nextPc)) :
    iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    exact step_exec_eff_frag_mon_raw_core_at A box horizon tr eff0 memCap synced mon s hprog heff
      (hready mon s) (hstep mon s)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_mon_core_at A oomBox dmBox eff0 memCap mon s hprog heff
        (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
        fun hrun hpc hdit s' hmstep => ?_
      have h1 :
          iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
          |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
            (⌜A.view.stateStatus s' = .Running ∧ A.stateDit s' = ditNext (A.stateDit s) ∧
               Pdelta (A.stepEffects s s')⌝ ∗ Q (A.statePc s'))) := by
        refine (hstep mon s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
        refine Iris.BI.exists_elim fun nextPc => ?_
        refine pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_
        subst hpc'
        exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core ⟨hrun', hdit', hpd⟩ .rfl)
      have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
      refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
      refine Iris.BI.exists_intro_trans (A.statePc s') ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine pure_sep_elim_l_core fun ⟨hrun', hdit', hpd⟩ => ?_
      exact pure_sep_intro_l_core ⟨hrun', rfl, hdit', hpd⟩ .rfl
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_partial_mon_core_at A box horizon tr eff0 memCap mon s hprog heff
        (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
        fun hrun hpc hdit s' hmstep => ?_
      have h1 :
          iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
          |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
            (⌜A.view.stateStatus s' = .Running ∧ A.stateDit s' = ditNext (A.stateDit s) ∧
               Pdelta (A.stepEffects s s')⌝ ∗ Q (A.statePc s'))) := by
        refine (hstep mon s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
        refine Iris.BI.exists_elim fun nextPc => ?_
        refine pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_
        subst hpc'
        exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core ⟨hrun', hdit', hpd⟩ .rfl)
      have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
      refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
      refine Iris.BI.exists_intro_trans (A.statePc s') ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine pure_sep_elim_l_core fun ⟨hrun', hdit', hpd⟩ => ?_
      exact pure_sep_intro_l_core ⟨hrun', rfl, hdit', hpd⟩ .rfl

/-- OOM- and exclusive-monitor-aware single-step traced transition rule over `EffFragStepCore`:
    works for arbitrary (possibly OOM-sensitive) `P`, `Q` by taking an explicit `allowOom : Bool`
    and `mon : Bool` step rule that may exit with `ExecStatus.OutOfMemory` when `allowOom = true`. -/
theorem step_exec_eff_frag_oom_mon_raw_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hready : ∀ (allowOom mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpOomMonCore A.view DivW allowOom mon s ∗ Pcode ∗ P) ⊢
        |==> ⌜A.exclMonReady s mon⌝)
    (hstep : ∀ (allowOom mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomMonCore A.view DivW allowOom mon s ∗ Pcode ∗ P) ⊢
          |==> (⌜allowOom = true ∧ A.view.stateStatus s' = .OutOfMemory ∧
                  A.view.stateMem s' = A.view.stateMem s⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomMonCore A.view DivW allowOom (A.exclMonNext s s' mon) s' ∗ Q nextPc))) :
    iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine step_exec_eff_frag_mon_raw_core_at A box horizon tr eff0 memCap synced mon s hprog heff
      (hready false mon s) fun hrun hpc hdit s' hmstep => ?_
    refine (hstep false mon s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.or_elim (Iris.BI.pure_elim' fun ⟨hf, _⟩ => by cases hf) .rfl
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_mon_core_at A oomBox dmBox eff0 memCap mon s hprog heff
        (hready true mon s) fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true mon s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono And.right).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_partial_mon_core_at A box horizon tr eff0 memCap mon s hprog heff
        (hready true mon s) fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true mon s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono (fun ⟨_, hst, _⟩ => hst)).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r

/-- Two-branch single-step traced transition rule splitting on a boolean predicate `cond s`,
    allowing distinct `EffFragStepCore` transitions (and therefore distinct trace deltas and
    memory-credit charges) on the `false` and `true` branches from a shared precondition `Rpre`,
    with exclusive-monitor tracking. -/
theorem step_exec_eff_frag_if_mon_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc nextPc : BitVec 64} (cond : State → Bool)
    {PdeltaF PdeltaT : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {fPreF fPostF fPreT fPostT : EffFragCore DivW}
    {Pcode Rpre P QF QT : Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW Pcode]
    [NoOomUPredCore A.view DivW P]
    [NoOomUPredCore A.view DivW QF]
    [NoOomUPredCore A.view DivW QT]
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (hpreF : Rpre ⊢ ownEffFragCore A.view DivW fPreF)
    (heffF : EffFragStepCore PdeltaF Pdit ditNext fPreF fPostF)
    (hpreT : Rpre ⊢ ownEffFragCore A.view DivW fPreT)
    (heffT : EffFragStepCore PdeltaT Pdit ditNext fPreT fPostT)
    (hready : ∀ (mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢ |==> ⌜A.exclMonReady s mon⌝)
    (hstep : ∀ (mon : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpMonCore A.view DivW mon s ∗ Pcode ∗ P) ⊢
          |==> iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                      A.stateDit s' = ditNext (A.stateDit s) ∧
                      (if cond s then PdeltaT (A.stepEffects s s')
                       else PdeltaF (A.stepEffects s s'))⌝ ∗
                     StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
                     (if cond s then QT else QF))) :
    iprop(Pcode ∗ Rpre ∗ P ∗
      (((ownEffFragCore A.view DivW fPostF ∗ QF) ∨ (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    cases hc : cond s with
    | false =>
      have hcont :
          iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                 (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                ExecAtEffRawCore A onExit nextPc) ⊢
          iprop(∀ pc' : BitVec 64,
            (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
            ExecAtEffRawCore A onExit pc') :=
        (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
      refine step_exec_eff_frag_mon_raw_core_at A box horizon tr eff0 memCap synced mon s hprog heffF
        (hready mon s) fun hrun hpc hdit s' hmstep => ?_
      have hs := hstep mon s hrun hpc hdit s' hmstep
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
      refine hs.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.exists_intro_trans nextPc
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl)))
    | true =>
      have hcont :
          iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                 (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                ExecAtEffRawCore A onExit nextPc) ⊢
          iprop(∀ pc' : BitVec 64,
            (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
            ExecAtEffRawCore A onExit pc') :=
        (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
      refine step_exec_eff_frag_mon_raw_core_at A box horizon tr eff0 memCap synced mon s hprog heffT
        (hready mon s) fun hrun hpc hdit s' hmstep => ?_
      have hs := hstep mon s hrun hpc hdit s' hmstep
      simp only [hc, ↓reduceIte] at hs
      refine hs.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.exists_intro_trans nextPc
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl)))
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      cases hc : cond s with
      | false =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_mon_core_at A oomBox dmBox eff0 memCap mon s hprog heffF
          (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep mon s hrun hpc hdit s' hmstep
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaF (A.stepEffects s s')⌝ ∗ QF)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
      | true =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_mon_core_at A oomBox dmBox eff0 memCap mon s hprog heffT
          (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep mon s hrun hpc hdit s' hmstep
        simp only [hc, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaT (A.stepEffects s s')⌝ ∗ QT)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      cases hc : cond s with
      | false =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_partial_mon_core_at A box horizon tr eff0 memCap mon s hprog heffF
          (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep mon s hrun hpc hdit s' hmstep
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaF (A.stepEffects s s')⌝ ∗ QF)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
      | true =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_partial_mon_core_at A box horizon tr eff0 memCap mon s hprog heffT
          (fun hrun hpc hdit => stateInterpOomMonCore_pure_of_strict A.view DivW (hready mon s hrun hpc hdit))
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep mon s hrun hpc hdit s' hmstep
        simp only [hc, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpMonCore A.view DivW mon s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpMonCore A.view DivW (A.exclMonNext s s' mon) s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaT (A.stepEffects s s')⌝ ∗ QT)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomMonCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))

/-! ## 3. Initial Effect Fragment & Traced Adequacy (`adequacy_safeRunEff_raw_budget_core`) -/

/-- Initial orthogonal effect-channel fragment for adequacy at optional memory-access cap `memCap`. -/
@[expose] def initEffFragCore {DivW : Type} (dit : Bool) (memCap : Option Nat) : EffFragCore DivW where
  eff      := .own []
  ct       := .own []
  sysc     := .own []
  dit      := some (.own 1, Iris.toAgree ⟨dit⟩)
  memCap   := some (Iris.toAgree ⟨memCap⟩)
  memCred  := match memCap with | none => .unbounded | some B => .finite B
  memSpent := ⟨0⟩

/-- Decompose `ownEffFragCore V DivW (initEffFragCore dit memCap)` into individual channel resources. -/
theorem ownEffFragCore_initEffFragCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dit : Bool) (memCap : Option Nat) :
    ownEffFragCore V DivW (initEffFragCore dit memCap) =
      iprop(ownEffectsCore V DivW [] ∗ ownCtTraceCore V DivW [] ∗ ownSyscallTraceCore V DivW [] ∗
        ownDitCore V DivW (.own 1) dit ∗ ownMemCapCore V DivW memCap ∗
        match memCap with
        | none => ownMemCreditsUnboundedCore V DivW
        | some B => ownMemCreditsCore V DivW B) := by
  have heq : initEffFragCore (DivW := DivW) dit memCap =
      ({ eff := .own [] } : EffFragCore DivW) •
      (({ ct := .own [] } : EffFragCore DivW) •
      (({ sysc := .own [] } : EffFragCore DivW) •
      (({ dit := some (.own 1, Iris.toAgree ⟨dit⟩) } : EffFragCore DivW) •
      (({ memCap := some (Iris.toAgree ⟨memCap⟩) } : EffFragCore DivW) •
      ({ memCred := match memCap with | none => .unbounded | some B => .finite B } : EffFragCore DivW))))) := by
    cases memCap with
    | none => apply EffFragCore.ext <;> rfl
    | some B =>
      apply EffFragCore.ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · show MemCredit.finite B = MemCredit.finite (0 + (0 + (0 + (0 + (0 + B)))))
        exact congrArg MemCredit.finite (by omega)
      · rfl
      · rfl
      · rfl
  rw [heq, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op]
  cases memCap <;> rfl

/-- Exclusive-monitor-tracked traced adequacy theorem for `ExecAtEffRawCore` with optional
    memory-access cap `memCap`, seeding all orthogonal effect, CT, syscall, DIT, and memory-access
    channels (`SafeRunTraceEffMonCore ... false [s0] [] s0`). -/
theorem adequacy_safeRunTraceEffMon_raw_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR} (memCap : Option Nat)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      A.exclMonReady A.exclMonNext onExit (fun _ _ _ => False) false [s0] [] s0 := by
  let onStopFalse : StopPredCore State := fun _ _ => False
  let onStopFalseMon : StopPredMonCore State := fun _ => onStopFalse
  have h1 : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      iprop(⌜A.view.stateStatus s0 = .Running ∧ A.statePc s0 = entryPc ∧
          ([s0] : List State).getLast? = some s0 ∧
          (false = true → ([] : List (AsmCore.Effect DivW)) = traceEffectsCore A.stepEffects [s0])⌝ -∗
        (StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
        |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStopFalseMon none) false [s0] [] s0⌝) := by
    have hexec' := hexec.trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hexec'
    exact (((((((hexec'.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFalseMon))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim [])).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim false)).trans
      (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        |==> (⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStopFalseMon none) false [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
        iprop((StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
          |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit (addHorizonMonCore onStopFalseMon none) false [s0] [] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl, fun h => nomatch h⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        (⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit onStopFalseMon false [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    (h2.trans bupd_pure_elim_core).trans
      (Iris.BI.pure_mono (SafeRunTraceEffMonCore.mono_stop fun _ _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateCore A.view s0) (◯V f0),
      (Iris.ORA.op (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none)
        (fragEffCore (initEffFragCore (A.stateDit s0) memCap)),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr
        ⟨hva, hsig, hinv, hrel, hmon, hhw⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) ?_)))
      refine ⟨rfl, rfl, rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, (fun h => nomatch h), fun _ h => nomatch h⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change memAccessBytes ([] : List (AsmCore.Effect DivW)) + B ≤ B
          simp [memAccessBytes]
  have hop_eq :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) =
          UPred.ownM (authStateCore A.view s0,
            (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none,
              (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpCore StateInterpOomMonCore StopTraceEffInterpCore StopTraceEffInterpMonCore
        stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateCore A.view s0) Iris.UORA.unit = authStateCore A.view s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        iprop(ownFragCore A.view DivW f0 ∗
            ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) =
          UPred.ownM (◯V f0,
            (fragEffCore (initEffFragCore (A.stateDit s0) memCap), (Iris.UORA.unit : GhostUR))) := by
      unfold ownFragCore ownEffFragCore machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V f0) Iris.UORA.unit = ◯V f0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  exact h3 0 ⟨x0, hv0⟩ hown0

/-- Core traced adequacy theorem for `ExecAtEffRawCore` with optional memory-access cap `memCap`,
    seeding all orthogonal effect, CT, syscall, DIT, and memory-access channels. -/
theorem adequacy_safeRunEff_raw_budget_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR} (memCap : Option Nat)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit [] s0 :=
  SafeRunTraceEffCore.to_safeRunEff (fun _ _ h => h)
    (adequacy_safeRunTraceEffMon_raw_core A memCap hrun hpc hva hrel hexec hsig hinv hmon hhw).to_safeRunTraceEff

/-- Exclusive-monitor-tracked OOM-tolerant traced adequacy theorem for `ExecAtEffRawCore` with
    optional memory-access cap `memCap` (`SafeRunEffOomOrMonCore ... false [] s0`). -/
theorem adequacy_safeRunEffOomOrMon_raw_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR} (memCap : Option Nat)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropOomCore A.view true s0 f0)
    (hexec : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunEffOomOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      A.exclMonReady A.exclMonNext onExit (fun _ _ => False) false [] s0 := by
  let oomFalse : State → Prop := fun _ => False
  let oomFalseMon : Bool → State → Prop := fun _ => oomFalse
  let emptyDm : BitVec 64 → Option DataCellUR := fun _ => none
  have h1 : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      iprop(⌜A.view.stateStatus s0 = .Running ∧ A.statePc s0 = entryPc⌝ -∗
        (StateInterpOomCore A.view DivW true s0 ∗
          (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
            ownFragCore A.view DivW (fragDataMemCore emptyDm))) -∗
        |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit oomFalseMon
          (fun s_pre => DataMemRel (A.view.stateMem s_pre) emptyDm) false [] s0⌝) := by
    have hexec' := hexec.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
    unfold ExecAtEffOomRawCore at hexec'
    exact (((((hexec'.trans (Iris.BI.forall_elim (DiscreteVal.mk oomFalseMon))).trans
      (Iris.BI.forall_elim (DiscreteVal.mk emptyDm))).trans
      (Iris.BI.forall_elim [])).trans (Iris.BI.forall_elim memCap)).trans
      (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpOomCore A.view DivW true s0 ∗
          (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
            ownFragCore A.view DivW (fragDataMemCore emptyDm))) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        |==> (⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit oomFalseMon
          (fun s_pre => DataMemRel (A.view.stateMem s_pre) emptyDm) false [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
        iprop((StateInterpOomCore A.view DivW true s0 ∗
            (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
              ownFragCore A.view DivW (fragDataMemCore emptyDm))) -∗
          |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            A.exclMonReady A.exclMonNext onExit oomFalseMon
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) emptyDm) false [] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterpOomCore A.view DivW true s0 ∗
          (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
            ownFragCore A.view DivW (fragDataMemCore emptyDm))) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        (⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          A.exclMonReady A.exclMonNext onExit oomFalseMon
          (fun s_pre => DataMemRel (A.view.stateMem s_pre) emptyDm) false [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    h2.trans bupd_pure_elim_core
  have hrel_all : MachineRelPropOomCore A.view true s0 (fragOomAllowedCore • f0) := by
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨hr, htp, hex, hic, hd, hc, han, hbrk, _, hfds, hfdc, hsi_, hso, hse, hfs, hva_, hsa, hsas, hsm, hsp, hoom, hmp⟩
    refine ⟨hr, htp, hex, hic, hd, hc, han, hbrk, trivial,
      fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfds,
      by show 0 + (toLinuxCore f0).os.fdCredit.val ≤ freeDynamicFds (A.view.stateOs s0).fs; omega,
      hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, ?_, hmp⟩
    · change VaSlotsRelOomCore A.view.vaCfg (A.view.stateMem s0) (Iris.ORA.op (Iris.UORA.unit : VaAccount) f0.vaSlots)
      rw [Iris.UORA.unit_left_id]; exact hva_
    · intro ag hag
      change Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true))) f0.oomMode = some ag at hag
      cases hf0 : f0.oomMode with
      | none => rw [hf0] at hag; injection hag with h; exact h.symm
      | some ag0 =>
        have hag0 := hoom ag0 hf0
        subst hag0
        rw [hf0] at hag
        injection hag with h
        rw [← h]; exact Iris.Agree.idemp
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateOomCore A.view true s0) (◯V (fragOomAllowedCore (Regs := Regs) • f0)),
      (Iris.ORA.op (authStopTraceEffOomCore oomFalse true [] (A.stateDit s0) memCap emptyDm)
        (fragEffCore (initEffFragCore (A.stateDit s0) memCap)),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr
        ⟨hva, hsig, hinv, hrel_all,
          by change ExclMonOptRel false (none • f0.exclMon); exact hmon,
          by change HwMonRel A.view s0 ((Iris.UORA.unit : HwMonFrag) • f0.hwMon)
             rw [Iris.UORA.unit_left_id]; exact hhw⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) ?_)))
      refine ⟨rfl, rfl, rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, (fun h => nomatch h), (fun _ h => nomatch h)⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change memAccessBytes ([] : List (AsmCore.Effect DivW)) + B ≤ B
          simp [memAccessBytes]
  have hop_eq :
      iprop((StateInterpOomCore A.view DivW true s0 ∗
          (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
            ownFragCore A.view DivW (fragDataMemCore emptyDm))) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) = UPred.ownM x0 := by
    have hdmUnit : ownFragCore A.view DivW (fragDataMemCore (Regs := Regs) emptyDm) =
        UPred.ownM (Iris.UORA.unit : WorldURCore A.view DivW) := rfl
    have hsi :
        iprop(StateInterpOomCore A.view DivW true s0 ∗
            (StopTraceEffInterpOomCore A.view DivW oomFalse true [] (A.stateDit s0) memCap emptyDm ∗
              ownFragCore A.view DivW (fragDataMemCore emptyDm))) =
          UPred.ownM (authStateOomCore A.view true s0,
            (authStopTraceEffOomCore oomFalse true [] (A.stateDit s0) memCap emptyDm,
              (Iris.UORA.unit : GhostUR))) := by
      rw [hdmUnit]
      unfold StateInterpOomCore StateInterpOomMonCore StopTraceEffInterpOomCore
        StopTraceEffInterpOomMonCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq, ← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateOomCore A.view true s0)
                (Iris.ORA.op (Iris.UORA.unit : MachineURCore A.view) Iris.UORA.unit) =
                authStateOomCore A.view true s0
              rw [Iris.UORA.unit_left_id, Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext
            (by change Iris.ORA.op Iris.UORA.unit
                  (Iris.ORA.op (authStopTraceEffOomCore oomFalse true [] (A.stateDit s0) memCap emptyDm) Iris.UORA.unit) = _
                rw [Iris.ORA.comm (x := authStopTraceEffOomCore oomFalse true [] (A.stateDit s0) memCap emptyDm),
                  Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])
            (by change Iris.ORA.op (Iris.UORA.unit : GhostUR) (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit) = _
                rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])))
    have hfr :
        iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
            ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) =
          UPred.ownM (◯V (fragOomAllowedCore (Regs := Regs) • f0),
            (fragEffCore (initEffFragCore (A.stateDit s0) memCap), (Iris.UORA.unit : GhostUR))) := by
      have hassoc :
          iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
              ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) =
            iprop(ownFragCore A.view DivW (fragOomAllowedCore (Regs := Regs) • f0) ∗
              ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) := by
        rw [ownFragCore_op]
        exact Iris.BI.sep_assoc.symm.to_eq
      rw [hassoc]
      unfold ownFragCore ownEffFragCore machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V (fragOomAllowedCore (Regs := Regs) • f0)) Iris.UORA.unit =
                ◯V (fragOomAllowedCore (Regs := Regs) • f0)
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  exact (h3 0 ⟨x0, hv0⟩ hown0).to_safeRunEffOomOrMon

/-! ## 4. Exact Erased-Mode Bridge Between `ExecAtRawCore` and `ExecAtEffRawCore` -/

/-- Lift a `LinuxModelArch` and `stepEffects` function into a `LinuxEffArch` sharing the same
    resource view and transition relation. -/
@[expose] def LinuxModelArch.toEffArch {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW)) :
    LinuxEffArch M.State Regs DivW where
  view := A.view
  statePc := A.statePc
  stateDit := A.stateDit
  exclMonReady := A.exclMonReady
  exclMonNext := A.exclMonNext
  stepRel := M.Step M.defaultProg
  stepEffects := stepEffects

/-- Untracked `ExecAtRawCore` can always conjure persistent `ownEffErasedCore` via a
    frame-preserving update on `StopTraceInterpHCore` / `StopTraceInterpOomCore`. -/
theorem effErased_elim_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    iprop(ownEffErasedCore A.view DivW -∗ ExecAtRawCore A onExit pc) ⊢
      ExecAtRawCore A onExit pc := by
  let Body := iprop(ownEffErasedCore A.view DivW -∗ ExecAtRawCore A onExit pc)
  change Body ⊢ ExecAtRawCore A onExit pc
  unfold ExecAtRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtStrictRawCore StateInterpTraceHMonCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have halloc := stopTraceInterpHMonCore_alloc_effErased A.view DivW box.val horizon tr
    have h1 :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
      have ha :
          iprop(StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) ⊢
          iprop(|==> (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
        (Iris.BI.sep_mono .rfl halloc).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono .rfl ha).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hre :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) ⊢
        iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) := by
      have hpull :
          iprop(StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)) ⊢
          iprop(ownEffErasedCore A.view DivW ∗
            (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) :=
        Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm
      refine (Iris.BI.sep_mono .rfl hpull).trans ?_
      refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine hre.trans ?_
    have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
      Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
    have hexec :
        ExecAtRawCore A onExit pc ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) -∗
          |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
            (addHorizonMonCore box.val horizon) mon tr s⌝) := by
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore StateInterpTraceHMonCore
      exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let DmF : Iris.UPred (WorldURCore A.view DivW) :=
        ownFragCore A.view DivW (fragDataMemCore dmBox.val)
      refine Iris.BI.sep_assoc.mp.trans ?_
      have halloc := stopTraceInterpOomMonCore_alloc_effErased A.view DivW oomBox.val dmBox.val
      have h1 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF))) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF)))) := by
        have hb :
            iprop(StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF) ⊢
            iprop(|==> ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF)) :=
          (Iris.BI.sep_mono halloc .rfl).trans Iris.BIUpdate.frame_right
        have ha :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF)) ⊢
            iprop(|==> (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF))) :=
          (Iris.BI.sep_mono .rfl hb).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hre :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF))) ⊢
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF))) := by
        have hpull :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF)) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (StateInterpOomMonCore A.view DivW true mon s ∗
                (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF))) := by
          have hp1 :
              iprop((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF) ⊢
              iprop((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF) ∗ ownEffErasedCore A.view DivW) :=
            Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
          exact (Iris.BI.sep_mono .rfl hp1).trans (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm)
        refine (Iris.BI.sep_mono .rfl hpull).trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        exact Iris.BI.sep_assoc.mpr
      refine hre.trans ?_
      have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have hexec :
          ExecAtRawCore A onExit pc ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
            StateInterpOomMonCore A.view DivW true mon s -∗
            (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF) ==∗
            ⌜SafeRunOomInvOrMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              oomBox.val (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon s⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtOomRawCore
        exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtOomPartialRawCore StateInterpTraceHOomMonCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have halloc := stopTraceInterpHMonCore_alloc_effErased A.view DivW box.val horizon tr
      have h1 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) ⊢
            iprop(|==> (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl halloc).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hre :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) ⊢
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) := by
        have hpull :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr)) :=
          Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm
        refine (Iris.BI.sep_mono .rfl hpull).trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        exact Iris.BI.sep_assoc.mpr
      refine hre.trans ?_
      have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have hexec :
          ExecAtRawCore A onExit pc ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceOomMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              (addHorizonMonCore (oomRelaxStopMonCore M.statusOf M.osOf (M.Step M.defaultProg)
                A.exclMonReady A.exclMonNext onExit box.val)
                horizon) mon tr s⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtOomPartialRawCore StateInterpTraceHOomMonCore
        exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Under persistent `ownEffErasedCore`, untracked `ExecAtRawCore` implies effect-erased
    `ExecAtEffRawCore`. -/
theorem effErased_execAtRawCore_to_execAtEffRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf)
    (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    iprop(ownEffErasedCore A.view DivW ∗ ExecAtRawCore A onExit pc) ⊢
      ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc := by
  let Body := ExecAtRawCore A onExit pc
  change iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢
    ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hre :
        iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
              (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s ∧
              (synced = true → eff = traceEffectsCore (A.toEffArch stepEffects).stepEffects tr)⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)) ⊢
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced ∗
              ownEffErasedCore A.view DivW))) := by
      have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
        congrFun hstatus s
      rw [hst]
      change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore stepEffects tr)⌝) ∗
        (StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)) ⊢ _
      have hweaken :
          (⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff = traceEffectsCore stepEffects tr)⌝ : Iris.UPred (WorldURCore A.view DivW)) ⊢
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ :=
        Iris.BI.pure_mono fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hweaken) .rfl).trans ?_
      have h1 :
          iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ⊢
          iprop(ownEffErasedCore A.view DivW ∗
            (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)) :=
        Iris.BI.sep_assoc.mp
      refine (Iris.BI.sep_mono h1 .rfl).trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    refine hre.trans ?_
    have hupd := stopTraceEffInterpMonCore_to_untracked_of_erased A.view DivW box.val tr eff (A.stateDit s) memCap horizon synced
    have h2 :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced ∗
              ownEffErasedCore A.view DivW))) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
      have ha :
          iprop(StateInterpMonCore A.view DivW mon s ∗
            (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced ∗
              ownEffErasedCore A.view DivW)) ⊢
          iprop(|==> (StateInterpMonCore A.view DivW mon s ∗
            (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
        (Iris.BI.sep_mono .rfl hupd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono .rfl ha).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hdrop :
        iprop(StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW) ⊢
          StopTraceInterpHMonCore A.view DivW box.val horizon tr :=
      sep_elim_l_core
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
    have hexec :
        Body ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpMonCore A.view DivW mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) -∗
          |==> ⌜SafeRunTraceMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
            (addHorizonMonCore box.val horizon) mon tr s⌝) := by
      dsimp only [Body]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore StateInterpTraceHMonCore
      exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
    refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
    refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
    change SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
      A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon) mon tr eff s
    rw [hstatus, hos]
    exact SafeRunTraceEffMonCore.of_safeRunTraceMon hsafe eff
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let DmF : Iris.UPred (WorldURCore A.view DivW) :=
        ownFragCore A.view DivW (fragDataMemCore dmBox.val)
      have hre :
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗ DmF))) ⊢
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
                ownEffErasedCore A.view DivW) ∗ DmF))) := by
        have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
          congrFun hstatus s
        rw [hst]
        change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗ DmF))) ⊢ _
        have h1 :
            iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝)) :=
          Iris.BI.sep_assoc.mp
        refine (Iris.BI.sep_mono h1 .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
        refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
        exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      refine hre.trans ?_
      have hupd := stopTraceEffInterpOomMonCore_to_untracked_of_erased A.view DivW oomBox.val eff (A.stateDit s) memCap dmBox.val
      have h2 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
                ownEffErasedCore A.view DivW) ∗ DmF))) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF)))) := by
        have hb :
            iprop((StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
                ownEffErasedCore A.view DivW) ∗ DmF) ⊢
            iprop(|==> ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF)) :=
          (Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right
        have ha :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff (A.stateDit s) memCap dmBox.val ∗
                ownEffErasedCore A.view DivW) ∗ DmF)) ⊢
            iprop(|==> (StateInterpOomMonCore A.view DivW true mon s ∗
              ((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF))) :=
          (Iris.BI.sep_mono .rfl hb).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hdrop :
          iprop((StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ ownEffErasedCore A.view DivW) ∗ DmF) ⊢
            iprop(StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF) :=
        Iris.BI.sep_mono sep_elim_l_core .rfl
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
      have hexec :
          Body ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
            StateInterpOomMonCore A.view DivW true mon s -∗
            (StopTraceInterpOomMonCore A.view DivW oomBox.val dmBox.val ∗ DmF) ==∗
            ⌜SafeRunOomInvOrMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              oomBox.val (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtOomRawCore
        exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
          (Iris.BI.sep_assoc.mpr.trans
            ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))))).trans ?_
      refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
      change SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
        A.exclMonReady A.exclMonNext (fun out _ => onExit out) oomBox.val
        (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff s
      rw [hstatus, hos]
      exact SafeRunEffOomInvOrMonCore.of_safeRunOomInvOrMon hsafe eff
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hre :
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW))) := by
        have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
          congrFun hstatus s
        rw [hst]
        change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢ _
        have h1 :
            iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)) :=
          Iris.BI.sep_assoc.mp
        refine (Iris.BI.sep_mono h1 .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
      refine hre.trans ?_
      have hupd := stopTraceEffInterpMonCore_to_untracked_of_erased A.view DivW box.val tr eff (A.stateDit s) memCap horizon
      have h2 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW))) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceEffInterpMonCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW)) ⊢
            iprop(|==> (StateInterpOomMonCore A.view DivW true mon s ∗
              (StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl hupd).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hdrop :
          iprop(StopTraceInterpHMonCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW) ⊢
            StopTraceInterpHMonCore A.view DivW box.val horizon tr :=
        sep_elim_l_core
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
      have hexec :
          Body ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpOomMonCore A.view DivW true mon s ∗ StopTraceInterpHMonCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceOomMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              (addHorizonMonCore (oomRelaxStopMonCore M.statusOf M.osOf (M.Step M.defaultProg)
                A.exclMonReady A.exclMonNext onExit box.val)
                horizon) mon tr s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtOomPartialRawCore StateInterpTraceHOomMonCore
        exact ((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
      refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
      change SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
        A.exclMonReady A.exclMonNext (fun out _ => onExit out)
        (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
          A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon))
        mon tr eff s
      rw [hstatus, hos]
      refine SafeRunTraceEffOomMonCore.of_safeRunTraceOomMon ?_ eff
      refine SafeRunTraceOomMonCore.mono_stop (fun _ _ _ hst => ?_) hsafe
      rcases hst with (hb | hp) | hh
      · exact Or.inl (Or.inl hb)
      · exact Or.inr (hp.mono_stop fun _ _ _ hb => Or.inl hb)
      · exact Or.inl (Or.inr hh)

private theorem dfrac_not_validN_own_one_op_eff (dq : Iris.DFrac) :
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

/-- Effect-erased `ExecAtEffRawCore` unconditionally implies untracked `ExecAtRawCore`. -/
theorem execAtEffRawCore_to_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf)
    (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc ⊢
      ExecAtRawCore A onExit pc := by
  let Body := ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc
  change Body ⊢ ExecAtRawCore A onExit pc
  unfold ExecAtRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtStrictRawCore StateInterpTraceHMonCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hx
    rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
    rcases hsi with ⟨x_m, x_st, hdist_si, hm, hst⟩
    obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
    have hvn : ✓{n} (x_exec • (x_m • x_st)) :=
      Iris.ORA.validN_of_ordN ((Iris.ORA.op_monoN_right_ord x_exec hdist_si).trans hdist) x.property
    have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceHMonCore box.val horizon tr) • zst :=
      Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
    have hv_st0 : ✓{0} (authStopTraceHMonCore (DivW := DivW) box.val horizon tr •
        ((x_exec.2.1 • x_m.2.1) • zst.2.1)) := by
      have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • (authStopTraceHMonCore (DivW := DivW) box.val horizon tr • zst.2.1))) := by
        have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
        rw [hst_eq] at hv0
        exact hv0
      have hperm :
          x_exec.2.1 • (x_m.2.1 • (authStopTraceHMonCore (DivW := DivW) box.val horizon tr • zst.2.1)) =
          authStopTraceHMonCore (DivW := DivW) box.val horizon tr • ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
        rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
            ← Iris.ORA.assoc (x := authStopTraceHMonCore (DivW := DivW) box.val horizon tr),
            Iris.ORA.comm (x := zst.2.1)]
      exact hperm ▸ h0
    rcases hrest : ((x_exec.2.1 • x_m.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
    have hrestAuth : restAuth = none := by
      cases restAuth with
      | none => rfl
      | some pa =>
        rcases pa with ⟨dq, _⟩
        rw [hrest] at hv_st0
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          authStopTraceHMonCore, authStopTraceEffMonCore, Iris.optionOp] at hv_st0
        exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
    subst hrestAuth
    have hrel_old :
        StopTraceViewRelCore M.State DivW 0
          (DiscreteVal.mk (((Sum.inl box.val, horizon.map Sum.inl), tr), (false, ({} : EffAuthCore DivW)))) restFrag := by
      rw [hrest] at hv_st0
      exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
    have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
    let k_spent : Nat := restFrag.2.memSpent.val
    let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
    let x_st' : WorldURCore A.view DivW :=
      stopTraceWorldCore A.view DivW (authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon) • zst
    let x' : WorldURCore A.view DivW := x_exec • (x_m • x_st')
    have hv_x' : ✓{n} x' := by
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · have hm_eq : x'.1 = (x_exec • (x_m • x_st)).1 := by
          rw [hst_eq]; rfl
        rw [hm_eq]; exact hvn.1
      · have hperm' :
            x'.2.1 =
            authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon •
              ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
          change x_exec.2.1 • (x_m.2.1 • (authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon • zst.2.1)) = _
          rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
              ← Iris.ORA.assoc (x := authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon),
              Iris.ORA.comm (x := zst.2.1)]
        rw [hperm', hrest]
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
        refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, (fun _ => her), ?_⟩
        · rcases her.1 with he | he <;> (rw [he]; trivial)
        · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
        · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
        · rw [her.2.2.2.1]; trivial
        · intro ag hag; rw [her.2.2.2.2.1] at hag; exact nomatch hag
        · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
          simp [memAccessBytes]
        · intro ag hag; rw [her.2.2.2.2.2] at hag; exact nomatch hag
      · have hg_eq : x'.2.2 = (x_exec • (x_m • x_st)).2.2 := by
          rw [hst_eq]; rfl
        rw [hg_eq]; exact hvn.2.2
    have hsi' :
        iprop(StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)
          n ⟨x_m • x_st', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
      ⟨x_m, x_st', Iris.ORA.ordN_refl _, hm, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩⟩
    have happ :
        iprop(Body ∗ (StateInterpMonCore A.view DivW mon s ∗
          StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)) ⊢
        iprop(⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
          A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon) mon tr eff0 s⌝) := by
      have h1 :
          Body ⊢
          iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
              (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s ∧
              (false = true → eff0 = traceEffectsCore (A.toEffArch stepEffects).stepEffects tr)⌝ -∗
            (StateInterpMonCore A.view DivW mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
            |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon) mon tr eff0 s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_l.trans ?_
        unfold ExecAtEffStrictRawCore
        exact (((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff0)).trans
          (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim false)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s)
      have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
        change A.view.stateStatus s = .Running
        rw [hstatus]; exact hrun
      have h2 :
          Body ⊢
          iprop((StateInterpMonCore A.view DivW mon s ∗
              StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
            |==> ⌜SafeRunTraceEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon) mon tr eff0 s⌝) :=
        (pure_sep_intro_l_core ⟨hrun', hpc, hlast, fun h => nomatch h⟩ h1).trans
          (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
      exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
    have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • x_st', Iris.ORA.ordN_refl _, hexec, hsi'⟩
    rw [hstatus, hos] at hres
    exact SafeRunTraceEffMonCore.to_safeRunTraceMon hres
  · apply Iris.BI.and_intro
    · unfold ExecAtOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
      rcases hsi with ⟨x_m, x_stdm, hdist_si, hm, hstdm⟩
      rcases hstdm with ⟨x_st, x_dm, hdist_stdm, hst, hdm⟩
      obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
      have hvn : ✓{n} (x_exec • (x_m • (x_st • x_dm))) :=
        Iris.ORA.validN_of_ordN
          ((Iris.ORA.op_monoN_right_ord x_exec ((Iris.ORA.op_monoN_right_ord x_m hdist_stdm).trans hdist_si)).trans hdist)
          x.property
      have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceOomMonCore (State := M.State) (DivW := DivW) oomBox.val dmBox.val) • zst :=
        Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
      have hv_st0 : ✓{0} (authStopTraceOomMonCore (State := M.State) (DivW := DivW) oomBox.val dmBox.val •
          (((x_exec.2.1 • x_m.2.1) • x_dm.2.1) • zst.2.1)) := by
        have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • ((authStopTraceOomMonCore (State := M.State) (DivW := DivW) oomBox.val dmBox.val • zst.2.1) • x_dm.2.1))) := by
          have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
          rw [hst_eq] at hv0
          exact hv0
        haveI : Std.Associative (α := StopTraceURCore M.State DivW) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
        haveI : Std.Commutative (α := StopTraceURCore M.State DivW) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
        have hperm :
            x_exec.2.1 • (x_m.2.1 • ((authStopTraceOomMonCore (State := M.State) (DivW := DivW) oomBox.val dmBox.val • zst.2.1) • x_dm.2.1)) =
            authStopTraceOomMonCore (State := M.State) (DivW := DivW) oomBox.val dmBox.val • (((x_exec.2.1 • x_m.2.1) • x_dm.2.1) • zst.2.1) := by
          ac_rfl
        exact hperm ▸ h0
      rcases hrest : (((x_exec.2.1 • x_m.2.1) • x_dm.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
      have hrestAuth : restAuth = none := by
        cases restAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hrest] at hv_st0
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceOomMonCore, authStopTraceEffOomMonCore, Iris.optionOp] at hv_st0
          exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
      subst hrestAuth
      have hrel_old :
          StopTraceViewRelCore M.State DivW 0
            (DiscreteVal.mk (((Sum.inr oomBox.val, some (Sum.inr dmBox.val)), ([] : List M.State)), (false, ({} : EffAuthCore DivW)))) restFrag := by
        rw [hrest] at hv_st0
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
      have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
      let k_spent : Nat := restFrag.2.memSpent.val
      let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
      let x_st' : WorldURCore A.view DivW :=
        stopTraceWorldCore A.view DivW (authStopTraceEffOomMonCore oomBox.val true eff0 (A.stateDit s) none dmBox.val) • zst
      let x' : WorldURCore A.view DivW := x_exec • (x_m • (x_st' • x_dm))
      have hv_x' : ✓{n} x' := by
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · have hm_eq : x'.1 = (x_exec • (x_m • (x_st • x_dm))).1 := by
            rw [hst_eq]; rfl
          rw [hm_eq]; exact hvn.1
        · haveI : Std.Associative (α := StopTraceURCore M.State DivW) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
          haveI : Std.Commutative (α := StopTraceURCore M.State DivW) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
          have hperm' :
              x'.2.1 =
              authStopTraceEffOomMonCore oomBox.val true eff0 (A.stateDit s) none dmBox.val •
                (((x_exec.2.1 • x_m.2.1) • x_dm.2.1) • zst.2.1) := by
            change x_exec.2.1 • (x_m.2.1 • ((authStopTraceEffOomMonCore oomBox.val true eff0 (A.stateDit s) none dmBox.val • zst.2.1) • x_dm.2.1)) = _
            ac_rfl
          rw [hperm', hrest]
          refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
          refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, (fun _ => her), ?_⟩
          · rcases her.1 with he | he <;> (rw [he]; trivial)
          · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
          · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
          · rw [her.2.2.2.1]; trivial
          · intro ag hag; rw [her.2.2.2.2.1] at hag; exact nomatch hag
          · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
            simp [memAccessBytes]
          · intro ag hag; rw [her.2.2.2.2.2] at hag; exact nomatch hag
        · have hg_eq : x'.2.2 = (x_exec • (x_m • (x_st • x_dm))).2.2 := by
            rw [hst_eq]; rfl
          rw [hg_eq]; exact hvn.2.2
      have hsi' :
          iprop(StateInterpOomMonCore A.view DivW true mon s ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) none dmBox.val ∗
              ownFragCore A.view DivW (fragDataMemCore dmBox.val)))
            n ⟨x_m • (x_st' • x_dm), Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
        ⟨x_m, x_st' • x_dm, Iris.ORA.ordN_refl _, hm, ⟨x_st', x_dm, Iris.ORA.ordN_refl _, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩, hdm⟩⟩
      have happ :
          iprop(Body ∗ (StateInterpOomMonCore A.view DivW true mon s ∗
            (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) none dmBox.val ∗
              ownFragCore A.view DivW (fragDataMemCore dmBox.val)))) ⊢
          iprop(⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
            A.exclMonReady A.exclMonNext (fun out _ => onExit out) oomBox.val
            (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff0 s⌝) := by
        have h1 :
            Body ⊢
            iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc⌝ -∗
              (StateInterpOomMonCore A.view DivW true mon s ∗
                (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) none dmBox.val ∗
                  ownFragCore A.view DivW (fragDataMemCore dmBox.val))) -∗
              |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                A.exclMonReady A.exclMonNext (fun out _ => onExit out) oomBox.val
                (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff0 s⌝) := by
          dsimp only [Body]
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
          unfold ExecAtEffOomRawCore
          exact (((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
            (Iris.BI.forall_elim eff0)).trans
            (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim mon)).trans
            (Iris.BI.forall_elim s)
        have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
          change A.view.stateStatus s = .Running
          rw [hstatus]; exact hrun
        have h2 :
            Body ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗
                (StopTraceEffInterpOomMonCore A.view DivW oomBox.val true eff0 (A.stateDit s) none dmBox.val ∗
                  ownFragCore A.view DivW (fragDataMemCore dmBox.val))) -∗
              |==> ⌜SafeRunEffOomInvOrMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                A.exclMonReady A.exclMonNext (fun out _ => onExit out) oomBox.val
                (fun s_pre => DataMemRel (A.view.stateMem s_pre) dmBox.val) mon eff0 s⌝) :=
          (pure_sep_intro_l_core ⟨hrun', hpc⟩ h1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
      have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • (x_st' • x_dm), Iris.ORA.ordN_refl _, hexec, hsi'⟩
      rw [hstatus, hos] at hres
      exact SafeRunEffOomInvOrMonCore.to_safeRunOomInvOrMon hres
    · unfold ExecAtOomPartialRawCore StateInterpTraceHOomMonCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
      rcases hsi with ⟨x_m, x_st, hdist_si, hm, hst⟩
      obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
      have hvn : ✓{n} (x_exec • (x_m • x_st)) :=
        Iris.ORA.validN_of_ordN ((Iris.ORA.op_monoN_right_ord x_exec hdist_si).trans hdist) x.property
      have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceHMonCore box.val horizon tr) • zst :=
        Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
      have hv_st0 : ✓{0} (authStopTraceHMonCore (DivW := DivW) box.val horizon tr •
          ((x_exec.2.1 • x_m.2.1) • zst.2.1)) := by
        have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • (authStopTraceHMonCore (DivW := DivW) box.val horizon tr • zst.2.1))) := by
          have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
          rw [hst_eq] at hv0
          exact hv0
        have hperm :
            x_exec.2.1 • (x_m.2.1 • (authStopTraceHMonCore (DivW := DivW) box.val horizon tr • zst.2.1)) =
            authStopTraceHMonCore (DivW := DivW) box.val horizon tr • ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
          rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
              ← Iris.ORA.assoc (x := authStopTraceHMonCore (DivW := DivW) box.val horizon tr),
              Iris.ORA.comm (x := zst.2.1)]
        exact hperm ▸ h0
      rcases hrest : ((x_exec.2.1 • x_m.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
      have hrestAuth : restAuth = none := by
        cases restAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hrest] at hv_st0
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceHMonCore, authStopTraceEffMonCore, Iris.optionOp] at hv_st0
          exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
      subst hrestAuth
      have hrel_old :
          StopTraceViewRelCore M.State DivW 0
            (DiscreteVal.mk (((Sum.inl box.val, horizon.map Sum.inl), tr), (false, ({} : EffAuthCore DivW)))) restFrag := by
        rw [hrest] at hv_st0
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
      have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
      let k_spent : Nat := restFrag.2.memSpent.val
      let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
      let x_st' : WorldURCore A.view DivW :=
        stopTraceWorldCore A.view DivW (authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon) • zst
      let x' : WorldURCore A.view DivW := x_exec • (x_m • x_st')
      have hv_x' : ✓{n} x' := by
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · have hm_eq : x'.1 = (x_exec • (x_m • x_st)).1 := by
            rw [hst_eq]; rfl
          rw [hm_eq]; exact hvn.1
        · have hperm' :
              x'.2.1 =
              authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon •
                ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
            change x_exec.2.1 • (x_m.2.1 • (authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon • zst.2.1)) = _
            rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
                ← Iris.ORA.assoc (x := authStopTraceEffMonCore box.val tr true eff0 (A.stateDit s) none horizon),
                Iris.ORA.comm (x := zst.2.1)]
          rw [hperm', hrest]
          refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
          refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, (fun _ => her), ?_⟩
          · rcases her.1 with he | he <;> (rw [he]; trivial)
          · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
          · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
          · rw [her.2.2.2.1]; trivial
          · intro ag hag; rw [her.2.2.2.2.1] at hag; exact nomatch hag
          · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
            simp [memAccessBytes]
          · intro ag hag; rw [her.2.2.2.2.2] at hag; exact nomatch hag
        · have hg_eq : x'.2.2 = (x_exec • (x_m • x_st)).2.2 := by
            rw [hst_eq]; rfl
          rw [hg_eq]; exact hvn.2.2
      have hsi' :
          iprop(StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)
            n ⟨x_m • x_st', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
        ⟨x_m, x_st', Iris.ORA.ordN_refl _, hm, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩⟩
      have happ :
          iprop(Body ∗ (StateInterpOomMonCore A.view DivW true mon s ∗
            StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)) ⊢
          iprop(⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
            A.exclMonReady A.exclMonNext (fun out _ => onExit out)
            (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon))
            mon tr eff0 s⌝) := by
        have h1 :
            Body ⊢
            iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝ -∗
              (StateInterpOomMonCore A.view DivW true mon s ∗
                StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
              |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                A.exclMonReady A.exclMonNext (fun out _ => onExit out)
                (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                  A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon))
                mon tr eff0 s⌝) := by
          dsimp only [Body]
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
          unfold ExecAtEffOomPartialRawCore
          exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
            (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff0)).trans
            (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim mon)).trans
            (Iris.BI.forall_elim s)
        have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
          change A.view.stateStatus s = .Running
          rw [hstatus]; exact hrun
        have h2 :
            Body ⊢
            iprop((StateInterpOomMonCore A.view DivW true mon s ∗
                StopTraceEffInterpMonCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
              |==> ⌜SafeRunTraceEffOomMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                A.exclMonReady A.exclMonNext (fun out _ => onExit out)
                (oomRelaxStopEffMonCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                  A.exclMonReady A.exclMonNext (fun out _ => onExit out) (addHorizonMonCore box.val horizon))
                mon tr eff0 s⌝) :=
          (pure_sep_intro_l_core ⟨hrun', hpc, hlast⟩ h1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
      have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • x_st', Iris.ORA.ordN_refl _, hexec, hsi'⟩
      rw [hstatus, hos] at hres
      have hmon_res := SafeRunTraceEffOomMonCore.to_safeRunTraceOomMon hres
      cases horizon with
      | none =>
        refine SafeRunTraceOomMonCore.mono_stop (fun _ _ _ hst => ?_) hmon_res
        rcases hst with (hb | ⟨_, hsome, _⟩) | hp
        · exact Or.inl (Or.inl hb)
        · nomatch hsome
        · exact Or.inl (Or.inr (hp.mono_stop fun _ _ _ hs => hs.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
      | some H =>
        have hswap : ∀ {mon' tr' s'},
            SafeRunTraceOomMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              (oomRelaxStopMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
                (addHorizonMonCore box.val (some H))) mon' tr' s' →
            SafeRunTraceOomMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
              (addHorizonMonCore
                (oomRelaxStopMonCore M.statusOf M.osOf (M.Step M.defaultProg) A.exclMonReady A.exclMonNext onExit
                  box.val) (some H)) mon' tr' s' := by
          intro mon' tr' s' h
          induction h with
          | exited hst hout => exact .exited hst hout
          | signaled hst hout => exact .signaled hst hout
          | oom hst => exact .oom hst
          | stop hrun' hst =>
            rcases hst with (hb | hh) | hp
            · exact .stop hrun' (Or.inl (Or.inl hb))
            · exact .stop hrun' (Or.inr hh)
            · exact (hp H).mono_stop fun _ _ _ hs => hs.elim
                (fun h1 => h1.elim (fun hb => Or.inl (Or.inl hb)) Or.inr) Or.inr
          | step hrun' hready hprog _ ih => exact .step hrun' hready hprog ih
        exact hswap hmon_res

/-! ## 5. History-Indexed Traced Safety, Execution Anchors, & Adequacy (`SafeRunEffHistCore`) -/

/-- History-indexed inductive total-correctness witness over a step relation
    `stepRel : List Eff → State → State → Prop` that observes the accumulated effect history
    `eff : List Eff`, appending `stepEffects s s'` along every transition. -/
inductive SafeRunEffHistCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : List Eff → State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) :
    List Eff → State → Prop where
  | exited {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit eff s
  | signaled {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit eff s
  | step {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel eff s s')
      (hnext : ∀ s', stepRel eff s s' →
        SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit (eff ++ stepEffects s s') s') :
      SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit eff s

namespace SafeRunEffHistCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : List Eff → State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Eff} {s : State}
    (h : SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit1 eff s) :
    SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunEff {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop}
    {stepRelHist : List Eff → State → State → Prop}
    {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop}
    (href : ∀ eff s s', stepRelHist eff s s' → stepRel s s')
    (hprog : ∀ eff s, statusOf s = .Running → (∃ s', stepRel s s') → ∃ s', stepRelHist eff s s')
    {eff : List Eff} {s : State}
    (h : SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s) :
    SafeRunEffHistCore statusOf osOf stepRelHist stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hpr _ ih =>
    exact .step hrun (hprog _ _ hrun hpr) fun s' hs' => ih s' (href _ _ _ hs')

theorem of_safeRunEff_const {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s) :
    SafeRunEffHistCore statusOf osOf (fun _ => stepRel) stepEffects onExit eff s :=
  of_safeRunEff (stepRelHist := fun _ => stepRel) (fun _ _ _ hs => hs) (fun _ _ _ hp => hp) h

theorem to_safeRunEff_const {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffHistCore statusOf osOf (fun _ => stepRel) stepEffects onExit eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih => exact .step hrun hprog ih

end SafeRunEffHistCore

/-- Stop-predicate-aware history-indexed inductive traced total-safety witness over
    `stepRel : List Eff → State → State → Prop` accumulating both the state trace `tr` and the
    projected effect trace `eff`. -/
inductive SafeRunTraceEffHistCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : List Eff → State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop)
    (onStop : StopPredCore State) :
    List State → List Eff → State → Prop where
  | exited {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | signaled {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | stop {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr s) :
      SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | step {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel eff s s')
      (hnext : ∀ s', stepRel eff s s' →
        SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop
          (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop tr eff s

namespace SafeRunTraceEffHistCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : List Eff → State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop : StopPredCore State}
    (himp : ∀ out eff, onExit1 out eff → onExit2 out eff)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit1 onStop tr eff s) :
    SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit2 onStop tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem mono_stop {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : List Eff → State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop}
    {onStop1 onStop2 : StopPredCore State}
    (himp : ∀ tr s, onStop1 tr s → onStop2 tr s)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop1 tr eff s) :
    SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop2 tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun (himp _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunEffHist {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : List Eff → State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : StopPredCore State}
    (hnoStop : ∀ tr s, ¬ onStop tr s)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects onExit onStop tr eff s) :
    SafeRunEffHistCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop _ hstop => exact False.elim (hnoStop _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTraceEff {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop}
    {stepRelHist : List Eff → State → State → Prop}
    {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : StopPredCore State}
    (href : ∀ eff s s', stepRelHist eff s s' → stepRel s s')
    (hprog : ∀ eff s, statusOf s = .Running → (∃ s', stepRel s s') → ∃ s', stepRelHist eff s s')
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s) :
    SafeRunTraceEffHistCore statusOf osOf stepRelHist stepEffects onExit onStop tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hpr _ ih =>
    exact .step hrun (hprog _ _ hrun hpr) fun s' hs' => ih s' (href _ _ _ hs')

/-- Convert a history-indexed `SafeRunTraceEffHistCore` derivation (with `onExit := False` and
    synchronized `eff = traceEffectsCore stepEffects tr`) into any history-indexed reachability
    inductive `SRT` (such as `ModelStepReaches`). -/
theorem to_reaches {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : List Eff → State → State → Prop}
    {stepEffects : State → State → List Eff}
    {onStop : StopPredCore State}
    {SRT : State → List Eff → Prop}
    {tr : List State} {eff : List Eff} {s : State}
    (hHere : ∀ {tr_f sf eff_f},
      statusOf sf = .Running →
      tr_f.head? = tr.head? →
      tr_f.getLast? = some sf →
      eff_f = traceEffectsCore stepEffects tr_f →
      onStop tr_f sf →
      SRT sf eff_f)
    (hStep : ∀ {s eff}, statusOf s = .Running →
      (∃ s', stepRel eff s s') →
      (∀ s', stepRel eff s s' → SRT s' (eff ++ stepEffects s s')) →
      SRT s eff)
    (h : SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects (fun _ _ => False) onStop tr eff s)
    (hlast : tr.getLast? = some s)
    (hsync : eff = traceEffectsCore stepEffects tr) :
    SRT s eff := by
  suffices ∀ {s0? : Option State} {tr eff s},
      (∀ {tr_f sf eff_f},
        statusOf sf = .Running →
        tr_f.head? = s0? →
        tr_f.getLast? = some sf →
        eff_f = traceEffectsCore stepEffects tr_f →
        onStop tr_f sf →
        SRT sf eff_f) →
      SafeRunTraceEffHistCore statusOf osOf stepRel stepEffects (fun _ _ => False) onStop tr eff s →
      tr.head? = s0? →
      tr.getLast? = some s →
      eff = traceEffectsCore stepEffects tr →
      SRT s eff from
    this hHere h rfl hlast hsync
  intro s0? tr eff s hH h
  induction h with
  | exited _ hout => intro _ _ _; exact False.elim hout
  | signaled _ hout => intro _ _ _; exact False.elim hout
  | stop hrun hstop =>
    intro hhead hlast hsync
    exact hH hrun hhead hlast hsync hstop
  | @step tr eff s hrun hprog _ ih =>
    intro hhead hlast hsync
    refine hStep hrun hprog fun s' hs' => ?_
    have hhead' : (tr ++ [s']).head? = s0? := by
      cases tr with
      | nil => simp at hlast
      | cons x rest => simpa using hhead
    exact ih s' hs' hhead' (getLast?_concat_core tr s') (by
      rw [hsync, traceEffectsCore_append_singleton stepEffects tr s s' hlast])

end SafeRunTraceEffHistCore

/-- History-indexed ISA-agnostic traced operational + resource-view architecture bundle over
    `AsmCore.Effect DivW` and `WorldURCore view DivW`. Unlike `LinuxEffArch`, `stepRel` receives
    the exact accumulated effect trace `eff` (evolving via `stepEffects`), enabling oracle-coupled
    history-dependent transition relations. -/
structure LinuxEffHistArch (State Regs DivW : Type) where
  view : LinuxCpuView State Regs
  statePc : State → BitVec 64
  stateDit : State → Bool
  stepRel : List (AsmCore.Effect DivW) → State → State → Prop
  stepEffects : State → State → List (AsmCore.Effect DivW)

/-- Lift a non-history `LinuxEffArch` into a `LinuxEffHistArch` ignoring the accumulated history. -/
@[expose] def LinuxEffArch.toHistArch {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW) : LinuxEffHistArch State Regs DivW where
  view := A.view
  statePc := A.statePc
  stateDit := A.stateDit
  stepRel := fun _ => A.stepRel
  stepEffects := A.stepEffects

/-- State-invariant-coupled, history-indexed strict traced continuation-passing execution anchor
    at `pc` in `UPred (WorldURCore A.view DivW)`. Carries an explicit state invariant `Pstate s`
    (such as public VM-metadata coupling) alongside the synchronized projected effect history
    `eff` fed into `A.stepRel eff s s'`. -/
@[expose] def ExecAtEffHistInvRawCore {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop)
    (Pstate : State → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List (AsmCore.Effect DivW)) (memCap : Option Nat) (synced : Bool) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
    (StateInterpCore A.view DivW s ∗
      StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
    |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      onExit (addHorizonCore box.val horizon) tr eff s⌝)

/-- History-indexed strict traced execution anchor with trivial state invariant. -/
abbrev ExecAtEffHistStrictRawCore {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  ExecAtEffHistInvRawCore A onExit (fun _ => True) pc

/-- `ExecAtEffHistInvRawCore` absorbs leading basic updates. -/
theorem bupd_execAtEffHistInvRawCore {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffHistInvRawCore A onExit Pstate pc) ⊢
      ExecAtEffHistInvRawCore A onExit Pstate pc := by
  let Body := ExecAtEffHistInvRawCore A onExit Pstate pc
  change (|==> Body) ⊢ ExecAtEffHistInvRawCore A onExit Pstate pc
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have h1 :
      iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧
          tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)) ⊢
      iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧
          tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced))) :=
    (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
  refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
  have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
      (StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
      |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore box.val horizon) tr eff s⌝) := by
    dsimp only [Body]
    unfold ExecAtEffHistInvRawCore
    exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Monotonicity of `ExecAtEffHistInvRawCore` in the exit postcondition `onExit`. -/
theorem execAtEffHistInvRawCore_mono {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit1 onExit2 : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffHistInvRawCore A onExit1 Pstate pc ⊢
      ExecAtEffHistInvRawCore A onExit2 Pstate pc := by
  let Body1 := ExecAtEffHistInvRawCore A onExit1 Pstate pc
  change Body1 ⊢ ExecAtEffHistInvRawCore A onExit2 Pstate pc
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
      (StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
      |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit1 (addHorizonCore box.val horizon) tr eff s⌝) := by
    dsimp only [Body1]
    unfold ExecAtEffHistInvRawCore
    exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  have h1 := (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (SafeRunTraceEffHistCore.mono himp)))

/-- Contravariant monotonicity of `ExecAtEffHistInvRawCore` in the state invariant `Pstate`. -/
theorem execAtEffHistInvRawCore_mono_state {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate1 Pstate2 : State → Prop}
    (himp : ∀ s, Pstate2 s → Pstate1 s) (pc : BitVec 64) :
    ExecAtEffHistInvRawCore A onExit Pstate1 pc ⊢
      ExecAtEffHistInvRawCore A onExit Pstate2 pc := by
  let Body1 := ExecAtEffHistInvRawCore A onExit Pstate1 pc
  change Body1 ⊢ ExecAtEffHistInvRawCore A onExit Pstate2 pc
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate1 s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ -∗
      (StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) -∗
      |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore box.val horizon) tr eff s⌝) := by
    dsimp only [Body1]
    unfold ExecAtEffHistInvRawCore
    exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  have hweaken :
      (⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate2 s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ :
        Iris.UPred (WorldURCore A.view DivW)) ⊢
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate1 s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝ :=
    Iris.BI.pure_mono fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, himp s h3, h4, h5⟩
  exact (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 hweaken) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

/-- Materialize `ownFragCore (fragPtsToUninitCore addr len)` into
    `ownFragCore (fragPtsToCore addr (.own 1) bs)` on demand under `ExecAtEffHistInvRawCore`. -/
theorem execAtEffHistInvRawCore_materialize_uninit {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ⊢
        ExecAtEffHistInvRawCore A onExit Pstate pc) :
    iprop(ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ⊢
      ExecAtEffHistInvRawCore A onExit Pstate pc := by
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  have hupd0 := stateInterpOomMonCore_materialize_uninit (DivW := DivW) A.view false false s addr len
  let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(StateInterpCore A.view DivW s ∗
      StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced)
  have hupd :
      iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
        |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
    dsimp only [SInterp]
    have hin :
        iprop((StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
        iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) :=
      Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    have hout :
        iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ⊢
        iprop((StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon synced) ∗
          ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
      Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
      (Iris.BIUpdate.mono hout))
  let R0 : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧
      tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝)
  have hpre :
      iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
        SInterp) ⊢
      iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) :=
    (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr)
  have hpost :
      iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
      iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore A.stepEffects tr)⌝) ∗
        SInterp) :=
    (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl)
  refine hpre.trans (((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_)
  refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
  have hs := h bs hbs_len
  unfold ExecAtEffHistInvRawCore at hs
  have hs1 := ((((((hs.trans (Iris.BI.forall_elim box)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Lift a non-history `ExecAtEffStrictRawCore` derivation into a history-indexed
    `ExecAtEffHistInvRawCore` when `A_hist` refines `A_raw` with the same `stepEffects`. -/
theorem execAtEffStrictRawCore_to_execAtEffHistInvRawCore {State Regs DivW : Type}
    (A_raw : LinuxEffArch State Regs DivW)
    (stepRelHist : List (AsmCore.Effect DivW) → State → State → Prop)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop} {pc : BitVec 64}
    (href : ∀ eff s s', stepRelHist eff s s' → A_raw.stepRel s s')
    (hprog : ∀ eff s, A_raw.view.stateStatus s = .Running →
      (∃ s', A_raw.stepRel s s') → ∃ s', stepRelHist eff s s') :
    let A_hist : LinuxEffHistArch State Regs DivW :=
      { view := A_raw.view, statePc := A_raw.statePc, stateDit := A_raw.stateDit,
        stepRel := stepRelHist, stepEffects := A_raw.stepEffects }
    ExecAtEffStrictRawCore A_raw onExit pc ⊢ ExecAtEffHistInvRawCore A_hist onExit Pstate pc := by
  intro A_hist
  let Body := ExecAtEffStrictRawCore A_raw onExit pc
  change Body ⊢ ExecAtEffHistInvRawCore A_hist onExit Pstate pc
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let boxMon : DiscreteVal (StopPredMonCore State) := DiscreteVal.mk (fun _ => box.val)
  have hb : Body ⊢ iprop(⌜A_raw.view.stateStatus s = .Running ∧ A_raw.statePc s = pc ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A_raw.stepEffects tr)⌝ -∗
      (StateInterpCore A_raw.view DivW s ∗
        StopTraceEffInterpCore A_raw.view DivW box.val tr true eff (A_raw.stateDit s) memCap horizon synced) -∗
      |==> ⌜SafeRunTraceEffMonCore A_raw.view.stateStatus A_raw.view.stateOs A_raw.stepRel A_raw.stepEffects
        A_raw.exclMonReady A_raw.exclMonNext onExit (addHorizonMonCore boxMon.val horizon) false tr eff s⌝) := by
    dsimp only [Body]
    unfold ExecAtEffStrictRawCore
    exact (((((((Iris.BI.forall_elim boxMon).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans
      (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s)
  have hweaken :
      (⌜A_hist.view.stateStatus s = .Running ∧ A_hist.statePc s = pc ∧ Pstate s ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A_hist.stepEffects tr)⌝ :
        Iris.UPred (WorldURCore A_hist.view DivW)) ⊢
      ⌜A_raw.view.stateStatus s = .Running ∧ A_raw.statePc s = pc ∧
        tr.getLast? = some s ∧ (synced = true → eff = traceEffectsCore A_raw.stepEffects tr)⌝ :=
    Iris.BI.pure_mono fun ⟨h1, h2, _, h4, h5⟩ => ⟨h1, h2, h4, h5⟩
  have h1 := (Iris.BI.sep_mono (Iris.BI.sep_mono hb hweaken) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono fun hs =>
    SafeRunTraceEffHistCore.of_safeRunTraceEff href hprog
      (SafeRunTraceEffMonCore.to_safeRunTraceEff (onStop := addHorizonCore box.val horizon) hs)))

/-- Per-state core of `step_exec_eff_hist_inv_frag_raw_core`: passes the accumulated history `eff0`,
    current state invariant `Pstate s`, effect-fragment relation `EffFragRelCore`, and history-indexed
    transition `A.stepRel eff0 s s'` to `hstep`, transitioning `Pstate` to `Pstate' nextPc`. -/
theorem step_exec_eff_hist_inv_frag_raw_core_at {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop} {Pstate' : BitVec 64 → State → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (synced : Bool) (s : State)
    (hprog : ∀ {eff : List (AsmCore.Effect DivW)} {s : State},
      A.view.stateStatus s = .Running → Pstate s → ∃ s', A.stepRel eff s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pstate s →
      Pdit (A.stateDit s) →
      EffFragRelCore ⟨eff0, A.stateDit s, memCap, synced⟩ fPre →
      ∀ s' : State, A.stepRel eff0 s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   Pstate' nextPc s' ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc)) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
        (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
      (StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
      iprop(|==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore box.val horizon) tr eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)
  let onStop := box.val
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
          (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝ ∗
        (((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ Pstate s ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore A.stepEffects tr)⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hpst, hlast, hsync⟩ => ?_)
  have hrel_agree :
      iprop(StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜EffFragRelCore ⟨eff0, A.stateDit s, memCap, synced⟩ fPre⌝ ∗
        (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpCore_ownEffFrag_extract A.view DivW onStop tr eff0
      (A.stateDit s) memCap fPre (fun hr => hr) horizon)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hrel_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hrel_eff => ?_)
  have hdit_ok : Pdit (A.stateDit s) := heff.dit_ok ⟨eff0, A.stateDit s, memCap, synced⟩ hrel_eff
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  refine SafeRunTraceEffHistCore.step hrun (hprog hrun hpst) fun s' hmstep => ?_
  have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat_core tr s'
  let delta := A.stepEffects s s'
  have hsync' : synced = true → eff0 ++ delta = traceEffectsCore A.stepEffects (tr ++ [s']) := by
    intro hs
    rw [hsync hs, traceEffectsCore_append_singleton A.stepEffects tr s s' hlast]
  have hbranch :
      iprop(((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hpst hdit_ok hrel_eff s' hmstep
    have h1 :
        iprop(((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((∃ nextPc : BitVec 64,
            ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧ Pstate' nextPc s' ∧
             A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧ Pstate' nextPc s' ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧ Pstate' nextPc s' ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hpst', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
          (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpCore_step_update_general A.view DivW onStop tr eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap s' fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap synced bf hpd hr) horizon
    have h2 :
        iprop(((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon synced ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
            ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
              ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ∗
          (StateInterpCore A.view DivW s' ∗
            StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced)) := by
      have ha1 :
          iprop((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpCore A.view DivW s' ∗
              StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon synced) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
            ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ⊢
        iprop((StateInterpCore A.view DivW s' ∗
            StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon synced) -∗
          |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
              ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ⊢
          ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧ Pstate' nextPc s' ∧
              (tr ++ [s']).getLast? = some s' ∧
              (synced = true → eff0 ++ delta = traceEffectsCore A.stepEffects (tr ++ [s']))⌝ -∗
            (StateInterpCore A.view DivW s' ∗
              StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon synced) -∗
            |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
        unfold ExecAtEffHistInvRawCore
        exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc', hpst', hlast', hsync'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- Unified ISA-neutral history-indexed single-step traced transition rule over any
    `EffFragStepCore` and state invariant transition `Pstate → Pstate'`. -/
theorem step_exec_eff_hist_inv_frag_raw_core {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop} {Pstate' : BitVec 64 → State → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hprog : ∀ {eff : List (AsmCore.Effect DivW)} {s : State},
      A.view.stateStatus s = .Running → Pstate s → ∃ s', A.stepRel eff s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (synced : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pstate s →
      Pdit (A.stateDit s) →
      EffFragRelCore ⟨eff0, A.stateDit s, memCap, synced⟩ fPre →
      ∀ s' : State, A.stepRel eff0 s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   Pstate' nextPc s' ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc)) :
    iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffHistInvRawCore A onExit (Pstate' nextPc) nextPc)) ⊢
      ExecAtEffHistInvRawCore A onExit Pstate pc := by
  unfold ExecAtEffHistInvRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff0 =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  exact step_exec_eff_hist_inv_frag_raw_core_at A box horizon tr eff0 memCap synced s hprog heff
    (hstep eff0 memCap synced s)

/-- History-indexed budgeted traced adequacy theorem for `ExecAtEffHistInvRawCore`, seeding all
    orthogonal effect, CT, syscall, DIT, and memory-access channels and producing
    `SafeRunEffHistCore` over `A.stepRel` and `A.stepEffects`. -/
theorem adequacy_safeRunEffHist_raw_budget_core {State Regs DivW : Type}
    (A : LinuxEffHistArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {Pstate : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR} (memCap : Option Nat)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hpst : Pstate s0)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      ExecAtEffHistInvRawCore A onExit Pstate entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hinv : A.view.stateInv s0 := by trivial)
    (hmon : ExclMonOptRel false f0.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel A.view s0 f0.hwMon := by
      first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    SafeRunEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit [] s0 := by
  let onStopFalse : StopPredCore State := fun _ _ => False
  have h1 : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      iprop(⌜A.view.stateStatus s0 = .Running ∧ A.statePc s0 = entryPc ∧ Pstate s0 ∧
          ([s0] : List State).getLast? = some s0 ∧
          (false = true → ([] : List (AsmCore.Effect DivW)) = traceEffectsCore A.stepEffects [s0])⌝ -∗
        (StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
        |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝) := by
    unfold ExecAtEffHistInvRawCore at hexec
    exact ((((((hexec.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFalse))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim [])).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim false)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        |==> (⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
        iprop((StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
          |==> ⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, hpst, rfl, fun h => nomatch h⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        (⌜SafeRunTraceEffHistCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    h2.trans bupd_pure_elim_core
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateCore A.view s0) (◯V f0),
      (Iris.ORA.op (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none)
        (fragEffCore (initEffFragCore (A.stateDit s0) memCap)),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr ⟨hva, hsig, hinv, hrel, hmon, hhw⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) ?_)))
      refine ⟨rfl, rfl, rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, (fun h => nomatch h), fun _ h => nomatch h⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change memAccessBytes ([] : List (AsmCore.Effect DivW)) + B ≤ B
          simp [memAccessBytes]
  have hop_eq :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) =
          UPred.ownM (authStateCore A.view s0,
            (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none,
              (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpCore StateInterpOomMonCore StopTraceEffInterpCore StopTraceEffInterpMonCore
        stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateCore A.view s0) Iris.UORA.unit = authStateCore A.view s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        iprop(ownFragCore A.view DivW f0 ∗
            ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) =
          UPred.ownM (◯V f0,
            (fragEffCore (initEffFragCore (A.stateDit s0) memCap), (Iris.UORA.unit : GhostUR))) := by
      unfold ownFragCore ownEffFragCore machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V f0) Iris.UORA.unit = ◯V f0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  exact SafeRunTraceEffHistCore.to_safeRunEffHist
    (fun _ _ h => by rcases h with h | ⟨_, h, _⟩ <;> exact nomatch h)
    (h3 0 ⟨x0, hv0⟩ hown0)

end AtomSep
