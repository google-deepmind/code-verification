/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import ProofLib.Arm64.Process.MtCompat

import Equivalence.Proofs.AtomSepInteractive
import Equivalence.Proofs.OomRefinesBridge
import ProofLib.Arm64.Process.ElfInit

/-!
# High-Ergonomics Batch/Driver Equivalence Bridges (`Equivalence.Proofs.BatchEquiv`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, zero TCB cost).
- **Purpose**: Lifts standard whole-binary `Arm64.Process.ElfRunsTo` proofs (under
  `Program.pureMem`, which is definitionally equal to `Program.linux`) directly into
  `Equivalence.ElfInteractiveRefines` without requiring callers to author `InteractiveModel`,
  `InteractiveBehavior`, or `channelTrace` proofs:
  - **`.oomAllowed` reference + finite-budget candidate**:
    `elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted` (general `Observer Ev Out` +
    optional `tracePost`) and the zero-`tracePost` `Observer.stdio` corollaries
    `elfInteractiveRefines_stdio_singleStream_of_elfRunsTo_oomTrue_and_budgeted` and
    `elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_oomTrue_and_budgeted`.
  - **Both sides budgeted (`MemLimit.scaled mult add`)**:
    `elfInteractiveRefines_of_elfRunsTo_budgeted_scaled` and its `Observer.stdio` single-stream
    and stdout-only corollaries.
  - **Single-stream trace projection**: Whenever a terminated run has `out.stderr = []` or
    `out.stdout = []`, `Observer.stdio.projectTrace sf.trace` is algebraically determined by
    `out.stdout` and `out.stderr` (`stdio_projectTrace_of_terminated_singleStream`), eliminating
    custom `tracePost` obligations on batch drivers.
-/

set_option autoImplicit false

namespace Equivalence

open Arm64 Arm64.Process

/-! ## 1. `Program.pureMem` / `Program.linux` & Single-Stream `Observer.stdio` Lemmas -/

/-- `Program.pureMem` and `Program.linux` are definitionally equal (`CpuProgram.ofSvc Syscall.standard`). -/
public theorem program_pureMem_eq_linux : Program.pureMem = Program.linux := rfl

/-- Componentwise characterization of `Observer.stdio.outcome` equality. -/
public theorem stdioOutcome_eq_iff {a b : ProcessOutcome} :
    Observer.stdio.outcome a = Observer.stdio.outcome b ↔
      a.exitCode = b.exitCode ∧
      a.signal = b.signal ∧
      a.fs.entries = b.fs.entries ∧
      a.fs.unreadStdin = b.fs.unreadStdin := by
  constructor
  · intro h
    refine ⟨congrArg StdioOutcome.exitCode h, congrArg StdioOutcome.signal h,
      congrArg StdioOutcome.fsEntries h, congrArg StdioOutcome.unreadStdin h⟩
  · rintro ⟨he, hs, hf, hu⟩
    change ({ exitCode := a.exitCode, signal := a.signal, fsEntries := a.fs.entries,
              unreadStdin := a.fs.unreadStdin } : StdioOutcome) =
           { exitCode := b.exitCode, signal := b.signal, fsEntries := b.fs.entries,
             unreadStdin := b.fs.unreadStdin }
    rw [he, hs, hf, hu]

/-- When no bytes are written to `stderr`, `Observer.stdio.projectTrace` equals
    `stdout.map StdioEvent.stdout`. -/
public theorem stdio_projectTrace_of_stderr_nil {tr : List TraceEvent}
    (h : ProcessOutcome.traceStreamBytes .stderr tr = []) :
    Observer.stdio.projectTrace tr =
      (ProcessOutcome.traceStreamBytes .stdout tr).map StdioEvent.stdout := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | writeByte s b =>
      cases s with
      | stdout =>
        simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
        exact congrArg (StdioEvent.stdout b :: ·) (ih h)
      | stderr =>
        simp only [ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h
        cases h
      | fd _ =>
        simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
        exact ih h
    | fileChanged _ =>
      simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
        ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
      exact ih h
    | readStdinByte _ =>
      simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
        ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
      exact ih h

/-- When no bytes are written to `stdout`, `Observer.stdio.projectTrace` equals
    `stderr.map StdioEvent.stderr`. -/
public theorem stdio_projectTrace_of_stdout_nil {tr : List TraceEvent}
    (h : ProcessOutcome.traceStreamBytes .stdout tr = []) :
    Observer.stdio.projectTrace tr =
      (ProcessOutcome.traceStreamBytes .stderr tr).map StdioEvent.stderr := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | writeByte s b =>
      cases s with
      | stdout =>
        simp only [ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h
        cases h
      | stderr =>
        simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
        exact congrArg (StdioEvent.stderr b :: ·) (ih h)
      | fd _ =>
        simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
          ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
        exact ih h
    | fileChanged _ =>
      simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
        ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
      exact ih h
    | readStdinByte _ =>
      simp only [Observer.stdio, Observer.projectTrace, StdioEvent.ofTraceEvent?,
        ProcessOutcome.traceStreamBytes, List.filterMap_cons] at h ⊢
      exact ih h

/-- Unified single-stream projection: whenever either `stderr` or `stdout` is empty,
    `Observer.stdio.projectTrace tr` is uniquely determined by `stdout` and `stderr`. -/
public theorem stdio_projectTrace_of_singleStream {tr : List TraceEvent}
    (h : ProcessOutcome.traceStreamBytes .stderr tr = [] ∨
         ProcessOutcome.traceStreamBytes .stdout tr = []) :
    Observer.stdio.projectTrace tr =
      (ProcessOutcome.traceStreamBytes .stdout tr).map StdioEvent.stdout ++
      (ProcessOutcome.traceStreamBytes .stderr tr).map StdioEvent.stderr := by
  rcases h with herr | hout
  · rw [stdio_projectTrace_of_stderr_nil herr, herr, List.map_nil, List.append_nil]
  · rw [stdio_projectTrace_of_stdout_nil hout, hout, List.map_nil, List.nil_append]

private theorem terminated_stdout_stderr {sf : State} {out : ProcessOutcome}
    (hterm : SingleProcessTerminatedOutcome sf out) :
    out.stdout = ProcessOutcome.traceStreamBytes .stdout sf.trace ∧
    out.stderr = ProcessOutcome.traceStreamBytes .stderr sf.trace := by
  rcases hterm with ⟨_, _, hout⟩ | ⟨_, _, hout⟩ <;> subst hout <;> exact ⟨rfl, rfl⟩

/-- On any terminated state with `out.stderr = [] ∨ out.stdout = []`,
    `Observer.stdio.projectTrace sf.trace` equals `out.stdout.map .stdout ++ out.stderr.map .stderr`. -/
public theorem stdio_projectTrace_of_terminated_singleStream {sf : State} {out : ProcessOutcome}
    (hterm : SingleProcessTerminatedOutcome sf out)
    (h : out.stderr = [] ∨ out.stdout = []) :
    Observer.stdio.projectTrace sf.trace =
      out.stdout.map StdioEvent.stdout ++ out.stderr.map StdioEvent.stderr := by
  obtain ⟨hout, herr⟩ := terminated_stdout_stderr hterm
  rw [hout, herr] at h ⊢
  exact stdio_projectTrace_of_singleStream h

/-- On any terminated stdout-only run (`out.stderr = []`),
    `Observer.stdio.projectTrace sf.trace = out.stdout.map StdioEvent.stdout`. -/
public theorem stdio_projectTrace_of_terminated_stdoutOnly {sf : State} {out : ProcessOutcome}
    (hterm : SingleProcessTerminatedOutcome sf out)
    (herr : out.stderr = []) :
    Observer.stdio.projectTrace sf.trace = out.stdout.map StdioEvent.stdout := by
  rw [stdio_projectTrace_of_terminated_singleStream hterm (Or.inl herr), herr,
    List.map_nil, List.append_nil]

/-! ## 2. `SingleProcessRunsTo` → `HasBehavior` Core Lemmas -/

private theorem step_running_local {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem terminated_not_running_local {sf : State} {out : ProcessOutcome}
    (hterm : SingleProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
  · change sf.status = _ at hst; rw [hst]; intro h; cases h
  · change sf.status = _ at hst; rw [hst]; intro h; cases h

private theorem terminated_not_oom_local {sf : State} {out : ProcessOutcome}
    (hterm : SingleProcessTerminatedOutcome sf out) : sf.status ≠ .OutOfMemory := by
  rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
  · change sf.status = _ at hst; rw [hst]; intro h; cases h
  · change sf.status = _ at hst; rw [hst]; intro h; cases h

private theorem terminated_outcome_unique_local {sf : State} {out1 out2 : ProcessOutcome}
    (h1 : SingleProcessTerminatedOutcome sf out1) (h2 : SingleProcessTerminatedOutcome sf out2) :
    out1 = out2 := by
  rcases h1 with ⟨c1, hs1, ho1⟩ | ⟨g1, hs1, ho1⟩ <;>
  rcases h2 with ⟨c2, hs2, ho2⟩ | ⟨g2, hs2, ho2⟩
  · rw [hs1] at hs2; injection hs2 with hc; subst hc; rw [ho1, ho2]
  · rw [hs1] at hs2; cases hs2
  · rw [hs1] at hs2; cases hs2
  · rw [hs1] at hs2; injection hs2 with hg; subst hg; rw [ho1, ho2]

private theorem steps_to_stepsTrace_local {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ eff, StepsTrace prog s1 s2 eff := by
  induction h with
  | refl _ => exact ⟨[], StepsTrace.refl _⟩
  | step h1 _ ih =>
    obtain ⟨eff, heff⟩ := ih
    exact ⟨_, StepsTrace.step h1 heff⟩

private theorem noWrong_of_processRunsTo {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hruns : SingleProcessRunsTo Program.linux s0 post oom tracePost) :
    ∀ sf, Steps Program.linux s0 sf → ¬ IsWrongState sf := by
  have aux : ∀ {s : State} {tr0 : List Effect}
      (hr : StepReachesTrace Program.linux (fun sf eff =>
        (∃ out, SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out eff) ∨
        (sf.status = .OutOfMemory ∧ oom sf)) s tr0),
      ∀ sf, Steps Program.linux s sf → ¬ IsWrongState sf := by
    intro s tr0 hr
    induction hr with
    | @here s _ hdone =>
      intro sf hsteps hwrong
      cases hsteps with
      | refl =>
        rcases hdone with ⟨_, hterm, _, _⟩ | ⟨hoom, _⟩
        · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
          · change s.status = _ at hst
            rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hst] at h <;> cases h
          · change s.status = _ at hst
            rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hst] at h <;> cases h
        · change s.status = .OutOfMemory at hoom
          rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hoom] at h <;> cases h
      | step h1 _ =>
        have hrun := step_running_local h1
        rcases hdone with ⟨_, hterm, _, _⟩ | ⟨hoom, _⟩
        · exact terminated_not_running_local hterm hrun
        · change s.status = .OutOfMemory at hoom; rw [hoom] at hrun; cases hrun
    | @step s _ hrun hprog _ ih =>
      intro sf hsteps hwrong
      cases hsteps with
      | refl =>
        rcases hwrong with h | h | ⟨_, h⟩ | ⟨_, hno⟩
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
        · exact hno hprog
      | step h1 hrest =>
        exact ih _ h1 sf hrest hwrong
  exact aux hruns

private theorem noOom_of_processRunsTo_false {s0 : State}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hruns : SingleProcessRunsTo Program.linux s0 post (fun _ => False) tracePost) :
    ∀ sf, Steps Program.linux s0 sf → sf.status ≠ .OutOfMemory := by
  have aux : ∀ {s : State} {tr0 : List Effect}
      (hr : StepReachesTrace Program.linux (fun sf eff =>
        (∃ out, SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out eff) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr0),
      ∀ sf, Steps Program.linux s sf → sf.status ≠ .OutOfMemory := by
    intro s tr0 hr
    induction hr with
    | @here s _ hdone =>
      intro sf hsteps hoom
      cases hsteps with
      | refl =>
        rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩
        · exact terminated_not_oom_local hterm hoom
        · exact False.elim hf
      | step h1 _ =>
        have hrun := step_running_local h1
        rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩
        · exact terminated_not_running_local hterm hrun
        · exact False.elim hf
    | @step s _ hrun _ _ ih =>
      intro sf hsteps hoom
      cases hsteps with
      | refl => rw [hrun] at hoom; cases hoom
      | step h1 hrest => exact ih _ h1 sf hrest hoom
  exact aux hruns

private theorem not_infinite_of_processRunsTo {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hruns : SingleProcessRunsTo Program.linux s0 post oom tracePost) :
    ∀ run : Nat → State, run 0 = s0 → (∀ k, Step Program.linux (run k) (run (k + 1))) → False := by
  have aux : ∀ {s : State} {tr0 : List Effect}
      (hr : StepReachesTrace Program.linux (fun sf eff =>
        (∃ out, SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out eff) ∨
        (sf.status = .OutOfMemory ∧ oom sf)) s tr0),
      ∀ run : Nat → State, run 0 = s → (∀ k, Step Program.linux (run k) (run (k + 1))) → False := by
    intro s tr0 hr
    induction hr with
    | @here s _ hdone =>
      intro run h0 hstep
      have hrun := step_running_local (hstep 0)
      rw [h0] at hrun
      rcases hdone with ⟨_, hterm, _, _⟩ | ⟨hoom, _⟩
      · exact terminated_not_running_local hterm hrun
      · change s.status = .OutOfMemory at hoom; rw [hoom] at hrun; cases hrun
    | step _ _ _ ih =>
      intro run h0 hstep
      exact ih (run 1) (h0 ▸ hstep 0) (fun k => run (k + 1)) rfl (fun k => hstep (k + 1))
  exact aux hruns

private theorem terminates_spec_of_processRunsTo {s0 sf : State} {rawOut : ProcessOutcome}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hruns : SingleProcessRunsTo Program.linux s0 post oom tracePost)
    (hsteps : Steps Program.linux s0 sf)
    (hterm : SingleProcessTerminatedOutcome sf rawOut) :
    ∃ eff, StepsTrace Program.linux s0 sf eff ∧ post rawOut ∧ tracePost rawOut eff := by
  obtain ⟨eff, hst⟩ := steps_to_stepsTrace_local hsteps
  have aux : ∀ {s : State} {tr0 : List Effect}
      (hr : StepReachesTrace Program.linux (fun sf eff =>
        (∃ out, SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out eff) ∨
        (sf.status = .OutOfMemory ∧ oom sf)) s tr0)
      {eff : List Effect},
      StepsTrace Program.linux s sf eff →
      post rawOut ∧ tracePost rawOut (tr0 ++ eff) := by
    intro s tr0 hr
    induction hr with
    | @here s tr0 hdone =>
      intro eff htr
      cases htr with
      | refl =>
        rw [List.append_nil]
        rcases hdone with ⟨out', hterm', hp, htp⟩ | ⟨hoom, _⟩
        · have heq := terminated_outcome_unique_local hterm' hterm
          subst heq; exact ⟨hp, htp⟩
        · exact False.elim (terminated_not_oom_local hterm hoom)
      | step h1 _ =>
        have hrun := step_running_local h1
        rcases hdone with ⟨_, hterm', _, _⟩ | ⟨hoom, _⟩
        · exact False.elim (terminated_not_running_local hterm' hrun)
        · change s.status = .OutOfMemory at hoom; rw [hoom] at hrun; cases hrun
    | @step s tr0 hrun _ _ ih =>
      intro eff htr
      cases htr with
      | refl => exact False.elim (terminated_not_running_local hterm hrun)
      | @step _ s2 _ eff2 h1 h2 =>
        have hres := ih s2 h1 h2
        rw [List.append_assoc] at hres
        exact hres
  have ⟨hp, htp⟩ := aux hruns hst
  exact ⟨eff, hst, hp, htp⟩

private theorem exists_terminates_of_processRunsTo {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hruns : SingleProcessRunsTo Program.linux s0 post oom tracePost)
    (hNoOom : ∀ s, Steps Program.linux s0 s → s.status ≠ .OutOfMemory) :
    ∃ sf rawOut eff,
      StepsTrace Program.linux s0 sf eff ∧
      Steps Program.linux s0 sf ∧
      SingleProcessTerminatedOutcome sf rawOut ∧
      post rawOut ∧
      tracePost rawOut eff := by
  have aux : ∀ {s : State} {tr0 : List Effect}
      (hr : StepReachesTrace Program.linux (fun sf eff =>
        (∃ out, SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out eff) ∨
        (sf.status = .OutOfMemory ∧ oom sf)) s tr0),
      (∀ u, Steps Program.linux s u → u.status ≠ .OutOfMemory) →
      ∃ sf rawOut eff,
        StepsTrace Program.linux s sf eff ∧
        Steps Program.linux s sf ∧
        SingleProcessTerminatedOutcome sf rawOut ∧
        post rawOut ∧
        tracePost rawOut (tr0 ++ eff) := by
    intro s tr0 hr
    induction hr with
    | @here s tr0 hdone =>
      intro hno
      rcases hdone with ⟨out, hterm, hp, htp⟩ | ⟨hoom, _⟩
      · exact ⟨s, out, [], StepsTrace.refl _, Steps.refl _, hterm, hp, by rwa [List.append_nil]⟩
      · exact False.elim (hno s (Steps.refl _) hoom)
    | @step s tr0 _ hprog _ ih =>
      intro hno
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨sf, rawOut, eff', htr', hst', hterm, hp, htp⟩ :=
        ih s' hstep (fun u hu => hno u (Steps.step hstep hu))
      rw [List.append_assoc] at htp
      exact ⟨sf, rawOut, stepEffects Program.linux s s' ++ eff',
        StepsTrace.step hstep htr', Steps.step hstep hst', hterm, hp, htp⟩
  exact aux hruns hNoOom

/-- Exact `HasBehavior` characterization for a deterministic terminating `ProcessRunsTo` state
    under any `Observer Ev Out`. -/
public theorem hasBehavior_iff_of_processRunsTo_det {Ev Out : Type}
    {obs : Observer Ev Out} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {tr : List Ev} {out : Out}
    (hruns : SingleProcessRunsTo Program.linux s0 post oom tracePost)
    (hNoOom : ∀ s, Steps Program.linux s0 s → s.status ≠ .OutOfMemory)
    (hDet : ∀ sf rawOut eff,
      StepsTrace Program.linux s0 sf eff →
      SingleProcessTerminatedOutcome sf rawOut →
      post rawOut →
      tracePost rawOut eff →
      obs.projectTrace sf.trace = tr ∧ obs.outcome rawOut = out) :
    (∀ t, ¬ HasBehavior obs s0 (.wrong t)) ∧
    (∀ t, ¬ HasBehavior obs s0 (.oom t)) ∧
    (∀ beh, HasBehavior obs s0 beh ↔ beh = .terminates tr out) := by
  have hNoW : ∀ t, ¬ HasBehavior obs s0 (.wrong t) := fun _ ⟨sf, hs, hw, _⟩ =>
    noWrong_of_processRunsTo hruns sf hs hw
  have hNoO : ∀ t, ¬ HasBehavior obs s0 (.oom t) := fun _ ⟨sf, hs, ho, _⟩ =>
    hNoOom sf hs ho
  refine ⟨hNoW, hNoO, fun beh => ⟨fun hB => ?_, fun hEq => ?_⟩⟩
  · cases beh with
    | terminates tr' out' =>
      rcases hB with ⟨sf, rawOut, hsteps, hterm, htr, hout⟩
      obtain ⟨eff, hst, hp, htp⟩ := terminates_spec_of_processRunsTo hruns hsteps hterm
      obtain ⟨htrEq, houtEq⟩ := hDet sf rawOut eff hst hterm hp htp
      rw [← htr, ← hout, htrEq, houtEq]
    | reacts _ =>
      rcases hB with ⟨run, h0, hstep, _, _⟩
      exact False.elim (not_infinite_of_processRunsTo hruns run h0 hstep)
    | diverges _ =>
      rcases hB with ⟨run, h0, hstep, _, _⟩
      exact False.elim (not_infinite_of_processRunsTo hruns run h0 hstep)
    | oom t => exact False.elim (hNoO t hB)
    | wrong t => exact False.elim (hNoW t hB)
  · subst hEq
    obtain ⟨sf, rawOut, eff, hst, hsteps, hterm, hp, htp⟩ :=
      exists_terminates_of_processRunsTo hruns hNoOom
    obtain ⟨htrEq, houtEq⟩ := hDet sf rawOut eff hst hterm hp htp
    exact ⟨sf, rawOut, hsteps, hterm, htrEq, houtEq⟩

/-! ## 3. Core Relational `ElfRunsTo` → `ElfInteractiveRefines` Bridges -/

private theorem setPhysMemAvail_idem_b (s : State) (m1 m2 : Nat) :
    (s.setPhysMemAvail m1).setPhysMemAvail m2 = s.setPhysMemAvail m2 := rfl

private theorem setPhysMemAvail_self_b (s : State) :
    s.setPhysMemAvail s.physMemAvail = s := rfl

/-- Core relational bridge: lifts an `.oomAllowed` (`oom := True`) `ElfRunsTo` proof for `elfA`
    and a finite-budget (`oom := False` at `budgetB`) `ElfRunsTo` proof for `elfB` into
    `ElfInteractiveRefines elfB elfA pre obs memLim`. -/
public theorem elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted_limit_rel
    {Ev Out : Type}
    {elfA elfB : List (BitVec 8)}
    {pre preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {tracePostA tracePostB : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {obs : Observer Ev Out}
    {memLim : Nat → MemLimit}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hLim : ∀ i0, pre i0 → MemLimit.finite (budgetB i0) ≤ memLim i0.init.physMemAvail)
    (hA : SingleElfRunsTo elfA pre postA (fun _ _ => True) Program.pureMem tracePostA cpuPre)
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem tracePostB cpuPre)
    (hRel : ∀ i0 s0A sfA rawOutA effA s0B sfB rawOutB effB,
      pre i0 →
      StepsTrace Program.pureMem s0A sfA effA →
      SingleProcessTerminatedOutcome sfA rawOutA →
      postA i0 rawOutA →
      tracePostA i0 rawOutA effA →
      StepsTrace Program.pureMem s0B sfB effB →
      SingleProcessTerminatedOutcome sfB rawOutB →
      postB (withPhysMem (budgetB i0) i0) rawOutB →
      tracePostB (withPhysMem (budgetB i0) i0) rawOutB effB →
      obs.projectTrace sfB.trace = obs.projectTrace sfA.trace ∧
      obs.outcome rawOutB = obs.outcome rawOutA) :
    ElfInteractiveRefines elfB elfA pre obs memLim cpuPre := by
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0A, hloadA, hRunsA⟩ := hrunA cpu hcpu inputs hpre hauxv
  let inpB := withPhysMem (budgetB inputs) inputs
  obtain ⟨s0B_min, hloadB_min, hRunsB_min⟩ := hrunB cpu hcpu inpB (hPreB inputs hpre) hauxv
  change imgB.loadState inpB cpu = .ok s0B_min at hloadB_min
  have hNoWrongB_min := noWrong_of_processRunsTo hRunsB_min
  have hNoOomB_min := noOom_of_processRunsTo_false hRunsB_min
  refine ⟨s0A, hloadA, budgetB inputs, hLim inputs hpre, fun mB hmB => ?_⟩
  have hmapB := AtomSep.Process.loadState_with_physMemAvail imgB inpB mB cpu
  have hwpEq : { inpB with init := { inpB.init with physMemAvail := mB } } =
      withPhysMem mB inputs := rfl
  rw [hwpEq, hloadB_min] at hmapB
  let s0B := s0B_min.setPhysMemAvail mB
  have hloadB : imgB.loadState (withPhysMem mB inputs) cpu = .ok s0B := hmapB
  have hs0B_min_eq : s0B_min = s0B.setPhysMemAvail (budgetB inputs) := by
    have hmapSelf := AtomSep.Process.loadState_with_physMemAvail imgB inpB (budgetB inputs) cpu
    have hwpSelf : { inpB with init := { inpB.init with physMemAvail := budgetB inputs } } =
        inpB := rfl
    rw [hwpSelf, hloadB_min] at hmapSelf
    have hminId : s0B_min = s0B_min.setPhysMemAvail (budgetB inputs) := by
      simpa [Except.map] using hmapSelf
    dsimp only [s0B]
    rw [setPhysMemAvail_idem_b]
    exact hminId
  have hpmB : s0B.physMemAvail = mB := rfl
  obtain ⟨hNoOomB_st, hNoWrongB_st⟩ :=
    noOom_and_noWrong_of_physMem_ge stepPhysMemShift_linux hs0B_min_eq (hpmB ▸ hmB)
      hNoWrongB_min hNoOomB_min
  have hNoWrongB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
    intro tr ⟨sf, hsteps, hwrong, _⟩
    exact hNoWrongB_st sf hsteps hwrong
  have hNoOomB : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
    intro tr ⟨sf, hsteps, hoom, _⟩
    exact hNoOomB_st sf hsteps hoom
  refine ⟨s0B, hloadB, hNoWrongB, fun _ hNoOomA => ⟨hNoOomB, fun behObs hBehB => ?_⟩⟩
  have hNotOom : ∀ tr, behObs ≠ .oom tr := fun tr heq => hNoOomB tr (heq ▸ hBehB)
  have hNotWrong : ∀ tr, behObs ≠ .wrong tr := fun tr heq => hNoWrongB tr (heq ▸ hBehB)
  have hBehB_min : HasBehavior obs s0B_min behObs :=
    hasBehavior_of_physMem_shift_noOom stepPhysMemShift_linux hs0B_min_eq hNoOomB_min hNoOomB_st
      hNotOom hNotWrong hBehB
  cases behObs with
  | terminates trB outB =>
    rcases hBehB_min with ⟨sfB, rawOutB, hstepsB, htermB, htrB, houtB⟩
    obtain ⟨effB, hstB, hpB, htpB⟩ :=
      terminates_spec_of_processRunsTo hRunsB_min hstepsB htermB
    have hNoOomA_st : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory := by
      intro s hsteps hoom
      exact hNoOomA (obs.projectTrace s.trace) ⟨s, hsteps, hoom, rfl⟩
    obtain ⟨sfA, rawOutA, effA, hstA, hstepsA, htermA, hpA, htpA⟩ :=
      exists_terminates_of_processRunsTo hRunsA hNoOomA_st
    obtain ⟨htrEq, houtEq⟩ :=
      hRel inputs s0A sfA rawOutA effA s0B_min sfB rawOutB effB
        hpre hstA htermA hpA htpA hstB htermB hpB htpB
    exact ⟨sfA, rawOutA, hstepsA, htermA, htrEq.symm.trans htrB, houtEq.symm.trans houtB⟩
  | reacts _ =>
    rcases hBehB_min with ⟨run, h0, hstep, _, _⟩
    exact False.elim (not_infinite_of_processRunsTo hRunsB_min run h0 hstep)
  | diverges _ =>
    rcases hBehB_min with ⟨run, h0, hstep, _, _⟩
    exact False.elim (not_infinite_of_processRunsTo hRunsB_min run h0 hstep)
  | oom tr => exact False.elim (hNotOom tr rfl)
  | wrong tr => exact False.elim (hNotWrong tr rfl)

/-- Core relational bridge for two budgeted `ElfRunsTo` proofs (`oom := False` at `budgetA` and
    `budgetB`), lifting into `ElfInteractiveRefines elfB elfA pre obs memLim`. -/
public theorem elfInteractiveRefines_of_elfRunsTo_budgeted_limit_rel
    {Ev Out : Type}
    {elfA elfB : List (BitVec 8)}
    {pre preA preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {tracePostA tracePostB : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {obs : Observer Ev Out}
    {memLim : Nat → MemLimit}
    {cpuPre : CpuProfile → Prop}
    (budgetA budgetB : ProcessInputs → Nat)
    (hPreA : ∀ i0, pre i0 → preA (withPhysMem (budgetA i0) i0))
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hLim : ∀ i0, pre i0 → MemLimit.finite (budgetB i0) ≤ memLim i0.init.physMemAvail)
    (hA : SingleElfRunsTo elfA preA postA (fun _ _ => False) Program.pureMem tracePostA cpuPre)
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem tracePostB cpuPre)
    (hRel : ∀ i0 s0A sfA rawOutA effA s0B sfB rawOutB effB,
      pre i0 →
      StepsTrace Program.pureMem s0A sfA effA →
      SingleProcessTerminatedOutcome sfA rawOutA →
      postA (withPhysMem (budgetA i0) i0) rawOutA →
      tracePostA (withPhysMem (budgetA i0) i0) rawOutA effA →
      StepsTrace Program.pureMem s0B sfB effB →
      SingleProcessTerminatedOutcome sfB rawOutB →
      postB (withPhysMem (budgetB i0) i0) rawOutB →
      tracePostB (withPhysMem (budgetB i0) i0) rawOutB effB →
      obs.projectTrace sfB.trace = obs.projectTrace sfA.trace ∧
      obs.outcome rawOutB = obs.outcome rawOutA) :
    ElfInteractiveRefines elfB elfA pre obs memLim cpuPre := by
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun cpu hcpu inputs hpre hauxv => ?_⟩
  let inpA := withPhysMem (budgetA inputs) inputs
  obtain ⟨s0A_bud, hloadA_bud, hRunsA_bud⟩ := hrunA cpu hcpu inpA (hPreA inputs hpre) hauxv
  change imgA.loadState inpA cpu = .ok s0A_bud at hloadA_bud
  have hmapA := AtomSep.Process.loadState_with_physMemAvail imgA inputs (budgetA inputs) cpu
  change imgA.loadState inpA cpu =
      (imgA.loadState inputs cpu).map (fun s0 => s0.setPhysMemAvail (budgetA inputs)) at hmapA
  rw [hloadA_bud] at hmapA
  cases hloadA : imgA.loadState inputs cpu with
  | error e =>
    rw [hloadA] at hmapA
    cases hmapA
  | ok s0A =>
    rw [hloadA] at hmapA
    have hs0A_bud_eq : s0A_bud = s0A.setPhysMemAvail (budgetA inputs) := by
      simpa [Except.map] using hmapA
    have hNoOomA_bud := noOom_of_processRunsTo_false hRunsA_bud
    let inpB := withPhysMem (budgetB inputs) inputs
    obtain ⟨s0B_min, hloadB_min, hRunsB_min⟩ := hrunB cpu hcpu inpB (hPreB inputs hpre) hauxv
    change imgB.loadState inpB cpu = .ok s0B_min at hloadB_min
    have hNoWrongB_min := noWrong_of_processRunsTo hRunsB_min
    have hNoOomB_min := noOom_of_processRunsTo_false hRunsB_min
    refine ⟨s0A, rfl, budgetB inputs, hLim inputs hpre, fun mB hmB => ?_⟩
    have hmapB := AtomSep.Process.loadState_with_physMemAvail imgB inpB mB cpu
    have hwpEq : { inpB with init := { inpB.init with physMemAvail := mB } } =
        withPhysMem mB inputs := rfl
    rw [hwpEq, hloadB_min] at hmapB
    let s0B := s0B_min.setPhysMemAvail mB
    have hloadB : imgB.loadState (withPhysMem mB inputs) cpu = .ok s0B := hmapB
    have hs0B_min_eq : s0B_min = s0B.setPhysMemAvail (budgetB inputs) := by
      have hmapSelf := AtomSep.Process.loadState_with_physMemAvail imgB inpB (budgetB inputs) cpu
      have hwpSelf : { inpB with init := { inpB.init with physMemAvail := budgetB inputs } } =
          inpB := rfl
      rw [hwpSelf, hloadB_min] at hmapSelf
      have hminId : s0B_min = s0B_min.setPhysMemAvail (budgetB inputs) := by
        simpa [Except.map] using hmapSelf
      dsimp only [s0B]
      rw [setPhysMemAvail_idem_b]
      exact hminId
    have hpmB : s0B.physMemAvail = mB := rfl
    obtain ⟨hNoOomB_st, hNoWrongB_st⟩ :=
      noOom_and_noWrong_of_physMem_ge stepPhysMemShift_linux hs0B_min_eq (hpmB ▸ hmB)
        hNoWrongB_min hNoOomB_min
    have hNoWrongB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
      intro tr ⟨sf, hsteps, hwrong, _⟩
      exact hNoWrongB_st sf hsteps hwrong
    have hNoOomB : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
      intro tr ⟨sf, hsteps, hoom, _⟩
      exact hNoOomB_st sf hsteps hoom
    refine ⟨s0B, hloadB, hNoWrongB, fun _ hNoOomA => ⟨hNoOomB, fun behObs hBehB => ?_⟩⟩
    have hNotOom : ∀ tr, behObs ≠ .oom tr := fun tr heq => hNoOomB tr (heq ▸ hBehB)
    have hNotWrong : ∀ tr, behObs ≠ .wrong tr := fun tr heq => hNoWrongB tr (heq ▸ hBehB)
    have hBehB_min : HasBehavior obs s0B_min behObs :=
      hasBehavior_of_physMem_shift_noOom stepPhysMemShift_linux hs0B_min_eq hNoOomB_min hNoOomB_st
        hNotOom hNotWrong hBehB
    have hBehA_bud : HasBehavior obs s0A_bud behObs := by
      cases behObs with
      | terminates trB outB =>
        rcases hBehB_min with ⟨sfB, rawOutB, hstepsB, htermB, htrB, houtB⟩
        obtain ⟨effB, hstB, hpB, htpB⟩ :=
          terminates_spec_of_processRunsTo hRunsB_min hstepsB htermB
        obtain ⟨sfA, rawOutA, effA, hstA, hstepsA, htermA, hpA, htpA⟩ :=
          exists_terminates_of_processRunsTo hRunsA_bud hNoOomA_bud
        obtain ⟨htrEq, houtEq⟩ :=
          hRel inputs s0A_bud sfA rawOutA effA s0B_min sfB rawOutB effB
            hpre hstA htermA hpA htpA hstB htermB hpB htpB
        exact ⟨sfA, rawOutA, hstepsA, htermA, htrEq.symm.trans htrB, houtEq.symm.trans houtB⟩
      | reacts _ =>
        rcases hBehB_min with ⟨run, h0, hstep, _, _⟩
        exact False.elim (not_infinite_of_processRunsTo hRunsB_min run h0 hstep)
      | diverges _ =>
        rcases hBehB_min with ⟨run, h0, hstep, _, _⟩
        exact False.elim (not_infinite_of_processRunsTo hRunsB_min run h0 hstep)
      | oom tr => exact False.elim (hNotOom tr rfl)
      | wrong tr => exact False.elim (hNotWrong tr rfl)
    have hNoOomA_st : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory := by
      intro s hsteps hoom
      exact hNoOomA (obs.projectTrace s.trace) ⟨s, hsteps, hoom, rfl⟩
    have hs0A_eq : s0A = s0A_bud.setPhysMemAvail s0A.physMemAvail := by
      rw [hs0A_bud_eq, setPhysMemAvail_idem_b, setPhysMemAvail_self_b]
    exact hasBehavior_of_physMem_shift_noOom stepPhysMemShift_linux hs0A_eq hNoOomA_st hNoOomA_bud
      hNotOom hNotWrong hBehA_bud

/-! ## 4. Model-Mediated `ElfRunsTo` → `ElfInteractiveRefines` Bridges -/

/-- Lift an `.oomAllowed` (`oom := True`) `ElfRunsTo` proof for `elfA` and a budgeted
    (`oom := False` at `budgetB`) `ElfRunsTo` proof for `elfB` sharing deterministic observable
    trace/outcome functions `traceOf` and `outOf` directly into
    `ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit`. -/
public theorem elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted
    {Ev Out : Type}
    {elfA elfB : List (BitVec 8)}
    {pre preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {tracePostA tracePostB : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {obs : Observer Ev Out}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (traceOf : ProcessInputs → List Ev)
    (outOf : ProcessInputs → Out)
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hA : SingleElfRunsTo elfA pre postA (fun _ _ => True) Program.pureMem tracePostA cpuPre)
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem tracePostB cpuPre)
    (hObsA : ∀ i0 s0 sf rawOut eff,
      pre i0 →
      StepsTrace Program.pureMem s0 sf eff →
      SingleProcessTerminatedOutcome sf rawOut →
      postA i0 rawOut →
      tracePostA i0 rawOut eff →
      obs.projectTrace sf.trace = traceOf i0 ∧ obs.outcome rawOut = outOf i0)
    (hObsB : ∀ i0 s0 sf rawOut eff,
      pre i0 →
      StepsTrace Program.pureMem s0 sf eff →
      SingleProcessTerminatedOutcome sf rawOut →
      postB (withPhysMem (budgetB i0) i0) rawOut →
      tracePostB (withPhysMem (budgetB i0) i0) rawOut eff →
      obs.projectTrace sf.trace = traceOf i0 ∧ obs.outcome rawOut = outOf i0) :
    ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit cpuPre :=
  elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted_limit_rel
    budgetB hPreB (fun _ _ => trivial) hA hB
    fun i0 s0A sfA rawOutA effA s0B sfB rawOutB effB hpre hstA htA hpA htpA hstB htB hpB htpB => by
      obtain ⟨hTrA, hOutA⟩ := hObsA i0 s0A sfA rawOutA effA hpre hstA htA hpA htpA
      obtain ⟨hTrB, hOutB⟩ := hObsB i0 s0B sfB rawOutB effB hpre hstB htB hpB htpB
      exact ⟨hTrB.trans hTrA.symm, hOutB.trans hOutA.symm⟩

/-- Lift two budgeted (`oom := False` at `budgetA` and `budgetB`) `ElfRunsTo` proofs sharing
    deterministic observable trace/outcome functions `traceOf` and `outOf` into
    `ElfInteractiveRefines elfB elfA pre obs (MemLimit.scaled mult add)` whenever `pre` ensures
    `budgetA i0 ≤ i0.init.physMemAvail` and `budgetB i0 ≤ mult * budgetA i0 + add`. -/
public theorem elfInteractiveRefines_of_elfRunsTo_budgeted_scaled
    {Ev Out : Type}
    {elfA elfB : List (BitVec 8)}
    {pre preA preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {tracePostA tracePostB : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {obs : Observer Ev Out}
    {cpuPre : CpuProfile → Prop}
    (mult add : Nat)
    (budgetA budgetB : ProcessInputs → Nat)
    (traceOf : ProcessInputs → List Ev)
    (outOf : ProcessInputs → Out)
    (hPreA : ∀ i0, pre i0 → preA (withPhysMem (budgetA i0) i0))
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hMemA : ∀ i0, pre i0 → budgetA i0 ≤ i0.init.physMemAvail)
    (hScale : ∀ i0, pre i0 → budgetB i0 ≤ mult * budgetA i0 + add)
    (hA : SingleElfRunsTo elfA preA postA (fun _ _ => False) Program.pureMem tracePostA cpuPre)
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem tracePostB cpuPre)
    (hObsA : ∀ i0 s0 sf rawOut eff,
      pre i0 →
      StepsTrace Program.pureMem s0 sf eff →
      SingleProcessTerminatedOutcome sf rawOut →
      postA (withPhysMem (budgetA i0) i0) rawOut →
      tracePostA (withPhysMem (budgetA i0) i0) rawOut eff →
      obs.projectTrace sf.trace = traceOf i0 ∧ obs.outcome rawOut = outOf i0)
    (hObsB : ∀ i0 s0 sf rawOut eff,
      pre i0 →
      StepsTrace Program.pureMem s0 sf eff →
      SingleProcessTerminatedOutcome sf rawOut →
      postB (withPhysMem (budgetB i0) i0) rawOut →
      tracePostB (withPhysMem (budgetB i0) i0) rawOut eff →
      obs.projectTrace sf.trace = traceOf i0 ∧ obs.outcome rawOut = outOf i0) :
    ElfInteractiveRefines elfB elfA pre obs (MemLimit.scaled mult add) cpuPre :=
  elfInteractiveRefines_of_elfRunsTo_budgeted_limit_rel
    budgetA budgetB hPreA hPreB
    (fun i0 hpre => by
      change budgetB i0 ≤ mult * i0.init.physMemAvail + add
      have h1 := hScale i0 hpre
      have h2 := Nat.mul_le_mul_left mult (hMemA i0 hpre)
      omega)
    hA hB
    fun i0 s0A sfA rawOutA effA s0B sfB rawOutB effB hpre hstA htA hpA htpA hstB htB hpB htpB => by
      obtain ⟨hTrA, hOutA⟩ := hObsA i0 s0A sfA rawOutA effA hpre hstA htA hpA htpA
      obtain ⟨hTrB, hOutB⟩ := hObsB i0 s0B sfB rawOutB effB hpre hstB htB hpB htpB
      exact ⟨hTrB.trans hTrA.symm, hOutB.trans hOutA.symm⟩

/-! ## 5. Zero-`tracePost` `Observer.stdio` Corollaries for Single-Stream & Stdout-Only Drivers -/

/-- Zero-`tracePost` `Observer.stdio` bridge for single-stream batch drivers
    (`out.stderr = [] ∨ out.stdout = []` on every run) with an `.oomAllowed` reference `elfA` and
    budgeted candidate `elfB`. -/
public theorem elfInteractiveRefines_stdio_singleStream_of_elfRunsTo_oomTrue_and_budgeted
    {elfA elfB : List (BitVec 8)}
    {pre preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hA : SingleElfRunsTo elfA pre postA (fun _ _ => True) Program.pureMem (cpuPre := cpuPre))
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hAgree : ∀ i0 outA outB,
      pre i0 →
      postA i0 outA →
      postB (withPhysMem (budgetB i0) i0) outB →
      (outA.stderr = [] ∨ outA.stdout = []) ∧
      outB.stdout = outA.stdout ∧
      outB.stderr = outA.stderr ∧
      Observer.stdio.outcome outB = Observer.stdio.outcome outA) :
    ElfInteractiveRefines elfB elfA pre Observer.stdio MemLimit.noLimit cpuPre :=
  elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted_limit_rel
    (obs := Observer.stdio) budgetB hPreB (fun _ _ => trivial) hA hB
    fun i0 _ sfA rawOutA _ _ sfB rawOutB _ hpre _ htA hpA _ _ htB hpB _ => by
      obtain ⟨hsingleA, houtEq, herrEq, hobsEq⟩ := hAgree i0 rawOutA rawOutB hpre hpA hpB
      have hsingleB : rawOutB.stderr = [] ∨ rawOutB.stdout = [] := by
        rw [houtEq, herrEq]; exact hsingleA
      refine ⟨?_, hobsEq⟩
      rw [stdio_projectTrace_of_terminated_singleStream htB hsingleB,
          stdio_projectTrace_of_terminated_singleStream htA hsingleA,
          houtEq, herrEq]

/-- Zero-`tracePost` `Observer.stdio` bridge for stdout-only batch drivers (`out.stderr = []`)
    with an `.oomAllowed` reference `elfA` and budgeted candidate `elfB`. -/
public theorem elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_oomTrue_and_budgeted
    {elfA elfB : List (BitVec 8)}
    {pre preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hA : SingleElfRunsTo elfA pre postA (fun _ _ => True) Program.pureMem (cpuPre := cpuPre))
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hAgree : ∀ i0 outA outB,
      pre i0 →
      postA i0 outA →
      postB (withPhysMem (budgetB i0) i0) outB →
      outA.stderr = [] ∧
      outB.stderr = [] ∧
      outB.stdout = outA.stdout ∧
      Observer.stdio.outcome outB = Observer.stdio.outcome outA) :
    ElfInteractiveRefines elfB elfA pre Observer.stdio MemLimit.noLimit cpuPre :=
  elfInteractiveRefines_stdio_singleStream_of_elfRunsTo_oomTrue_and_budgeted
    budgetB hPreB hA hB fun i0 outA outB hpre hpA hpB => by
      obtain ⟨herrA, herrB, houtEq, hobsEq⟩ := hAgree i0 outA outB hpre hpA hpB
      exact ⟨Or.inl herrA, houtEq, herrB.trans herrA.symm, hobsEq⟩

/-- Zero-`tracePost` `Observer.stdio` bridge for single-stream batch drivers with both sides
    budgeted, yielding `MemLimit.scaled mult add`. -/
public theorem elfInteractiveRefines_stdio_singleStream_of_elfRunsTo_budgeted_scaled
    {elfA elfB : List (BitVec 8)}
    {pre preA preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (mult add : Nat)
    (budgetA budgetB : ProcessInputs → Nat)
    (hPreA : ∀ i0, pre i0 → preA (withPhysMem (budgetA i0) i0))
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hMemA : ∀ i0, pre i0 → budgetA i0 ≤ i0.init.physMemAvail)
    (hScale : ∀ i0, pre i0 → budgetB i0 ≤ mult * budgetA i0 + add)
    (hA : SingleElfRunsTo elfA preA postA (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hAgree : ∀ i0 outA outB,
      pre i0 →
      postA (withPhysMem (budgetA i0) i0) outA →
      postB (withPhysMem (budgetB i0) i0) outB →
      (outA.stderr = [] ∨ outA.stdout = []) ∧
      outB.stdout = outA.stdout ∧
      outB.stderr = outA.stderr ∧
      Observer.stdio.outcome outB = Observer.stdio.outcome outA) :
    ElfInteractiveRefines elfB elfA pre Observer.stdio (MemLimit.scaled mult add) cpuPre :=
  elfInteractiveRefines_of_elfRunsTo_budgeted_limit_rel
    (obs := Observer.stdio) budgetA budgetB hPreA hPreB
    (fun i0 hpre => by
      change budgetB i0 ≤ mult * i0.init.physMemAvail + add
      have h1 := hScale i0 hpre
      have h2 := Nat.mul_le_mul_left mult (hMemA i0 hpre)
      omega)
    hA hB
    fun i0 _ sfA rawOutA _ _ sfB rawOutB _ hpre _ htA hpA _ _ htB hpB _ => by
      obtain ⟨hsingleA, houtEq, herrEq, hobsEq⟩ := hAgree i0 rawOutA rawOutB hpre hpA hpB
      have hsingleB : rawOutB.stderr = [] ∨ rawOutB.stdout = [] := by
        rw [houtEq, herrEq]; exact hsingleA
      refine ⟨?_, hobsEq⟩
      rw [stdio_projectTrace_of_terminated_singleStream htB hsingleB,
          stdio_projectTrace_of_terminated_singleStream htA hsingleA,
          houtEq, herrEq]

/-- Zero-`tracePost` `Observer.stdio` bridge for stdout-only batch drivers (`out.stderr = []`)
    with both sides budgeted, yielding `MemLimit.scaled mult add`. -/
public theorem elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_budgeted_scaled
    {elfA elfB : List (BitVec 8)}
    {pre preA preB : ProcessInputs → Prop}
    {postA postB : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (mult add : Nat)
    (budgetA budgetB : ProcessInputs → Nat)
    (hPreA : ∀ i0, pre i0 → preA (withPhysMem (budgetA i0) i0))
    (hPreB : ∀ i0, pre i0 → preB (withPhysMem (budgetB i0) i0))
    (hMemA : ∀ i0, pre i0 → budgetA i0 ≤ i0.init.physMemAvail)
    (hScale : ∀ i0, pre i0 → budgetB i0 ≤ mult * budgetA i0 + add)
    (hA : SingleElfRunsTo elfA preA postA (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hB : SingleElfRunsTo elfB preB postB (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hAgree : ∀ i0 outA outB,
      pre i0 →
      postA (withPhysMem (budgetA i0) i0) outA →
      postB (withPhysMem (budgetB i0) i0) outB →
      outA.stderr = [] ∧
      outB.stderr = [] ∧
      outB.stdout = outA.stdout ∧
      Observer.stdio.outcome outB = Observer.stdio.outcome outA) :
    ElfInteractiveRefines elfB elfA pre Observer.stdio (MemLimit.scaled mult add) cpuPre :=
  elfInteractiveRefines_stdio_singleStream_of_elfRunsTo_budgeted_scaled
    mult add budgetA budgetB hPreA hPreB hMemA hScale hA hB
    fun i0 outA outB hpre hpA hpB => by
      obtain ⟨herrA, herrB, houtEq, hobsEq⟩ := hAgree i0 outA outB hpre hpA hpB
      exact ⟨Or.inl herrA, houtEq, herrB.trans herrA.symm, hobsEq⟩

end Equivalence
