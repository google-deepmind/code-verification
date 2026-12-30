/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Proofs.AtomSepInteractive

import ProofLib.Arm64.Process.ElfInit

/-!
# `.oomAllowed` & Scaled-Budget Refinement Bridges (`Equivalence.Proofs.OomRefinesBridge`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, zero TCB cost).
- **Purpose**:
  - Discharges `StepPhysMemShift Program.linux` (`stepPhysMemShift_linux`) and
    `IsStdioFsObserver Observer.stdio` (`isStdioFsObserver_stdio`) in one term.
  - Lifts an `.oomAllowed` (`oom := fun _ _ _ => True`) `ElfRefinesInteractiveBehaviorDemonic`
    proof for reference binary `elfA` together with a finite-budget (`oom := fun _ _ _ => False`
    at `budgetB`) proof for candidate binary `elfB` directly into whole-binary
    `Equivalence.ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit` (or any `memLim`
    bounding `budgetB` via `elfInteractiveRefines_of_oomTrue_and_budgeted_limit`).
  - Lifts paired budgeted `ElfRefinesInteractiveBehaviorDemonic` proofs with linear budget scaling
    (`budgetB inp0 ≤ mult * budgetA inp0 + add` on inputs with `budgetA inp0 ≤ physMemAvail`) into
    `Equivalence.ElfInteractiveRefines elfB elfA pre obs (MemLimit.scaled mult add)`.
-/

set_option autoImplicit false

namespace Equivalence

open Arm64 Arm64.Process

/-- `Program.linux` satisfies the one-step bidirectional physical-memory shift law (via
    `AtomSep.Process.step_pureMem_physMem_sim`, since `Program.pureMem = Program.linux`). -/
public theorem stepPhysMemShift_linux : StepPhysMemShift Program.linux :=
  fun {_ _} m2 hstep => AtomSep.Process.step_pureMem_physMem_sim m2 hstep

/-- `Observer.stdio` satisfies `IsStdioFsObserver`. -/
public theorem isStdioFsObserver_stdio : IsStdioFsObserver Observer.stdio :=
  ⟨rfl, rfl⟩

private theorem steps_trans_local {prog : Program} {s1 s2 s3 : State}
    (h1 : Steps prog s1 s2) (h2 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step ha _ ih => exact Steps.step ha (ih h2)

private theorem steps_to_stepsTrace {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ tr, StepsTrace prog s1 s2 tr := by
  induction h with
  | refl _ => exact ⟨[], StepsTrace.refl _⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, StepsTrace.step h1 htr⟩

private theorem stepsTrace_to_steps {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 := by
  induction h with
  | refl _ => exact Steps.refl _
  | step h1 _ ih => exact Steps.step h1 ih

private theorem setPhysMemAvail_idem_local (s : State) (m1 m2 : Nat) :
    (s.setPhysMemAvail m1).setPhysMemAvail m2 = s.setPhysMemAvail m2 := rfl

private theorem setPhysMemAvail_self_local (s : State) :
    s.setPhysMemAvail s.physMemAvail = s := rfl

private theorem processPartialRunsTo_noOom_of_oomTrue
    {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    (hpart : SingleProcessPartialRunsTo prog s0 post (fun _ => True))
    (hNoOom : ∀ s, Steps prog s0 s → s.status ≠ .OutOfMemory) :
    SingleProcessPartialRunsTo prog s0 post (fun _ => False) := by
  intro s tr hst
  obtain ⟨halw, hstep⟩ := hpart s tr hst
  refine ⟨halw, ?_⟩
  rcases hstep with h | ⟨hoom, _⟩ | h
  · exact Or.inl h
  · exfalso; exact hNoOom s (stepsTrace_to_steps hst) hoom
  · exact Or.inr (Or.inr h)

private theorem no_wrong_and_no_oom_of_partialRunsTo {s0 : State}
    (hpart : SingleProcessPartialRunsTo Program.linux s0 (fun _ => True) (fun _ => False)) :
    (∀ sf, Steps Program.linux s0 sf → ¬ IsWrongState sf) ∧
    (∀ sf, Steps Program.linux s0 sf → sf.status ≠ .OutOfMemory) := by
  constructor
  · intro sf hsteps hwrong
    obtain ⟨tr, hst⟩ := steps_to_stepsTrace hsteps
    rcases (hpart sf tr hst).2 with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩ | ⟨hrun, hprog⟩
    · rcases hterm with ⟨_, hstE, _⟩ | ⟨_, hstS, _⟩
      · change sf.status = _ at hstE
        rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hstE] at h <;> cases h
      · change sf.status = _ at hstS
        rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hstS] at h <;> cases h
    · exact False.elim hf
    · change sf.status = .Running at hrun
      rcases hwrong with h | h | ⟨_, h⟩ | ⟨_, hno⟩
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h
      · exact hno hprog
  · intro sf hsteps hoom
    obtain ⟨tr, hst⟩ := steps_to_stepsTrace hsteps
    rcases (hpart sf tr hst).2 with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩ | ⟨hrun, _⟩
    · rcases hterm with ⟨_, hstE, _⟩ | ⟨_, hstS, _⟩
      · change sf.status = _ at hstE; rw [hstE] at hoom; cases hoom
      · change sf.status = _ at hstS; rw [hstS] at hoom; cases hoom
    · exact False.elim hf
    · change sf.status = .Running at hrun; rw [hrun] at hoom; cases hoom

private theorem steps_physMem_ge_sim
    (hShift : StepPhysMemShift Program.linux)
    {s0Lo : State} {delta : Nat}
    (hNoOomLo : ∀ s, Steps Program.linux s0Lo s → s.status ≠ .OutOfMemory)
    {sHi sfHi : State} (hsteps : Steps Program.linux sHi sfHi) :
    ∀ {sLo : State} {mLo : Nat},
      Steps Program.linux s0Lo sLo →
      sLo = sHi.setPhysMemAvail mLo →
      sHi.physMemAvail = mLo + delta →
      ∃ sfLo mLo', Steps Program.linux s0Lo sfLo ∧
        sfLo = sfHi.setPhysMemAvail mLo' ∧
        sfHi.physMemAvail = mLo' + delta := by
  induction hsteps with
  | refl _ =>
    intro sLo mLo hreach hEq hPm
    exact ⟨sLo, mLo, hreach, hEq, hPm⟩
  | @step s1 _ _ hst _ ih =>
    intro sLo mLo hreach hEq hPm
    have hle : mLo ≤ s1.physMemAvail := by omega
    rcases hShift mLo hst with ⟨_, hback⟩ | ⟨sLo', hstepLo', hrest⟩
    · obtain ⟨sLo', hstepLo', hoomLo⟩ := hback hle
      rw [← hEq] at hstepLo'
      exact False.elim (hNoOomLo sLo' (steps_trans_local hreach (Steps.step hstepLo' (Steps.refl _))) hoomLo)
    · rw [← hEq] at hstepLo'
      have hreach' : Steps Program.linux s0Lo sLo' :=
        steps_trans_local hreach (Steps.step hstepLo' (Steps.refl _))
      rcases hrest with hoomLo | ⟨mLo', hEq', hPm'⟩
      · exact False.elim (hNoOomLo sLo' hreach' hoomLo)
      · exact ih hreach' hEq' (hPm' delta hPm)

/-- Upward monotonicity of OOM-freedom and fault-freedom under `StepPhysMemShift Program.linux`:
    if `s0Lo = s0Hi.setPhysMemAvail mLo` with `mLo ≤ s0Hi.physMemAvail`, and `s0Lo` is both
    fault-free and OOM-free, then `s0Hi` is also OOM-free and fault-free. -/
public theorem noOom_and_noWrong_of_physMem_ge
    (hShift : StepPhysMemShift Program.linux)
    {s0Lo s0Hi : State} {mLo : Nat}
    (hs0 : s0Lo = s0Hi.setPhysMemAvail mLo)
    (hle : mLo ≤ s0Hi.physMemAvail)
    (hNoWrongLo : ∀ s, Steps Program.linux s0Lo s → ¬ IsWrongState s)
    (hNoOomLo : ∀ s, Steps Program.linux s0Lo s → s.status ≠ .OutOfMemory) :
    (∀ s, Steps Program.linux s0Hi s → s.status ≠ .OutOfMemory) ∧
    (∀ s, Steps Program.linux s0Hi s → ¬ IsWrongState s) := by
  have hPm0 : s0Hi.physMemAvail = mLo + (s0Hi.physMemAvail - mLo) := by omega
  have hNoOomHi : ∀ s, Steps Program.linux s0Hi s → s.status ≠ .OutOfMemory := by
    intro s hsteps hoom
    obtain ⟨sLo, _, hreachLo, hEq, _⟩ :=
      steps_physMem_ge_sim hShift hNoOomLo hsteps (Steps.refl _) hs0 hPm0
    have hst : sLo.status = s.status := by rw [hEq]; rfl
    exact hNoOomLo sLo hreachLo (hst.trans hoom)
  refine ⟨hNoOomHi, fun s hsteps hwrong => ?_⟩
  obtain ⟨sLo, _, hreachLo, hEq, _⟩ :=
    steps_physMem_ge_sim hShift hNoOomLo hsteps (Steps.refl _) hs0 hPm0
  have hst : sLo.status = s.status := by rw [hEq]; rfl
  rcases hwrong with h | h | ⟨msg, h⟩ | ⟨hrun, hstuck⟩
  · exact hNoWrongLo sLo hreachLo (Or.inl (hst.trans h))
  · exact hNoWrongLo sLo hreachLo (Or.inr (Or.inl (hst.trans h)))
  · exact hNoWrongLo sLo hreachLo (Or.inr (Or.inr (Or.inl ⟨msg, hst.trans h⟩)))
  · have hrunLo : sLo.status = .Running := hst.trans hrun
    have hcanStepLo : ∃ sLo', Step Program.linux sLo sLo' :=
      Classical.byContradiction fun hno =>
        hNoWrongLo sLo hreachLo (Or.inr (Or.inr (Or.inr ⟨hrunLo, hno⟩)))
    obtain ⟨sLo', hstepLo'⟩ := hcanStepLo
    have hreachLo' : Steps Program.linux s0Lo sLo' :=
      steps_trans_local hreachLo (Steps.step hstepLo' (Steps.refl _))
    rcases hShift s.physMemAvail hstepLo' with ⟨hoomLo, _⟩ | ⟨s', hstep', _⟩
    · exact hNoOomLo sLo' hreachLo' hoomLo
    · have hsEq : sLo.setPhysMemAvail s.physMemAvail = s := by
        rw [hEq, setPhysMemAvail_idem_local, setPhysMemAvail_self_local]
      rw [hsEq] at hstep'
      exact hstuck ⟨s', hstep'⟩

/-- Lift an `.oomAllowed` (`oom := True`) refinement of `elfA` and a finite-budget (`oom := False`
    at `budgetB`) refinement of `elfB` into `ElfInteractiveRefines elfB elfA pre obs memLim` for
    any memory-limit policy `memLim` bounding `budgetB`. -/
public theorem elfInteractiveRefines_of_oomTrue_and_budgeted_limit
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {beh : ProcessInputs → InteractiveBehavior}
    {obs : Observer StdioEvent StdioOutcome}
    {memLim : Nat → MemLimit}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (hLim : ∀ inp0, pre inp0 → MemLimit.finite (budgetB inp0) ≤ memLim inp0.init.physMemAvail)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractiveBehaviorDemonic elfA
      (fun inputs chunks => pre inputs ∧ chunks = [inputs.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => True) cpuPre)
    (hB : ElfRefinesInteractiveBehaviorDemonic elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hbeh_mem : ∀ inp0 m, pre inp0 → beh (withPhysMem m inp0) = beh inp0) :
    ElfInteractiveRefines elfB elfA pre obs memLim cpuPre := by
  have hMono : ∀ s₁ s₂, Step Program.linux s₁ s₂ →
      channelTrace s₁.trace <+: channelTrace s₂.trace :=
    fun _ _ h => channelTrace_prefix_of_prefix (step_pureMem_trace_prefix h)
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0A, hloadA_I, hpartA, hbodyA⟩ := hrunA cpu hcpu inputs [inputs.stdin] ⟨hpre, rfl⟩ hauxv
  have hloadA : imgA.loadState inputs cpu = .ok s0A := by
    rw [loadStateQueued_singleton] at hloadA_I; exact hloadA_I
  let inpB := withPhysMem (budgetB inputs) inputs
  obtain ⟨s0B_min, hloadB_I, hpartB_min, hbodyB_min⟩ :=
    hrunB cpu hcpu inpB [inputs.stdin] ⟨inputs, hpre, rfl, rfl⟩ hauxv
  have hloadB_min : imgB.loadState inpB cpu = .ok s0B_min := by
    have hsin : inpB.stdin = inputs.stdin := rfl
    rw [← hsin, loadStateQueued_singleton] at hloadB_I; exact hloadB_I
  obtain ⟨hNoWrongB_min_st, hNoOomB_min_st⟩ := no_wrong_and_no_oom_of_partialRunsTo hpartB_min
  have hbodyB' := hbodyB_min hNoOomB_min_st
  dsimp only at hbodyB'
  rw [hbeh_mem inputs (budgetB inputs) hpre] at hbodyB'
  obtain ⟨_, _, hIffB_min⟩ :=
    hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartB_min hbodyB'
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
    rw [setPhysMemAvail_idem_local]
    exact hminId
  have hpmB : s0B.physMemAvail = mB := rfl
  obtain ⟨hNoOomB_st, hNoWrongB_st⟩ :=
    noOom_and_noWrong_of_physMem_ge hStepShift hs0B_min_eq (hpmB ▸ hmB)
      hNoWrongB_min_st hNoOomB_min_st
  have hNoWrongB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
    intro tr ⟨sf, hsteps, hwrong, _⟩
    exact hNoWrongB_st sf hsteps hwrong
  have hNoOomB : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
    intro tr ⟨sf, hsteps, hoom, _⟩
    exact hNoOomB_st sf hsteps hoom
  refine ⟨s0B, hloadB, hNoWrongB, fun _ hNoOomA => ⟨hNoOomB, fun behObs hBehB => ?_⟩⟩
  have hNoOomA_st : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory := by
    intro s hsteps hoom
    exact hNoOomA (obs.projectTrace s.trace) ⟨s, hsteps, hoom, rfl⟩
  have hNotOom : ∀ tr, behObs ≠ .oom tr := fun tr heq => hNoOomB tr (heq ▸ hBehB)
  have hNotWrong : ∀ tr, behObs ≠ .wrong tr := fun tr heq => hNoWrongB tr (heq ▸ hBehB)
  have hBehB_min : HasBehavior obs s0B_min behObs :=
    hasBehavior_of_physMem_shift_noOom hStepShift hs0B_min_eq hNoOomB_min_st hNoOomB_st
      hNotOom hNotWrong hBehB
  have hpartA_noOom := processPartialRunsTo_noOom_of_oomTrue hpartA hNoOomA_st
  have hbodyA' := hbodyA hNoOomA_st
  obtain ⟨_, _, hIffA⟩ :=
    hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartA_noOom hbodyA'
  exact (hIffA behObs).mpr ((hIffB_min behObs).mp hBehB_min)

/-- Lift an `.oomAllowed` (`oom := True`) refinement of `elfA` and a finite-budget (`oom := False`
    at `budgetB`) refinement of `elfB` directly into
    `ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit`. -/
public theorem elfInteractiveRefines_of_oomTrue_and_budgeted
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {beh : ProcessInputs → InteractiveBehavior}
    {obs : Observer StdioEvent StdioOutcome}
    {cpuPre : CpuProfile → Prop}
    (budgetB : ProcessInputs → Nat)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractiveBehaviorDemonic elfA
      (fun inputs chunks => pre inputs ∧ chunks = [inputs.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => True) cpuPre)
    (hB : ElfRefinesInteractiveBehaviorDemonic elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hbeh_mem : ∀ inp0 m, pre inp0 → beh (withPhysMem m inp0) = beh inp0) :
    ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit cpuPre :=
  elfInteractiveRefines_of_oomTrue_and_budgeted_limit budgetB (fun _ _ => trivial) hObs hStepShift
    hA hB hbeh_mem

/-- Lift paired budgeted `ElfRefinesInteractiveBehaviorDemonic` proofs of `elfA` (at `budgetA`)
    and `elfB` (at `budgetB`) into `ElfInteractiveRefines elfB elfA pre obs memLim` for any
    memory-limit policy `memLim` bounding `budgetB`. -/
public theorem elfInteractiveRefines_of_budgeted_limit
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {beh : ProcessInputs → InteractiveBehavior}
    {obs : Observer StdioEvent StdioOutcome}
    {memLim : Nat → MemLimit}
    {cpuPre : CpuProfile → Prop}
    (budgetA budgetB : ProcessInputs → Nat)
    (hLim : ∀ inp0, pre inp0 → MemLimit.finite (budgetB inp0) ≤ memLim inp0.init.physMemAvail)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractiveBehaviorDemonic elfA
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetA inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hB : ElfRefinesInteractiveBehaviorDemonic elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hbeh_mem : ∀ inp0 m, pre inp0 → beh (withPhysMem m inp0) = beh inp0) :
    ElfInteractiveRefines elfB elfA pre obs memLim cpuPre := by
  have hMono : ∀ s₁ s₂, Step Program.linux s₁ s₂ →
      channelTrace s₁.trace <+: channelTrace s₂.trace :=
    fun _ _ h => channelTrace_prefix_of_prefix (step_pureMem_trace_prefix h)
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0A_bud, hloadA_bud_I, hpartA_bud, hbodyA_bud⟩ :=
    hrunA cpu hcpu (withPhysMem (budgetA inputs) inputs) [inputs.stdin] ⟨inputs, hpre, rfl, rfl⟩ hauxv
  have hloadA_bud : imgA.loadState (withPhysMem (budgetA inputs) inputs) cpu = .ok s0A_bud := by
    have hsin : (withPhysMem (budgetA inputs) inputs).stdin = inputs.stdin := rfl
    rw [← hsin, loadStateQueued_singleton] at hloadA_bud_I
    exact hloadA_bud_I
  have hmapA := AtomSep.Process.loadState_with_physMemAvail imgA inputs (budgetA inputs) cpu
  change imgA.loadState (withPhysMem (budgetA inputs) inputs) cpu =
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
    let inpB := withPhysMem (budgetB inputs) inputs
    obtain ⟨s0B_min, hloadB_I, hpartB_min, hbodyB_min⟩ :=
      hrunB cpu hcpu inpB [inputs.stdin] ⟨inputs, hpre, rfl, rfl⟩ hauxv
    have hloadB_min : imgB.loadState inpB cpu = .ok s0B_min := by
      have hsin : inpB.stdin = inputs.stdin := rfl
      rw [← hsin, loadStateQueued_singleton] at hloadB_I
      exact hloadB_I
    have hNoOomA_bud : ∀ s, Steps Program.linux s0A_bud s → s.status ≠ .OutOfMemory :=
      (no_wrong_and_no_oom_of_partialRunsTo hpartA_bud).2
    obtain ⟨hNoWrongB_min_st, hNoOomB_min_st⟩ := no_wrong_and_no_oom_of_partialRunsTo hpartB_min
    have hbodyA' := hbodyA_bud hNoOomA_bud
    have hbodyB' := hbodyB_min hNoOomB_min_st
    dsimp only at hbodyA' hbodyB'
    rw [hbeh_mem inputs (budgetA inputs) hpre] at hbodyA'
    rw [hbeh_mem inputs (budgetB inputs) hpre] at hbodyB'
    obtain ⟨_, _, hIffA_bud⟩ :=
      hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartA_bud hbodyA'
    obtain ⟨_, _, hIffB_min⟩ :=
      hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartB_min hbodyB'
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
      rw [setPhysMemAvail_idem_local]
      exact hminId
    have hpmB : s0B.physMemAvail = mB := rfl
    obtain ⟨hNoOomB_st, hNoWrongB_st⟩ :=
      noOom_and_noWrong_of_physMem_ge hStepShift hs0B_min_eq (hpmB ▸ hmB)
        hNoWrongB_min_st hNoOomB_min_st
    have hNoWrongB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
      intro tr ⟨sf, hsteps, hwrong, _⟩
      exact hNoWrongB_st sf hsteps hwrong
    have hNoOomB : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
      intro tr ⟨sf, hsteps, hoom, _⟩
      exact hNoOomB_st sf hsteps hoom
    refine ⟨s0B, hloadB, hNoWrongB, fun _ hNoOomA => ⟨hNoOomB, fun behObs hBehB => ?_⟩⟩
    have hNoOomA_st : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory := by
      intro s hsteps hoom
      exact hNoOomA (obs.projectTrace s.trace) ⟨s, hsteps, hoom, rfl⟩
    have hNotOom : ∀ tr, behObs ≠ .oom tr := fun tr heq => hNoOomB tr (heq ▸ hBehB)
    have hNotWrong : ∀ tr, behObs ≠ .wrong tr := fun tr heq => hNoWrongB tr (heq ▸ hBehB)
    have hBehB_min : HasBehavior obs s0B_min behObs :=
      hasBehavior_of_physMem_shift_noOom hStepShift hs0B_min_eq hNoOomB_min_st hNoOomB_st
        hNotOom hNotWrong hBehB
    have hBehA_bud : HasBehavior obs s0A_bud behObs :=
      (hIffA_bud behObs).mpr ((hIffB_min behObs).mp hBehB_min)
    have hs0A_eq : s0A = s0A_bud.setPhysMemAvail s0A.physMemAvail := by
      rw [hs0A_bud_eq, setPhysMemAvail_idem_local, setPhysMemAvail_self_local]
    exact hasBehavior_of_physMem_shift_noOom hStepShift hs0A_eq hNoOomA_st hNoOomA_bud
      hNotOom hNotWrong hBehA_bud

/-- Lift paired budgeted `ElfRefinesInteractiveBehaviorDemonic` proofs of `elfA` (at `budgetA`)
    and `elfB` (at `budgetB`) into `ElfInteractiveRefines elfB elfA pre obs (MemLimit.scaled mult add)`
    whenever `pre` ensures `budgetA inp0 ≤ inp0.init.physMemAvail` and
    `budgetB inp0 ≤ mult * budgetA inp0 + add`. -/
public theorem elfInteractiveRefines_of_budgeted_scaled
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {beh : ProcessInputs → InteractiveBehavior}
    {obs : Observer StdioEvent StdioOutcome}
    {cpuPre : CpuProfile → Prop}
    (mult add : Nat)
    (budgetA budgetB : ProcessInputs → Nat)
    (hMemA : ∀ inp0, pre inp0 → budgetA inp0 ≤ inp0.init.physMemAvail)
    (hScale : ∀ inp0, pre inp0 → budgetB inp0 ≤ mult * budgetA inp0 + add)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractiveBehaviorDemonic elfA
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetA inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hB : ElfRefinesInteractiveBehaviorDemonic elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False) cpuPre)
    (hbeh_mem : ∀ inp0 m, pre inp0 → beh (withPhysMem m inp0) = beh inp0) :
    ElfInteractiveRefines elfB elfA pre obs (MemLimit.scaled mult add) cpuPre :=
  elfInteractiveRefines_of_budgeted_limit budgetA budgetB
    (fun inp0 hpre => by
      change budgetB inp0 ≤ mult * inp0.init.physMemAvail + add
      have h1 := hScale inp0 hpre
      have h2 := Nat.mul_le_mul_left mult (hMemA inp0 hpre)
      omega)
    hObs hStepShift hA hB hbeh_mem

end Equivalence
