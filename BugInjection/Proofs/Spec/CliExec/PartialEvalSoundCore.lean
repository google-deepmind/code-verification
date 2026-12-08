/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Linux.Effects
public import Arm64.Trusted.Process.Semantics
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundInst

/-!
# Spec-Free Multi-Step Soundness of Partial & Relocatable-`mmap` Evaluation (`PartialEvalSoundCore`)

Lifts single-instruction relational soundness (`fastEvalInstPartial_step_sound`) to single-step
(`fastStepPartial_sound`), fuel-bounded (`fastRunStepsPartial_sound`), `2 ^ k`-doubling
(`fastRunPow2Partial_sound`, `fastRunChunkPartial_sound`), arbitrary exact-step
(`fastRunExactPartial_sound`), and reflexive-transitive `FastReachablePartial`
(`fastReachablePartial_sound`) theorems against `Arm64.StepReaches Program.pureMem`.

100% spec-free (imports ONLY `Arm64` and spec-free `CliExec` modules).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundCore

open Arm64 (Effect Memory Program State Step StepReaches StepReachesTrace)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced lookupStepEntryPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (PartialFastState)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (
  GuardedPreserved
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (
  FastReachablePartial fastRunChunkPartial fastRunChunkPartial_eq fastRunExactPartial
  fastRunExactPartial_reachable fastRunPow2Partial fastRunStepsPartial fastStepPartial
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem (
  GuardedStaticMapped
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundInst (
  fastEvalInstPartial_step_sound
)

/-- Spec-free program-fetch soundness invariant (definitionally equal to
`PlacedExecSound.FastProgSoundPlaced`): every 4-byte-aligned `.instr inst` lookup in `fp`
decodes from frozen executable memory in any `m` satisfying `m0.KeepsFrozen m`. -/
@[expose] def PartialProgSound (fp : FastProgPlaced) (m0 : Memory) : Prop :=
  ∀ (pc : BitVec 64) (m : Memory),
    m0.KeepsFrozen m →
    pc.toNat % 4 = 0 →
    match lookupStepEntryPlaced fp (pc.toNat / 4) with
    | .instr inst => Program.pureMem.fetchMem m pc = some inst
    | .unmapped => True

private theorem pureMem_svc : Program.pureMem.svc = Arm64.Syscall.standard := rfl

theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsFrozen_trans {m0 m1 m2 : Memory}
    (h01 : m0.KeepsFrozen m1) (h12 : m1.KeepsFrozen m2) : m0.KeepsFrozen m2 := by
  intro a hf0
  rcases h01 a hf0 with ⟨hr1, hp1, hv1⟩
  have hf1 : m1.Frozen a := by unfold Arm64.Mem.Frozen at hf0 ⊢; rwa [hp1]
  rcases h12 a hf1 with ⟨hr2, hp2, hv2⟩
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

theorem guardedPreserved_refl (gs : List (BitVec 64 × Nat)) (m : Memory) :
    GuardedPreserved gs m m :=
  fun _ _ _ _ => rfl

theorem guardedPreserved_trans {gs : List (BitVec 64 × Nat)} {m0 m1 m2 : Memory}
    (h01 : GuardedPreserved gs m0 m1) (h12 : GuardedPreserved gs m1 m2) :
    GuardedPreserved gs m0 m2 :=
  fun p hp a ha => (h12 p hp a ha).trans (h01 p hp a ha)

/-- Monotonicity of `StepReaches`. -/
theorem stepReaches_mono {prog : Program} {P Q : State → Prop} {s : State}
    (himp : ∀ sf, P sf → Q sf) (h : StepReaches prog P s) :
    StepReaches prog Q s := by
  induction h with
  | here hp => exact .here (himp _ hp)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Sequential composition (`bind`) of `StepReaches` trees across nondeterministic steps. -/
theorem stepReaches_bind {prog : Program} {P Q : State → Prop} {s : State}
    (h1 : StepReaches prog P s) (h2 : ∀ sm, P sm → StepReaches prog Q sm) :
    StepReaches prog Q s := by
  induction h1 with
  | here hp => exact h2 _ hp
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Lift a trace-independent `StepReaches` tree to `StepReachesTrace` from any initial trace `tr`. -/
theorem stepReachesTrace_of_stepReaches {prog : Program} {P : State → Prop} {s : State}
    (h : StepReaches prog P s) :
    ∀ tr : List Effect, StepReachesTrace prog (fun sf _ => P sf) s tr := by
  induction h with
  | here hp => intro tr; exact .here hp
  | step hrun hprog _ ih =>
    intro tr
    exact .step hrun hprog (fun s' hs' => ih s' hs' _)

/-- Single-step relational soundness of `fastStepPartial` under `Program.pureMem`. -/
theorem fastStepPartial_sound
    {fp : FastProgPlaced} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps ps' : PartialFastState} {s : State}
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem)
    (hstep : fastStepPartial fp ps = some ps') :
    StepReaches Program.pureMem
      (fun s' =>
        (∃ ρ', ps'.Agrees ρ' s') ∧
        GuardedStaticMapped ps' ∧
        m0.KeepsFrozen s'.mem ∧
        GuardedPreserved ps.guardedStatic s.mem s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic)
      s := by
  unfold fastStepPartial at hstep
  cases hst : ps.fs.status <;> rw [hst] at hstep
  · dsimp only at hstep
    have hmod_eq : ∀ x, Nat.mod x 4 = x % 4 := fun _ => rfl
    have hdiv_eq : ∀ x, Nat.div x 4 = x / 4 := fun _ => rfl
    rw [hag.pc, hmod_eq, hdiv_eq] at hstep
    have hrun : s.status = .Running := hag.status.symm.trans hst
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
      rcases hcond with ⟨hmod4, _⟩
      have hspec := hfp s.pc s.mem hkf hmod4
      cases hget : lookupStepEntryPlaced fp (s.pc.toNat / 4) with
      | unmapped => rw [hget] at hstep; nomatch hstep
      | instr inst =>
        rw [hget] at hstep hspec
        obtain ⟨hprog, hall⟩ := fastEvalInstPartial_step_sound pureMem_svc hrun hspec hag hgm hstep
        refine .step hrun hprog (fun s' hs' => .here ?_)
        obtain ⟨ρ', hag', hkf_step, hgp, hgm', hgs_eq⟩ := hall s' hs'
        exact ⟨⟨ρ', hag'⟩, hgm', keepsFrozen_trans hkf hkf_step, hgp, hgs_eq⟩
    · nomatch hstep
  all_goals nomatch hstep

/-- Fuel-bounded relational soundness of `fastRunStepsPartial` under `Program.pureMem`. -/
theorem fastRunStepsPartial_sound
    {fuel : Nat} {fp : FastProgPlaced} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps psf : PartialFastState} {s : State}
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunStepsPartial fuel fp ps = some psf) :
    StepReaches Program.pureMem
      (fun sf =>
        (∃ ρ', psf.Agrees ρ' sf) ∧
        GuardedStaticMapped psf ∧
        m0.KeepsFrozen sf.mem ∧
        GuardedPreserved ps.guardedStatic s.mem sf.mem ∧
        psf.guardedStatic = ps.guardedStatic)
      s := by
  induction fuel generalizing ρ ps s with
  | zero =>
    unfold fastRunStepsPartial at hrun
    injection hrun with hrun; subst hrun
    exact .here ⟨⟨ρ, hag⟩, hgm, hkf, guardedPreserved_refl _ _, rfl⟩
  | succ n ih =>
    unfold fastRunStepsPartial at hrun
    cases hst : ps.fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hstep : fastStepPartial fp ps with
      | none => rw [hstep] at hrun; nomatch hrun
      | some ps1 =>
        rw [hstep] at hrun
        refine stepReaches_bind (fastStepPartial_sound hfp hag hgm hkf hstep) (fun s1 h1 => ?_)
        rcases h1 with ⟨⟨ρ1, hag1⟩, hgm1, hkf1, hgp1, hgs1⟩
        refine stepReaches_mono ?_ (ih hag1 hgm1 hkf1 hrun)
        intro sf ⟨hρf, hgmf, hkff, hgp2, hgs2⟩
        rw [hgs1] at hgp2
        exact ⟨hρf, hgmf, hkff, guardedPreserved_trans hgp1 hgp2, hgs2.trans hgs1⟩
    all_goals
      injection hrun with hrun; subst hrun
      exact .here ⟨⟨ρ, hag⟩, hgm, hkf, guardedPreserved_refl _ _, rfl⟩

/-- `2 ^ k`-doubling relational soundness of `fastRunPow2Partial` under `Program.pureMem`. -/
theorem fastRunPow2Partial_sound
    {fp : FastProgPlaced} {k : Nat} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps psf : PartialFastState} {s : State}
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunPow2Partial fp k ps = some psf) :
    StepReaches Program.pureMem
      (fun sf =>
        (∃ ρ', psf.Agrees ρ' sf) ∧
        GuardedStaticMapped psf ∧
        m0.KeepsFrozen sf.mem ∧
        GuardedPreserved ps.guardedStatic s.mem sf.mem ∧
        psf.guardedStatic = ps.guardedStatic)
      s := by
  induction k generalizing ρ ps psf s with
  | zero =>
    unfold fastRunPow2Partial at hrun
    cases hst : ps.fs.status <;> rw [hst] at hrun
    · exact fastStepPartial_sound hfp hag hgm hkf hrun
    all_goals
      injection hrun with hrun; subst hrun
      exact .here ⟨⟨ρ, hag⟩, hgm, hkf, guardedPreserved_refl _ _, rfl⟩
  | succ n ih =>
    unfold fastRunPow2Partial at hrun
    cases hst : ps.fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2Partial fp n ps with
      | none => rw [hmid] at hrun; nomatch hrun
      | some ps1 =>
        rw [hmid] at hrun
        refine stepReaches_bind (ih hag hgm hkf hmid) (fun s1 h1 => ?_)
        rcases h1 with ⟨⟨ρ1, hag1⟩, hgm1, hkf1, hgp1, hgs1⟩
        refine stepReaches_mono ?_ (ih hag1 hgm1 hkf1 hrun)
        intro sf ⟨hρf, hgmf, hkff, hgp2, hgs2⟩
        rw [hgs1] at hgp2
        exact ⟨hρf, hgmf, hkff, guardedPreserved_trans hgp1 hgp2, hgs2.trans hgs1⟩
    all_goals
      injection hrun with hrun; subst hrun
      exact .here ⟨⟨ρ, hag⟩, hgm, hkf, guardedPreserved_refl _ _, rfl⟩

/-- Cached `2 ^ k`-step chunk soundness of `fastRunChunkPartial` under `Program.pureMem`. -/
theorem fastRunChunkPartial_sound
    {fp : FastProgPlaced} {k : Nat} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps psf : PartialFastState} {s : State}
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunChunkPartial fp k ps = some psf) :
    StepReaches Program.pureMem
      (fun sf =>
        (∃ ρ', psf.Agrees ρ' sf) ∧
        GuardedStaticMapped psf ∧
        m0.KeepsFrozen sf.mem ∧
        GuardedPreserved ps.guardedStatic s.mem sf.mem ∧
        psf.guardedStatic = ps.guardedStatic)
      s :=
  fastRunPow2Partial_sound hfp hag hgm hkf (fastRunChunkPartial_eq hrun)

/-- Lift a `FastReachablePartial` multi-chunk trace to `StepReaches Program.pureMem`. -/
theorem fastReachablePartial_sound
    {fp : FastProgPlaced} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps psf : PartialFastState} {s : State}
    (hreach : FastReachablePartial fp ps psf)
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem) :
    StepReaches Program.pureMem
      (fun sf =>
        (∃ ρ', psf.Agrees ρ' sf) ∧
        GuardedStaticMapped psf ∧
        m0.KeepsFrozen sf.mem ∧
        GuardedPreserved ps.guardedStatic s.mem sf.mem ∧
        psf.guardedStatic = ps.guardedStatic)
      s := by
  induction hreach generalizing ρ s with
  | refl _ => exact .here ⟨⟨ρ, hag⟩, hgm, hkf, guardedPreserved_refl _ _, rfl⟩
  | chunk fuel hrun => exact fastRunStepsPartial_sound hfp hag hgm hkf hrun
  | pow2 k hrun => exact fastRunPow2Partial_sound hfp hag hgm hkf hrun
  | trans _ _ ih1 ih2 =>
    refine stepReaches_bind (ih1 hag hgm hkf) (fun s1 h1 => ?_)
    rcases h1 with ⟨⟨ρ1, hag1⟩, hgm1, hkf1, hgp1, hgs1⟩
    refine stepReaches_mono ?_ (ih2 hag1 hgm1 hkf1)
    intro sf ⟨hρf, hgmf, hkff, hgp2, hgs2⟩
    rw [hgs1] at hgp2
    exact ⟨hρf, hgmf, hkff, guardedPreserved_trans hgp1 hgp2, hgs2.trans hgs1⟩

/-- Cached arbitrary-step soundness of `fastRunExactPartial` under `Program.pureMem`. -/
theorem fastRunExactPartial_sound
    {fp : FastProgPlaced} {n : Nat} {m0 : Memory} {ρ : Nat → BitVec 64}
    {ps psf : PartialFastState} {s : State}
    (hfp : PartialProgSound fp m0)
    (hag : ps.Agrees ρ s)
    (hgm : GuardedStaticMapped ps)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunExactPartial fp n ps = some psf) :
    StepReaches Program.pureMem
      (fun sf =>
        (∃ ρ', psf.Agrees ρ' sf) ∧
        GuardedStaticMapped psf ∧
        m0.KeepsFrozen sf.mem ∧
        GuardedPreserved ps.guardedStatic s.mem sf.mem ∧
        psf.guardedStatic = ps.guardedStatic)
      s :=
  fastReachablePartial_sound (fastRunExactPartial_reachable hrun) hfp hag hgm hkf

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundCore

end
