/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced

/-!
# Soundness of the Hook-Free `Program.pureMem` CLI Evaluator (`PlacedExecSound`)

Proves single-step, fuel-bounded, `2 ^ k`-doubling, and `FastReachablePlaced` soundness for
`PlacedExecCore` against `Program.pureMem` and `CryptoVerification.SignalSession.cliRun`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound

open Arm64 (CpuProgram Effect Instr LinuxVmMeta Mem Memory Perm Program State Step StepReachesTrace Steps)
open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome
  ProcessRunsTo ProcessTerminatedOutcome)
open CryptoVerification.SignalSession (CliRunsTo Inputs Outcome OutcomeMatchesProcess
  cliProcessInputs cliRun filesOf)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Line64 btGet rawCellAt)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (FastProgPlaced FastReachablePlaced
  FastReachablePlacedCore checkFastAborted checkFastExited checkFastExited0
  decodeStepFromLinePlaced fastEvalInstPlaced fastRunPow2PlacedCore fastRunStepsPlacedCore
  fastStepPlacedCore isExitedWith isSignaledWith lookupStepEntryPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (checkFastAborted_sound
  checkFastExited0_sound checkFastExited_sound)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (EvalSoundPlaced
  fastEvalInstPlaced_sound)

export Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (isExitedWith isSignaledWith
  checkFastExited checkFastExited0 checkFastAborted)
export Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  checkFastExited_sound checkFastExited0_sound checkFastAborted_sound)
export Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (EvalSoundPlaced
  fastEvalInstPlaced_sound)

/-- Soundness of a pre-decoded `FastProgPlaced` table `fp` against `Program.pureMem` and initial
memory `m0`: every 4-byte-aligned `.instr inst` lookup in `fp` decodes from frozen executable memory
in any `m` satisfying `m0.KeepsFrozen m`. -/
def FastProgSoundPlaced (fp : FastProgPlaced) (m0 : Memory) : Prop :=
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
    (h1 : m0.KeepsFrozen m1) (h2 : m1.KeepsFrozen m2) : m0.KeepsFrozen m2 := by
  intro a hf0
  rcases h1 a hf0 with ⟨hr1, hp1, hv1⟩
  have hf1 : m1.Frozen a := by unfold Mem.Frozen at hf0 ⊢; rwa [hp1]
  rcases h2 a hf1 with ⟨hr2, hp2, hv2⟩
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

private theorem cell_frozen_exec_read8_placed {m0 m : Memory} {a : BitVec 64}
    {pv : Perm × Arm64.LinuxVmMeta} {b : BitVec 8}
    (hkf : m0.KeepsFrozen m) (hcell : m0.cells a = some (some pv, b))
    (hx : pv.1.x = true) (hw : pv.1.w = false) :
    (m.perm a).x = true ∧ m.read8 a = b := by
  rcases pv with ⟨p, v⟩
  dsimp only at hx hw
  have hm0_perm : m0.perm a = some p := by simp [Mem.perm, hcell]
  have hm0_read : m0.read8 a = b := by simp [Mem.read8, hcell]
  have hfrz : m0.Frozen a := by simp [Mem.Frozen, hm0_perm, Perm.frozen, hx, hw]
  rcases hkf a hfrz with ⟨hr, hp, _⟩
  rw [hp, hm0_perm]
  exact ⟨hx, hr.trans hm0_read⟩

/-- Extract the four frozen executable byte cells from
`decodeStepFromLinePlaced line w = .instr inst`. -/
theorem decodeStepFromLinePlaced_valid (rxLines : BinTree Line64) (hi w : Nat) (line : Line64)
    (hline : btGet 58 rxLines hi = some line) (hw : w < 16) :
    match decodeStepFromLinePlaced line w with
    | .instr inst =>
        ∃ p0 b0 p1 b1 p2 b2 p3 b3,
          (rawCellAt rxLines (64 * hi + 4 * w) = some (some p0, b0) ∧ p0.1.x = true ∧ p0.1.w = false) ∧
          (rawCellAt rxLines (64 * hi + 4 * w + 1) = some (some p1, b1) ∧ p1.1.x = true ∧ p1.1.w = false) ∧
          (rawCellAt rxLines (64 * hi + 4 * w + 2) = some (some p2, b2) ∧ p2.1.x = true ∧ p2.1.w = false) ∧
          (rawCellAt rxLines (64 * hi + 4 * w + 3) = some (some p3, b3) ∧ p3.1.x = true ∧ p3.1.w = false) ∧
          Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some inst
    | .unmapped => True := by
  have hc : ∀ j, j < 4 → rawCellAt rxLines (64 * hi + 4 * w + j) = btGet 6 line (4 * w + j) := by
    intro j hj
    dsimp only [rawCellAt]
    have hdiv : (64 * hi + 4 * w + j) / 64 = hi := by omega
    have hmod : (64 * hi + 4 * w + j) % 64 = 4 * w + j := by omega
    rw [hdiv, hmod, hline]
  have hc0 : rawCellAt rxLines (64 * hi + 4 * w) = btGet 6 line (4 * w) := by
    simpa only [Nat.add_zero] using hc 0 (by omega)
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  unfold decodeStepFromLinePlaced
  cases h0 : btGet 6 line (4 * w) with
  | none => trivial
  | some c0 =>
    rcases c0 with ⟨op0, b0⟩
    cases op0 with
    | none => trivial
    | some pv0 =>
      rcases pv0 with ⟨p0, v0⟩
      cases h1 : btGet 6 line (4 * w + 1) with
      | none => trivial
      | some c1 =>
        rcases c1 with ⟨op1, b1⟩
        cases op1 with
        | none => trivial
        | some pv1 =>
          rcases pv1 with ⟨p1, v1⟩
          cases h2 : btGet 6 line (4 * w + 2) with
          | none => trivial
          | some c2 =>
            rcases c2 with ⟨op2, b2⟩
            cases op2 with
            | none => trivial
            | some pv2 =>
              rcases pv2 with ⟨p2, v2⟩
              cases h3 : btGet 6 line (4 * w + 3) with
              | none => trivial
              | some c3 =>
                rcases c3 with ⟨op3, b3⟩
                cases op3 with
                | none => trivial
                | some pv3 =>
                  rcases pv3 with ⟨p3, v3⟩
                  by_cases hflags :
                      (p0.x && !p0.w && p1.x && !p1.w && p2.x && !p2.w && p3.x && !p3.w) = true
                  · simp only [hflags, ↓reduceIte]
                    cases hdec : Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
                    | none => trivial
                    | some inst =>
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflags
                      rcases hflags with ⟨⟨⟨⟨⟨⟨⟨hx0, hw0⟩, hx1⟩, hw1⟩, hx2⟩, hw2⟩, hx3⟩, hw3⟩
                      exact ⟨(p0, v0), b0, (p1, v1), b1, (p2, v2), b2, (p3, v3), b3,
                        ⟨hc0.trans h0, hx0, hw0⟩, ⟨hc1.trans h1, hx1, hw1⟩,
                        ⟨hc2.trans h2, hx2, hw2⟩, ⟨hc3.trans h3, hx3, hw3⟩, hdec⟩
                  · simp [hflags]

/-- A decoded `.instr inst` in `rxLines` at a 4-byte-aligned `pc` implies
`Program.pureMem.fetchMem m pc = some inst` whenever `m0` agrees with `rxLines` on `pc .. pc + 3`
and `m0.KeepsFrozen m`. -/
theorem decodeStepFromLinePlaced_fetchMem
    {rxLines : BinTree Line64} {m0 m : Memory} {pc : BitVec 64} {line : Line64} {inst : Instr}
    (hm0 : ∀ j < 4, m0.cells (pc + BitVec.ofNat 64 j) =
      rawCellAt rxLines (pc + BitVec.ofNat 64 j).toNat)
    (hkf : m0.KeepsFrozen m)
    (hmod4 : pc.toNat % 4 = 0)
    (hline : btGet 58 rxLines ((pc.toNat / 4) / 16) = some line)
    (hdec : decodeStepFromLinePlaced line ((pc.toNat / 4) % 16) = .instr inst) :
    Program.pureMem.fetchMem m pc = some inst := by
  have hv := decodeStepFromLinePlaced_valid rxLines
    ((pc.toNat / 4) / 16) ((pc.toNat / 4) % 16) line hline (by omega)
  rw [hdec] at hv
  rcases hv with ⟨p0, b0, p1, b1, p2, b2, p3, b3,
    ⟨hc0, hx0, hw0⟩, ⟨hc1, hx1, hw1⟩, ⟨hc2, hx2, hw2⟩, ⟨hc3, hx3, hw3⟩, hdecode⟩
  have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
  have hbase_eq : 64 * ((pc.toNat / 4) / 16) + 4 * ((pc.toNat / 4) % 16) = pc.toNat := by omega
  rw [hbase_eq] at hc0 hc1 hc2 hc3
  have htoNat_j : ∀ j < 4, (pc + BitVec.ofNat 64 j).toNat = pc.toNat + j := by
    intro j hj
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hm0_0 : m0.cells (pc + 0#64) = some (some p0, b0) :=
    (hm0 0 (by omega)).trans (by rw [htoNat_j 0 (by omega), Nat.add_zero]; exact hc0)
  have hm0_1 : m0.cells (pc + 1#64) = some (some p1, b1) :=
    (hm0 1 (by omega)).trans (by rw [htoNat_j 1 (by omega)]; exact hc1)
  have hm0_2 : m0.cells (pc + 2#64) = some (some p2, b2) :=
    (hm0 2 (by omega)).trans (by rw [htoNat_j 2 (by omega)]; exact hc2)
  have hm0_3 : m0.cells (pc + 3#64) = some (some p3, b3) :=
    (hm0 3 (by omega)).trans (by rw [htoNat_j 3 (by omega)]; exact hc3)
  obtain ⟨hex0, hrd0⟩ := cell_frozen_exec_read8_placed hkf hm0_0 hx0 hw0
  obtain ⟨hex1, hrd1⟩ := cell_frozen_exec_read8_placed hkf hm0_1 hx1 hw1
  obtain ⟨hex2, hrd2⟩ := cell_frozen_exec_read8_placed hkf hm0_2 hx2 hw2
  obtain ⟨hex3, hrd3⟩ := cell_frozen_exec_read8_placed hkf hm0_3 hx3 hw3
  rw [BitVec.add_zero] at hex0
  have ha2 : pc + 1#64 + 1#64 = pc + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : pc + 2#64 + 1#64 = pc + 3#64 := by rw [BitVec.add_assoc]; rfl
  have hcanExec : m.canExec pc 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, hex0, Bool.true_and, ha2, hex1, ha3, hex2, hex3]
  have hread32 : m.read32 pc = b3 ++ b2 ++ b1 ++ b0 := by
    simp only [Mem.read32, hrd0, hrd1, hrd2, hrd3]
  simp only [CpuProgram.fetchMem, hmod4, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte,
    hcanExec, Bool.not_true, hread32, hdecode]

/-- Single deterministic transition: `Step prog s s'` and `s'` is the unique `Step prog` successor. -/
def StepDet (prog : Program) (s s' : State) : Prop :=
  Step prog s s' ∧ ∀ s'', Step prog s s'' → s'' = s'

/-- Reflexive-transitive closure of deterministic transitions `StepDet`. -/
inductive StepsDet (prog : Program) : State → State → Prop where
  | refl (s : State) : StepsDet prog s s
  | step {s1 s2 s3 : State} (h1 : StepDet prog s1 s2) (h2 : StepsDet prog s2 s3) :
      StepsDet prog s1 s3

theorem StepsDet.trans {prog : Program} {s1 s2 s3 : State}
    (h1 : StepsDet prog s1 s2) (h2 : StepsDet prog s2 s3) : StepsDet prog s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem StepsDet.to_steps {prog : Program} {s1 s2 : State}
    (h : StepsDet prog s1 s2) : Steps prog s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step hs _ ih => exact .step hs.1 ih

theorem stepDet_of_instStepDet {prog : Program} {inst : Instr} {s s' : State}
    (h_run : s.status = .Running)
    (h_fetch : prog.fetchMem s.mem s.pc = some inst)
    (hinst : FastEvalScalar.InstStepDet prog inst s s') :
    StepDet prog s s' := by
  unfold FastEvalScalar.InstStepDet at hinst
  by_cases hsvc : inst = .system false 0#16
  · subst hsvc
    simp only [↓reduceIte] at hinst
    refine ⟨Step.exec_svc h_run h_fetch ((hinst s').mpr rfl), fun s'' hs'' => ?_⟩
    cases hs'' with
    | exec _ hf' hne => rw [h_fetch] at hf'; injection hf' with hi; exact absurd hi.symm hne
    | exec_svc _ _ hrel => exact (hinst s'').mp hrel
    | halt_unmapped _ hf' => rw [h_fetch] at hf'; cases hf'
  · simp only [hsvc, ↓reduceIte] at hinst
    subst hinst
    refine ⟨Step.exec h_run h_fetch hsvc, fun s'' hs'' => ?_⟩
    cases hs'' with
    | exec _ hf' _ => rw [h_fetch] at hf'; injection hf' with hi; subst hi; rfl
    | exec_svc _ hf' _ => rw [h_fetch] at hf'; injection hf' with hi; exact absurd hi hsvc
    | halt_unmapped _ hf' => rw [h_fetch] at hf'; cases hf'

/-- Single-step deterministic soundness of `fastStepPlacedCore` under `Program.pureMem`. -/
theorem fastStepPlacedCore_sound
    {evalF : Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {m0 : Memory} {fs fs' : FastState} {s : State}
    (heval : EvalSoundPlaced evalF)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hstep : fastStepPlacedCore evalF fp fs = some fs') :
    ∃ s' : State,
      StepDet Program.pureMem s s' ∧
      fs'.Agrees s' ∧
      m0.KeepsFrozen s'.mem := by
  unfold fastStepPlacedCore at hstep
  cases hst : fs.status <;> rw [hst] at hstep
  · dsimp only at hstep
    have hmod_eq : ∀ x, Nat.mod x 4 = x % 4 := fun _ => rfl
    have hdiv_eq : ∀ x, Nat.div x 4 = x / 4 := fun _ => rfl
    rw [hag.pc, hmod_eq, hdiv_eq] at hstep
    have h_run : s.status = .Running := hag.status.symm.trans hst
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
      rcases hcond with ⟨hmod4, _⟩
      have hspec := hfp s.pc s.mem hkf hmod4
      cases hget : lookupStepEntryPlaced fp (s.pc.toNat / 4) with
      | unmapped =>
        rw [hget] at hstep
        nomatch hstep
      | instr inst =>
        rw [hget] at hstep hspec
        obtain ⟨s', hinst, hag', hkf_step⟩ := heval pureMem_svc hag hstep
        exact ⟨s', stepDet_of_instStepDet h_run hspec hinst, hag',
          keepsFrozen_trans hkf hkf_step⟩
    · nomatch hstep
  all_goals nomatch hstep

theorem fastRunStepsPlacedCore_sound
    {evalF : Instr → FastState → Option FastState}
    {fuel : Nat} {fp : FastProgPlaced} {m0 : Memory} {fs fsf : FastState} {s : State}
    (heval : EvalSoundPlaced evalF)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunStepsPlacedCore evalF fuel fp fs = some fsf) :
    ∃ sf : State,
      StepsDet Program.pureMem s sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem := by
  induction fuel generalizing fs s with
  | zero =>
    injection hrun with hrun; subst hrun
    exact ⟨s, .refl s, hag, hkf⟩
  | succ n ih =>
    unfold fastRunStepsPlacedCore at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hstep : fastStepPlacedCore evalF fp fs with
      | none => rw [hstep] at hrun; nomatch hrun
      | some fs' =>
        rw [hstep] at hrun
        obtain ⟨s', hsem1, hag', hkf'⟩ := fastStepPlacedCore_sound heval hfp hag hkf hstep
        obtain ⟨sf, hsems, hagf, hkff⟩ := ih hag' hkf' hrun
        exact ⟨sf, .step hsem1 hsems, hagf, hkff⟩
    all_goals
      injection hrun with hrun; subst hrun
      exact ⟨s, .refl s, hag, hkf⟩

theorem fastRunPow2PlacedCore_sound
    {evalF : Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {k : Nat} {m0 : Memory} {fs fsf : FastState} {s : State}
    (heval : EvalSoundPlaced evalF)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunPow2PlacedCore evalF fp k fs = some fsf) :
    ∃ sf : State,
      StepsDet Program.pureMem s sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem := by
  induction k generalizing fs fsf s with
  | zero =>
    unfold fastRunPow2PlacedCore at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · obtain ⟨s', hsem1, hag', hkf'⟩ := fastStepPlacedCore_sound heval hfp hag hkf hrun
      exact ⟨s', .step hsem1 (.refl s'), hag', hkf'⟩
    all_goals
      injection hrun with hrun; subst hrun
      exact ⟨s, .refl s, hag, hkf⟩
  | succ n ih =>
    unfold fastRunPow2PlacedCore at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2PlacedCore evalF fp n fs with
      | none => rw [hmid] at hrun; nomatch hrun
      | some fs' =>
        rw [hmid] at hrun
        obtain ⟨s', hst1, hag', hkf'⟩ := ih hag hkf hmid
        obtain ⟨sf, hst2, hagf, hkff⟩ := ih hag' hkf' hrun
        exact ⟨sf, hst1.trans hst2, hagf, hkff⟩
    all_goals
      injection hrun with hrun; subst hrun
      exact ⟨s, .refl s, hag, hkf⟩

/-- Lift a `FastReachablePlacedCore` trace to deterministic semantic `StepsDet Program.pureMem`
preserving `FastState.Agrees` and `m0.KeepsFrozen`. -/
theorem fastReachablePlacedCore_sound
    {evalF : Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {m0 : Memory} {fs0 fsf : FastState} {s0 : State}
    (hreach : FastReachablePlacedCore evalF fp fs0 fsf)
    (heval : EvalSoundPlaced evalF)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs0.Agrees s0)
    (hkf : m0.KeepsFrozen s0.mem) :
    ∃ sf : State,
      StepsDet Program.pureMem s0 sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem := by
  induction hreach generalizing s0 with
  | refl _ => exact ⟨s0, .refl s0, hag, hkf⟩
  | chunk fuel hrun => exact fastRunStepsPlacedCore_sound heval hfp hag hkf hrun
  | pow2 k hrun => exact fastRunPow2PlacedCore_sound heval hfp hag hkf hrun
  | trans _ _ ih1 ih2 =>
    obtain ⟨sm, hst1, hagm, hkfm⟩ := ih1 hag hkf
    obtain ⟨sf, hst2, hagf, hkff⟩ := ih2 hagm hkfm
    exact ⟨sf, hst1.trans hst2, hagf, hkff⟩

/-! ## Deterministic-Path `ProcessRunsTo` and `cliRun` Adequacy -/

private theorem step_status_running {prog : Program} {s s' : State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

private theorem stepReachesTrace_of_stepsDet {onExit : ProcessOutcome → Prop} {s0 sf : State}
    (hsteps : StepsDet Program.pureMem s0 sf)
    (hsf : ∃ out, ProcessTerminatedOutcome sf out ∧ onExit out) :
    ∀ tr : List Effect, StepReachesTrace Program.pureMem
      (fun s _ => (∃ out, ProcessTerminatedOutcome s out ∧ onExit out ∧ True) ∨
        (s.status = .OutOfMemory ∧ False)) s0 tr := by
  induction hsteps with
  | refl s =>
    intro tr
    rcases hsf with ⟨out, hterm, hout⟩
    exact .here (Or.inl ⟨out, hterm, hout, trivial⟩)
  | step hdet _ ih =>
    intro tr
    refine .step (step_status_running hdet.1) ⟨_, hdet.1⟩ (fun s'' hs'' => ?_)
    rw [hdet.2 s'' hs'']
    exact ih hsf _

private theorem processRunsTo_of_stepsDet {onExit : ProcessOutcome → Prop} {s0 sf : State}
    (hsteps : StepsDet Program.pureMem s0 sf)
    (hsf : ∃ out, ProcessTerminatedOutcome sf out ∧ onExit out) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) :=
  stepReachesTrace_of_stepsDet hsteps hsf []

private theorem processTerminatedOutcome_unique {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) :
    out₁ = out₂ := by
  rcases h₁ with ⟨code₁, hst₁, rfl⟩ | ⟨sig₁, hst₁, rfl⟩ <;>
    rcases h₂ with ⟨code₂, hst₂, rfl⟩ | ⟨sig₂, hst₂, rfl⟩ <;>
    rw [hst₁] at hst₂ <;> cases hst₂ <;> rfl

private theorem processTerminatedOutcome_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> rw [hst] <;> intro hr <;> cases hr

private theorem outcomeObserved_unique {o₁ o₂ : Outcome} {out : ProcessOutcome}
    (h₁ : OutcomeMatchesProcess o₁ out) (h₂ : OutcomeMatchesProcess o₂ out) : o₁ = o₂ := by
  cases o₁ <;> cases o₂
  · rcases h₁ with ⟨_, rfl, rfl, _, rfl⟩; rcases h₂ with ⟨_, rfl, rfl, _, rfl⟩; rfl
  · rcases h₁ with ⟨hs₁, _⟩; rcases h₂ with ⟨hs₂, _⟩; rw [hs₁] at hs₂; cases hs₂
  · rcases h₁ with ⟨hs₁, _⟩; rcases h₂ with ⟨hs₂, _⟩; rw [hs₁] at hs₂; cases hs₂
  · rfl

private theorem stepReachesTrace_outcome_unique {o₁ o₂ : Outcome} {s : State} {tr : List Effect}
    (h₁ : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ OutcomeMatchesProcess o₁ out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr)
    (h₂ : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ OutcomeMatchesProcess o₂ out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr) :
    o₁ = o₂ := by
  induction h₁ with
  | here hd1 =>
    rcases hd1 with ⟨out1, hterm1, hobs1, _⟩ | ⟨_, hfalse⟩
    · cases h₂ with
      | here hd2 =>
        rcases hd2 with ⟨out2, hterm2, hobs2, _⟩ | ⟨_, hfalse⟩
        · cases processTerminatedOutcome_unique hterm1 hterm2
          exact outcomeObserved_unique hobs1 hobs2
        · exact False.elim hfalse
      | step hrun2 _ _ => exact absurd hrun2 (processTerminatedOutcome_not_running hterm1)
    · exact False.elim hfalse
  | step hrun1 hprog1 _ ih =>
    cases h₂ with
    | here hd2 =>
      rcases hd2 with ⟨_, hterm2, _, _⟩ | ⟨_, hfalse⟩
      · exact absurd hrun1 (processTerminatedOutcome_not_running hterm2)
      · exact False.elim hfalse
    | step _ _ hnext2 =>
      obtain ⟨s', hs'⟩ := hprog1
      exact ih s' hs' (hnext2 s' hs')

/-- `CliRunsTo` uniquely determines the CLI `Outcome` for given `elf` and `inp`. -/
theorem cliRunsTo_unique {elf : ElfImage} {inp : Inputs} {o₁ o₂ : Outcome}
    (h₁ : CliRunsTo elf inp o₁) (h₂ : CliRunsTo elf inp o₂) : o₁ = o₂ := by
  rcases h₁ with ⟨s0, hLoad₁, hRuns₁⟩
  rcases h₂ with ⟨_, hLoad₂, hRuns₂⟩
  rw [hLoad₁] at hLoad₂; cases hLoad₂
  exact stepReachesTrace_outcome_unique hRuns₁ hRuns₂

theorem cliRun_eq_some {elf : ElfImage} {inp : Inputs} {o : Outcome}
    (h : CliRunsTo elf inp o) : cliRun elf inp = some o := by
  unfold cliRun
  split
  · next hex => exact congrArg some (cliRunsTo_unique (Classical.choose_spec hex) h)
  · next hne => exact absurd ⟨o, h⟩ hne

theorem cliRun_eq_some_of_steps {elf : ElfImage} {inp : Inputs} {out : Outcome}
    {s0 sf : State} {code : BitVec 64}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hsteps : StepsDet Program.pureMem s0 sf)
    (hst : sf.status = .Exited code)
    (hout : OutcomeMatchesProcess out (ProcessOutcome.ofState code sf)) :
    cliRun elf inp = some out :=
  cliRun_eq_some ⟨s0, hload,
    processRunsTo_of_stepsDet hsteps ⟨_, Or.inl ⟨code, hst, rfl⟩, hout⟩⟩

theorem cliRun_eq_some_of_signaled {elf : ElfImage} {inp : Inputs} {out : Outcome}
    {s0 sf : State} {sig : BitVec 7}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hsteps : StepsDet Program.pureMem s0 sf)
    (hst : sf.status = .Signaled sig)
    (hout : OutcomeMatchesProcess out (ProcessOutcome.ofSignal sig sf)) :
    cliRun elf inp = some out :=
  cliRun_eq_some ⟨s0, hload,
    processRunsTo_of_stepsDet hsteps ⟨_, Or.inr ⟨sig, hst, rfl⟩, hout⟩⟩

/-- End-to-end exit soundness: a `FastReachablePlaced` trace ending in `checkFastExited` determines
`cliRun elf inp`. -/
theorem cliRun_of_fastReachablePlaced_exited
    {elf : ElfImage} {inp : Inputs} {fp : FastProgPlaced} {m0 : Memory}
    {s0 : State} {fs0 fsf : FastState} {code : BitVec 64}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hfp : FastProgSoundPlaced fp m0)
    (hag0 : fs0.Agrees s0)
    (hkf0 : m0.KeepsFrozen s0.mem)
    (hreach : FastReachablePlaced fp fs0 fsf)
    (hchk : checkFastExited fsf code outStdout outFiles = true) :
    cliRun elf inp = some (.exited (code.toNat % 256) outStdout (filesOf outFiles)) := by
  obtain ⟨sf, hsteps, hagf, _⟩ :=
    fastReachablePlacedCore_sound hreach fastEvalInstPlaced_sound hfp hag0 hkf0
  obtain ⟨hst, hout⟩ := checkFastExited_sound hagf hchk
  exact cliRun_eq_some_of_steps hload hsteps hst hout

theorem cliRun_of_fastReachablePlaced
    {elf : ElfImage} {inp : Inputs} {fp : FastProgPlaced} {m0 : Memory}
    {s0 : State} {fs0 fsf : FastState}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hfp : FastProgSoundPlaced fp m0)
    (hag0 : fs0.Agrees s0)
    (hkf0 : m0.KeepsFrozen s0.mem)
    (hreach : FastReachablePlaced fp fs0 fsf)
    (hchk : checkFastExited0 fsf outStdout outFiles = true) :
    cliRun elf inp = some (.exited 0 outStdout (filesOf outFiles)) :=
  cliRun_of_fastReachablePlaced_exited hload hfp hag0 hkf0 hreach hchk

theorem cliRun_of_fastReachablePlaced_aborted
    {elf : ElfImage} {inp : Inputs} {fp : FastProgPlaced} {m0 : Memory}
    {s0 : State} {fs0 fsf : FastState}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hfp : FastProgSoundPlaced fp m0)
    (hag0 : fs0.Agrees s0)
    (hkf0 : m0.KeepsFrozen s0.mem)
    (hreach : FastReachablePlaced fp fs0 fsf)
    (hchk : checkFastAborted fsf = true) :
    cliRun elf inp = some .aborted := by
  obtain ⟨sf, hsteps, hagf, _⟩ :=
    fastReachablePlacedCore_sound hreach fastEvalInstPlaced_sound hfp hag0 hkf0
  obtain ⟨hst, hout⟩ := checkFastAborted_sound hagf hchk
  exact cliRun_eq_some_of_signaled hload hsteps hst hout

end Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound
