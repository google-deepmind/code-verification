/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Effects.TheoryCore
public import Arm64.Trusted.Process

/-!
# Unified `MtState` Physical-Memory Shift Simulation & `MachineTraceLaws` (`ProofLib.Process.MtPhysMem`)

- **Layer / Role**: Untrusted foundational process & effect-trace infrastructure (`ProofLib:Process`,
  importing only `ProofLib.Effects.TheoryCore` and `Arm64.Trusted.Process` — zero separation-logic
  or `Iris` dependency).
- **Purpose & Key Exports**:
  1. Unified `MtState` trace & reachability foundations (`mtStep_procStatus_running`,
     `mtStepsTrace_to_steps`, `mtSteps_to_stepsTrace`, `mtStepsTrace_append`, `mtStepsTrace_trans`,
     `mtStepsTrace_single`, `mtStepsTrace_of_not_running`, `mtStepReachesTrace_mono`,
     `mtStepReachesTrace_to_stepReaches`, `mtStepReachesTrace_trans`,
     `mtStepReachesTrace_exitsWith_spec`) and `instMachineTraceLawsArm64Mt : MachineTraceLaws arm64Machine`.
  2. Architectural & multi-threaded effect-trace invariance under `setPhysMemAvail`
     (`stepEffects_setPhysMemAvail`, `mtStepEffects_setPhysMemAvail`).
  3. Single-threaded & unified multi-threaded physical-memory shift simulation for `Program.pureMem`
     (`execInstPure_setPhysMemAvail`, `step_pureMem_physMem_sim`, `mtStep_pureMem_physMem_sim`,
     `mtStepU_pureMem_physMem_sim`, `mtStep_pureMem_physMem_add`, `mtStepU_pureMem_physMem_add`).
  4. Whole-process & whole-binary physical-memory monotonicity and OOM-shift theorems on unified
     `arm64Machine` (`loadState_with_physMemAvail`, `mtLoadState_with_physMemAvail`,
     `mtProcessRunsTo_of_physMem_add`, `mtProcessRunsTo_of_physMem_ge`,
     `mtProcessRunsTo_of_physMem_shift`, `mtElfRunsTo_oomTrue_of_budgeted`) — supporting arbitrary
     `tracePost` predicates.
-/

set_option autoImplicit false

public section

namespace Arm64.Process

open Arm64

/-- Override the available dynamic physical memory budget on `ms.shared` (proof helper used for
    OOM-monotonicity shift simulations). -/
@[expose] def MtState.setPhysMemAvail (ms : MtState) (avail : Nat) : MtState :=
  { ms with shared := { ms.shared with physMemAvail := avail } }

/-! ## 1. `MtState` Trace Foundations & `MachineTraceLaws arm64Machine` -/

/-- Only processes with `procStatus = .Running` can take a labeled `MtStep`. -/
theorem mtStep_procStatus_running {prog : Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') : ms.procStatus = .Running := by
  cases h <;> simp [MtState.procStatus, SharedLinuxState.procStatus, *]

/-- Only processes with `procStatus = .Running` can take an unlabeled `MtStepU`. -/
theorem mtStepU_procStatus_running {prog : Program} {ms ms' : MtState}
    (h : MtStepU prog ms ms') : ms.procStatus = .Running := by
  obtain ⟨_, hs⟩ := h
  exact mtStep_procStatus_running hs

/-- Trace erasure: any `MtStepsTrace` derivation projects to `MtSteps`. -/
theorem mtStepsTrace_to_steps {prog : Program} {ms1 ms2 : MtState} {tr : List Effect}
    (h : MtStepsTrace prog ms1 ms2 tr) : MtSteps prog ms1 ms2 := by
  induction h with
  | refl ms => exact .refl ms
  | step h1 _ ih => exact .step ⟨_, h1⟩ ih

/-- Trace existence: any `MtSteps` derivation lifts to some `MtStepsTrace`. -/
theorem mtSteps_to_stepsTrace {prog : Program} {ms1 ms2 : MtState}
    (h : MtSteps prog ms1 ms2) : ∃ tr, MtStepsTrace prog ms1 ms2 tr := by
  induction h with
  | refl ms => exact ⟨[], .refl ms⟩
  | step h1 _ ih =>
    obtain ⟨tid, hs⟩ := h1
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, .step hs htr⟩

/-- Transitivity / trace concatenation for `MtStepsTrace`. -/
theorem mtStepsTrace_append {prog : Program} {ms1 ms2 ms3 : MtState} {tr1 tr2 : List Effect}
    (h1 : MtStepsTrace prog ms1 ms2 tr1) (h2 : MtStepsTrace prog ms2 ms3 tr2) :
    MtStepsTrace prog ms1 ms3 (tr1 ++ tr2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact .step hs (ih h2)

/-- Alias for `mtStepsTrace_append`. -/
theorem mtStepsTrace_trans {prog : Program} {ms1 ms2 ms3 : MtState} {tr1 tr2 : List Effect}
    (h1 : MtStepsTrace prog ms1 ms2 tr1) (h2 : MtStepsTrace prog ms2 ms3 tr2) :
    MtStepsTrace prog ms1 ms3 (tr1 ++ tr2) :=
  mtStepsTrace_append h1 h2

/-- A single labeled `MtStep` lifts to a one-step `MtStepsTrace`. -/
theorem mtStepsTrace_single {prog : Program} {ms1 ms2 : MtState} {tid : Tid}
    (h : MtStep prog ms1 tid ms2) :
    MtStepsTrace prog ms1 ms2 (mtStepEffects prog ms1 tid ms2) := by
  simpa using MtStepsTrace.step h (.refl ms2)

/-- Any `MtStepsTrace` starting from a non-`.Running` process state is reflexive with empty trace. -/
theorem mtStepsTrace_of_not_running {prog : Program} {ms ms' : MtState} {tr : List Effect}
    (h : MtStepsTrace prog ms ms' tr) (hnr : ms.procStatus ≠ .Running) :
    ms' = ms ∧ tr = [] := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step h1 _ => exact absurd (mtStep_procStatus_running h1) hnr

/-- Monotonicity of `MtStepReachesTrace` in its terminal predicate. -/
theorem mtStepReachesTrace_mono {prog : Program} {done1 done2 : MtState → List Effect → Prop}
    {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done1 ms tr)
    (himp : ∀ sf trf, done1 sf trf → done2 sf trf) :
    MtStepReachesTrace prog done2 ms tr := by
  induction h with
  | here hdone => exact .here (himp _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Trace erasure on demonic reachability: `MtStepReachesTrace` projects to `MtStepReaches`. -/
theorem mtStepReachesTrace_to_stepReaches {prog : Program}
    {done : MtState → Prop} {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog (fun sf _ => done sf) ms tr) :
    MtStepReaches prog done ms := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih =>
    obtain ⟨tid, ms', hs⟩ := hprog
    exact .step hrun ⟨ms', tid, hs⟩ (fun _ ⟨tid', hs'⟩ => ih tid' _ hs')

/-- Sequential composition (bind/transitivity) for `MtStepReachesTrace`. -/
theorem mtStepReachesTrace_trans {prog : Program}
    {mid done : MtState → List Effect → Prop} {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog mid ms tr)
    (hk : ∀ ms' tr', mid ms' tr' → MtStepReachesTrace prog done ms' tr') :
    MtStepReachesTrace prog done ms tr := by
  induction h with
  | here hmid => exact hk _ _ hmid
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Every exiting trace of a process satisfying OOM-free `MtStepReachesTrace` satisfies
    `post out ∧ tracePost out (pfx ++ tr)`. -/
theorem mtStepReachesTrace_exitsWith_spec {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {ms0 msf : MtState} {pfx tr : List Effect} {out : ProcessOutcome}
    (hreach : MtStepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ False)) ms0 pfx)
    (hsteps : MtStepsTrace prog ms0 msf tr)
    (hterm : ProcessTerminatedOutcome msf out) :
    post out ∧ tracePost out (pfx ++ tr) := by
  induction hreach generalizing tr with
  | @here ms pfx hdone =>
    rcases hdone with ⟨out', hterm', hp', ht'⟩ | ⟨_, hf⟩
    · have ⟨heq, htr_nil⟩ :=
        mtStepsTrace_of_not_running hsteps (AtomSep.Effects.terminated_not_running_for hterm')
      subst heq; subst htr_nil
      have hout := AtomSep.Effects.terminated_outcome_unique_for hterm hterm'
      subst hout
      simpa using And.intro hp' ht'
    · exact False.elim hf
  | @step ms pfx hrun _ _ ih =>
    cases hsteps with
    | refl _ =>
      exact absurd hrun (AtomSep.Effects.terminated_not_running_for hterm)
    | @step _ ms2 _ tid trRest h1 hrest =>
      have hres := ih tid ms2 h1 hrest
      simpa [List.append_assoc] using hres

/-- `MachineTraceLaws` instance for the unified multi-threaded `arm64Machine`. -/
instance instMachineTraceLawsArm64Mt : AtomSep.Effects.MachineTraceLaws arm64Machine where
  stepsTrace_to_steps := mtStepsTrace_to_steps
  steps_to_stepsTrace := mtSteps_to_stepsTrace
  stepReachesTrace_mono := mtStepReachesTrace_mono
  stepReachesTrace_exitsWith_spec := mtStepReachesTrace_exitsWith_spec

/-! ## 2. Effect-Trace Invariance Under `setPhysMemAvail` -/

private theorem setPhysMemAvail_simdCanReadElems (s : State) (n : Nat) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdCanReadElems (s.setPhysMemAvail n) rawEa elemBytes k =
        simdCanReadElems s rawEa elemBytes k
  | 0, _ => rfl
  | k + 1, rawEa => by
    unfold simdCanReadElems
    rw [setPhysMemAvail_simdCanReadElems s n elemBytes k]
    rfl

private theorem setPhysMemAvail_simdCanWriteElems (s : State) (n : Nat) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdCanWriteElems (s.setPhysMemAvail n) rawEa elemBytes k =
        simdCanWriteElems s rawEa elemBytes k
  | 0, _ => rfl
  | k + 1, rawEa => by
    unfold simdCanWriteElems
    rw [setPhysMemAvail_simdCanWriteElems s n elemBytes k]
    rfl

private theorem setPhysMemAvail_simdElemEffects (isLoad : Bool) (s : State) (n : Nat)
    (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      simdElemEffects isLoad (s.setPhysMemAvail n) rawEa elemBytes k =
        simdElemEffects isLoad s rawEa elemBytes k
  | 0, _ => rfl
  | k + 1, rawEa => by
    unfold simdElemEffects
    rw [setPhysMemAvail_simdElemEffects isLoad s n elemBytes k]
    rfl

private theorem instEffectsBase_setPhysMemAvail (s s' : State) (inst : Instr) (m1 m2 : Nat) :
    instEffectsBase (s.setPhysMemAvail m1) (s'.setPhysMemAvail m2) inst =
      instEffectsBase s s' inst := by
  cases inst
  all_goals first
    | rfl
    | (dsimp only [instEffectsBase]
       simp only [setPhysMemAvail_simdCanReadElems, setPhysMemAvail_simdCanWriteElems,
         setPhysMemAvail_simdElemEffects]
       rfl)

private theorem nonDitDataVals_setPhysMemAvail (s s' : State) (inst : Instr)
    (base : List Effect) (m1 m2 : Nat) :
    nonDitDataVals (s.setPhysMemAvail m1) (s'.setPhysMemAvail m2) inst base =
      nonDitDataVals s s' inst base := by
  cases inst <;> rfl

/-- `Arm64.stepEffects` is independent of `physMemAvail` on both pre- and post-states. -/
theorem stepEffects_setPhysMemAvail (prog : Program) (s s' : State) (m1 m2 : Nat) :
    stepEffects prog (s.setPhysMemAvail m1) (s'.setPhysMemAvail m2) = stepEffects prog s s' := by
  unfold stepEffects
  have hf : prog.fetchState (s.setPhysMemAvail m1) = prog.fetchState s := rfl
  have hpc : (s.setPhysMemAvail m1).pc = s.pc := rfl
  rw [hf, hpc]
  cases prog.fetchState s with
  | none => rfl
  | some inst =>
    dsimp only [instEffects]
    rw [instEffectsBase_setPhysMemAvail, nonDitDataVals_setPhysMemAvail]
    rfl

private theorem instEffects_setPhysMemAvail (s s' : State) (inst : Instr) (m1 m2 : Nat) :
    instEffects (s.setPhysMemAvail m1) (s'.setPhysMemAvail m2) inst = instEffects s s' inst := by
  dsimp only [instEffects]
  rw [instEffectsBase_setPhysMemAvail, nonDitDataVals_setPhysMemAvail]
  rfl

/-- `mtStepEffects` is independent of `shared.physMemAvail` on both pre- and post-states. -/
theorem mtStepEffects_setPhysMemAvail (prog : Program) (ms ms' : MtState) (tid : Tid)
    (m1 m2 : Nat) :
    mtStepEffects prog (ms.setPhysMemAvail m1) tid (ms'.setPhysMemAvail m2) =
      mtStepEffects prog ms tid ms' := by
  unfold mtStepEffects
  have hth1 : (ms.setPhysMemAvail m1).threads = ms.threads := rfl
  have hth2 : (ms'.setPhysMemAvail m2).threads = ms'.threads := rfl
  rw [hth1, hth2]
  cases ms.threads tid with
  | none => rfl
  | some ts =>
    dsimp only
    cases (ts.futexWait.isSome ||
        ((prog.threading == .multiThread) && ts.sigTrampolineDepth > 0 && ts.pc == KERNEL_RT_SIGRETURN_PC)) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfetch : prog.fetchState ((ms.setPhysMemAvail m1).toThreadSingle ts) =
          prog.fetchState (ms.toThreadSingle ts) := rfl
      have hge : (ms'.setPhysMemAvail m2).shared.groupExit = ms'.shared.groupExit := rfl
      have hst1 : ((ms.setPhysMemAvail m1).toThreadSingle ts).status = (ms.toThreadSingle ts).status := rfl
      have hdeliv : hasDeliverableSig (ms.setPhysMemAvail m1) ts = hasDeliverableSig ms ts := rfl
      cases ms'.threads tid with
      | none =>
        have htr : isDeliverSigTransition (ms.setPhysMemAvail m1) ts ts (ms'.setPhysMemAvail m2) =
            isDeliverSigTransition ms ts ts ms' := rfl
        dsimp only
        rw [hdeliv, htr]
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
        rw [hfetch]
        split
        · rw [hge, hst1]
          cases ms'.shared.groupExit with
          | some _ => exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms.toThreadSingle ts) m1 m1
          | none =>
            cases (ms.toThreadSingle ts).status with
            | Exited _ => rfl
            | Running | Halted | OutOfMemory | Exception _ | Signaled _ | Panicked =>
              exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms.toThreadSingle ts) m1 m1
        · exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms.toThreadSingle ts) m1 m1
      | some ts' =>
        have hst2 : ((ms'.setPhysMemAvail m2).toThreadSingle ts').status = (ms'.toThreadSingle ts').status := rfl
        have htr : isDeliverSigTransition (ms.setPhysMemAvail m1) ts ts' (ms'.setPhysMemAvail m2) =
            isDeliverSigTransition ms ts ts' ms' := rfl
        dsimp only
        rw [hdeliv, htr]
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
        rw [hfetch]
        split
        · rw [hge, hst2]
          cases ms'.shared.groupExit with
          | some _ => exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms'.toThreadSingle ts') m1 m2
          | none =>
            cases (ms'.toThreadSingle ts').status with
            | Exited _ => rfl
            | Running | Halted | OutOfMemory | Exception _ | Signaled _ | Panicked =>
              exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms'.toThreadSingle ts') m1 m2
        · exact stepEffects_setPhysMemAvail prog (ms.toThreadSingle ts) (ms'.toThreadSingle ts') m1 m2

/-! ## 3. Single-Threaded Instruction & Syscall Physical-Memory Shift Simulation -/

private def PhysMemInv (f : State → State) : Prop :=
  ∀ s n, f (s.setPhysMemAvail n) = (f s).setPhysMemAvail n

private def SvcSimRel (rel : Syscall.SyscallRel) : Prop :=
  ∀ s1 s1' m2, rel s1 s1' →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', rel (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', rel (s1.setPhysMemAvail m2) s2' ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))

private theorem setPhysMemAvail_idem (s : State) (m n : Nat) :
    (s.setPhysMemAvail m).setPhysMemAvail n = s.setPhysMemAvail n := rfl

private theorem setPhysMemAvail_self (s : State) :
    s.setPhysMemAvail s.physMemAvail = s := rfl

private theorem physMemInv_physMemAvail {f : State → State} (hf : PhysMemInv f) (s : State) :
    (f s).physMemAvail = s.physMemAvail := by
  have h := congrArg CpuState.physMemAvail (hf s s.physMemAvail)
  simpa [CpuState.setPhysMemAvail, CpuState.physMemAvail] using h

private theorem svcSimRel_of_physMemInv {f : State → State} (hf : PhysMemInv f) :
    SvcSimRel (SvcRel.ofFn f) := by
  intro s1 s1' m2 h
  rw [SvcRel.ofFn] at h
  subst h
  refine Or.inr ⟨f (s1.setPhysMemAvail m2), rfl, Or.inr ⟨m2, hf s1 m2, ?_, ?_⟩⟩
  · intro delta hdelta
    rw [physMemInv_physMemAvail hf s1, hdelta]
  · intro delta hdelta
    rw [physMemInv_physMemAvail hf s1, hdelta]

private theorem setPhysMemAvail_readReg64 (s : State) (n : Nat) (r : Reg) :
    (s.setPhysMemAvail n).readReg64 r = s.readReg64 r := rfl
private theorem setPhysMemAvail_readReg32 (s : State) (n : Nat) (r : Reg) :
    (s.setPhysMemAvail n).readReg32 r = s.readReg32 r := rfl
private theorem setPhysMemAvail_readReg (s : State) (n : Nat) (w : Width) (r : Reg) :
    (s.setPhysMemAvail n).readReg w r = s.readReg w r := rfl
private theorem setPhysMemAvail_readVReg128_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg128 = s.readVReg128 := rfl
private theorem setPhysMemAvail_readVReg64 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg64 i = s.readVReg64 i := rfl
private theorem setPhysMemAvail_readVReg32 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg32 i = s.readVReg32 i := rfl
private theorem setPhysMemAvail_readVReg16 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg16 i = s.readVReg16 i := rfl
private theorem setPhysMemAvail_getSigAction (s : State) (n : Nat) (sig : BitVec 32) :
    (s.setPhysMemAvail n).getSigAction sig = s.getSigAction sig := rfl
private theorem setPhysMemAvail_exclWillFail (s : State) (n : Nat) :
    (s.setPhysMemAvail n).exclWillFail = s.exclWillFail := rfl
private theorem setPhysMemAvail_checkRegSPAligned (s : State) (n : Nat) (r : Reg) :
    checkRegSPAligned (s.setPhysMemAvail n) r = checkRegSPAligned s r := rfl
private theorem setPhysMemAvail_checkAddrSPAligned (s : State) (n : Nat) (a : AddrMode) :
    checkAddrSPAligned (s.setPhysMemAvail n) a = checkAddrSPAligned s a := rfl
private theorem setPhysMemAvail_evalAddrMode (s : State) (n : Nat) (a : AddrMode) :
    evalAddrMode (s.setPhysMemAvail n) a = evalAddrMode s a := rfl
private theorem setPhysMemAvail_mem (s : State) (n : Nat) :
    (s.setPhysMemAvail n).mem = s.mem := rfl
private theorem setPhysMemAvail_fs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).fs = s.fs := rfl
private theorem setPhysMemAvail_pc (s : State) (n : Nat) :
    (s.setPhysMemAvail n).pc = s.pc := rfl
private theorem setPhysMemAvail_sp (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sp = s.sp := rfl
private theorem setPhysMemAvail_regs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).regs = s.regs := rfl
private theorem setPhysMemAvail_pstate (s : State) (n : Nat) :
    (s.setPhysMemAvail n).pstate = s.pstate := rfl
private theorem setPhysMemAvail_fpsr (s : State) (n : Nat) :
    (s.setPhysMemAvail n).fpsr = s.fpsr := rfl
private theorem setPhysMemAvail_fpcr (s : State) (n : Nat) :
    (s.setPhysMemAvail n).fpcr = s.fpcr := rfl
private theorem setPhysMemAvail_tbi0 (s : State) (n : Nat) :
    (s.setPhysMemAvail n).tbi0 = s.tbi0 := rfl
private theorem setPhysMemAvail_untagDataAddr (s : State) (n : Nat) (a : BitVec 64) :
    (s.setPhysMemAvail n).untagDataAddr a = s.untagDataAddr a := rfl
private theorem setPhysMemAvail_untagDataAddr_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).untagDataAddr = s.untagDataAddr := rfl
private theorem setPhysMemAvail_tpidrEl0 (s : State) (n : Nat) :
    (s.setPhysMemAvail n).tpidrEl0 = s.tpidrEl0 := rfl
private theorem setPhysMemAvail_brkStart (s : State) (n : Nat) :
    (s.setPhysMemAvail n).brkStart = s.brkStart := rfl
private theorem setPhysMemAvail_brk (s : State) (n : Nat) :
    (s.setPhysMemAvail n).brk = s.brk := rfl
private theorem setPhysMemAvail_trace (s : State) (n : Nat) :
    (s.setPhysMemAvail n).trace = s.trace := rfl
private theorem setPhysMemAvail_status (s : State) (n : Nat) :
    (s.setPhysMemAvail n).status = s.status := rfl
private theorem setPhysMemAvail_sigAltStack (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigAltStack = s.sigAltStack := rfl
private theorem setPhysMemAvail_sigMask (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigMask = s.sigMask := rfl
private theorem setPhysMemAvail_sigPending (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sigPending = s.sigPending := rfl
private theorem setPhysMemAvail_dit (s : State) (n : Nat) :
    (s.setPhysMemAvail n).dit = s.dit := rfl
private theorem setPhysMemAvail_writeReg64 (s : State) (n : Nat) (r : Reg) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeReg64 r v = (s.writeReg64 r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeReg32 (s : State) (n : Nat) (r : Reg) (v : BitVec 32) :
    (s.setPhysMemAvail n).writeReg32 r v = (s.writeReg32 r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeReg (s : State) (n : Nat) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeReg w r v = (s.writeReg w r v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg128 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 128) :
    (s.setPhysMemAvail n).writeVReg128 i v = (s.writeVReg128 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg64 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 64) :
    (s.setPhysMemAvail n).writeVReg64 i v = (s.writeVReg64 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg32 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 32) :
    (s.setPhysMemAvail n).writeVReg32 i v = (s.writeVReg32 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeVReg16 (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 16) :
    (s.setPhysMemAvail n).writeVReg16 i v = (s.writeVReg16 i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_advancePC (s : State) (n : Nat) :
    (s.setPhysMemAvail n).advancePC = s.advancePC.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setPC (s : State) (n : Nat) (pc : BitVec 64) :
    (s.setPhysMemAvail n).setPC pc = (s.setPC pc).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setPState (s : State) (n : Nat) (ps : PState) :
    (s.setPhysMemAvail n).setPState ps = (s.setPState ps).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setFpsr (s : State) (n : Nat) (f : BitVec 32) :
    (s.setPhysMemAvail n).setFpsr f = (s.setFpsr f).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_orFpsr (s : State) (n : Nat) (f : BitVec 32) :
    (s.setPhysMemAvail n).orFpsr f = (s.orFpsr f).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setFpcr (s : State) (n : Nat) (f : BitVec 32) :
    (s.setPhysMemAvail n).setFpcr f = (s.setFpcr f).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setMem (s : State) (n : Nat) (m : Memory) :
    (s.setPhysMemAvail n).setMem m = (s.setMem m).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_storeMem (s : State) (n : Nat) (m : Memory) :
    (s.setPhysMemAvail n).storeMem m = (s.storeMem m).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setExclMon (s : State) (n : Nat) (mon : Option ExclMonitor) :
    (s.setPhysMemAvail n).setExclMon mon = (s.setExclMon mon).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_clearExclMon (s : State) (n : Nat) :
    (s.setPhysMemAvail n).clearExclMon = s.clearExclMon.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_exclMon (s : State) (n : Nat) :
    (s.setPhysMemAvail n).exclMon = s.exclMon := rfl
private theorem setPhysMemAvail_zvaGranule (s : State) (n : Nat) :
    (s.setPhysMemAvail n).zvaGranule = s.zvaGranule := rfl
private theorem setPhysMemAvail_cacheLine (s : State) (n : Nat) :
    (s.setPhysMemAvail n).cacheLine = s.cacheLine := rfl
private theorem setPhysMemAvail_setStatus (s : State) (n : Nat) (st : ExecStatus) :
    (s.setPhysMemAvail n).setStatus st = (s.setStatus st).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setBrk (s : State) (n : Nat) (b : BitVec 64) :
    (s.setPhysMemAvail n).setBrk b = (s.setBrk b).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setFs (s : State) (n : Nat) (fs : FsState) :
    (s.setPhysMemAvail n).setFs fs = (s.setFs fs).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigAction (s : State) (n : Nat) (sig : BitVec 32) (act : SigAction) :
    (s.setPhysMemAvail n).setSigAction sig act = (s.setSigAction sig act).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigAltStack (s : State) (n : Nat) (sas : SigAltStack) :
    (s.setPhysMemAvail n).setSigAltStack sas = (s.setSigAltStack sas).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigMask (s : State) (n : Nat) (m : BitVec 64) :
    (s.setPhysMemAvail n).setSigMask m = (s.setSigMask m).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSigPending (s : State) (n : Nat) (p : BitVec 64) :
    (s.setPhysMemAvail n).setSigPending p = (s.setSigPending p).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setDit (s : State) (n : Nat) (d : Bool) :
    (s.setPhysMemAvail n).setDit d = (s.setDit d).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_stepExclOracle (s : State) (n : Nat) :
    (s.setPhysMemAvail n).stepExclOracle = s.stepExclOracle.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_appendTrace (s : State) (n : Nat) (evs : List TraceEvent) :
    (s.setPhysMemAvail n).appendTrace evs = (s.appendTrace evs).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_vregs (s : State) (n : Nat) :
    (s.setPhysMemAvail n).vregs = s.vregs := rfl
private theorem setPhysMemAvail_exclFails (s : State) (n : Nat) :
    (s.setPhysMemAvail n).exclFails = s.exclFails := rfl
private theorem setPhysMemAvail_spAligned (s : State) (n : Nat) :
    (s.setPhysMemAvail n).spAligned = s.spAligned := rfl
private theorem setPhysMemAvail_readVReg128 (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readVReg128 i = s.readVReg128 i := rfl
private theorem setPhysMemAvail_readReg64_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg64 = s.readReg64 := rfl
private theorem setPhysMemAvail_readReg32_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg32 = s.readReg32 := rfl
private theorem setPhysMemAvail_readReg_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readReg = s.readReg := rfl
private theorem setPhysMemAvail_readVReg64_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg64 = s.readVReg64 := rfl
private theorem setPhysMemAvail_readVReg32_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg32 = s.readVReg32 := rfl
private theorem setPhysMemAvail_readVReg16_fn (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readVReg16 = s.readVReg16 := rfl
private theorem setPhysMemAvail_checkRegSPAligned_fn (s : State) (n : Nat) :
    checkRegSPAligned (s.setPhysMemAvail n) = checkRegSPAligned s := rfl
private theorem setPhysMemAvail_setPhysMemAvail (s : State) (m n : Nat) :
    (s.setPhysMemAvail m).setPhysMemAvail n = s.setPhysMemAvail n := rfl
private theorem ite_eq_cond {α : Sort _} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl
private theorem cond_setPhysMemAvail (b : Bool) (t e : State) (n : Nat) :
    (cond b t e).setPhysMemAvail n = cond b (t.setPhysMemAvail n) (e.setPhysMemAvail n) := by
  cases b <;> rfl
private theorem cond_writeReg (b : Bool) (t e : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (cond b t e).writeReg w r v = cond b (t.writeReg w r v) (e.writeReg w r v) := by
  cases b <;> rfl
private theorem cond_advancePC (b : Bool) (t e : State) :
    (cond b t e).advancePC = cond b t.advancePC e.advancePC := by
  cases b <;> rfl
private theorem ite_setPhysMemAvail {c : Prop} [Decidable c] (a b : State) (n : Nat) :
    (if c then a else b).setPhysMemAvail n =
      if c then a.setPhysMemAvail n else b.setPhysMemAvail n := by
  split <;> rfl
private theorem setPhysMemAvail_cpu (s : State) (n : Nat) :
    (s.setPhysMemAvail n).cpu = s.cpu := rfl
private theorem setPhysMemAvail_sve (s : State) (n : Nat) :
    (s.setPhysMemAvail n).sve = s.sve := rfl
private theorem setPhysMemAvail_readZReg (s : State) (n : Nat) (i : BitVec 5) :
    (s.setPhysMemAvail n).readZReg i = s.readZReg i := rfl
private theorem setPhysMemAvail_readPReg (s : State) (n : Nat) (i : BitVec 4) :
    (s.setPhysMemAvail n).readPReg i = s.readPReg i := rfl
private theorem setPhysMemAvail_readFfr (s : State) (n : Nat) :
    (s.setPhysMemAvail n).readFfr = s.readFfr := rfl
private theorem setPhysMemAvail_writeZReg (s : State) (n : Nat) (i : BitVec 5) (v : BitVec 2048) :
    (s.setPhysMemAvail n).writeZReg i v = (s.writeZReg i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writePReg (s : State) (n : Nat) (i : BitVec 4) (v : BitVec 256) :
    (s.setPhysMemAvail n).writePReg i v = (s.writePReg i v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_writeFfr (s : State) (n : Nat) (v : BitVec 256) :
    (s.setPhysMemAvail n).writeFfr v = (s.writeFfr v).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_setSve (s : State) (n : Nat) (sve : SveState) :
    (s.setPhysMemAvail n).setSve sve = (s.setSve sve).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_icache (s : State) (n : Nat) :
    (s.setPhysMemAvail n).icache = s.icache := rfl
private theorem setPhysMemAvail_dsbIcache (s : State) (n : Nat) :
    (s.setPhysMemAvail n).dsbIcache = s.dsbIcache.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_isbIcache (s : State) (n : Nat) :
    (s.setPhysMemAvail n).isbIcache = s.isbIcache.setPhysMemAvail n := rfl
private theorem setPhysMemAvail_dcCvauLine (s : State) (n : Nat) (ea : BitVec 64) :
    (s.setPhysMemAvail n).dcCvauLine ea = (s.dcCvauLine ea).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_icIvauLine (s : State) (n : Nat) (ea : BitVec 64) :
    (s.setPhysMemAvail n).icIvauLine ea = (s.icIvauLine ea).setPhysMemAvail n := rfl
private theorem setPhysMemAvail_mk (regs : RegFile) (vregs : VRegFile) (sp pc : BitVec 64)
    (pstate : PState) (mem : Memory) (tpidrEl0 : BitVec 64) (fpsr fpcr : BitVec 32)
    (tbi0 dit : Bool) (exclFails : List Bool) (exclMon : Option ExclMonitor)
    (cpu : CpuProfile) (sve : SveState) (icache : BitVec 64 → ICacheState)
    (status : ExecStatus) (s : State) (n : Nat) :
    (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon
      cpu sve icache status (s.setPhysMemAvail n).os) =
    (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon
      cpu sve icache status s.os).setPhysMemAvail n := rfl

private theorem simdLoadRegsUntag_setPhysMemAvail (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) (n : Nat),
      simdLoadRegsUntag untag sz m k vt ea (s.setPhysMemAvail n) =
        (simdLoadRegsUntag untag sz m k vt ea s).setPhysMemAvail n
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, s, n => by
    unfold simdLoadRegsUntag
    rw [setPhysMemAvail_writeVReg128]
    exact simdLoadRegsUntag_setPhysMemAvail untag sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _ n

private theorem setPhysMemAvail_simdCanReadElems_fn (s : State) (n : Nat) :
    simdCanReadElems (s.setPhysMemAvail n) = simdCanReadElems s := by
  funext rawEa elemBytes k; exact setPhysMemAvail_simdCanReadElems s n elemBytes k rawEa

private theorem setPhysMemAvail_simdCanWriteElems_fn (s : State) (n : Nat) :
    simdCanWriteElems (s.setPhysMemAvail n) = simdCanWriteElems s := by
  funext rawEa elemBytes k; exact setPhysMemAvail_simdCanWriteElems s n elemBytes k rawEa

private def srSetPhys (r : AsmCore.SyscallResult) (n : Nat) : AsmCore.SyscallResult :=
  { r with os := r.os.setPhysMemAvail n }

private theorem setPhysMemAvail_os (s : State) (n : Nat) : (s.setPhysMemAvail n).os = s.os.setPhysMemAvail n := rfl
private theorem osSetPhys_fs (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).fs = os.fs := rfl
private theorem osSetPhys_physMemAvail (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).physMemAvail = n := rfl
private theorem osSetPhys_brk (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).brk = os.brk := rfl
private theorem osSetPhys_brkStart (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).brkStart = os.brkStart := rfl
private theorem osSetPhys_sigMask (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigMask = os.sigMask := rfl
private theorem osSetPhys_sigPending (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigPending = os.sigPending := rfl
private theorem osSetPhys_sigAltStack (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).sigAltStack = os.sigAltStack := rfl
private theorem osSetPhys_rlimits (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).rlimits = os.rlimits := rfl
private theorem osSetPhys_totalVm (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).totalVm = os.totalVm := rfl
private theorem osSetPhys_dataVm (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).dataVm = os.dataVm := rfl
private theorem osSetPhys_dataSegBytes (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).dataSegBytes = os.dataSegBytes := rfl
private theorem osSetPhys_isStackByte (os : LinuxOsState) (n : Nat) : (os.setPhysMemAvail n).isStackByte = os.isStackByte := rfl
private theorem osSetPhys_touchesUnfaultedStack (os : LinuxOsState) (n : Nat) (m : Memory) (b : BitVec 64) (l : Nat) :
    (os.setPhysMemAvail n).touchesUnfaultedStack m b l = os.touchesUnfaultedStack m b l := rfl
private theorem osSetPhys_rlimitAsExceeded (os : LinuxOsState) (n add : Nat) :
    (os.setPhysMemAvail n).rlimitAsExceeded add = os.rlimitAsExceeded add := rfl
private theorem osSetPhys_rlimitDataExceeded (os : LinuxOsState) (n add : Nat) :
    (os.setPhysMemAvail n).rlimitDataExceeded add = os.rlimitDataExceeded add := rfl
private theorem osSetPhys_checkBrkDataRlimit (os : LinuxOsState) (n : Nat) (a : BitVec 64) :
    (os.setPhysMemAvail n).checkBrkDataRlimit a = os.checkBrkDataRlimit a := rfl
private theorem osSetPhys_getSigAction (os : LinuxOsState) (n : Nat) (sig : BitVec 32) :
    (os.setPhysMemAvail n).getSigAction sig = os.getSigAction sig := rfl
private theorem osSetPhys_setFs (os : LinuxOsState) (n : Nat) (fs' : FsState) :
    (os.setPhysMemAvail n).setFs fs' = (os.setFs fs').setPhysMemAvail n := rfl
private theorem osSetPhys_appendTrace (os : LinuxOsState) (n : Nat) (evs : List TraceEvent) :
    (os.setPhysMemAvail n).appendTrace evs = (os.appendTrace evs).setPhysMemAvail n := rfl
private theorem osSetPhys_fsizeExceededResult (mem : Memory) (os : LinuxOsState) (n : Nat) :
    AsmCore.fsizeExceededResult mem (os.setPhysMemAvail n) =
      srSetPhys (AsmCore.fsizeExceededResult mem os) n := by
  unfold AsmCore.fsizeExceededResult
  dsimp only [LinuxOsState.setPhysMemAvail, LinuxOsState.getSigAction]
  split
  · rfl
  · split <;> rfl

private theorem applySyscallResult_srSetPhys (s : State) (r : AsmCore.SyscallResult) (n : Nat) :
    applySyscallResult (s.setPhysMemAvail n) (srSetPhys r n) =
      (applySyscallResult s r).setPhysMemAvail n := by
  cases r.status <;> rfl

private theorem physMemInv_of_os
    {f : AsmCore.SyscallAbi → AsmCore.SyscallArgs → Memory → LinuxOsState → AsmCore.SyscallResult}
    (hf : ∀ args mem os n,
      f arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (f arm64Abi args mem os) n) :
    PhysMemInv (fun s => applySyscallResult s (f arm64Abi (arm64Args s) s.mem s.os)) := by
  intro s n
  have hargs : arm64Args (s.setPhysMemAvail n) = arm64Args s := rfl
  change applySyscallResult (s.setPhysMemAvail n)
      (f arm64Abi (arm64Args (s.setPhysMemAvail n)) s.mem (s.os.setPhysMemAvail n)) = _
  rw [hargs, hf, applySyscallResult_srSetPhys]

private theorem eq_of_ite_sr {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : AsmCore.SyscallResult} {n : Nat}
    (ht : a1 = srSetPhys a2 n) (hf : b1 = srSetPhys b2 n) :
    (if c then a1 else b1) = srSetPhys (if c then a2 else b2) n := by
  cases inst <;> assumption

private theorem applyOpenVerdict_os_setPhysMemAvail (mem : Memory) (os : LinuxOsState) (n : Nat)
    (v : OpenVerdict) :
    AsmCore.applyOpenVerdict mem (os.setPhysMemAvail n) v =
      srSetPhys (AsmCore.applyOpenVerdict mem os v) n := by
  cases v with
  | opened _ _ ch => cases ch <;> rfl
  | errno _ => rfl
  | trap _ => rfl

private theorem eq_of_ite_physMem {c : Prop} [inst : Decidable c] {a1 b1 a2 b2 : State} {n : Nat}
    (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    (if c then a1 else b1) = (if c then a2 else b2).setPhysMemAvail n := by
  cases inst
  · exact hf
  · exact ht

private theorem eq_of_ite_writeReg_adv_physMem {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r : Reg} {v1 v2 : BitVec 64} {n : Nat}
    (hv : v1 = v2) (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    ((if c then a1 else b1).writeReg w r v1).advancePC =
      ((if c then a2 else b2).writeReg w r v2).advancePC.setPhysMemAvail n := by
  subst hv
  cases inst
  · change (b1.writeReg w r v1).advancePC = (b2.writeReg w r v1).advancePC.setPhysMemAvail n
    rw [hf]; rfl
  · change (a1.writeReg w r v1).advancePC = (a2.writeReg w r v1).advancePC.setPhysMemAvail n
    rw [ht]; rfl

private theorem eq_of_ite_writeReg2_adv_physMem {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r1 r2 : Reg} {u1 u2 v1 v2 : BitVec 64} {n : Nat}
    (hu : u1 = u2) (hv : v1 = v2)
    (ht : a1 = a2.setPhysMemAvail n) (hf : b1 = b2.setPhysMemAvail n) :
    (((if c then a1 else b1).writeReg w r1 u1).writeReg w r2 v1).advancePC =
      (((if c then a2 else b2).writeReg w r1 u2).writeReg w r2 v2).advancePC.setPhysMemAvail n := by
  subst hu; subst hv
  cases inst
  · change ((b1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      ((b2.writeReg w r1 u1).writeReg w r2 v1).advancePC.setPhysMemAvail n
    rw [hf]; rfl
  · change ((a1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      ((a2.writeReg w r1 u1).writeReg w r2 v1).advancePC.setPhysMemAvail n
    rw [ht]; rfl

private theorem readIovecs_os_setPhysMemAvail (mem : Memory) (os : LinuxOsState) (n : Nat) :
    ∀ (k : Nat) (vec : BitVec 64),
      AsmCore.readIovecs mem (os.setPhysMemAvail n) vec k =
        match AsmCore.readIovecs mem os vec k with
        | .ok segs => .ok segs
        | .error e => .error (srSetPhys e n)
  | 0, _ => rfl
  | k + 1, vec => by
    unfold AsmCore.readIovecs
    cases !mem.allPerm (·.r) vec 16
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases !mem.canRead vec 16
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (mem.read64 (vec + 8#64)).slt 0#64
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [readIovecs_os_setPhysMemAvail mem os n k (vec + 16#64)]
          cases AsmCore.readIovecs mem os (vec + 16#64) k <;> rfl
        · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

private theorem execIovLoop_os_setPhysMemAvail
    {step : AsmCore.SyscallHandler}
    (hstep : ∀ args mem os n,
      step arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (step arm64Abi args mem os) n)
    (args : AsmCore.SyscallArgs) (n : Nat) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat),
      AsmCore.execIovLoop step arm64Abi args mem (os.setPhysMemAvail n) acc segs =
        srSetPhys (AsmCore.execIovLoop step arm64Abi args mem os acc segs) n
  | [], _, _, _ => rfl
  | (base, len) :: rest, mem, os, acc => by
    unfold AsmCore.execIovLoop
    rw [hstep]
    generalize step arm64Abi { args with a1 := base, a2 := len } mem os = r
    cases r with
    | mk m o st rt wr ap =>
      cases st
      · dsimp only [srSetPhys]
        cases rt.slt 0#64
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact eq_of_ite_sr rfl (execIovLoop_os_setPhysMemAvail hstep args n rest m o _)
        · simp only [↓reduceIte]
          exact eq_of_ite_sr rfl rfl
      all_goals rfl
    all_goals rfl

private theorem applySimdResult_setPhysMemAvail (s : State) (n : Nat)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    applySimdResult (s.setPhysMemAvail n) rd r = (applySimdResult s rd r).setPhysMemAvail n := by
  cases r <;> rfl

private theorem applySimdSatResult_setPhysMemAvail (s : State) (n : Nat)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    applySimdSatResult (s.setPhysMemAvail n) rd r f =
      (applySimdSatResult s rd r f).setPhysMemAvail n := by
  cases r <;> cases f <;> rfl

private theorem physMemInv_execAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) :
    PhysMemInv (execAddSubImm w op rd rn imm12 shift12) := by
  intro s n; dsimp only [execAddSubImm]; repeat rw [setPhysMemAvail_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) :
    PhysMemInv (execAddSubExt w op rd rn rm ext amount) := by
  intro s n; dsimp only [execAddSubExt]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_readReg64]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    PhysMemInv (execAddSubShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execAddSubShift]; repeat rw [setPhysMemAvail_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem physMemInv_execAddSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Reg) :
    PhysMemInv (execAddSubCarry w op rd rn rm) := by
  intro s n; dsimp only [execAddSubCarry]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> rfl

private theorem physMemInv_execLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) : PhysMemInv (execLogicalImm w op rd rn mask) := by
  intro s n; dsimp only [execLogicalImm]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> rfl

private theorem physMemInv_execLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    PhysMemInv (execLogicalShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execLogicalShift]
  repeat rw [setPhysMemAvail_readReg]
  repeat rw [setPhysMemAvail_pstate]
  cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> rfl

private theorem physMemInv_execCondCompare (w : Width) (isSub isImm : Bool)
    (rn : Reg) (rhs : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) :
    PhysMemInv (execCondCompare w isSub isImm rn rhs rm nzcv cond) := by
  intro s n; dsimp only [execCondCompare]
  repeat rw [setPhysMemAvail_pstate]
  repeat rw [setPhysMemAvail_readReg]
  apply eq_of_ite_physMem
  · cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> rfl
  · rfl

private theorem physMemInv_execLdr (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) : PhysMemInv (execLdr w sz signed rt addr) := by
  intro s n
  dsimp only [execLdr]
  rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) :
    PhysMemInv (execStr sz rt addr) := by
  intro s n
  dsimp only [execStr]
  rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_storeMem, setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_storeMem, setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) :
    PhysMemInv (execLdp w signed rt1 rt2 addr) := by
  intro s n
  dsimp only [execLdp]
  rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_execStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) :
    PhysMemInv (execStp w rt1 rt2 addr) := by
  intro s n
  dsimp only [execStp]
  rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_storeMem, setPhysMemAvail_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
      setPhysMemAvail_mem, setPhysMemAvail_readReg64, setPhysMemAvail_setStatus,
      setPhysMemAvail_storeMem, setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]

private theorem physMemInv_ldarStlr (sz : MemWidth) (isLoad : Bool) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldarStlr sz isLoad rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_storeMem, setPhysMemAvail_advancePC]

private theorem physMemInv_ldxr (sz : MemWidth) (acq : Bool) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldxr sz acq rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_setExclMon, setPhysMemAvail_advancePC]

private theorem physMemInv_stxr (sz : MemWidth) (rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.stxr sz rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem, setPhysMemAvail_exclMon]
  cases s.exclMon <;> (
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_exclWillFail, setPhysMemAvail_stepExclOracle,
      setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_storeMem, setPhysMemAvail_clearExclMon, setPhysMemAvail_advancePC])

private theorem physMemInv_ldxp (sz : MemWidth) (acq : Bool) (rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.ldxp sz acq rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_setExclMon, setPhysMemAvail_advancePC]

private theorem physMemInv_stxp (sz : MemWidth) (rel : Bool) (rs rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.stxp sz rel rs rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem, setPhysMemAvail_exclMon]
  cases s.exclMon <;> (
    simp only [ite_eq_cond]
    simp only [cond_setPhysMemAvail, setPhysMemAvail_exclWillFail, setPhysMemAvail_stepExclOracle,
      setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
      setPhysMemAvail_storeMem, setPhysMemAvail_clearExclMon, setPhysMemAvail_advancePC])

private theorem physMemInv_cas (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.cas sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, cond_writeReg, cond_advancePC, setPhysMemAvail_cpu,
    setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_clearExclMon,
    setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_casp (sz : MemWidth) (acq rel : Bool) (rs rs2 rn rt rt2 : Reg) :
    PhysMemInv (execInstPure (.casp sz acq rel rs rs2 rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn, setPhysMemAvail_readReg_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, cond_writeReg, cond_advancePC, setPhysMemAvail_cpu,
    setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_clearExclMon,
    setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_atomicRmw (op : AtomicOp) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    PhysMemInv (execInstPure (.atomicRmw op sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_cpu, setPhysMemAvail_setStatus,
    setPhysMemAvail_storeMem, setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_ldapr (sz : MemWidth) (rn rt : Reg) :
    PhysMemInv (execInstPure (.ldapr sz rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_cpu, setPhysMemAvail_setStatus, setPhysMemAvail_writeReg,
    setPhysMemAvail_advancePC]

private theorem physMemInv_ldapurStlur (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg) (offset : BitVec 64) :
    PhysMemInv (execInstPure (.ldapurStlur sz opc rn rt offset)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail, setPhysMemAvail_cpu, setPhysMemAvail_setStatus, 
    setPhysMemAvail_storeMem, setPhysMemAvail_writeReg, setPhysMemAvail_advancePC]

private theorem physMemInv_simdLdSt1Single (isLoad q postIdx : Bool) (rm : VReg)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    PhysMemInv (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  simp only [ite_eq_cond]
  simp only [cond_setPhysMemAvail,
    setPhysMemAvail_regs, setPhysMemAvail_vregs, setPhysMemAvail_sp, setPhysMemAvail_pc,
    setPhysMemAvail_pstate, setPhysMemAvail_tpidrEl0, setPhysMemAvail_fpsr,
    setPhysMemAvail_fpcr, setPhysMemAvail_tbi0,
    setPhysMemAvail_dit, setPhysMemAvail_exclFails, setPhysMemAvail_exclMon,
    setPhysMemAvail_cpu, setPhysMemAvail_sve, setPhysMemAvail_icache,
    setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128, setPhysMemAvail_writeReg64,
    setPhysMemAvail_storeMem, setPhysMemAvail_advancePC, setPhysMemAvail_mk]

private theorem physMemInv_postIdx_finish (n : Nat) (postIdx : Bool)
    (rn : Reg) (eaInc : BitVec 64) {s1 s1' : State} (h1 : s1' = s1.setPhysMemAvail n) :
    (if postIdx then (s1'.writeReg64 rn eaInc).advancePC else s1'.advancePC) =
    (if postIdx then (s1.writeReg64 rn eaInc).advancePC else s1.advancePC).setPhysMemAvail n := by
  subst h1; cases postIdx <;> rfl

private theorem physMemInv_simdLdStSingle (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg)
    (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    PhysMemInv (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem,
    setPhysMemAvail_simdCanReadElems_fn, setPhysMemAvail_simdCanWriteElems_fn]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  dsimp only
  apply eq_of_ite_physMem
  · apply eq_of_ite_physMem; · rfl
    refine physMemInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setPhysMemAvail_writeVReg128]
  · apply eq_of_ite_physMem; · rfl
    exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_storeMem _ _ _)

private theorem physMemInv_simdLdStMulti (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg) :
    PhysMemInv (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_readVReg128_fn, setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem,
    setPhysMemAvail_simdCanReadElems_fn, setPhysMemAvail_simdCanWriteElems_fn]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  dsimp only
  apply eq_of_ite_physMem
  · apply eq_of_ite_physMem; · rfl
    refine physMemInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setPhysMemAvail_writeVReg128]
  · apply eq_of_ite_physMem; · rfl
    exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_storeMem _ _ _)

private theorem physMemInv_simdLd1r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd1r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _ (setPhysMemAvail_writeVReg128 _ _ _ _)

private theorem setPhysMemAvail_writeVReg128_2 (s : State) (n : Nat)
    (i1 i2 : VReg) (v1 v2 : BitVec 128) :
    ((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2 =
      ((s.writeVReg128 i1 v1).writeVReg128 i2 v2).setPhysMemAvail n := rfl

private theorem setPhysMemAvail_writeVReg128_3 (s : State) (n : Nat)
    (i1 i2 i3 : VReg) (v1 v2 v3 : BitVec 128) :
    (((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3 =
      (((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).setPhysMemAvail n := rfl

private theorem setPhysMemAvail_writeVReg128_4 (s : State) (n : Nat)
    (i1 i2 i3 i4 : VReg) (v1 v2 v3 v4 : BitVec 128) :
    ((((s.setPhysMemAvail n).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4 =
      ((((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4).setPhysMemAvail n := rfl

private theorem physMemInv_simdLd2r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd2r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem, setPhysMemAvail_simdCanReadElems_fn]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_2 s n _ _ _ _)

private theorem physMemInv_simdLd3r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd3r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem, setPhysMemAvail_simdCanReadElems_fn]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_3 s n _ _ _ _ _ _)

private theorem physMemInv_simdLd4r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : PhysMemInv (execInstPure (.simdLd4r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setPhysMemAvail_checkRegSPAligned_fn, setPhysMemAvail_readReg64_fn,
    setPhysMemAvail_untagDataAddr_fn, setPhysMemAvail_mem, setPhysMemAvail_simdCanReadElems_fn]
  apply eq_of_ite_physMem; · rfl
  apply eq_of_ite_physMem; · rfl
  exact physMemInv_postIdx_finish n postIdx rn _
    (setPhysMemAvail_writeVReg128_4 s n _ _ _ _ _ _ _ _)

private theorem physMemInv_simdThreeSame (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) :
    PhysMemInv (execInstPure (.simdThreeSame q u size rm opcode rn rd)) := by
  intro s n
  dsimp only [execInstPure]
  rw [setPhysMemAvail_readVReg128_fn]
  apply eq_of_ite_physMem
  · rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
      first | rfl | exact applySimdSatResult_setPhysMemAvail s n rd _ _ | omega
  · repeat (first | apply eq_of_ite_physMem | rw [applySimdSatResult_setPhysMemAvail] | rfl)

private theorem sve_ite_congr_eq {α : Sort _} {c : Prop} [inst : Decidable c] {a1 a2 b1 b2 : α}
    (ha : a1 = a2) (hb : b1 = b2) : (if c then a1 else b1) = (if c then a2 else b2) := by
  cases inst <;> assumption

private theorem sve_ite_opt_map {α β : Type _} {c : Prop} [inst : Decidable c] (f : α → β)
    {a1 b1 : Option β} {a2 b2 : Option α}
    (ha : a1 = a2.map f) (hb : b1 = b2.map f) :
    (if c then a1 else b1) = (if c then a2 else b2).map f := by
  cases inst <;> assumption

private theorem setPhysMemAvail_execLd1Normal_go (es msz : SveElemSize) (signed : Bool)
    (s : State) (n : Nat) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 2048),
      Sve.execLd1Normal.go es msz signed (s.setPhysMemAvail n) pgVal step rem e curAddr acc =
        Sve.execLd1Normal.go es msz signed s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1Normal.go; dsimp only
    simp only [setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLd1Normal_go ..))
      (setPhysMemAvail_execLd1Normal_go ..)

private theorem setPhysMemAvail_execLd1Normal (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1Normal es msz signed pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1Normal es msz signed pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLd1Normal]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_execLd1Normal_go]
  cases Sve.execLd1Normal.go es msz signed s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr 0#2048 <;> rfl

private theorem setPhysMemAvail_execLd1 (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1 kind es msz signed pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1 kind es msz signed pg zt addr s).setPhysMemAvail n := by
  cases kind with
  | normal | nonTemporal => exact setPhysMemAvail_execLd1Normal ..
  | firstFault | nonFault => rfl

private theorem setPhysMemAvail_execSt1_go (es msz : SveElemSize)
    (s : State) (n : Nat) (pgVal : BitVec 256) (srcVal : BitVec 2048) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execSt1.go es msz (s.setPhysMemAvail n) pgVal srcVal step rem e curAddr curMem =
        Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr curMem
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, curMem => by
    unfold Sve.execSt1.go; dsimp only
    simp only [setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execSt1_go ..))
      (setPhysMemAvail_execSt1_go ..)

private theorem setPhysMemAvail_execSt1 (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execSt1 es msz pg zt addr (s.setPhysMemAvail n) =
      (Sve.execSt1 es msz pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execSt1]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg,
    setPhysMemAvail_mem, setPhysMemAvail_execSt1_go]
  cases Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem setPhysMemAvail_execLd1rq_goQuad (es : SveElemSize) (s : State) (n : Nat)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 128),
      Sve.execLd1rq.goQuad es (s.setPhysMemAvail n) pgVal step rem e curAddr acc =
        Sve.execLd1rq.goQuad es s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1rq.goQuad; dsimp only
    simp only [setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLd1rq_goQuad ..))
      (setPhysMemAvail_execLd1rq_goQuad ..)

private theorem setPhysMemAvail_execLd1rq (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLd1rq es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLd1rq es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLd1rq]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_execLd1rq_goQuad]
  cases Sve.execLd1rq.goQuad es s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (16 / es.bytes) 0 addr 0#128 <;> rfl

private theorem setPhysMemAvail_execLdN_goLane (nreg : Nat) (es : SveElemSize) (addr : BitVec 64)
    (s : State) (n : Nat) (pgVal : BitVec 256) (r : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execLdN.goLane nreg es addr (s.setPhysMemAvail n) pgVal r rem e acc =
        Sve.execLdN.goLane nreg es addr s pgVal r rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execLdN.goLane; dsimp only
    simp only [setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execLdN_goLane ..))
      (setPhysMemAvail_execLdN_goLane ..)

private theorem setPhysMemAvail_execLdN_goRegs (zt : BitVec 5)
    (loadOneReg : Nat → Option (BitVec 2048)) (n : Nat) :
    ∀ (rem r : Nat) (cur : State),
      Sve.execLdN.goRegs zt loadOneReg rem r (cur.setPhysMemAvail n) =
        (Sve.execLdN.goRegs zt loadOneReg rem r cur).map (·.setPhysMemAvail n)
  | 0, _, _ => rfl
  | k + 1, r, cur => by
    unfold Sve.execLdN.goRegs
    cases loadOneReg r with
    | none => rfl
    | some zVal =>
      exact setPhysMemAvail_execLdN_goRegs zt loadOneReg n k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal)

private theorem setPhysMemAvail_execLdN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execLdN nreg es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execLdN nreg es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execLdN]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg]
  have hload : (fun r => Sve.execLdN.goLane nreg es addr (s.setPhysMemAvail n) (s.readPReg (pg.zeroExtend 4)) r
        (es.lanes s.sve.vlBytes) 0 0#2048) =
      (fun r => Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r
        (es.lanes s.sve.vlBytes) 0 0#2048) := by
    funext r; exact setPhysMemAvail_execLdN_goLane ..
  rw [hload, setPhysMemAvail_execLdN_goRegs]
  cases Sve.execLdN.goRegs zt _ nreg 0 s <;> rfl

private theorem setPhysMemAvail_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State) (n : Nat)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goReg es zt (s.setPhysMemAvail n) pgVal step remR r e curAddr curMem =
        Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem
  | 0, _, _, _, _ => rfl
  | k + 1, r, e, curAddr, curMem => by
    unfold Sve.execStN.goReg; dsimp only
    simp only [setPhysMemAvail_readZReg, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq (sve_ite_congr_eq rfl (setPhysMemAvail_execStN_goReg ..))
      (setPhysMemAvail_execStN_goReg ..)

private theorem setPhysMemAvail_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (n : Nat) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goLane nreg es zt (s.setPhysMemAvail n) pgVal step remE e curAddr curMem =
        Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, curMem => by
    unfold Sve.execStN.goLane
    rw [setPhysMemAvail_execStN_goReg]
    cases Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rfl
    | some p => exact setPhysMemAvail_execStN_goLane nreg es zt s n pgVal step k (e + 1) p.2 p.1

private theorem setPhysMemAvail_execStN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : Nat) :
    Sve.execStN nreg es pg zt addr (s.setPhysMemAvail n) =
      (Sve.execStN nreg es pg zt addr s).setPhysMemAvail n := by
  dsimp only [Sve.execStN]
  simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_mem,
    setPhysMemAvail_execStN_goLane]
  cases Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem setPhysMemAvail_goGatherSV (s : State) (n : Nat)
    (msz : SveElemSize) (signed offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherSV (s.setPhysMemAvail n) msz signed offSigned offIs64
          es pgVal base zmVal scale rem e acc =
        Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64
          es pgVal base zmVal scale rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherSV; dsimp only
    simp only [setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goGatherSV ..))
      (setPhysMemAvail_goGatherSV ..)

private theorem setPhysMemAvail_goGatherVI (s : State) (n : Nat)
    (is64 : Bool) (msz : SveElemSize) (signed : Bool)
    (es : SveElemSize) (pgVal : BitVec 256)
    (znVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherVI (s.setPhysMemAvail n) is64 msz signed
          es pgVal znVal immOff rem e acc =
        Sve.execMemOrCtrl?.goGatherVI s is64 msz signed
          es pgVal znVal immOff rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherVI; dsimp only
    simp only [setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goGatherVI ..))
      (setPhysMemAvail_goGatherVI ..)

private theorem setPhysMemAvail_goScatterSV (s : State) (n : Nat)
    (msz : SveElemSize) (offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (m : Memory),
      Sve.execMemOrCtrl?.goScatterSV (s.setPhysMemAvail n) msz offSigned offIs64
          es pgVal base zmVal ztVal scale rem e m =
        Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64
          es pgVal base zmVal ztVal scale rem e m
  | 0, _, _ => rfl
  | k + 1, e, m => by
    unfold Sve.execMemOrCtrl?.goScatterSV; dsimp only
    simp only [setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goScatterSV ..))
      (setPhysMemAvail_goScatterSV ..)

private theorem setPhysMemAvail_goScatterVI (s : State) (n : Nat)
    (is64 : Bool) (msz : SveElemSize)
    (es : SveElemSize) (pgVal : BitVec 256)
    (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (m : Memory),
      Sve.execMemOrCtrl?.goScatterVI (s.setPhysMemAvail n) is64 msz
          es pgVal znVal ztVal immOff rem e m =
        Sve.execMemOrCtrl?.goScatterVI s is64 msz
          es pgVal znVal ztVal immOff rem e m
  | 0, _, _ => rfl
  | k + 1, e, m => by
    unfold Sve.execMemOrCtrl?.goScatterVI; dsimp only
    simp only [setPhysMemAvail_untagDataAddr]
    exact sve_ite_congr_eq
      (sve_ite_congr_eq rfl (setPhysMemAvail_goScatterVI ..))
      (setPhysMemAvail_goScatterVI ..)

private theorem setPhysMemAvail_execMemOrCtrl? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execMemOrCtrl? op (s.setPhysMemAvail n) =
      (Sve.execMemOrCtrl? op s).map (·.setPhysMemAvail n) := by
  cases op with
  | ld1Imm kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases kind with
    | firstFault | nonFault => rfl
    | normal | nonTemporal =>
      simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
      exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1 ..))
  | ld1Reg kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases kind with
    | firstFault | nonFault => rfl
    | normal | nonTemporal =>
      simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
      exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1 ..))
  | st1Imm _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execSt1 ..))
  | st1Reg _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execSt1 ..))
  | ld1rqImm _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1rq ..))
  | ld1rqReg _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLd1rq ..))
  | ldNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLdN ..))
  | ldNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execLdN ..))
  | stNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execStN ..))
  | stNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_readReg64]
    exact sve_ite_opt_map _ rfl (congrArg some (setPhysMemAvail_execStN ..))
  | ld1GatherScalarVec _ _ _ firstFault _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setPhysMemAvail_spAligned, setPhysMemAvail_sve,
        setPhysMemAvail_readReg64, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg,
        setPhysMemAvail_goGatherSV]
      refine sve_ite_opt_map _ rfl ?_
      cases Sve.execMemOrCtrl?.goGatherSV s _ _ _ _ _ _ _ _ _ _ _ _ <;> rfl
  | ld1GatherVecImm _ _ _ firstFault _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setPhysMemAvail_sve, setPhysMemAvail_readPReg,
        setPhysMemAvail_readZReg, setPhysMemAvail_goGatherVI]
      cases Sve.execMemOrCtrl?.goGatherVI s _ _ _ _ _ _ _ _ _ _ <;> rfl
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_readReg64,
      setPhysMemAvail_readPReg, setPhysMemAvail_readZReg, setPhysMemAvail_mem,
      setPhysMemAvail_goScatterSV]
    refine sve_ite_opt_map _ rfl ?_
    cases Sve.execMemOrCtrl?.goScatterSV s _ _ _ _ _ _ _ _ _ _ _ s.mem <;> rfl
  | st1ScatterVecImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setPhysMemAvail_sve, setPhysMemAvail_readPReg, setPhysMemAvail_readZReg,
      setPhysMemAvail_mem, setPhysMemAvail_goScatterVI]
    cases Sve.execMemOrCtrl?.goScatterVI s _ _ _ _ _ _ _ _ _ s.mem <;> rfl
  | _ =>
    dsimp only [Sve.execMemOrCtrl?]
    try simp only [setPhysMemAvail_spAligned, setPhysMemAvail_sve, setPhysMemAvail_pstate,
      setPhysMemAvail_mem, setPhysMemAvail_untagDataAddr, setPhysMemAvail_readReg64,
      setPhysMemAvail_readPReg, setPhysMemAvail_readZReg, setPhysMemAvail_readFfr]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl))

private theorem setPhysMemAvail_execArith? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execArith? op (s.setPhysMemAvail n) =
      (Sve.execArith? op s).map (·.setPhysMemAvail n) := by
  cases op <;> (
    dsimp only [Sve.execArith?]
    try simp only [setPhysMemAvail_sve, setPhysMemAvail_readReg64, setPhysMemAvail_readVReg64,
      setPhysMemAvail_readZReg, setPhysMemAvail_readPReg]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl)))

private theorem setPhysMemAvail_execFp? (op : SveInstr) (s : State) (n : Nat) :
    Sve.execFp? op (s.setPhysMemAvail n) =
      (Sve.execFp? op s).map (·.setPhysMemAvail n) := by
  cases op <;> (
    dsimp only [Sve.execFp?]
    try simp only [setPhysMemAvail_fpcr]
    repeat (first | rfl | apply sve_ite_opt_map _ | (split <;> try rfl)))

private theorem physMemInv_execSveInst (op : SveInstr) : PhysMemInv (execSveInst op) := by
  intro s n
  unfold execSveInst
  rw [setPhysMemAvail_cpu, setPhysMemAvail_execMemOrCtrl?, setPhysMemAvail_execArith?, setPhysMemAvail_execFp?]
  split
  · rfl
  · split
    · rfl
    · cases Sve.execMemOrCtrl? op s with
      | some s' => rfl
      | none =>
        cases Sve.execArith? op s with
        | some s' => rfl
        | none =>
          cases Sve.execFp? op s with
          | some s' => rfl
          | none => rfl

private theorem physMemInv_execInst_noSyscalls (inst : Instr) :
    PhysMemInv (execInstPure inst) := by
  intro s n
  cases inst with
  | ldarStlr sz isLoad rn rt => exact physMemInv_ldarStlr sz isLoad rn rt s n
  | ldxr sz acq rn rt => exact physMemInv_ldxr sz acq rn rt s n
  | stxr sz rel rs rn rt => exact physMemInv_stxr sz rel rs rn rt s n
  | ldxp sz acq rn rt rt2 => exact physMemInv_ldxp sz acq rn rt rt2 s n
  | stxp sz rel rs rn rt rt2 => exact physMemInv_stxp sz rel rs rn rt rt2 s n
  | cas sz acq rel rs rn rt => exact physMemInv_cas sz acq rel rs rn rt s n
  | casp sz acq rel rs rs2 rn rt rt2 => exact physMemInv_casp sz acq rel rs rs2 rn rt rt2 s n
  | atomicRmw op sz acq rel rs rn rt => exact physMemInv_atomicRmw op sz acq rel rs rn rt s n
  | ldapr sz rn rt => exact physMemInv_ldapr sz rn rt s n
  | ldapurStlur sz opc rn rt offset => exact physMemInv_ldapurStlur sz opc rn rt offset s n
  | addSubImm w op rd rn imm12 shift12 => exact physMemInv_execAddSubImm w op rd rn imm12 shift12 s n
  | addSubExt w op rd rn rm ext amount => exact physMemInv_execAddSubExt w op rd rn rm ext amount s n
  | addSubShift w op rd rn rm shift amount => exact physMemInv_execAddSubShift w op rd rn rm shift amount s n
  | addSubCarry w op rd rn rm => exact physMemInv_execAddSubCarry w op rd rn rm s n
  | logicalImm w op rd rn mask => exact physMemInv_execLogicalImm w op rd rn mask s n
  | logicalShift w op rd rn rm shift amount => exact physMemInv_execLogicalShift w op rd rn rm shift amount s n
  | condCompareReg w isSub rn rm nzcv cond =>
    exact physMemInv_execCondCompare w isSub false rn 0#64 rm nzcv cond s n
  | condCompareImm w isSub rn imm5 nzcv cond =>
    exact physMemInv_execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s n
  | ldr w sz signed rt addr => exact physMemInv_execLdr w sz signed rt addr s n
  | str sz rt addr => exact physMemInv_execStr sz rt addr s n
  | ldp w signed rt1 rt2 addr => exact physMemInv_execLdp w signed rt1 rt2 addr s n
  | stp w rt1 rt2 addr => exact physMemInv_execStp w rt1 rt2 addr s n
  | ldnp sz rn rt rt2 offset =>
    exact physMemInv_execLdp (match sz with | .X64 => .W64 | _ => .W32) false rt rt2 (.Offset rn offset) s n
  | stnp sz rn rt rt2 offset =>
    exact physMemInv_execStp (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset) s n
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_writeReg64,
        setPhysMemAvail_advancePC]
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_setStatus, setPhysMemAvail_writeVReg128,
        setPhysMemAvail_writeReg64, setPhysMemAvail_advancePC]
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_evalAddrMode, setPhysMemAvail_untagDataAddr_fn]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setPhysMemAvail, setPhysMemAvail_checkAddrSPAligned,
        setPhysMemAvail_mem, setPhysMemAvail_readVReg128,
        setPhysMemAvail_setStatus, setPhysMemAvail_storeMem, setPhysMemAvail_writeReg64,
        setPhysMemAvail_advancePC]
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact physMemInv_simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt s n
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact physMemInv_simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt s n
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact physMemInv_simdLdStMulti isLoad q size selem rn postIdx rm vt s n
  | simdLd1r q size rn postIdx rm vt => exact physMemInv_simdLd1r q size rn postIdx rm vt s n
  | simdLd2r q size rn postIdx rm vt => exact physMemInv_simdLd2r q size rn postIdx rm vt s n
  | simdLd3r q size rn postIdx rm vt => exact physMemInv_simdLd3r q size rn postIdx rm vt s n
  | simdLd4r q size rn postIdx rm vt => exact physMemInv_simdLd4r q size rn postIdx rm vt s n
  | simdThreeSame q u size rm opcode rn rd =>
    exact physMemInv_simdThreeSame q u size rm opcode rn rd s n
  | simdElem op =>
    dsimp only [execInstPure]
    rw [setPhysMemAvail_cpu, setPhysMemAvail_readVReg128_fn]
    cases op with
    | int scalar q op' is32 idx rm rn rd =>
      cases op' with
      | sqrdmlah | sqrdmlsh =>
        dsimp only
        cases s.cpu.rdm <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · rfl
        · exact applySimdSatResult_setPhysMemAvail s n _ _ _
      | _ =>
        dsimp only
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact applySimdSatResult_setPhysMemAvail s n _ _ _
    | dot q unsigned idx rm rn rd =>
      dsimp only
      cases s.cpu.dotprod <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · rfl
      · exact applySimdSatResult_setPhysMemAvail s n _ _ _
    | fp scalar q op' prec idx rm rn rd =>
      cases prec with
      | h =>
        dsimp only
        cases s.cpu.fp16 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rfl
        · by_cases hfp : (s.fpcr != 0#32) = true
          · simp [hfp, CpuState.setPhysMemAvail, CpuState.setStatus]
          · simp only [Bool.true_and, hfp, Bool.false_eq_true, ↓reduceIte, CpuState.setPhysMemAvail]
            exact applySimdSatResult_setPhysMemAvail s n _ _ _
      | s | d =>
        dsimp only
        by_cases hfp : (s.fpcr != 0#32) = true
        · simp [hfp, CpuState.setPhysMemAvail, CpuState.setStatus]
        · simp only [Bool.true_and, hfp, Bool.false_eq_true, ↓reduceIte, CpuState.setPhysMemAvail]
          exact applySimdSatResult_setPhysMemAvail s n _ _ _
  | sve op =>
    exact physMemInv_execSveInst op s n
  | _ =>
    dsimp only [execInstPure]
    try dsimp only [execLdrLit, execMoveWide, execBitfield,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    try rw [setPhysMemAvail_readVReg128_fn]
    try rw [setPhysMemAvail_readVReg64_fn]
    try rw [setPhysMemAvail_readVReg32_fn]
    try rw [setPhysMemAvail_readVReg16_fn]
    try rw [setPhysMemAvail_readReg64_fn]
    try rw [setPhysMemAvail_readReg32_fn]
    try rw [setPhysMemAvail_readReg_fn]
    try rw [setPhysMemAvail_checkRegSPAligned_fn]
    try rw [setPhysMemAvail_untagDataAddr_fn]
    try rw [setPhysMemAvail_simdCanReadElems_fn]
    try rw [setPhysMemAvail_simdCanWriteElems_fn]
    try rw [setPhysMemAvail_mem]
    try simp only [ite_eq_cond]
    simp only [
      cond_setPhysMemAvail, ite_setPhysMemAvail,
      setPhysMemAvail_pc, setPhysMemAvail_sp,
      setPhysMemAvail_regs, setPhysMemAvail_vregs, setPhysMemAvail_pstate,
      setPhysMemAvail_fpsr, setPhysMemAvail_fpcr, setPhysMemAvail_tbi0,
      setPhysMemAvail_tpidrEl0, setPhysMemAvail_status,
      setPhysMemAvail_dit, setPhysMemAvail_exclFails, setPhysMemAvail_exclMon,
      setPhysMemAvail_cpu, setPhysMemAvail_zvaGranule, setPhysMemAvail_cacheLine, setPhysMemAvail_sve, setPhysMemAvail_icache,
      setPhysMemAvail_dsbIcache, setPhysMemAvail_isbIcache,
      setPhysMemAvail_dcCvauLine, setPhysMemAvail_icIvauLine,
      setPhysMemAvail_writeReg64, setPhysMemAvail_writeReg32, setPhysMemAvail_writeReg,
      setPhysMemAvail_writeVReg128, setPhysMemAvail_writeVReg64, setPhysMemAvail_writeVReg32,
      setPhysMemAvail_writeVReg16,
      setPhysMemAvail_advancePC, setPhysMemAvail_setPC, setPhysMemAvail_setPState,
      setPhysMemAvail_setFpsr, setPhysMemAvail_orFpsr, setPhysMemAvail_setFpcr,
      setPhysMemAvail_storeMem, 
      setPhysMemAvail_clearExclMon, setPhysMemAvail_setStatus, setPhysMemAvail_setDit,
      applySimdResult_setPhysMemAvail, applySimdSatResult_setPhysMemAvail,
      simdLoadRegsUntag_setPhysMemAvail, setPhysMemAvail_mk]
    try with_reducible rfl

private theorem physMemInv_os_execRead :
    ∀ args mem os n,
      AsmCore.execRead arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execRead arm64Abi args mem os) n := by
  intro args mem os n
  dsimp only [AsmCore.execRead]
  simp only [osSetPhys_fs, osSetPhys_setFs, osSetPhys_appendTrace]
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr
    · repeat (first | apply eq_of_ite_sr | rfl)
    apply eq_of_ite_sr
    · cases desc.kind with
      | eventfd efd =>
        dsimp only [AsmCore.execEventfdRead]
        simp only [osSetPhys_fs, osSetPhys_setFs]
        repeat (first | apply eq_of_ite_sr | rfl)
      | _ => rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr
    · apply eq_of_ite_sr
      · cases os.fs.stdinQueue <;> repeat (first | apply eq_of_ite_sr | rfl)
      · repeat (first | apply eq_of_ite_sr | rfl)
    · repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execRead : PhysMemInv execRead :=
  physMemInv_of_os physMemInv_os_execRead

private theorem physMemInv_execMkdirat : PhysMemInv execMkdirat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execMkdirat]
    simp only [osSetPhys_fs]
    cases readCString mem args.a1 with
    | trap _ | errno _ => rfl
    | ok _ =>
      dsimp only
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      cases resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
      | trap _ | errno _ => rfl
      | ok res =>
        rcases res with ⟨parent?, new?, target?⟩
        cases target? with
        | some _ => rfl
        | none =>
          cases parent? <;> cases new?
          · rfl
          · rfl
          · rfl
          · rename_i parentPath newPath
            dsimp only
            cases os.fs.tree.lookupName parentPath with
            | none => rfl
            | some parentIno =>
              dsimp only
              cases os.fs.tree.inodes parentIno with
              | none => rfl
              | some parentInode =>
                dsimp only
                cases checkOwnerPerm parentInode S_IWUSR <;> rfl

private theorem physMemInv_execUnlinkat : PhysMemInv execUnlinkat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execUnlinkat]
    simp only [osSetPhys_fs]
    apply eq_of_ite_sr; · rfl
    cases readCString mem args.a1 with
    | trap _ | errno _ => rfl
    | ok rawPath =>
      dsimp only
      apply eq_of_ite_sr; · rfl
      cases ((splitSlash rawPath).filter (!·.isEmpty)).getLast? with
      | none => rfl
      | some _ =>
        dsimp only
        cases resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
        | trap _ | errno _ => rfl
        | ok res =>
          rcases res with ⟨parentPath?, targetPath?, targetIno?⟩
          dsimp only
          apply eq_of_ite_sr; · rfl
          apply eq_of_ite_sr; · rfl
          cases parentPath? with
          | none => rfl
          | some parentPath =>
            cases targetPath? with
            | none => rfl
            | some _ =>
              cases targetIno? with
              | none => rfl
              | some targetIno =>
                dsimp only
                cases os.fs.tree.lookupName parentPath with
                | none => rfl
                | some parentIno =>
                  cases os.fs.tree.inodes targetIno with
                  | none => rfl
                  | some inode =>
                    dsimp only
                    cases os.fs.tree.inodes parentIno with
                    | none => rfl
                    | some parentInode =>
                      dsimp only
                      apply eq_of_ite_sr
                      · cases checkOwnerPerm parentInode S_IWUSR with
                        | errno _ | trap _ => rfl
                        | ok _ => repeat (first | apply eq_of_ite_sr | rfl)
                      · apply eq_of_ite_sr; · rfl
                        cases checkOwnerPerm parentInode S_IWUSR with
                        | errno _ | trap _ => rfl
                        | ok _ =>
                          apply eq_of_ite_sr; · rfl
                          cases inode.content <;> rfl

private theorem physMemInv_execSymlinkat : PhysMemInv execSymlinkat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execSymlinkat]
    simp only [osSetPhys_fs]
    cases readCBytes mem args.a0 with
    | trap _ => rfl
    | errno _ => dsimp only; cases readCString mem args.a2 <;> rfl
    | ok _ =>
      dsimp only
      cases readCString mem args.a2 with
      | trap _ => rfl
      | errno _ => exact eq_of_ite_sr rfl rfl
      | ok _ =>
        dsimp only
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        cases resolveAtPath os.fs (args.a1.truncate 32) _ (followLast := false) with
        | trap _ | errno _ => rfl
        | ok res =>
          rcases res with ⟨parentPath?, newPath?, target?⟩
          cases target? with
          | some _ => rfl
          | none =>
            cases parentPath? <;> cases newPath?
            · rfl
            · rfl
            · rfl
            · rename_i parentPath newPath
              dsimp only
              apply eq_of_ite_sr; · rfl
              cases os.fs.tree.lookupName parentPath with
              | none => rfl
              | some parentIno =>
                dsimp only
                cases os.fs.tree.inodes parentIno with
                | none => rfl
                | some parentInode =>
                  dsimp only
                  cases checkOwnerPerm parentInode S_IWUSR <;> rfl

private theorem physMemInv_execFallocate : PhysMemInv execFallocate :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFallocate]
    simp only [osSetPhys_fs, osSetPhys_rlimits]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩
      dsimp only
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr
      · cases os.fs.stdioKindOf fd desc <;> rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      obtain ⟨ino?, hino⟩ : ∃ x, os.fs.tree.inodes desc.ino = x := ⟨_, rfl⟩
      simp only [hino]
      cases ino? <;>
        (try (rename_i inode; rcases inode with ⟨_, content⟩; cases content))
      all_goals
        first
        | rfl
        | (dsimp only
           apply eq_of_ite_sr; · rfl
           cases os.rlimits.rlimFsize with
           | none =>
             dsimp only
             cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;>
               (dsimp only; simp only [osSetPhys_setFs, osSetPhys_appendTrace]; try rfl)
           | some lim =>
             dsimp only
             by_cases hgt : decide (args.a2.toNat + args.a3.toNat > lim) = true
             · simp only [hgt, ↓reduceIte]; exact osSetPhys_fsizeExceededResult mem os n
             · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
               cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;>
                 (dsimp only; simp only [osSetPhys_setFs, osSetPhys_appendTrace]; try rfl))

private theorem physMemInv_execFchmod : PhysMemInv execFchmod :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFchmod]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      dsimp only
      cases desc.kind with
      | localFile | localDir | memfd =>
        cases os.fs.tree.inodes desc.ino with
        | none => rfl
        | some _ => exact eq_of_ite_sr rfl rfl
      | _ => rfl

private theorem physMemInv_execFchmodat : PhysMemInv execFchmodat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFchmodat]
    simp only [osSetPhys_fs]
    cases readCString mem args.a1 with
    | errno _ | trap _ => rfl
    | ok _ =>
      dsimp only
      cases resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := true) with
      | errno _ | trap _ => rfl
      | ok res =>
        rcases res with ⟨_, _, target?⟩
        cases target? with
        | none => rfl
        | some targetIno =>
          dsimp only
          cases os.fs.tree.inodes targetIno with
          | none => rfl
          | some _ => exact eq_of_ite_sr rfl rfl

private theorem physMemInv_execUtimensat : PhysMemInv execUtimensat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execUtimensat]
    simp only [osSetPhys_fs]
    have hbody : ∀ (tc : AsmCore.FsResolve (Bool × Bool)),
        (match tc with
        | .errno e => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-e)
        | .trap msg => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) msg
        | .ok (bothOmit, nsecOk) =>
          if bothOmit then
            AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) 0#64
          else if args.a1 == 0#64 && args.a0.truncate 32 != AT_FDCWD_W32 then
            if args.a3.truncate 32 != 0#32 then
              AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-EINVAL)
            else
              match os.fs.lookupFd (args.a0.truncate 32) with
              | .errno err => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-err)
              | .trap msg => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) msg
              | .ok (_, desc) =>
                match desc.kind with
                | .localFile | .localDir | .memfd =>
                  if !nsecOk then AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-EINVAL)
                  else AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) 0#64
                | .oPath => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-EBADF)
                | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ | .custom _ => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) "unmodeled non-file fd"
          else
            if (args.a3.truncate 32 &&& ~~~(AT_SYMLINK_NOFOLLOW_W32 ||| AT_EMPTY_PATH_W32)) != 0#32 then
              AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-EINVAL)
            else
              match readCString mem args.a1 with
              | .errno e => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-e)
              | .trap msg => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) msg
              | .ok rawPath =>
                let followLast := (args.a3.truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
                let allowEmpty := (args.a3.truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32
                match resolveAtPath os.fs (args.a0.truncate 32) rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
                | .errno e => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-e)
                | .trap msg => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) msg
                | .ok (_, _, none) => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-ENOENT)
                | .ok (_, _, some targetIno) =>
                  match os.fs.tree.inodes targetIno with
                  | none => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-ENOENT)
                  | some _ =>
                    if !nsecOk then AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-EINVAL)
                    else AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) 0#64) =
        srSetPhys (match tc with
        | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
        | .trap msg => AsmCore.SyscallResult.trap mem os msg
        | .ok (bothOmit, nsecOk) =>
          if bothOmit then
            AsmCore.SyscallResult.retVal mem os 0#64
          else if args.a1 == 0#64 && args.a0.truncate 32 != AT_FDCWD_W32 then
            if args.a3.truncate 32 != 0#32 then
              AsmCore.SyscallResult.retVal mem os (-EINVAL)
            else
              match os.fs.lookupFd (args.a0.truncate 32) with
              | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
              | .trap msg => AsmCore.SyscallResult.trap mem os msg
              | .ok (_, desc) =>
                match desc.kind with
                | .localFile | .localDir | .memfd =>
                  if !nsecOk then AsmCore.SyscallResult.retVal mem os (-EINVAL)
                  else AsmCore.SyscallResult.retVal mem os 0#64
                | .oPath => AsmCore.SyscallResult.retVal mem os (-EBADF)
                | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled non-file fd"
          else
            if (args.a3.truncate 32 &&& ~~~(AT_SYMLINK_NOFOLLOW_W32 ||| AT_EMPTY_PATH_W32)) != 0#32 then
              AsmCore.SyscallResult.retVal mem os (-EINVAL)
            else
              match readCString mem args.a1 with
              | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
              | .trap msg => AsmCore.SyscallResult.trap mem os msg
              | .ok rawPath =>
                let followLast := (args.a3.truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
                let allowEmpty := (args.a3.truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32
                match resolveAtPath os.fs (args.a0.truncate 32) rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
                | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
                | .trap msg => AsmCore.SyscallResult.trap mem os msg
                | .ok (_, _, none) => AsmCore.SyscallResult.retVal mem os (-ENOENT)
                | .ok (_, _, some targetIno) =>
                  match os.fs.tree.inodes targetIno with
                  | none => AsmCore.SyscallResult.retVal mem os (-ENOENT)
                  | some _ =>
                    if !nsecOk then AsmCore.SyscallResult.retVal mem os (-EINVAL)
                    else AsmCore.SyscallResult.retVal mem os 0#64) n := by
      intro tc
      cases tc with
      | errno _ | trap _ => rfl
      | ok p =>
        rcases p with ⟨bothOmit, nsecOk⟩
        dsimp only
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr
        · apply eq_of_ite_sr; · rfl
          cases os.fs.lookupFd (args.a0.truncate 32) with
          | errno _ | trap _ => rfl
          | ok p =>
            rcases p with ⟨_, desc⟩
            dsimp only
            cases desc.kind <;> first | rfl | exact eq_of_ite_sr rfl rfl
        · apply eq_of_ite_sr; · rfl
          cases readCString mem args.a1 with
          | errno _ | trap _ => rfl
          | ok _ =>
            dsimp only
            cases resolveAtPath os.fs _ _ (followLast := _) (allowEmpty := _) with
            | errno _ | trap _ => rfl
            | ok res =>
              rcases res with ⟨_, _, target?⟩
              cases target? with
              | none => rfl
              | some targetIno =>
                dsimp only
                cases os.fs.tree.inodes targetIno with
                | none => rfl
                | some _ => exact eq_of_ite_sr rfl rfl
    exact hbody _

private theorem physMemInv_execStatx : PhysMemInv execStatx :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execStatx]
    simp only [osSetPhys_fs]
    apply eq_of_ite_sr; · rfl
    cases (if args.a1 == 0#64 && ((args.a2.truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32) then .ok ""
           else readCString mem args.a1) with
    | errno _ | trap _ => rfl
    | ok rawPath =>
      dsimp only
      cases resolveAtPath os.fs (args.a0.truncate 32) rawPath
          (followLast := (args.a2.truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32)
          (allowEmpty := (args.a2.truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32) with
      | errno _ | trap _ => rfl
      | ok res =>
        rcases res with ⟨_, _, target?⟩
        cases target? with
        | none => rfl
        | some targetIno =>
          dsimp only
          cases os.fs.tree.inodes targetIno with
          | none => rfl
          | some inode =>
            dsimp only
            generalize encodeStatx targetIno inode (os.fs.tree.linkCount targetIno) = bs
            exact eq_of_ite_sr (eq_of_ite_sr rfl rfl) rfl

private theorem physMemInv_execOpenat2 : PhysMemInv execOpenat2 :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execOpenat2]
    simp only [osSetPhys_fs]
    repeat (apply eq_of_ite_sr; · rfl)
    cases readCString mem args.a1 with
    | trap _ => rfl
    | errno _ => cases os.fs.allocFdFrom 0 <;> rfl
    | ok _ => exact applyOpenVerdict_os_setPhysMemAvail mem os n _

private theorem physMemInv_execSocket : PhysMemInv execSocket :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execSocket]
    simp only [osSetPhys_fs]
    cases os.fs.allocFdFrom 0 <;> repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execEventfd2 : PhysMemInv execEventfd2 :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execEventfd2]
    simp only [osSetPhys_fs]
    cases os.fs.allocFdFrom 0 <;> repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execEpollCreate1 : PhysMemInv execEpollCreate1 :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execEpollCreate1]
    simp only [osSetPhys_fs]
    cases os.fs.allocFdFrom 0 <;> repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execEpollCtl : PhysMemInv execEpollCtl :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execEpollCtl]
    simp only [osSetPhys_fs]
    repeat (first | apply eq_of_ite_sr | rfl | split)

private theorem physMemInv_execSetsockopt : PhysMemInv execSetsockopt :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execSetsockopt]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      dsimp only
      cases desc.kind with
      | socket sock =>
        apply eq_of_ite_sr; · rfl
        cases sock with
        | unix _ => repeat (first | apply eq_of_ite_sr | rfl)
        | inet _ sockState =>
          cases sockState <;> repeat (first | apply eq_of_ite_sr | rfl)
      | _ => rfl

private theorem physMemInv_execUmask : PhysMemInv execUmask := fun _ _ => rfl

private theorem physMemInv_execFchdir : PhysMemInv execFchdir :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFchdir]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      dsimp only
      cases desc.kind with
      | localDir | oPath =>
        cases os.fs.tree.inodes desc.ino with
        | none => rfl
        | some inode =>
          dsimp only
          apply eq_of_ite_sr; · rfl
          cases checkOwnerPerm inode S_IXUSR <;> rfl
      | _ => rfl

private theorem physMemInv_os_execWriteCommon (b : Bool) :
    ∀ args mem os n,
      AsmCore.execWriteCommon arm64Abi args mem (os.setPhysMemAvail n) b =
        srSetPhys (AsmCore.execWriteCommon arm64Abi args mem os b) n := by
  intro args mem os n
  dsimp only [AsmCore.execWriteCommon]
  simp only [osSetPhys_fs, osSetPhys_rlimits, osSetPhys_setFs, osSetPhys_appendTrace]
  apply eq_of_ite_sr; · rfl
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd32, slot, ofd⟩
    dsimp only
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr
    · cases b with
      | true =>
        simp only [↓reduceIte]
        cases os.fs.stdioKindOfSlot fd32 slot ofd <;>
          repeat (first | apply eq_of_ite_sr | rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply eq_of_ite_sr; · rfl
        cases os.fs.stdioOutputStream? fd32 slot <;>
          repeat (first | apply eq_of_ite_sr | rfl)
    · apply eq_of_ite_sr; · (cases b <;> repeat (first | apply eq_of_ite_sr | rfl))
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · exact eq_of_ite_sr rfl rfl
      apply eq_of_ite_sr
      · split
        · cases b
          · dsimp only [AsmCore.execEventfdWrite, Bool.false_eq_true, ↓reduceIte]
            simp only [osSetPhys_fs, osSetPhys_setFs]
            repeat (first | apply eq_of_ite_sr | rfl)
          · rfl
        · exact eq_of_ite_sr rfl rfl
        · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only
        repeat (first | apply eq_of_ite_sr | rfl)
      | some lim =>
        dsimp only
        have h_ite_except : ∀ (c : Bool) (e1 e2 : AsmCore.SyscallResult) (v : Nat)
            (f1 f2 : Nat → AsmCore.SyscallResult),
            e1 = srSetPhys e2 n → f1 v = srSetPhys (f2 v) n →
            (match (if c = true then Except.error e1 else Except.ok v) with
             | .error res => res | .ok x => f1 x) =
            srSetPhys (match (if c = true then Except.error e2 else Except.ok v) with
             | .error res => res | .ok x => f2 x) n := by
          intro c _ _ _ _ _ he hf; cases c <;> simp [he, hf]
        refine h_ite_except _ _ _ _ _ _ (osSetPhys_fsizeExceededResult mem os n) ?_
        repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_os_execWrite :
    ∀ args mem os n,
      AsmCore.execWrite arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execWrite arm64Abi args mem os) n :=
  physMemInv_os_execWriteCommon false

private theorem physMemInv_execWrite : PhysMemInv execWrite :=
  physMemInv_of_os physMemInv_os_execWrite

private theorem physMemInv_execPwrite64 : PhysMemInv execPwrite64 :=
  physMemInv_of_os (physMemInv_os_execWriteCommon true)

private theorem physMemInv_execLseek : PhysMemInv execLseek :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execLseek]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩
      try dsimp only
      cases desc.kind <;> cases os.fs.stdioKindOf fd desc <;>
        repeat (first | apply eq_of_ite_sr | split | rfl)

private theorem physMemInv_os_execRwvCommon {step : AsmCore.SyscallHandler}
    (hstep : ∀ args mem os n,
      step arm64Abi args mem (os.setPhysMemAvail n) = srSetPhys (step arm64Abi args mem os) n)
    (isRead : Bool) :
    ∀ args mem os n,
      AsmCore.execRwvCommon step isRead arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execRwvCommon step isRead arm64Abi args mem os) n := by
  intro args mem os n
  unfold AsmCore.execRwvCommon
  dsimp only
  simp only [osSetPhys_fs]
  apply eq_of_ite_sr
  · apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    rw [readIovecs_os_setPhysMemAvail]
    cases AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error _ => rfl
    | ok segs =>
      dsimp only
      repeat (first | apply eq_of_ite_sr | rfl)
  · rw [hstep]
    generalize step arm64Abi { args with a1 := 0#64, a2 := 0#64 } mem os = probe
    cases probe with
    | mk m o st rt wr ap =>
      cases st
      · dsimp only [srSetPhys]
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        rw [readIovecs_os_setPhysMemAvail]
        cases AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
        | error _ => rfl
        | ok segs =>
          dsimp only
          simp only [osSetPhys_rlimits]
          apply eq_of_ite_sr; · rfl
          apply eq_of_ite_sr; · rfl
          apply eq_of_ite_sr; · rfl
          cases os.fs.lookupFd (args.a0.truncate 32) with
          | errno _ | trap _ => rfl
          | ok p =>
            rcases p with ⟨_, desc⟩
            dsimp only
            apply eq_of_ite_sr; · rfl
            apply eq_of_ite_sr
            · cases os.rlimits.rlimFsize with
              | none => exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
              | some lim =>
                dsimp only
                apply eq_of_ite_sr
                · exact osSetPhys_fsizeExceededResult mem os n
                · exact execIovLoop_os_setPhysMemAvail hstep args n
                    (AsmCore.truncateIovecs segs (lim - os.fs.writePos desc)) mem os 0
            · exact execIovLoop_os_setPhysMemAvail hstep args n segs mem os 0
      all_goals rfl

private theorem physMemInv_execReadv : PhysMemInv execReadv :=
  physMemInv_of_os (physMemInv_os_execRwvCommon physMemInv_os_execRead true)

private theorem physMemInv_execWritev : PhysMemInv execWritev :=
  physMemInv_of_os (physMemInv_os_execRwvCommon physMemInv_os_execWrite false)

private theorem physMemInv_execOpenat : PhysMemInv execOpenat :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execOpenat]
    simp only [osSetPhys_fs]
    cases AsmCore.checkOpenFlags arm64Abi (args.a2.truncate 32) with
    | some v => exact applyOpenVerdict_os_setPhysMemAvail mem os n v
    | none =>
      cases readCString mem args.a1 with
      | trap _ => rfl
      | errno _ => cases os.fs.allocFdFrom 0 <;> rfl
      | ok _ => exact applyOpenVerdict_os_setPhysMemAvail mem os n _

private theorem physMemInv_os_execRenameatCommon (flags : BitVec 32) :
    ∀ args mem os n,
      AsmCore.execRenameatCommon flags arm64Abi args mem (os.setPhysMemAvail n) =
        srSetPhys (AsmCore.execRenameatCommon flags arm64Abi args mem os) n := by
  intro args mem os n
  dsimp only [AsmCore.execRenameatCommon]
  simp only [osSetPhys_fs]
  apply eq_of_ite_sr; · rfl
  apply eq_of_ite_sr; · rfl
  cases readCString mem args.a1 with
  | trap _ | errno _ => rfl
  | ok oldRaw =>
    dsimp only
    cases readCString mem args.a3 with
    | trap _ | errno _ => rfl
    | ok newRaw =>
      dsimp only
      apply eq_of_ite_sr; · rfl
      cases resolveAtPath os.fs (args.a0.truncate 32) _ (followLast := false) with
      | trap _ | errno _ => rfl
      | ok res1 =>
        rcases res1 with ⟨oldParentPath?, oldPath?, oldTargetIno?⟩
        dsimp only
        apply eq_of_ite_sr; · rfl
        cases resolveAtPath os.fs (args.a2.truncate 32) _ (followLast := false) with
        | trap _ | errno _ => rfl
        | ok res2 =>
          rcases res2 with ⟨newParentPath?, newPath?, newTargetIno?⟩
          dsimp only
          apply eq_of_ite_sr; · rfl
          apply eq_of_ite_sr; · rfl
          cases oldParentPath? with
          | none => rfl
          | some oldParentPath =>
            cases oldPath? with
            | none => rfl
            | some oldPath =>
              cases oldTargetIno? with
              | none => rfl
              | some oldIno =>
                cases newParentPath? with
                | none => rfl
                | some newParentPath =>
                  cases newPath? with
                  | none => rfl
                  | some newPath =>
                    dsimp only
                    cases os.fs.tree.inodes oldIno with
                    | none => rfl
                    | some oldInode =>
                      cases os.fs.tree.lookupName oldParentPath with
                      | none => rfl
                      | some oldParentIno =>
                        cases os.fs.tree.lookupName newParentPath with
                        | none => rfl
                        | some newParentIno =>
                          dsimp only
                          cases os.fs.tree.inodes oldParentIno with
                          | none => rfl
                          | some oldParentInode =>
                            cases os.fs.tree.inodes newParentIno with
                            | none => rfl
                            | some newParentInode =>
                              dsimp only
                              repeat (apply eq_of_ite_sr; · rfl)
                              cases checkOwnerPerm oldParentInode S_IWUSR with
                              | errno _ | trap _ => rfl
                              | ok _ =>
                                dsimp only
                                cases checkOwnerPerm newParentInode S_IWUSR with
                                | errno _ | trap _ => rfl
                                | ok _ =>
                                  dsimp only
                                  have hfin : ∀ (oe : Option (BitVec 64)) (sp : AsmCore.FsResolve Unit),
                                      (match oe with
                                      | some err => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-err)
                                      | none =>
                                        match sp with
                                        | .errno err => AsmCore.SyscallResult.retVal mem (os.setPhysMemAvail n) (-err)
                                        | .trap msg => AsmCore.SyscallResult.trap mem (os.setPhysMemAvail n) msg
                                        | .ok () =>
                                          let fs1 := os.fs.setTree (os.fs.tree.renamePath oldPath newPath)
                                          let fs2 := (fs1.invalidateDirSnapshots oldParentIno).invalidateDirSnapshots newParentIno
                                          let fs' := if oldInode.content == .dir && oldParentIno != newParentIno then fs2.invalidateDirSnapshots oldIno else fs2
                                          let os1 := (os.setPhysMemAvail n).setFs fs'
                                          let os' := match oldInode.content with
                                            | .file _ => os1.appendTrace [.fileChanged oldPath.toPathString, .fileChanged newPath.toPathString]
                                            | _ => os1
                                          AsmCore.SyscallResult.retVal mem os' 0#64) =
                                      srSetPhys (match oe with
                                      | some err => AsmCore.SyscallResult.retVal mem os (-err)
                                      | none =>
                                        match sp with
                                        | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
                                        | .trap msg => AsmCore.SyscallResult.trap mem os msg
                                        | .ok () =>
                                          let fs1 := os.fs.setTree (os.fs.tree.renamePath oldPath newPath)
                                          let fs2 := (fs1.invalidateDirSnapshots oldParentIno).invalidateDirSnapshots newParentIno
                                          let fs' := if oldInode.content == .dir && oldParentIno != newParentIno then fs2.invalidateDirSnapshots oldIno else fs2
                                          let os1 := os.setFs fs'
                                          let os' := match oldInode.content with
                                            | .file _ => os1.appendTrace [.fileChanged oldPath.toPathString, .fileChanged newPath.toPathString]
                                            | _ => os1
                                          AsmCore.SyscallResult.retVal mem os' 0#64) n := by
                                    intro oe sp
                                    cases oe with
                                    | some _ => rfl
                                    | none =>
                                      cases sp with
                                      | errno _ | trap _ => rfl
                                      | ok _ =>
                                        cases oldInode.content <;> rfl
                                  exact hfin _ _

private theorem physMemInv_execRenameat : PhysMemInv execRenameat :=
  physMemInv_of_os (physMemInv_os_execRenameatCommon 0#32)

private theorem physMemInv_execRenameat2 : PhysMemInv execRenameat2 :=
  physMemInv_of_os fun args mem os n => physMemInv_os_execRenameatCommon (args.a4.truncate 32) args mem os n

private theorem physMemInv_execFtruncate : PhysMemInv execFtruncate :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFtruncate]
    simp only [osSetPhys_fs, osSetPhys_rlimits, osSetPhys_setFs, osSetPhys_appendTrace]
    apply eq_of_ite_sr; · rfl
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩
      dsimp only
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr; · rfl
      apply eq_of_ite_sr
      · cases os.fs.stdioKindOf fd desc <;>
          repeat (first | apply eq_of_ite_sr | rfl)
      · apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        apply eq_of_ite_sr; · rfl
        obtain ⟨ino?, hino⟩ : ∃ x, os.fs.tree.inodes desc.ino = x := ⟨_, rfl⟩
        simp only [hino]
        cases ino? with
        | none =>
          by_cases hlt : decide (0 < args.a1.toNat) = true
          · simp only [hlt, ↓reduceIte]
            cases os.rlimits.rlimFsize with
            | none =>
              dsimp only
              apply eq_of_ite_sr; · rfl
              cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl
            | some lim =>
              dsimp only
              by_cases hgt : decide (args.a1.toNat > lim) = true
              · simp only [hgt, ↓reduceIte]; exact osSetPhys_fsizeExceededResult mem os n
              · simp only [hgt]
                apply eq_of_ite_sr; · rfl
                cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl
          · simp only [hlt]
            apply eq_of_ite_sr; · rfl
            cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl
        | some inode =>
          by_cases hlt : decide (inode.content.size < args.a1.toNat) = true
          · simp only [hlt, ↓reduceIte]
            cases os.rlimits.rlimFsize with
            | none =>
              dsimp only
              apply eq_of_ite_sr; · rfl
              rcases inode with ⟨_, c⟩
              cases c <;>
                cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl
            | some lim =>
              dsimp only
              by_cases hgt : decide (args.a1.toNat > lim) = true
              · simp only [hgt, ↓reduceIte]; exact osSetPhys_fsizeExceededResult mem os n
              · simp only [hgt]
                apply eq_of_ite_sr; · rfl
                rcases inode with ⟨_, c⟩
                cases c <;>
                  cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl
          · simp only [hlt]
            apply eq_of_ite_sr; · rfl
            rcases inode with ⟨_, c⟩
            cases c <;>
              cases (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) <;> rfl

private theorem physMemInv_execFsync : PhysMemInv execFsync :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFsync]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩
      dsimp only
      cases desc.kind with
      | oPath | socket _ | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ | memfd | localDir | localFile | custom _ => rfl
      | stdio => cases os.fs.stdioKindOf fd desc <;> rfl

private theorem physMemInv_execClose : PhysMemInv execClose :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execClose]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p => rcases p with ⟨_, desc⟩; dsimp only; cases desc.kind <;> rfl

private theorem physMemInv_execFstat : PhysMemInv execFstat :=
  physMemInv_of_os fun args mem os n => by
    unfold AsmCore.execFstat
    dsimp only
    simp only [osSetPhys_fs]
    generalize encodeLinuxStat = enc
    cases os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      dsimp only
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execFcntl : PhysMemInv execFcntl :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFcntl]
    simp only [osSetPhys_fs]
    cases os.fs.lookupFdSlot (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, _, _⟩
      try dsimp only
      repeat (first | apply eq_of_ite_sr | split | rfl)

private theorem physMemInv_execIoctl : PhysMemInv execIoctl :=
  physMemInv_of_os fun args mem os n => by
    cases os with | mk _ _ fs =>
    unfold AsmCore.execIoctl
    dsimp only [LinuxOsState.setPhysMemAvail]
    generalize fs.ttyWinsize.toBytes = twb
    generalize fs.ttyTermios.toBytes = ttb
    generalize leBytes32 = l32
    cases fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩
      dsimp only
      cases desc.kind <;> cases fs.stdioKindOf fd desc <;>
        repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execExit : PhysMemInv execExit := fun _ _ => rfl
private theorem physMemInv_execSetTidAddress : PhysMemInv execSetTidAddress := fun _ _ => rfl
private theorem physMemInv_execGetpid : PhysMemInv execGetpid := fun _ _ => rfl

private theorem physMemInv_execFutex : PhysMemInv execFutex :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execFutex]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execRtSigprocmask : PhysMemInv execRtSigprocmask :=
  physMemInv_of_os fun args mem os n => by
    unfold AsmCore.execRtSigprocmask
    dsimp only
    simp only [osSetPhys_sigMask]
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    apply eq_of_ite_sr; · rfl
    cases args.a1 == 0#64 <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, osSetPhys_sigMask, osSetPhys_sigPending];
       repeat (first | apply eq_of_ite_sr | rfl))

private theorem physMemInv_execSigaltstack : PhysMemInv execSigaltstack :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execSigaltstack]
    simp only [osSetPhys_sigAltStack]
    generalize SigAltStack.toBytes os.sigAltStack args.sp = oldBs
    cases args.a0 == 0#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (mem.read32 (args.a0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; repeat (first | apply eq_of_ite_sr | rfl))
    · simp only [↓reduceIte]
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execRtSigaction : PhysMemInv execRtSigaction :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execRtSigaction]
    simp only [osSetPhys_getSigAction]
    generalize SigAction.toBytes (os.getSigAction (args.a0.truncate 32)) = oldBs
    cases args.a1 == 0#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (args.a0.truncate 32 == LINUX_SIGABRT && mem.read64 args.a1 == SIG_IGN) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; repeat (first | apply eq_of_ite_sr | rfl))
    · simp only [↓reduceIte]
      repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execTkill : PhysMemInv execTkill :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execTkill]
    simp only [osSetPhys_sigMask, osSetPhys_sigPending, osSetPhys_getSigAction]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execTgkill : PhysMemInv execTgkill :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execTgkill]
    simp only [osSetPhys_sigMask, osSetPhys_sigPending, osSetPhys_getSigAction]
    repeat (first | apply eq_of_ite_sr | rfl)

private theorem physMemInv_execMadvise : PhysMemInv execMadvise :=
  physMemInv_of_os fun args mem os n => by
    dsimp only [AsmCore.execMadvise]
    repeat (first | apply eq_of_ite_sr | rfl)

private def SrSim (delta : Nat) (rHi rLo : AsmCore.SyscallResult) : Prop :=
  rLo.status = .OutOfMemory ∨ rHi = srSetPhys rLo (rLo.os.physMemAvail + delta)

private theorem svcSimRel_eq_id {s1 s1' a1 a2 : State} {m2 : Nat}
    (h : s1' = a1) (heq : a2 = a1.setPhysMemAvail m2)
    (hpm : a1.physMemAvail = s1.physMemAvail) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', s2' = a2 ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = a2 ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  subst h
  exact Or.inr ⟨a2, rfl, Or.inr ⟨m2, heq, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩

private theorem svcSimRel_eq_shift {s1 s1' a1 a2 : State} {m2 m2' : Nat}
    (h : s1' = a1) (heq : a2 = a1.setPhysMemAvail m2')
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta)
    (hshiftFwd : ∀ delta, m2 = s1.physMemAvail + delta → m2' = a1.physMemAvail + delta) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', s2' = a2 ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = a2 ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ k, s2' = s1'.setPhysMemAvail k ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = k + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → k = s1'.physMemAvail + delta)) := by
  subst h
  exact Or.inr ⟨a2, rfl, Or.inr ⟨m2', heq, hshift, hshiftFwd⟩⟩

private theorem svcSimRel_of_ite {c : Prop} [inst : Decidable c]
    {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (h : if c then P1 else P2)
    (ht : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)))
    (hf : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (if c then Q1 s2' else Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (if c then Q1 s2' else Q2 s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  cases inst with
  | isFalse hc => simp only [hc, ↓reduceIte] at h ⊢; exact hf h
  | isTrue hc => simp only [hc, ↓reduceIte] at h ⊢; exact ht h

private theorem svcSimRel_of_or {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (h : P1 ∨ P2)
    (hl : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)))
    (hr : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (Q1 s2' ∨ Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (Q1 s2' ∨ Q2 s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  rcases h with h1 | h2
  · rcases hl h1 with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
    · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', Or.inl hq, h2⟩⟩
    · exact Or.inr ⟨s2', Or.inl hq, hrest⟩
  · rcases hr h2 with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
    · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', Or.inr hq, h2⟩⟩
    · exact Or.inr ⟨s2', Or.inr hq, hrest⟩

private theorem svcSimRel_of_exists' {α : Type _} {s1 s1' : State} {m2 : Nat}
    {P : α → Prop} {Q : α → State → Prop}
    (hf : ∀ x, P x →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q x s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q x s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (∃ x, P x) →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (∃ x, Q x s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (∃ x, Q x s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  rintro ⟨x, hx⟩
  rcases hf x hx with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
  · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', ⟨x, hq⟩, h2⟩⟩
  · exact Or.inr ⟨s2', ⟨x, hq⟩, hrest⟩

private theorem svcSimRel_of_and' {s1 s1' : State} {m2 : Nat}
    {A P : Prop} {Q : State → Prop}
    (hf : P →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (A ∧ P) →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (A ∧ Q s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (A ∧ Q s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  rintro ⟨ha, hp⟩
  rcases hf hp with ⟨hoom, hback⟩ | ⟨s2', hq, hrest⟩
  · exact Or.inl ⟨hoom, fun hle => let ⟨s2', hq, h2⟩ := hback hle; ⟨s2', ⟨ha, hq⟩, h2⟩⟩
  · exact Or.inr ⟨s2', ⟨ha, hq⟩, hrest⟩

private theorem svcSimRel_of_ite' {c : Prop} [inst : Decidable c]
    {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (ht : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)))
    (hf : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (if c then P1 else P2) →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (if c then Q1 s2' else Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (if c then Q1 s2' else Q2 s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) :=
  fun h => svcSimRel_of_ite h ht hf

private theorem svcSimRel_of_or' {s1 s1' : State} {m2 : Nat} {P1 P2 : Prop} {Q1 Q2 : State → Prop}
    (hl : P1 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q1 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q1 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)))
    (hr : P2 →
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q2 s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q2 s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) :
    (P1 ∨ P2) →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', (Q1 s2' ∨ Q2 s2') ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', (Q1 s2' ∨ Q2 s2') ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) :=
  fun h => svcSimRel_of_or h hl hr

private theorem svcSimRel_eq_id' {s1 s1' a1 a2 : State} {m2 : Nat}
    (heq : a2 = a1.setPhysMemAvail m2)
    (hpm : a1.physMemAvail = s1.physMemAvail) :
    s1' = a1 →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → ∃ s2', s2' = a2 ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = a2 ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) :=
  fun h => svcSimRel_eq_id h heq hpm

private theorem svcSimRel_budget_eq {need avail1 avail2 : Nat} {s1 s1' ok1 ok2 : State} {m2 : Nat}
    (h : s1' = if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1)
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hmonFwd : s1.physMemAvail ≤ m2 → avail1 ≤ avail2)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hshiftFwd : ∀ delta, m2 = s1.physMemAvail + delta → avail2 = avail1 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', s2' = (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) ∧
          s2'.status = .OutOfMemory)) ∨
    ∃ s2', s2' = (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  subst h
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ⟨_, rfl, ?_⟩
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_, fun delta hd => ?_⟩
      · have ha := hshift delta hd; rw [hok_pm]; omega
      · have ha := hshiftFwd delta hd; rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact Or.inl ⟨rfl, Nat.lt_of_not_le fun hge => h2ok (Nat.le_trans h1ok (hmonFwd hge))⟩
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte]
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

private theorem svcSimRel_budget_prop {need avail1 avail2 : Nat} {s1 s1' ok1 ok2 : State} {m2 : Nat}
    (h : if !decide (need ≤ avail1) then s1' = s1.setStatus .OutOfMemory else s1' = ok1)
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hmonFwd : s1.physMemAvail ≤ m2 → avail1 ≤ avail2)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hshiftFwd : ∀ delta, m2 = s1.physMemAvail + delta → avail2 = avail1 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', (if !decide (need ≤ avail2) then s2' = (s1.setPhysMemAvail m2).setStatus .OutOfMemory else s2' = ok2) ∧
          s2'.status = .OutOfMemory)) ∨
    ∃ s2', (if !decide (need ≤ avail2) then s2' = (s1.setPhysMemAvail m2).setStatus .OutOfMemory else s2' = ok2) ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    subst h
    refine Or.inr ?_
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ok2, rfl, Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_, fun delta hd => ?_⟩⟩
      · have ha := hshift delta hd; rw [hok_pm]; omega
      · have ha := hshiftFwd delta hd; rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, rfl,
        Or.inl ⟨rfl, Nat.lt_of_not_le fun hge => h2ok (Nat.le_trans h1ok (hmonFwd hge))⟩⟩
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte] at h
    subst h
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, rfl, rfl⟩

private def SvcSimDet (f : State → State) : Prop :=
  ∀ s1 m2,
    ((f s1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → (f (s1.setPhysMemAvail m2)).status = .OutOfMemory)) ∨
    (((f (s1.setPhysMemAvail m2)).status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
      ∃ m2', f (s1.setPhysMemAvail m2) = (f s1).setPhysMemAvail m2' ∧
        (∀ delta, s1.physMemAvail = m2 + delta → (f s1).physMemAvail = m2' + delta) ∧
        (∀ delta, m2 = s1.physMemAvail + delta → m2' = (f s1).physMemAvail + delta))

private theorem svcSimRel_of_det {f : State → State} (hf : SvcSimDet f) :
    SvcSimRel (SvcRel.ofFn f) := by
  intro s1 s1' m2 h
  rw [SvcRel.ofFn] at h
  subst h
  rcases hf s1 m2 with ⟨hoom, hback⟩ | hrest
  · exact Or.inl ⟨hoom, fun hle => ⟨f (s1.setPhysMemAvail m2), rfl, hback hle⟩⟩
  · exact Or.inr ⟨f (s1.setPhysMemAvail m2), rfl, hrest⟩

private theorem svcSimDet_of_ite {c : Prop} [inst : Decidable c] {s1 a1 b1 a2 b2 : State} {m2 : Nat}
    (ht : (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
      ((a2.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
        (∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) ∧
        (∀ delta, m2 = s1.physMemAvail + delta → m2' = a1.physMemAvail + delta)))
    (hf : (b1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → b2.status = .OutOfMemory)) ∨
      ((b2.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨ ∃ m2', b2 = b1.setPhysMemAvail m2' ∧
        (∀ delta, s1.physMemAvail = m2 + delta → b1.physMemAvail = m2' + delta) ∧
        (∀ delta, m2 = s1.physMemAvail + delta → m2' = b1.physMemAvail + delta))) :
    ((if c then a1 else b1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail → (if c then a2 else b2).status = .OutOfMemory)) ∨
    (((if c then a2 else b2).status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
      ∃ m2', (if c then a2 else b2) = (if c then a1 else b1).setPhysMemAvail m2' ∧
        (∀ delta, s1.physMemAvail = m2 + delta → (if c then a1 else b1).physMemAvail = m2' + delta) ∧
        (∀ delta, m2 = s1.physMemAvail + delta → m2' = (if c then a1 else b1).physMemAvail + delta)) := by
  cases inst
  · exact hf
  · exact ht

private theorem svcSimDet_id {s1 a1 a2 : State} {m2 : Nat}
    (heq : a2 = a1.setPhysMemAvail m2)
    (hpm : a1.physMemAvail = s1.physMemAvail) :
    (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
    ((a2.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
      (∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) ∧
      (∀ delta, m2 = s1.physMemAvail + delta → m2' = a1.physMemAvail + delta)) :=
  Or.inr (Or.inr ⟨m2, heq, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩)

private theorem svcSimDet_shift {s1 a1 a2 : State} {m2 delta_pm : Nat}
    (heq : a2 = a1.setPhysMemAvail (m2 + delta_pm))
    (hpm : a1.physMemAvail = s1.physMemAvail + delta_pm) :
    (a1.status = .OutOfMemory ∧ (m2 ≤ s1.physMemAvail → a2.status = .OutOfMemory)) ∨
    ((a2.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨ ∃ m2', a2 = a1.setPhysMemAvail m2' ∧
      (∀ delta, s1.physMemAvail = m2 + delta → a1.physMemAvail = m2' + delta) ∧
      (∀ delta, m2 = s1.physMemAvail + delta → m2' = a1.physMemAvail + delta)) :=
  Or.inr (Or.inr ⟨m2 + delta_pm, heq, fun _ hd => by rw [hpm, hd, Nat.add_right_comm],
    fun _ hd => by rw [hpm, hd, Nat.add_right_comm]⟩)

private theorem svcSimDet_budget {need avail1 avail2 : Nat} {s1 ok1 ok2 : State} {m2 : Nat}
    (hmon : m2 ≤ s1.physMemAvail → avail2 ≤ avail1)
    (hmonFwd : s1.physMemAvail ≤ m2 → avail1 ≤ avail2)
    (hshift : ∀ delta, s1.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hshiftFwd : ∀ delta, m2 = s1.physMemAvail + delta → avail2 = avail1 + delta)
    (hok_eq : ok2 = ok1.setPhysMemAvail (avail2 - need))
    (hok_pm : ok1.physMemAvail = avail1 - need) :
    ((if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2).status = .OutOfMemory)) ∨
    (((if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2).status = .OutOfMemory ∧
        m2 < s1.physMemAvail) ∨
      ∃ m2', (if !decide (need ≤ avail2) then (s1.setPhysMemAvail m2).setStatus .OutOfMemory else ok2) =
          (if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).setPhysMemAvail m2' ∧
        (∀ delta, s1.physMemAvail = m2 + delta →
          (if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).physMemAvail = m2' + delta) ∧
        (∀ delta, m2 = s1.physMemAvail + delta →
          m2' = (if !decide (need ≤ avail1) then s1.setStatus .OutOfMemory else ok1).physMemAvail + delta)) := by
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ?_
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨avail2 - need, hok_eq, fun delta hd => ?_, fun delta hd => ?_⟩
      · have ha := hshift delta hd; rw [hok_pm]; omega
      · have ha := hshiftFwd delta hd; rw [hok_pm]; omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact Or.inl ⟨rfl, Nat.lt_of_not_le fun hge => h2ok (Nat.le_trans h1ok (hmonFwd hge))⟩
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte]
    refine Or.inl ⟨rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    rfl

private theorem applySyscallResult_ite {c : Prop} [inst : Decidable c] (s : State)
    (a b : AsmCore.SyscallResult) :
    applySyscallResult s (if c then a else b) =
      if c then applySyscallResult s a else applySyscallResult s b := by
  cases inst <;> rfl

private def SvcSimDetSr (s : State) (m2 : Nat) (r1 r2 : AsmCore.SyscallResult) : Prop :=
  ((applySyscallResult s r1).status = .OutOfMemory ∧
    (m2 ≤ s.physMemAvail → (applySyscallResult (s.setPhysMemAvail m2) r2).status = .OutOfMemory)) ∨
  (((applySyscallResult (s.setPhysMemAvail m2) r2).status = .OutOfMemory ∧ m2 < s.physMemAvail) ∨
    ∃ m2', applySyscallResult (s.setPhysMemAvail m2) r2 = (applySyscallResult s r1).setPhysMemAvail m2' ∧
      (∀ delta, s.physMemAvail = m2 + delta → (applySyscallResult s r1).physMemAvail = m2' + delta) ∧
      (∀ delta, m2 = s.physMemAvail + delta → m2' = (applySyscallResult s r1).physMemAvail + delta))

private theorem svcSimDetSr_of_ite {c : Prop} [inst : Decidable c] {s : State} {m2 : Nat}
    {r1 r1' r2 r2' : AsmCore.SyscallResult}
    (ht : SvcSimDetSr s m2 r1 r2) (hf : SvcSimDetSr s m2 r1' r2') :
    SvcSimDetSr s m2 (if c then r1 else r1') (if c then r2 else r2') := by
  cases inst
  · exact hf
  · exact ht

private theorem svcSimDetSr_id {s : State} {m2 : Nat} {r1 r2 : AsmCore.SyscallResult}
    (heq : applySyscallResult (s.setPhysMemAvail m2) r2 = (applySyscallResult s r1).setPhysMemAvail m2 := by rfl)
    (hpm : (applySyscallResult s r1).physMemAvail = s.physMemAvail := by rfl) :
    SvcSimDetSr s m2 r1 r2 :=
  svcSimDet_id heq hpm

private theorem svcSimDetSr_budget {need avail1 avail2 : Nat} {s : State} {m2 : Nat}
    {ok1 ok2 : AsmCore.SyscallResult}
    (hmon : m2 ≤ s.physMemAvail → avail2 ≤ avail1)
    (hmonFwd : s.physMemAvail ≤ m2 → avail1 ≤ avail2)
    (hshift : ∀ delta, s.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hshiftFwd : ∀ delta, m2 = s.physMemAvail + delta → avail2 = avail1 + delta)
    (hok_eq : applySyscallResult (s.setPhysMemAvail m2) ok2 =
      (applySyscallResult s ok1).setPhysMemAvail (avail2 - need) := by rfl)
    (hok_pm : (applySyscallResult s ok1).physMemAvail = avail1 - need := by rfl) :
    SvcSimDetSr s m2
      (if !decide (need ≤ avail1) then AsmCore.SyscallResult.oom s.mem s.os else ok1)
      (if !decide (need ≤ avail2) then AsmCore.SyscallResult.oom s.mem (s.os.setPhysMemAvail m2) else ok2) := by
  unfold SvcSimDetSr
  rw [applySyscallResult_ite, applySyscallResult_ite]
  exact svcSimDet_budget hmon hmonFwd hshift hshiftFwd hok_eq hok_pm

private theorem svcSimRel_execMunmap : SvcSimRel (SvcRel.ofFn execMunmap) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetSr s m2
    (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execMunmap arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execMunmap, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os,
    osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm, osSetPhys_isStackByte]
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  exact svcSimDet_shift rfl rfl

private theorem svcSimRel_execBrk : SvcSimRel (SvcRel.ofFn execBrk) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetSr s m2
    (AsmCore.execBrk arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execBrk arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execBrk, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem,
    setPhysMemAvail_os, osSetPhys_brkStart, osSetPhys_brk, osSetPhys_physMemAvail,
    osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_isStackByte, osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded,
    osSetPhys_checkBrkDataRlimit]
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
  apply svcSimDetSr_of_ite
  · apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    exact svcSimDet_shift rfl rfl
  · apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    apply svcSimDetSr_of_ite; · exact svcSimDetSr_id
    exact svcSimDetSr_budget (fun h => h) (fun h => h) (fun _ h => h) (fun _ h => h)

private theorem dirtyIcacheRange_status (s : State) (addr : BitVec 64) (size : Nat) :
    (s.dirtyIcacheRange addr size).status = s.status := rfl

private theorem dirtyIcacheRange_physMemAvail (s : State) (addr : BitVec 64) (size : Nat) :
    (s.dirtyIcacheRange addr size).physMemAvail = s.physMemAvail := rfl

private theorem setPhysMemAvail_dirtyIcacheRange (s : State) (n : Nat) (addr : BitVec 64) (size : Nat) :
    (s.setPhysMemAvail n).dirtyIcacheRange addr size = (s.dirtyIcacheRange addr size).setPhysMemAvail n := rfl

private theorem ite_dirtyIcacheRange_status (b : Bool) (s : State) (addr : BitVec 64) (size : Nat) :
    (if b = true then s.dirtyIcacheRange addr size else s).status = s.status := by
  cases b <;> rfl

private theorem ite_dirtyIcacheRange_physMemAvail (b : Bool) (s : State) (addr : BitVec 64) (size : Nat) :
    (if b = true then s.dirtyIcacheRange addr size else s).physMemAvail = s.physMemAvail := by
  cases b <;> rfl

private def SvcSimDetMprotect (s : State) (m2 : Nat) (r1 r2 : AsmCore.SyscallResult) : Prop :=
  let st1 := match execMprotectDirtySpan s r1 with
    | some (addr, span) => (applySyscallResult s r1).dirtyIcacheRange addr span
    | none => applySyscallResult s r1
  let st2 := match execMprotectDirtySpan (s.setPhysMemAvail m2) r2 with
    | some (addr, span) => (applySyscallResult (s.setPhysMemAvail m2) r2).dirtyIcacheRange addr span
    | none => applySyscallResult (s.setPhysMemAvail m2) r2
  (st1.status = .OutOfMemory ∧ (m2 ≤ s.physMemAvail → st2.status = .OutOfMemory)) ∨
  ((st2.status = .OutOfMemory ∧ m2 < s.physMemAvail) ∨ ∃ m2', st2 = st1.setPhysMemAvail m2' ∧
    (∀ delta, s.physMemAvail = m2 + delta → st1.physMemAvail = m2' + delta) ∧
    (∀ delta, m2 = s.physMemAvail + delta → m2' = st1.physMemAvail + delta))

private theorem execMprotectDirtySpan_setPhysMemAvail (s : State) (m2 : Nat)
    (r1 r2 : AsmCore.SyscallResult)
    (hwr : r1.writeRet = r2.writeRet) (hret : r1.ret = r2.ret) :
    execMprotectDirtySpan (s.setPhysMemAvail m2) r2 = execMprotectDirtySpan s r1 := by
  unfold execMprotectDirtySpan
  dsimp only [arm64Args, arm64Abi]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, hwr, hret]
  rfl

private theorem match_dirtySpan_physMemAvail (s : State) (r : AsmCore.SyscallResult)
    (d : Option (BitVec 64 × Nat)) :
    (match d with
      | some (addr, span) => (applySyscallResult s r).dirtyIcacheRange addr span
      | none => applySyscallResult s r).physMemAvail = (applySyscallResult s r).physMemAvail := by
  cases d with
  | none => rfl
  | some p => exact dirtyIcacheRange_physMemAvail _ _ _

private theorem svcSimDetMprotect_of_ite {c : Prop} [inst : Decidable c] {s : State} {m2 : Nat}
    {r1 r1' r2 r2' : AsmCore.SyscallResult}
    (ht : SvcSimDetMprotect s m2 r1 r2) (hf : SvcSimDetMprotect s m2 r1' r2') :
    SvcSimDetMprotect s m2 (if c then r1 else r1') (if c then r2 else r2') := by
  cases inst
  · exact hf
  · exact ht

private theorem svcSimDetMprotect_id {s : State} {m2 : Nat} {r1 r2 : AsmCore.SyscallResult}
    (hwr : r1.writeRet = r2.writeRet := by rfl)
    (hret : r1.ret = r2.ret := by rfl)
    (heq : applySyscallResult (s.setPhysMemAvail m2) r2 = (applySyscallResult s r1).setPhysMemAvail m2 := by rfl)
    (hpm : (applySyscallResult s r1).physMemAvail = s.physMemAvail := by rfl) :
    SvcSimDetMprotect s m2 r1 r2 := by
  dsimp only [SvcSimDetMprotect]
  rw [execMprotectDirtySpan_setPhysMemAvail s m2 r1 r2 hwr hret]
  rcases execMprotectDirtySpan s r1 with _ | ⟨addr, span⟩
  · exact svcSimDet_id heq hpm
  · dsimp only
    exact svcSimDet_id (by rw [heq, setPhysMemAvail_dirtyIcacheRange])
      (by rw [dirtyIcacheRange_physMemAvail, hpm])

private theorem svcSimDetMprotect_budget {need avail1 avail2 : Nat} {s : State} {m2 : Nat}
    {ok1 ok2 : AsmCore.SyscallResult}
    (hmon : m2 ≤ s.physMemAvail → avail2 ≤ avail1)
    (hmonFwd : s.physMemAvail ≤ m2 → avail1 ≤ avail2)
    (hshift : ∀ delta, s.physMemAvail = m2 + delta → avail1 = avail2 + delta)
    (hshiftFwd : ∀ delta, m2 = s.physMemAvail + delta → avail2 = avail1 + delta)
    (hwr : ok1.writeRet = ok2.writeRet := by rfl)
    (hret : ok1.ret = ok2.ret := by rfl)
    (hok_eq : applySyscallResult (s.setPhysMemAvail m2) ok2 =
      (applySyscallResult s ok1).setPhysMemAvail (avail2 - need) := by rfl)
    (hok_pm : (applySyscallResult s ok1).physMemAvail = avail1 - need := by rfl) :
    SvcSimDetMprotect s m2
      (if !decide (need ≤ avail1) then AsmCore.SyscallResult.oom s.mem s.os else ok1)
      (if !decide (need ≤ avail2) then AsmCore.SyscallResult.oom s.mem (s.os.setPhysMemAvail m2) else ok2) := by
  dsimp only [SvcSimDetMprotect]
  by_cases h1ok : need ≤ avail1
  · simp only [h1ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ?_
    by_cases h2ok : need ≤ avail2
    · simp only [h2ok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [execMprotectDirtySpan_setPhysMemAvail s m2 ok1 ok2 hwr hret]
      refine Or.inr ⟨avail2 - need, ?_, fun delta hd => ?_, fun delta hd => ?_⟩
      · rcases execMprotectDirtySpan s ok1 with _ | ⟨addr, span⟩
        · exact hok_eq
        · dsimp only; rw [hok_eq, setPhysMemAvail_dirtyIcacheRange]
      · rw [match_dirtySpan_physMemAvail, hok_pm]
        have ha := hshift delta hd
        omega
      · rw [match_dirtySpan_physMemAvail, hok_pm]
        have ha := hshiftFwd delta hd
        omega
    · simp only [h2ok, decide_false, Bool.not_false, ↓reduceIte]
      exact Or.inl ⟨by cases execMprotectDirtySpan _ _ <;> rfl,
        Nat.lt_of_not_le fun hge => h2ok (Nat.le_trans h1ok (hmonFwd hge))⟩
  · simp only [h1ok, decide_false, Bool.not_false, ↓reduceIte]
    refine Or.inl ⟨by cases execMprotectDirtySpan _ _ <;> rfl, fun hle => ?_⟩
    have ha := hmon hle
    have h2bad : ¬ need ≤ avail2 := by omega
    simp only [h2bad, decide_false, Bool.not_false, ↓reduceIte]
    cases execMprotectDirtySpan _ _ <;> rfl

private theorem svcSimDetMprotect_mapped (s : State) (m2 : Nat)
    (prot : BitVec 64) (addr : BitVec 64) (span : Nat) (retCode : BitVec 64) :
    SvcSimDetMprotect s m2
      (AsmCore.execMprotectMapped prot s.mem s.os addr span retCode)
      (AsmCore.execMprotectMapped prot s.mem (s.os.setPhysMemAvail m2) addr span retCode) := by
  dsimp only [AsmCore.execMprotectMapped]
  simp only [osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_isStackByte, osSetPhys_rlimitDataExceeded]
  apply svcSimDetMprotect_of_ite
  · exact svcSimDetMprotect_of_ite svcSimDetMprotect_id
      (svcSimDetMprotect_of_ite (svcSimDetMprotect_of_ite svcSimDetMprotect_id svcSimDetMprotect_id) svcSimDetMprotect_id)
  apply svcSimDetMprotect_of_ite
  · exact svcSimDetMprotect_of_ite svcSimDetMprotect_id
      (svcSimDetMprotect_of_ite (svcSimDetMprotect_of_ite svcSimDetMprotect_id svcSimDetMprotect_id) svcSimDetMprotect_id)
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite
  · by_cases hgt : span > PAGE_SIZE <;> simp only [hgt, ↓reduceIte] <;> exact svcSimDetMprotect_id
  · exact svcSimDetMprotect_budget (fun h => h) (fun h => h) (fun _ h => h) (fun _ h => h)

private theorem svcSimRel_execMprotect : SvcSimRel (SvcRel.ofFn execMprotect) := by
  apply svcSimRel_of_det
  intro s m2
  change SvcSimDetMprotect s m2
    (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execMprotect arm64Abi (arm64Args (s.setPhysMemAvail m2)) (s.setPhysMemAvail m2).mem (s.setPhysMemAvail m2).os)
  dsimp only [AsmCore.execMprotect, arm64Abi, arm64Args]
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem,
    setPhysMemAvail_os, osSetPhys_touchesUnfaultedStack]
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_mapped s m2 _ _ _ _
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  apply svcSimDetMprotect_of_ite; · exact svcSimDetMprotect_id
  exact svcSimDetMprotect_mapped s m2 _ _ _ _

private theorem svcSimRel_execClockGettimeRel : SvcSimRel execClockGettimeRel := by
  intro s1 s1' m2 h
  dsimp only [execClockGettimeRel, AsmCore.execClockGettimeRel, arm64Abi, arm64Args] at h ⊢
  repeat rw [setPhysMemAvail_readReg64]
  repeat rw [setPhysMemAvail_mem]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h
        exact svcSimRel_of_ite h (fun h => svcSimRel_eq_id h rfl rfl) (fun h => svcSimRel_eq_id h rfl rfl)
      · rintro ⟨ts, hts⟩
        subst hts
        refine Or.inr ⟨_, ⟨ts, rfl⟩, Or.inr ⟨m2, ?_, fun _ hd => hd, fun _ hd => hd⟩⟩
        generalize encodeTimespec ts = bs
        rfl

private theorem svcSimRel_execGetrandomRel : SvcSimRel execGetrandomRel := by
  intro s1 s1' m2 h
  dsimp only [execGetrandomRel, AsmCore.execGetrandomRel, arm64Abi, arm64Args] at h ⊢
  repeat rw [setPhysMemAvail_readReg64]
  repeat rw [setPhysMemAvail_mem]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h
        apply svcSimRel_of_ite h
        · intro h; exact svcSimRel_eq_id h rfl rfl
        · intro h; exact svcSimRel_eq_id h rfl rfl
      · intro h
        apply svcSimRel_of_ite h
        · intro h
          apply svcSimRel_of_ite h
          · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h; exact svcSimRel_eq_id h rfl rfl
        · rintro ⟨bytes, hlen, hbytes⟩
          subst hbytes
          exact Or.inr ⟨_, ⟨bytes, hlen, rfl⟩, Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩

private theorem svcSimRel_execSchedGetaffinityRel : SvcSimRel execSchedGetaffinityRel := by
  intro s1 s1' m2 h
  dsimp only [execSchedGetaffinityRel, liftRel] at h ⊢
  rw [show arm64Args (s1.setPhysMemAvail m2) = arm64Args s1 from rfl]
  dsimp only [AsmCore.execSchedGetaffinityRel] at h ⊢
  simp only [setPhysMemAvail_mem, setPhysMemAvail_os]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · rintro ⟨nr, hge, hle, h⟩
    split at h
    · next hlt =>
      subst h
      exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, ↓reduceIte]; rfl⟩,
        Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
    · next hlt =>
      rcases h with rfl | h
      · exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, ↓reduceIte]; exact Or.inl rfl⟩,
          Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
      · split at h
        · next hpid =>
          subst h
          exact Or.inr ⟨_, ⟨nr, hge, hle, by simp only [hlt, hpid, ↓reduceIte]; exact Or.inr rfl⟩,
            Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
        · next hpid =>
          split at h
          · next hpid2 =>
            subst h
            exact Or.inr ⟨_, ⟨nr, hge, hle, by
              simp only [hlt, hpid, hpid2, ↓reduceIte]; exact Or.inr rfl⟩,
              Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
          · next hpid2 =>
            rcases h with rfl | h
            · exact Or.inr ⟨_, ⟨nr, hge, hle, by
                simp only [hlt, hpid, hpid2, ↓reduceIte]; exact Or.inr (Or.inl rfl)⟩,
                Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
            · split at h
              · next hcw =>
                split at h
                · next hcw1 =>
                  subst h
                  exact Or.inr ⟨_, ⟨nr, hge, hle, by
                    simp only [hlt, hpid, hpid2, hcw, hcw1, ↓reduceIte]
                    exact Or.inr (Or.inr rfl)⟩,
                    Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
                · next hcw1 =>
                  subst h
                  exact Or.inr ⟨_, ⟨nr, hge, hle, by
                    simp only [hlt, hpid, hpid2, hcw, hcw1, ↓reduceIte]
                    exact Or.inr (Or.inr rfl)⟩,
                    Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
              · next hcw =>
                rcases h with ⟨words, rfl⟩
                exact Or.inr ⟨_, ⟨nr, hge, hle, by
                  simp only [hlt, hpid, hpid2, hcw, ↓reduceIte]
                  exact Or.inr (Or.inr ⟨words, rfl⟩)⟩,
                  Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩

private theorem svcSimRel_execMmapAt (s1 s1' : State) (m2 : Nat)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat)
    (h : s1' = applySyscallResult s1
      (AsmCore.execMmapAt s1.mem s1.os base size prot baseMem reclaimed oldMapped oldData)) :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', s2' = applySyscallResult (s1.setPhysMemAvail m2)
          (AsmCore.execMmapAt s1.mem (s1.os.setPhysMemAvail m2) base size prot baseMem reclaimed oldMapped oldData) ∧
          s2'.status = .OutOfMemory)) ∨
    (∃ s2', s2' = applySyscallResult (s1.setPhysMemAvail m2)
        (AsmCore.execMmapAt s1.mem (s1.os.setPhysMemAvail m2) base size prot baseMem reclaimed oldMapped oldData) ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) := by
  dsimp only [AsmCore.execMmapAt] at h ⊢
  simp only [applySyscallResult_ite, osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded] at h ⊢
  by_cases hp : (prot == MMAP_PROT_NONE) = true
  · simp only [hp, ↓reduceIte] at h ⊢
    by_cases hlim : (decide (oldMapped < size) && s1.os.rlimitAsExceeded (size - oldMapped)) = true
    · simp only [hlim, ↓reduceIte] at h ⊢
      exact svcSimRel_eq_id h rfl rfl
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hrecl : (reclaimed == 0) = true
      · simp only [hrecl, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_id h rfl rfl
      · simp only [hrecl, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_shift h rfl
          (fun _ hd => by
            change s1.physMemAvail + reclaimed = m2 + reclaimed + _
            rw [hd, Nat.add_right_comm])
          (fun _ hd => by
            change m2 + reclaimed = s1.physMemAvail + reclaimed + _
            rw [hd, Nat.add_right_comm])
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hpr : (prot == MMAP_PROT_READ) = true
    · simp only [hpr, ↓reduceIte] at h ⊢
      by_cases hlim : (decide (oldMapped < size) && s1.os.rlimitAsExceeded (size - oldMapped)) = true
      · simp only [hlim, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_id h rfl rfl
      · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hrecl : (reclaimed == 0) = true
        · simp only [hrecl, ↓reduceIte] at h ⊢
          exact svcSimRel_eq_id h rfl rfl
        · simp only [hrecl, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact svcSimRel_eq_shift h rfl
            (fun _ hd => by
              change s1.physMemAvail + reclaimed = m2 + reclaimed + _
              rw [hd, Nat.add_right_comm])
            (fun _ hd => by
              change m2 + reclaimed = s1.physMemAvail + reclaimed + _
              rw [hd, Nat.add_right_comm])
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hlim : ((decide (oldMapped < size) && s1.os.rlimitAsExceeded (size - oldMapped)) ||
          s1.os.rlimitDataExceeded (size - oldMapped)) = true
      · simp only [hlim, ↓reduceIte] at h ⊢
        exact svcSimRel_eq_id h rfl rfl
      · simp only [hlim, Bool.false_eq_true, ↓reduceIte, applySyscallResult_ite] at h ⊢
        exact svcSimRel_budget_eq h (fun hle => Nat.add_le_add_right hle _)
          (fun hle => Nat.add_le_add_right hle _)
          (fun _ hd => by change s1.physMemAvail + _ = _ + _; rw [hd, Nat.add_right_comm])
          (fun _ hd => by change m2 + _ = s1.physMemAvail + _ + _; rw [hd, Nat.add_right_comm]) rfl rfl

private theorem svcSimRel_execMmapRel : SvcSimRel execMmapRel := by
  intro s1 s1' m2 h
  dsimp only [execMmapRel, liftRel, AsmCore.execMmapRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h; exact svcSimRel_eq_id h rfl rfl
      · intro h
        apply svcSimRel_of_ite h
        · intro h
          apply svcSimRel_of_ite h
          · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h
                apply svcSimRel_of_ite h
                · intro h
                  apply svcSimRel_of_or h
                  · intro h; exact svcSimRel_eq_id h rfl rfl
                  · intro h
                    apply svcSimRel_of_or h
                    · intro h; exact svcSimRel_eq_id h rfl rfl
                    · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                apply svcSimRel_of_ite h
                · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h
                  exact svcSimRel_execMmapAt s1 s1' m2 (s1.readReg64 Reg.x0)
                    (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat) (s1.readReg64 Reg.x2)
                    s1.mem 0 0 0 h
        · intro h
          apply svcSimRel_of_ite h
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                simpa only [osSetPhys_isStackByte] using
                  svcSimRel_execMmapAt s1 s1' m2 (s1.readReg64 Reg.x0)
                    (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat) (s1.readReg64 Reg.x2)
                    (s1.mem.unmapNonFrozen (s1.readReg64 Reg.x0) (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                    (s1.mem.countRw (s1.readReg64 Reg.x0) (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                    (s1.mem.countPerm (fun x => x.mapped) (s1.readReg64 Reg.x0)
                      (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                    (s1.mem.countDataRw s1.os.isStackByte (s1.readReg64 Reg.x0)
                      (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat))
                    h
          · intro h
            apply svcSimRel_of_or h
            · rintro ⟨base, hval, hbase⟩
              rcases svcSimRel_execMmapAt s1 s1' m2 base
                  (AsmCore.pageAlignUp (s1.readReg64 Reg.x1).toNat) (s1.readReg64 Reg.x2)
                  s1.mem 0 0 0 hbase with ⟨hoom, hback⟩ | ⟨s2', hs2', hrest⟩
              · refine Or.inl ⟨hoom, fun hle => ?_⟩
                obtain ⟨s2', hs2', hoom2⟩ := hback hle
                exact ⟨s2', ⟨base, hval, hs2'⟩, hoom2⟩
              · exact Or.inr ⟨s2', ⟨base, hval, hs2'⟩, hrest⟩
            · rintro ⟨hno, hoom⟩
              subst hoom
              exact Or.inl ⟨rfl, fun _ => ⟨(s1.setPhysMemAvail m2).setStatus .OutOfMemory, ⟨hno, rfl⟩, rfl⟩⟩

private theorem svcSimRel_execMremapRel : SvcSimRel execMremapRel := by
  intro s1 s1' m2 h
  dsimp only [execMremapRel, AsmCore.execMremapRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os,
    osSetPhys_physMemAvail, osSetPhys_totalVm, osSetPhys_dataVm,
    osSetPhys_isStackByte, osSetPhys_rlimitAsExceeded, osSetPhys_rlimitDataExceeded]
  apply svcSimRel_of_ite h
  · intro h; exact svcSimRel_eq_id h rfl rfl
  · intro h
    apply svcSimRel_of_ite h
    · intro h; exact svcSimRel_eq_id h rfl rfl
    · intro h
      apply svcSimRel_of_ite h
      · intro h; exact svcSimRel_eq_id h rfl rfl
      · intro h
        apply svcSimRel_of_or h
        · intro h; exact svcSimRel_eq_id h rfl rfl
        · intro h
          apply svcSimRel_of_ite h
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                apply svcSimRel_of_ite h
                · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h; exact svcSimRel_eq_id h rfl rfl
          · intro h
            apply svcSimRel_of_ite h
            · intro h; exact svcSimRel_eq_id h rfl rfl
            · intro h
              apply svcSimRel_of_ite h
              · intro h; exact svcSimRel_eq_id h rfl rfl
              · intro h
                apply svcSimRel_of_ite h
                · intro h; exact svcSimRel_eq_id h rfl rfl
                · intro h
                  apply svcSimRel_of_ite h
                  · intro h; exact svcSimRel_eq_id h rfl rfl
                  · intro h
                    apply svcSimRel_of_or h
                    · intro h; exact svcSimRel_eq_id h rfl rfl
                    · intro h
                      apply svcSimRel_of_ite h
                      · intro h
                        by_cases hle : Arm64.pageAlignUp (s1.readReg64 Reg.x2).toNat ≤
                            Arm64.pageAlignUp (s1.readReg64 Reg.x1).toNat
                        · simp only [hle, decide_true, ↓reduceIte] at h ⊢
                          exact svcSimRel_eq_shift h rfl
                            (fun _ hd => by
                              change s1.physMemAvail + _ - _ = _ + _
                              rw [hd, Nat.add_sub_assoc hle, Nat.add_right_comm, ← Nat.add_sub_assoc hle]
                              rfl)
                            (fun _ hd => by
                              change m2 + _ - _ = s1.physMemAvail + _ - _ + _
                              rw [hd, Nat.add_sub_assoc hle, Nat.add_right_comm, ← Nat.add_sub_assoc hle])
                        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          apply svcSimRel_of_ite h
                          · intro h; exact svcSimRel_eq_id h rfl rfl
                          · intro h
                            apply svcSimRel_of_ite h
                            · intro h; exact svcSimRel_eq_id h rfl rfl
                            · intro h
                              exact svcSimRel_budget_prop h (fun hle => Nat.add_le_add_right hle _)
                                (fun hle => Nat.add_le_add_right hle _)
                                (fun _ hd => by change s1.physMemAvail + _ = _ + _; rw [hd, Nat.add_right_comm])
                                (fun _ hd => by change m2 + _ = s1.physMemAvail + _ + _; rw [hd, Nat.add_right_comm]) rfl rfl
                      · intro h
                        apply svcSimRel_of_ite h
                        · intro h; exact svcSimRel_eq_id h rfl rfl
                        · intro h
                          apply svcSimRel_of_or h
                          · rintro ⟨newBase, hval, hbase⟩
                            simp only [applySyscallResult_ite] at hbase ⊢
                            rcases svcSimRel_budget_eq (m2 := m2)
                                (avail2 := m2 + Arm64.pageAlignUp (s1.readReg64 Reg.x1).toNat)
                                hbase (fun h => Nat.add_le_add_right h _)
                                (fun h => Nat.add_le_add_right h _)
                                (fun _ h => by change s1.physMemAvail + _ = _ + _; rw [h, Nat.add_right_comm])
                                (fun _ h => by change m2 + _ = s1.physMemAvail + _ + _; rw [h, Nat.add_right_comm]) rfl rfl with
                              ⟨hoom, hback⟩ | ⟨s2', hs2', hrest⟩
                            · refine Or.inl ⟨hoom, fun hle => ?_⟩
                              obtain ⟨s2', hs2', hoom2⟩ := hback hle
                              exact ⟨s2', ⟨newBase, hval, hs2'⟩, hoom2⟩
                            · exact Or.inr ⟨s2', ⟨newBase, hval, hs2'⟩, hrest⟩
                          · rintro ⟨hno, henomem⟩
                            subst henomem
                            exact Or.inr ⟨_, ⟨hno, rfl⟩, Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩

private theorem svcSimRel_dispatch :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, SvcSimRel p.2) →
      SvcSimRel (Syscall.dispatch table)
  | [], _ => fun s1 s1' m2 h => by
    unfold Syscall.dispatch List.find? at h ⊢
    exact svcSimRel_eq_id h rfl rfl
  | (nr, rel) :: rest, hall => by
    intro s1 s1' m2 h
    unfold Syscall.dispatch List.find? at h ⊢
    rw [setPhysMemAvail_readReg64]
    cases hmatch : nr == s1.readReg64 Reg.x8
    · simp only [hmatch] at h ⊢
      exact svcSimRel_dispatch rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s1 s1' m2 h
    · simp only [hmatch] at h ⊢
      exact hall (nr, rel) (List.Mem.head _) s1 s1' m2 h

private theorem svcSimRel_execDevUrandomReadRel {s1 s1' : State} {m2 : Nat}
    {buf count : BitVec 64} {pos : Nat} {acc : FdAccessMode} :
    AsmCore.execDevUrandomReadRel arm64Abi buf count pos acc s1.mem s1.os
      (fun r => s1' = applySyscallResult s1 r) →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', AsmCore.execDevUrandomReadRel arm64Abi buf count pos acc s1.mem (s1.os.setPhysMemAvail m2)
          (fun r => s2' = applySyscallResult (s1.setPhysMemAvail m2) r) ∧
          s2'.status = .OutOfMemory)) ∨
    ∃ s2', AsmCore.execDevUrandomReadRel arm64Abi buf count pos acc s1.mem (s1.os.setPhysMemAvail m2)
      (fun r => s2' = applySyscallResult (s1.setPhysMemAvail m2) r) ∧
      ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
  dsimp only [AsmCore.execDevUrandomReadRel, arm64Abi]
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  refine svcSimRel_of_ite'
    (svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)) ?_
  exact svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl)

private theorem svcSimRel_execReadRel : SvcSimRel execReadRel := by
  intro s1 s1' m2 h
  dsimp only [execReadRel, AsmCore.execReadRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ =>
    exact svcSimRel_of_physMemInv physMemInv_execRead s1 s1' m2
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only
    refine svcSimRel_of_ite' svcSimRel_execDevUrandomReadRel ?_
    exact svcSimRel_of_physMemInv physMemInv_execRead s1 s1' m2

private theorem svcSimRel_execPread64Rel : SvcSimRel execPread64Rel := by
  intro s1 s1' m2 h
  dsimp only [execPread64Rel, AsmCore.execPread64Rel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (by cases s1.os.fs.stdioKindOf fd desc <;>
      first | exact svcSimRel_eq_id' rfl rfl | exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)) ?_
    refine svcSimRel_of_ite' (by repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)) ?_
    refine svcSimRel_of_ite' svcSimRel_execDevUrandomReadRel ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    cases s1.os.fs.tree.inodes desc.ino with
    | none =>
      dsimp only; repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)
    | some inode =>
      rcases inode with ⟨_, content⟩
      cases content with
      | opaqueFile _ =>
        refine svcSimRel_of_ite' (svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl)) ?_
        exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)
      | _ =>
        dsimp only; repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)

private theorem svcSimRel_execGetdents64Rel : SvcSimRel execGetdents64Rel := by
  intro s1 s1' m2 h
  dsimp only [execGetdents64Rel, AsmCore.execGetdents64Rel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    cases desc.kind with
    | localDir =>
      cases s1.os.fs.tree.pathOf desc.ino with
      | none => exact svcSimRel_eq_id' rfl rfl
      | some dirPath =>
        dsimp only
        cases desc.dirSnapshot with
        | some snap =>
          cases snap with
          | invalidated => exact svcSimRel_eq_id' rfl rfl
          | active _ _ =>
            dsimp only
            repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)
        | none =>
          dsimp only
          refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
          refine svcSimRel_of_exists' fun _ => svcSimRel_of_and' ?_
          repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execReadlinkatRel : SvcSimRel execReadlinkatRel := by
  intro s1 s1' m2 h
  dsimp only [execReadlinkatRel, AsmCore.execReadlinkatRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  cases readCString s1.mem (s1.readReg64 Reg.x1) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok _ =>
    dsimp only
    cases resolveAtPath s1.os.fs ((s1.readReg64 Reg.x0).truncate 32) _ (followLast := false) (allowEmpty := true) with
    | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
    | ok res =>
      rcases res with ⟨_, _, target?⟩
      cases target? with
      | none => exact svcSimRel_eq_id' rfl rfl
      | some targetIno =>
        dsimp only
        cases s1.os.fs.tree.inodes targetIno with
        | none => exact svcSimRel_eq_id' rfl rfl
        | some inode =>
          dsimp only
          cases inode.content with
          | symlink _ => repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)
          | opaqueSymlink _ =>
            refine svcSimRel_of_ite' (svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)) ?_
            exact svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl))
          | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execPpollRel : SvcSimRel execPpollRel := by
  intro s1 s1' m2 h
  dsimp only [execPpollRel, AsmCore.execPpollRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  have hpost : ∀ (tvSec tvNsec : BitVec 64) (isZero : Bool),
      (let ufds := s1.readReg64 Reg.x0
       let nfds := ((s1.readReg64 Reg.x1).truncate 32).toNat
       let tsp := s1.readReg64 Reg.x2
       let sigmask := s1.readReg64 Reg.x3
       let sigsetsize := s1.readReg64 Reg.x4
       let vaLim := arm64Abi.userVaLimit.toNat
       let finishTsp (os : LinuxOsState) (st : State) (r : State)
           (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
           (m1 : Memory) (ret : BitVec 64) : Prop :=
         if tsp == 0#64 || isZeroTimeout then
           r = applySyscallResult st (AsmCore.SyscallResult.retVal m1 os ret)
         else if !s1.mem.canWrite tsp 16 then
           if !s1.mem.canWrite tsp 1 then
             r = applySyscallResult st (AsmCore.SyscallResult.retVal m1 os ret)
           else
             r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll partial tsp writeback fault")
         else
           ∃ remSec remNsec : BitVec 64,
             !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
             (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
             r = applySyscallResult st (AsmCore.SyscallResult.retVal
               (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
       let checkPostTsp (os : LinuxOsState) (st : State) (r : State) : Prop :=
         if sigmask != 0#64 && sigsetsize != 8#64 then
           r = applySyscallResult st (AsmCore.SyscallResult.retVal s1.mem os (-EINVAL))
         else if sigmask != 0#64 then
           if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s1.mem.allPerm (·.r) sigmask 8 then
             r = applySyscallResult st (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET)
           else
             r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll (non-null sigmask)")
         else if nfds > FsState.maxOpenFds then
           finishTsp os st r tvSec tvNsec isZero s1.mem (-EINVAL)
         else if nfds == 0 then
           if !decide (ufds.toNat ≤ vaLim) then
             finishTsp os st r tvSec tvNsec isZero s1.mem EFAULT_RET
           else if isZero then
             r = applySyscallResult st (AsmCore.SyscallResult.retVal s1.mem os 0#64)
           else if tsp == 0#64 then
             r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll (null timeout)")
           else
             finishTsp os st r tvSec tvNsec false s1.mem 0#64 ∨
             finishTsp os st r tvSec tvNsec false s1.mem (-EINTR)
         else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s1.mem.allPerm (·.r) ufds (nfds * 8) then
           finishTsp os st r tvSec tvNsec isZero s1.mem EFAULT_RET
         else if !s1.mem.canRead ufds (nfds * 8) then
           r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "ppoll ufds in lazy-free memory")
         else
           let runRel : Prop :=
             let allRelOk := (List.range nfds).all fun i =>
               let entry := ufds + BitVec.ofNat 64 (i * 8)
               let fd := s1.mem.read32 entry
               let events := s1.mem.read16 (entry + 4#64)
               if fd.slt 0#32 then true
               else
                 match s1.os.fs.fds (fd.zeroExtend 64) with
                 | none => !decide (fd.toNat < 3) || s1.os.fs.isStdioClosed fd.toNat
                 | some desc =>
                   match desc.kind with
                   | .oPath => true
                   | .socket sock =>
                     sock.isPollable &&
                       (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                   | _ => false
             let hasPollableSock := (List.range nfds).any fun i =>
               let fd := s1.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
               if fd.slt 0#32 then false
               else
                 match s1.os.fs.fds (fd.zeroExtend 64) with
                 | some desc =>
                   match desc.kind with
                   | .socket sock => sock.isPollable
                   | _ => false
                 | none => false
             if allRelOk && hasPollableSock then
               if !allPpollReventsWritable s1.mem ufds nfds then
                 if !anyPpollReventsWritable s1.mem ufds nfds then
                   finishTsp os st r tvSec tvNsec isZero s1.mem EFAULT_RET
                 else
                   r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll partial revents fault")
               else if isZero then
                 ∃ revs : List (BitVec 16),
                   revs.length = nfds ∧
                   ValidPollRevents s1.os.fs ufds s1.mem revs ∧
                   r = applySyscallResult st (AsmCore.SyscallResult.retVal (writePollRevents s1.mem ufds revs) os
                     (BitVec.ofNat 64 (revs.countP (· != 0#16))))
               else if tsp == 0#64 then
                 r = applySyscallResult st (AsmCore.SyscallResult.retVal
                   (writePollRevents s1.mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
                 ∃ revs : List (BitVec 16),
                   revs.length = nfds ∧
                   ValidPollRevents s1.os.fs ufds s1.mem revs ∧
                   revs.countP (· != 0#16) > 0 ∧
                   r = applySyscallResult st (AsmCore.SyscallResult.retVal (writePollRevents s1.mem ufds revs) os
                     (BitVec.ofNat 64 (revs.countP (· != 0#16))))
               else
                 finishTsp os st r tvSec tvNsec false
                   (writePollRevents s1.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
                 ∃ revs : List (BitVec 16),
                   revs.length = nfds ∧
                   ValidPollRevents s1.os.fs ufds s1.mem revs ∧
                   finishTsp os st r tvSec tvNsec false (writePollRevents s1.mem ufds revs)
                     (BitVec.ofNat 64 (revs.countP (· != 0#16)))
             else if tsp == 0#64 then
               r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll (null timeout)")
             else if !isZero then
               r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll (non-zero timeout)")
             else
               r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll")
           if isZero then
             match evalPpollEntries s1.os.fs s1.mem ufds nfds 0 0 with
             | some (m', count) =>
               if !allPpollReventsWritable s1.mem ufds nfds then
                 if !anyPpollReventsWritable s1.mem ufds nfds then
                   r = applySyscallResult st (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET)
                 else
                   r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll partial revents fault")
               else
                 r = applySyscallResult st (AsmCore.SyscallResult.retVal m' os (BitVec.ofNat 64 count))
             | none => runRel
           else
             runRel
       checkPostTsp s1.os s1 s1' →
       (s1'.status = .OutOfMemory ∧
         (m2 ≤ s1.physMemAvail → ∃ s2', checkPostTsp (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
       ∃ s2', checkPostTsp (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧
         ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
           ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
             (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
             (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) := by
    intro tvSec tvNsec isZero
    dsimp only
    have hfinish : ∀ (isZ : Bool) (m1 : Memory) (ret : BitVec 64),
        let f (os : LinuxOsState) (st : State) (r : State) : Prop :=
          let tsp := s1.readReg64 Reg.x2
          if tsp == 0#64 || isZ then
            r = applySyscallResult st (AsmCore.SyscallResult.retVal m1 os ret)
          else if !s1.mem.canWrite tsp 16 then
            if !s1.mem.canWrite tsp 1 then
              r = applySyscallResult st (AsmCore.SyscallResult.retVal m1 os ret)
            else
              r = applySyscallResult st (AsmCore.SyscallResult.trap s1.mem os "unmodeled ppoll partial tsp writeback fault")
          else
            ∃ remSec remNsec : BitVec 64,
              !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
              (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
              r = applySyscallResult st (AsmCore.SyscallResult.retVal
                (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
        f s1.os s1 s1' →
        (s1'.status = .OutOfMemory ∧
          (m2 ≤ s1.physMemAvail → ∃ s2', f (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
        ∃ s2', f (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧
          ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
            ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
              (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
              (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
      intro isZ m1 ret
      dsimp only
      repeat (first
        | exact svcSimRel_eq_id' rfl rfl
        | refine svcSimRel_of_ite' ?_ ?_
        | refine svcSimRel_of_exists' fun _ => ?_
        | refine svcSimRel_of_and' ?_)
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)) ?_
    refine svcSimRel_of_ite' (hfinish isZero s1.mem (-EINVAL)) ?_
    refine svcSimRel_of_ite' (by
      refine svcSimRel_of_ite' (hfinish isZero s1.mem EFAULT_RET) ?_
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      exact svcSimRel_of_or' (hfinish false s1.mem 0#64) (hfinish false s1.mem (-EINTR))) ?_
    refine svcSimRel_of_ite' (hfinish isZero s1.mem EFAULT_RET) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' ?_ ?_
    · cases evalPpollEntries s1.os.fs s1.mem (s1.readReg64 Reg.x0) ((s1.readReg64 Reg.x1).truncate 32).toNat 0 0 with
      | some p =>
        rcases p with ⟨_, _⟩
        repeat (first | exact svcSimRel_eq_id' rfl rfl | refine svcSimRel_of_ite' ?_ ?_)
      | none =>
        repeat (first
          | exact svcSimRel_eq_id' rfl rfl
          | exact hfinish isZero s1.mem EFAULT_RET
          | exact hfinish false _ (-EINTR)
          | exact hfinish false _ _
          | refine svcSimRel_of_ite' ?_ ?_
          | refine svcSimRel_of_or' ?_ ?_
          | refine svcSimRel_of_exists' fun _ => ?_
          | refine svcSimRel_of_and' ?_)
    · repeat (first
        | exact svcSimRel_eq_id' rfl rfl
        | exact hfinish isZero s1.mem EFAULT_RET
        | exact hfinish false _ (-EINTR)
        | exact hfinish false _ _
        | refine svcSimRel_of_ite' ?_ ?_
        | refine svcSimRel_of_or' ?_ ?_
        | refine svcSimRel_of_exists' fun _ => ?_
        | refine svcSimRel_of_and' ?_)
  revert h
  refine svcSimRel_of_ite' (hpost 0#64 0#64 false) ?_
  cases readTimespec s1.mem (s1.readReg64 Reg.x2) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨tvSec, tvNsec⟩
    dsimp only
    exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (hpost tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64))

private theorem svcSimRel_execConnectRel : SvcSimRel execConnectRel := by
  intro s1 s1' m2 h
  unfold execConnectRel at h ⊢
  simp only [show arm64Args (s1.setPhysMemAvail m2) = arm64Args s1 from rfl,
    setPhysMemAvail_mem, setPhysMemAvail_os]
  dsimp only [AsmCore.execConnectRel, arm64Abi, arm64Args] at h ⊢
  rw [osSetPhys_fs]
  revert h
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ => exact svcSimRel_eq_id' rfl rfl
      | inet st sockState =>
        dsimp only
        refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
        refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
        cases st <;> cases sockState <;> try exact svcSimRel_eq_id' rfl rfl
        all_goals (
          refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
          cases decodeSockaddrIn? (s1.mem.readBytes (s1.readReg64 Reg.x1) 16) with
          | none => exact svcSimRel_eq_id' rfl rfl
          | some _ =>
            repeat (first
              | exact svcSimRel_eq_id' rfl rfl
              | refine svcSimRel_of_or' ?_ ?_
              | refine svcSimRel_of_exists' fun _ => ?_
              | refine svcSimRel_of_and' ?_))
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execSendtoRel : SvcSimRel execSendtoRel := by
  intro s1 s1' m2 h
  dsimp only [execSendtoRel, AsmCore.execSendtoRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs,
    osSetPhys_sigMask, osSetPhys_getSigAction]
  have hepipe_eq :
      let flags := (s1.readReg64 Reg.x3).truncate 32
      let e1 : AsmCore.SyscallResult :=
        if (flags &&& MSG_NOSIGNAL) != 0#32 then
          AsmCore.SyscallResult.retVal s1.mem s1.os (-EPIPE)
        else
          let blocked := (s1.os.sigMask &&& (1#64 <<< 12)) != 0#64
          let act := s1.os.getSigAction 13#32
          if !blocked && act.handler == 1#64 then
            AsmCore.SyscallResult.retVal s1.mem s1.os (-EPIPE)
          else if !blocked && act.handler == 0#64 then
            AsmCore.SyscallResult.halt s1.mem s1.os (.Signaled 13#7)
          else
            AsmCore.SyscallResult.trap s1.mem s1.os "unmodeled blocked or caught SIGPIPE"
      let e2 : AsmCore.SyscallResult :=
        if (flags &&& MSG_NOSIGNAL) != 0#32 then
          AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (-EPIPE)
        else
          let blocked := (s1.os.sigMask &&& (1#64 <<< 12)) != 0#64
          let act := s1.os.getSigAction 13#32
          if !blocked && act.handler == 1#64 then
            AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (-EPIPE)
          else if !blocked && act.handler == 0#64 then
            AsmCore.SyscallResult.halt s1.mem (s1.os.setPhysMemAvail m2) (.Signaled 13#7)
          else
            AsmCore.SyscallResult.trap s1.mem (s1.os.setPhysMemAvail m2) "unmodeled blocked or caught SIGPIPE"
      applySyscallResult (s1.setPhysMemAvail m2) e2 = (applySyscallResult s1 e1).setPhysMemAvail m2 ∧
      (applySyscallResult s1 e1).physMemAvail = s1.physMemAvail := by
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  have hdoSend : ∀ (st : SocketType),
      (let buf := s1.readReg64 Reg.x1
       let len' := min (s1.readReg64 Reg.x2).toNat MAX_RW_COUNT
       let flags := (s1.readReg64 Reg.x3).truncate 32
       let epipeRes : AsmCore.SyscallResult :=
         if (flags &&& MSG_NOSIGNAL) != 0#32 then
           AsmCore.SyscallResult.retVal s1.mem s1.os (-EPIPE)
         else
           let blocked := (s1.os.sigMask &&& (1#64 <<< 12)) != 0#64
           let act := s1.os.getSigAction 13#32
           if !blocked && act.handler == 1#64 then
             AsmCore.SyscallResult.retVal s1.mem s1.os (-EPIPE)
           else if !blocked && act.handler == 0#64 then
             AsmCore.SyscallResult.halt s1.mem s1.os (.Signaled 13#7)
           else
             AsmCore.SyscallResult.trap s1.mem s1.os "unmodeled blocked or caught SIGPIPE"
       let sendErr : Prop :=
         ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
           s1' = applySyscallResult s1 (if st == .stream && e == EPIPE then epipeRes else AsmCore.SyscallResult.retVal s1.mem s1.os (-e))
       if len' > 0 && !s1.mem.allPerm (·.r) buf len' then
         if !s1.mem.allPerm (·.r) buf 1 || st != .stream then
           s1' = applySyscallResult s1 (AsmCore.SyscallResult.retVal s1.mem s1.os EFAULT_RET) ∨ sendErr
         else
           s1' = applySyscallResult s1 (AsmCore.SyscallResult.trap s1.mem s1.os "unmodeled sendto partial-fault short send")
       else if len' > 0 && !s1.mem.canRead buf len' then
         s1' = applySyscallResult s1 (AsmCore.SyscallResult.trap s1.mem s1.os "sendto buf in lazy-free memory")
       else
         ((if st == .stream then
             ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
               s1' = applySyscallResult s1 (AsmCore.SyscallResult.retVal s1.mem s1.os (BitVec.ofNat 64 n))
           else
             s1' = applySyscallResult s1 (AsmCore.SyscallResult.retVal s1.mem s1.os (BitVec.ofNat 64 len'))) ∨
          sendErr)) →
      let Q (s2' : State) : Prop :=
        let buf := s1.readReg64 Reg.x1
        let len' := min (s1.readReg64 Reg.x2).toNat MAX_RW_COUNT
        let flags := (s1.readReg64 Reg.x3).truncate 32
        let epipeRes : AsmCore.SyscallResult :=
          if (flags &&& MSG_NOSIGNAL) != 0#32 then
            AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (-EPIPE)
          else
            let blocked := (s1.os.sigMask &&& (1#64 <<< 12)) != 0#64
            let act := s1.os.getSigAction 13#32
            if !blocked && act.handler == 1#64 then
              AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (-EPIPE)
            else if !blocked && act.handler == 0#64 then
              AsmCore.SyscallResult.halt s1.mem (s1.os.setPhysMemAvail m2) (.Signaled 13#7)
            else
              AsmCore.SyscallResult.trap s1.mem (s1.os.setPhysMemAvail m2) "unmodeled blocked or caught SIGPIPE"
        let sendErr : Prop :=
          ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
            s2' = applySyscallResult (s1.setPhysMemAvail m2) (if st == .stream && e == EPIPE then epipeRes else AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (-e))
        if len' > 0 && !s1.mem.allPerm (·.r) buf len' then
          if !s1.mem.allPerm (·.r) buf 1 || st != .stream then
            s2' = applySyscallResult (s1.setPhysMemAvail m2) (AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) EFAULT_RET) ∨ sendErr
          else
            s2' = applySyscallResult (s1.setPhysMemAvail m2) (AsmCore.SyscallResult.trap s1.mem (s1.os.setPhysMemAvail m2) "unmodeled sendto partial-fault short send")
        else if len' > 0 && !s1.mem.canRead buf len' then
          s2' = applySyscallResult (s1.setPhysMemAvail m2) (AsmCore.SyscallResult.trap s1.mem (s1.os.setPhysMemAvail m2) "sendto buf in lazy-free memory")
        else
          ((if st == .stream then
              ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
                s2' = applySyscallResult (s1.setPhysMemAvail m2) (AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (BitVec.ofNat 64 n))
            else
              s2' = applySyscallResult (s1.setPhysMemAvail m2) (AsmCore.SyscallResult.retVal s1.mem (s1.os.setPhysMemAvail m2) (BitVec.ofNat 64 len'))) ∨
           sendErr)
      (s1'.status = .OutOfMemory ∧
        (m2 ≤ s1.physMemAvail → ∃ s2', Q s2' ∧ s2'.status = .OutOfMemory)) ∨
      ∃ s2', Q s2' ∧
        ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
          ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
            (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
    intro st
    dsimp only
    refine svcSimRel_of_ite' (svcSimRel_of_ite' (svcSimRel_of_or' (svcSimRel_eq_id' rfl rfl) ?_) (svcSimRel_eq_id' rfl rfl)) ?_
    · refine svcSimRel_of_exists' fun e => svcSimRel_of_and' ?_
      by_cases hse : (st == .stream && e == EPIPE) = true
      · simp only [hse, ↓reduceIte]
        exact svcSimRel_eq_id' hepipe_eq.1 hepipe_eq.2
      · simp only [hse, Bool.false_eq_true, ↓reduceIte]
        exact svcSimRel_eq_id' rfl rfl
    refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
    refine svcSimRel_of_or' ?_ ?_
    · refine svcSimRel_of_ite' (svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl))
        (svcSimRel_eq_id' rfl rfl)
    · refine svcSimRel_of_exists' fun e => svcSimRel_of_and' ?_
      by_cases hse : (st == .stream && e == EPIPE) = true
      · simp only [hse, ↓reduceIte]
        exact svcSimRel_eq_id' hepipe_eq.1 hepipe_eq.2
      · simp only [hse, Bool.false_eq_true, ↓reduceIte]
        exact svcSimRel_eq_id' rfl rfl
  revert h
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      cases sock with
      | unix st => exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (hdoSend st)
      | inet st sockState =>
        cases st <;> cases sockState <;> try exact svcSimRel_eq_id' rfl rfl
        · exact svcSimRel_eq_id' hepipe_eq.1 hepipe_eq.2
        · exact hdoSend .stream
        · exact svcSimRel_eq_id' hepipe_eq.1 hepipe_eq.2
        all_goals (
          refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
          refine svcSimRel_of_ite' ?_ ?_
          · refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
            cases decodeSockaddrInOrUnspec? (s1.mem.readBytes (s1.readReg64 Reg.x4) 16) with
            | none => exact svcSimRel_eq_id' rfl rfl
            | some _ =>
              refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
              refine svcSimRel_of_ite' (svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl)) ?_
              exact hdoSend .dgram
          · first
            | exact svcSimRel_of_ite' (svcSimRel_of_exists' fun _ => svcSimRel_of_and' (svcSimRel_eq_id' rfl rfl)) (hdoSend .dgram)
            | exact svcSimRel_eq_id' rfl rfl)
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execRecvfromRel : SvcSimRel execRecvfromRel := by
  intro s1 s1' m2 h
  unfold execRecvfromRel at h ⊢
  simp only [show arm64Args (s1.setPhysMemAvail m2) = arm64Args s1 from rfl,
    setPhysMemAvail_mem, setPhysMemAvail_os]
  dsimp only [AsmCore.execRecvfromRel, arm64Abi, arm64Args] at h ⊢
  rw [osSetPhys_fs]
  have hdoRecv : ∀ (st : SocketType) (peer? : Option SockaddrIn),
      (let buf := s1.readReg64 Reg.x1
       let len' := min (s1.readReg64 Reg.x2).toNat MAX_RW_COUNT
       let flags := (s1.readReg64 Reg.x3).truncate 32
       let srcAddr := s1.readReg64 Reg.x4
       let addrlenPtr := s1.readReg64 Reg.x5
       let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
       let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
       let body (os : LinuxOsState) (stState : State) (r : State) : Prop :=
         let recvErr : Prop :=
           ∃ e : BitVec 64,
             (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
             r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os (-e))
         let checkSrcAddr (bufWritable : Bool) : Prop :=
           if srcAddr == 0#64 then
             if bufWritable then
               (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                 (if hasTrunc && (st == .dgram || st == .seqpacket) then
                   origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                  else
                   origLen ≤ len' ∧ outBytes.length = origLen) ∧
                 r = applySyscallResult stState (AsmCore.SyscallResult.retVal (s1.mem.writeBytes buf outBytes) os (BitVec.ofNat 64 origLen))) ∨
               recvErr
             else
               r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET) ∨
               recvErr ∨
               r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os 0#64)
           else
             match peer? with
             | none =>
               r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
             | some peer =>
               let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
                 if bufWritable then
                   (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                     r = applySyscallResult stState (AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) os errRet)) ∨
                   recvErr
                 else
                   r = applySyscallResult stState (AsmCore.SyscallResult.retVal mBase os EFAULT_RET) ∨
                   r = applySyscallResult stState (AsmCore.SyscallResult.retVal mBase os errRet) ∨
                   recvErr
               if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s1.mem.allPerm (·.r) addrlenPtr 4 then
                 failSrc s1.mem EFAULT_RET
               else if !s1.mem.canRead addrlenPtr 4 then
                 r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "recvfrom addrlen in lazy-free memory")
               else
                 let userLen := s1.mem.read32 addrlenPtr
                 if userLen.slt 0#32 then
                   failSrc s1.mem (-EINVAL)
                 else
                   let klen : Nat := if st == .dgram then 16 else 0
                   let copyLen := min userLen.toNat klen
                   if !s1.mem.canWrite addrlenPtr 4 then
                     if !s1.mem.canWrite addrlenPtr 1 then
                       failSrc s1.mem EFAULT_RET
                     else
                       r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom partial-fault addrlen")
                   else
                     let mLen := s1.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                     if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                         !s1.mem.canWrite srcAddr copyLen) then
                       if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s1.mem.canWrite srcAddr 1 then
                         failSrc mLen EFAULT_RET
                       else
                         r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom partial-fault srcAddr")
                     else
                       let sinBytes := encodeSockaddrIn peer
                       let applySrc (m : Memory) : Memory :=
                         let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                         if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                       if bufWritable then
                         (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                           (if hasTrunc && (st == .dgram || st == .seqpacket) then
                             origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                            else
                             origLen ≤ len' ∧ outBytes.length = origLen) ∧
                           r = applySyscallResult stState (AsmCore.SyscallResult.retVal
                             (applySrc (s1.mem.writeBytes buf outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                         recvErr
                       else
                         r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET) ∨
                         recvErr ∨
                         r = applySyscallResult stState (AsmCore.SyscallResult.retVal (applySrc s1.mem) os 0#64)
         if len' > 0 && !s1.mem.canWrite buf len' then
           if !s1.mem.canWrite buf 1 then
             checkSrcAddr false
           else
             r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom partial-fault buf")
         else
           checkSrcAddr true
       body s1.os s1 s1' →
       (s1'.status = .OutOfMemory ∧
         (m2 ≤ s1.physMemAvail → ∃ s2', body (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
       ∃ s2', body (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧
         ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
           ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
             (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
             (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta))) := by
    intro st peer?
    dsimp only
    have hcheckSrc : ∀ (bufWritable : Bool),
        let buf := s1.readReg64 Reg.x1
        let len' := min (s1.readReg64 Reg.x2).toNat MAX_RW_COUNT
        let flags := (s1.readReg64 Reg.x3).truncate 32
        let srcAddr := s1.readReg64 Reg.x4
        let addrlenPtr := s1.readReg64 Reg.x5
        let vaLim := (BitVec.ofNat 64 USER_VA_LIMIT).toNat
        let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
        let f (os : LinuxOsState) (stState : State) (r : State) : Prop :=
          let recvErr : Prop :=
            ∃ e : BitVec 64,
              (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
              r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os (-e))
          if srcAddr == 0#64 then
            if bufWritable then
              (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                (if hasTrunc && (st == .dgram || st == .seqpacket) then
                  origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                 else
                  origLen ≤ len' ∧ outBytes.length = origLen) ∧
                r = applySyscallResult stState (AsmCore.SyscallResult.retVal (s1.mem.writeBytes buf outBytes) os (BitVec.ofNat 64 origLen))) ∨
              recvErr
            else
              r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET) ∨
              recvErr ∨
              r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os 0#64)
          else
            match peer? with
            | none =>
              r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
            | some peer =>
              let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
                if bufWritable then
                  (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                    r = applySyscallResult stState (AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) os errRet)) ∨
                  recvErr
                else
                  r = applySyscallResult stState (AsmCore.SyscallResult.retVal mBase os EFAULT_RET) ∨
                  r = applySyscallResult stState (AsmCore.SyscallResult.retVal mBase os errRet) ∨
                  recvErr
              if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !s1.mem.allPerm (·.r) addrlenPtr 4 then
                failSrc s1.mem EFAULT_RET
              else if !s1.mem.canRead addrlenPtr 4 then
                r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "recvfrom addrlen in lazy-free memory")
              else
                let userLen := s1.mem.read32 addrlenPtr
                if userLen.slt 0#32 then
                  failSrc s1.mem (-EINVAL)
                else
                  let klen : Nat := if st == .dgram then 16 else 0
                  let copyLen := min userLen.toNat klen
                  if !s1.mem.canWrite addrlenPtr 4 then
                    if !s1.mem.canWrite addrlenPtr 1 then
                      failSrc s1.mem EFAULT_RET
                    else
                      r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom partial-fault addrlen")
                  else
                    let mLen := s1.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                        !s1.mem.canWrite srcAddr copyLen) then
                      if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !s1.mem.canWrite srcAddr 1 then
                        failSrc mLen EFAULT_RET
                      else
                        r = applySyscallResult stState (AsmCore.SyscallResult.trap s1.mem os "unmodeled recvfrom partial-fault srcAddr")
                    else
                      let sinBytes := encodeSockaddrIn peer
                      let applySrc (m : Memory) : Memory :=
                        let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                        if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                      if bufWritable then
                        (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                          (if hasTrunc && (st == .dgram || st == .seqpacket) then
                            origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                           else
                            origLen ≤ len' ∧ outBytes.length = origLen) ∧
                          r = applySyscallResult stState (AsmCore.SyscallResult.retVal
                            (applySrc (s1.mem.writeBytes buf outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                        recvErr
                      else
                        r = applySyscallResult stState (AsmCore.SyscallResult.retVal s1.mem os EFAULT_RET) ∨
                        recvErr ∨
                        r = applySyscallResult stState (AsmCore.SyscallResult.retVal (applySrc s1.mem) os 0#64)
        f s1.os s1 s1' →
        (s1'.status = .OutOfMemory ∧
          (m2 ≤ s1.physMemAvail → ∃ s2', f (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
        ∃ s2', f (s1.os.setPhysMemAvail m2) (s1.setPhysMemAvail m2) s2' ∧
          ((s2'.status = .OutOfMemory ∧ m2 < s1.physMemAvail) ∨
            ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
              (∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) ∧
              (∀ delta, m2 = s1.physMemAvail + delta → m2' = s1'.physMemAvail + delta)) := by
      intro bufWritable
      dsimp only
      refine svcSimRel_of_ite' ?_ ?_
      · repeat (first
          | exact svcSimRel_eq_id' rfl rfl
          | refine svcSimRel_of_ite' ?_ ?_
          | refine svcSimRel_of_or' ?_ ?_
          | refine svcSimRel_of_exists' fun _ => ?_
          | refine svcSimRel_of_and' ?_)
      · cases peer? with
        | none => exact svcSimRel_eq_id' rfl rfl
        | some _ =>
          repeat (first
            | exact svcSimRel_eq_id' rfl rfl
            | refine svcSimRel_of_ite' ?_ ?_
            | refine svcSimRel_of_or' ?_ ?_
            | refine svcSimRel_of_exists' fun _ => ?_
            | refine svcSimRel_of_and' ?_)
    exact svcSimRel_of_ite' (svcSimRel_of_ite' (hcheckSrc false) (svcSimRel_eq_id' rfl rfl)) (hcheckSrc true)
  revert h
  refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      cases sock with
      | unix st => exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (hdoRecv st none)
      | inet st sockState =>
        cases st <;> cases sockState <;> try exact svcSimRel_eq_id' rfl rfl
        · exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl))
        · rename_i peer
          exact svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) (hdoRecv .stream (some peer))
        · repeat (first
            | exact svcSimRel_eq_id' rfl rfl
            | refine svcSimRel_of_ite' ?_ ?_
            | refine svcSimRel_of_or' ?_ ?_
            | refine svcSimRel_of_exists' fun _ => ?_
            | refine svcSimRel_of_and' ?_)
        · rename_i peer
          exact hdoRecv .dgram (some peer)
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execGetsockoptRel : SvcSimRel execGetsockoptRel := by
  intro s1 s1' m2 h
  dsimp only [execGetsockoptRel, AsmCore.execGetsockoptRel, arm64Abi, arm64Args] at h ⊢
  repeat rw [setPhysMemAvail_readReg64]
  rw [setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ =>
        dsimp only
        repeat (first
          | exact svcSimRel_eq_id' rfl rfl
          | refine svcSimRel_of_ite' ?_ ?_
          | refine svcSimRel_of_exists' fun _ => ?_
          | refine svcSimRel_of_and' ?_)
      | inet _ sockState =>
        cases sockState with
        | connecting _ => exact svcSimRel_eq_id' rfl rfl
        | _ =>
          dsimp only
          repeat (first
            | exact svcSimRel_eq_id' rfl rfl
            | refine svcSimRel_of_ite' ?_ ?_
            | refine svcSimRel_of_exists' fun _ => ?_
            | refine svcSimRel_of_and' ?_)
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execShutdownRel : SvcSimRel execShutdownRel := by
  intro s1 s1' m2 h
  dsimp only [execShutdownRel, AsmCore.execShutdownRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  cases s1.os.fs.lookupFd ((s1.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ => exact svcSimRel_eq_id' rfl rfl
  | ok p =>
    rcases p with ⟨_, desc⟩
    dsimp only
    cases desc.kind with
    | socket sock =>
      dsimp only
      refine svcSimRel_of_ite' (svcSimRel_eq_id' rfl rfl) ?_
      cases sock with
      | unix _ => exact svcSimRel_eq_id' rfl rfl
      | inet st sockState =>
        by_cases hsh : (((s1.readReg64 Reg.x1).truncate 32 == SHUT_RD || (s1.readReg64 Reg.x1).truncate 32 == SHUT_RDWR) && !desc.sockRcvShutdown) = true <;>
          (simp only [hsh, Bool.false_eq_true, ↓reduceIte];
           cases st <;> cases sockState with
           | connected _ => exact svcSimRel_of_or' (svcSimRel_eq_id' rfl rfl) (svcSimRel_eq_id' rfl rfl)
           | _ => exact svcSimRel_eq_id' rfl rfl)
    | _ => exact svcSimRel_eq_id' rfl rfl

private theorem svcSimRel_execEpollPwaitRel : SvcSimRel execEpollPwaitRel := by
  intro s1 s1' m2 h
  dsimp only [execEpollPwaitRel, AsmCore.execEpollPwaitRel, AsmCore.ValidEpollDelivery,
    arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os, osSetPhys_fs]
  revert h
  repeat' (first
    | exact svcSimRel_eq_id' rfl rfl
    | refine svcSimRel_of_ite' ?_ ?_
    | refine svcSimRel_of_or' ?_ ?_
    | refine svcSimRel_of_exists' fun _ => ?_
    | refine svcSimRel_of_and' ?_
    | split)

private theorem physMemInv_execSchedYield : PhysMemInv execSchedYield := fun _ _ => rfl

private theorem physMemInv_execNewfstatat : PhysMemInv (liftHandler AsmCore.execNewfstatat) :=
  physMemInv_of_os fun args mem os n => by
    unfold AsmCore.execNewfstatat
    dsimp only
    simp only [osSetPhys_fs]
    generalize encodeLinuxStat = enc
    apply eq_of_ite_sr; · rfl
    cases (if (args.a1 == 0#64 && (((args.a3.truncate 32) &&& AT_EMPTY_PATH_W32) != 0#32)) = true
        then .ok "" else readCString mem args.a1) with
    | errno _ | trap _ => rfl
    | ok rawPath =>
      dsimp only
      apply eq_of_ite_sr
      · unfold AsmCore.execFstat
        dsimp only
        simp only [osSetPhys_fs]
        generalize encodeLinuxStat = enc2
        generalize encodeGenericDevStat = encDev
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => rfl
        | ok p =>
          rcases p with ⟨_, desc⟩
          dsimp only
          repeat (first | apply eq_of_ite_sr | rfl)
      · cases resolveAtPath os.fs (args.a0.truncate 32) rawPath
            (followLast := (args.a3.truncate 32 &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32)
            (allowEmpty := (args.a3.truncate 32 &&& AT_EMPTY_PATH_W32) != 0#32) with
        | errno _ | trap _ => rfl
        | ok res =>
          rcases res with ⟨_, _, _ | targetIno⟩
          · rfl
          · dsimp only
            cases os.fs.tree.inodes targetIno with
            | none => rfl
            | some inode =>
              dsimp only
              repeat (first | apply eq_of_ite_sr | rfl)

private theorem svcSimRel_execMadviseRel : SvcSimRel (liftRel AsmCore.execMadviseRel) := by
  intro s1 s1' m2 h
  dsimp only [liftRel, AsmCore.execMadviseRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os]
  apply svcSimRel_of_ite h
  · intro h
    revert h
    repeat' (first
      | exact svcSimRel_eq_id' rfl rfl
      | refine svcSimRel_of_ite' ?_ ?_
      | refine svcSimRel_of_or' ?_ ?_)
  · intro h
    exact svcSimRel_of_physMemInv physMemInv_execMadvise s1 s1' m2 h

private theorem svcSimRel_execPrctlRel : SvcSimRel execPrctlRel := by
  intro s1 s1' m2 h
  dsimp only [execPrctlRel, liftRel, AsmCore.execPrctlRel, arm64Abi, arm64Args] at h ⊢
  simp only [setPhysMemAvail_readReg64, setPhysMemAvail_mem, setPhysMemAvail_os]
  revert h
  repeat' (first
    | exact svcSimRel_eq_id' rfl rfl
    | refine svcSimRel_of_ite' ?_ ?_
    | refine svcSimRel_of_or' ?_ ?_
    | split)

private theorem svcSimRel_standard : SvcSimRel Syscall.standard := by
  apply svcSimRel_dispatch Syscall.standardTable
  intro p hp
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.eventpollTable, Syscall.allocTable, Syscall.signalsTable,
    Syscall.timeTable, Syscall.randomTable, Syscall.miscTable, Syscall.netTable,
    AsmCore.Syscall.stdioTable, AsmCore.Syscall.fileIoOnlyTable, AsmCore.Syscall.pollTable,
    AsmCore.Syscall.eventpollTable, AsmCore.Syscall.allocTable, AsmCore.Syscall.signalsTable,
    AsmCore.Syscall.timeTable, AsmCore.Syscall.randomTable, AsmCore.Syscall.miscTable,
    AsmCore.Syscall.netTable, Arm64.liftTable, AsmCore.Syscall.overrideEntry,
    arm64AllocNrs, List.map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_execReadRel
    · exact svcSimRel_of_physMemInv physMemInv_execWrite
    · exact svcSimRel_of_physMemInv physMemInv_execReadv
    · exact svcSimRel_of_physMemInv physMemInv_execWritev
    · exact svcSimRel_of_physMemInv physMemInv_execExit
    · exact svcSimRel_of_physMemInv physMemInv_execExit
  · rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execFcntl
    · exact svcSimRel_of_physMemInv physMemInv_execIoctl
    · exact svcSimRel_of_physMemInv physMemInv_execUnlinkat
    · exact svcSimRel_of_physMemInv physMemInv_execRenameat
    · exact svcSimRel_of_physMemInv physMemInv_execFtruncate
    · exact svcSimRel_of_physMemInv physMemInv_execFchdir
    · exact svcSimRel_of_physMemInv physMemInv_execOpenat
    · exact svcSimRel_of_physMemInv physMemInv_execClose
    · exact svcSimRel_of_physMemInv physMemInv_execLseek
    · exact svcSimRel_execPread64Rel
    · exact svcSimRel_of_physMemInv physMemInv_execPwrite64
    · exact svcSimRel_of_physMemInv physMemInv_execNewfstatat
    · exact svcSimRel_of_physMemInv physMemInv_execFstat
    · exact svcSimRel_of_physMemInv physMemInv_execFsync
    · exact svcSimRel_of_physMemInv physMemInv_execRenameat2
    · exact svcSimRel_of_physMemInv physMemInv_execMkdirat
    · exact svcSimRel_of_physMemInv physMemInv_execSymlinkat
    · exact svcSimRel_of_physMemInv physMemInv_execFallocate
    · exact svcSimRel_of_physMemInv physMemInv_execFchmod
    · exact svcSimRel_of_physMemInv physMemInv_execFchmodat
    · exact svcSimRel_execGetdents64Rel
    · exact svcSimRel_execReadlinkatRel
    · exact svcSimRel_of_physMemInv physMemInv_execUtimensat
    · exact svcSimRel_of_physMemInv physMemInv_execUmask
    · exact svcSimRel_of_physMemInv physMemInv_execStatx
    · exact svcSimRel_of_physMemInv physMemInv_execOpenat2
  · rcases hp with rfl
    exact svcSimRel_execPpollRel
  · rcases hp with rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execEventfd2
    · exact svcSimRel_of_physMemInv physMemInv_execEpollCreate1
    · exact svcSimRel_of_physMemInv physMemInv_execEpollCtl
    · exact svcSimRel_execEpollPwaitRel
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_execBrk
    · exact svcSimRel_execMunmap
    · exact svcSimRel_execMremapRel
    · exact svcSimRel_execMmapRel
    · exact svcSimRel_execMprotect
    · exact svcSimRel_execMadviseRel
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execTkill
    · exact svcSimRel_of_physMemInv physMemInv_execTgkill
    · exact svcSimRel_of_physMemInv physMemInv_execSigaltstack
    · exact svcSimRel_of_physMemInv physMemInv_execRtSigaction
    · exact svcSimRel_of_physMemInv physMemInv_execRtSigprocmask
  · rcases hp with rfl
    exact svcSimRel_execClockGettimeRel
  · rcases hp with rfl
    exact svcSimRel_execGetrandomRel
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execSetTidAddress
    · exact svcSimRel_of_physMemInv physMemInv_execFutex
    · exact svcSimRel_execSchedGetaffinityRel
    · exact svcSimRel_of_physMemInv physMemInv_execSchedYield
    · exact svcSimRel_execPrctlRel
    · exact svcSimRel_of_physMemInv physMemInv_execGetpid
    · exact svcSimRel_of_physMemInv physMemInv_execGetpid
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact svcSimRel_of_physMemInv physMemInv_execSocket
    · exact svcSimRel_execConnectRel
    · exact svcSimRel_execSendtoRel
    · exact svcSimRel_execRecvfromRel
    · exact svcSimRel_of_physMemInv physMemInv_execSetsockopt
    · exact svcSimRel_execGetsockoptRel
    · exact svcSimRel_execShutdownRel

private theorem svcSimRel_evalSvcRel {svc : Syscall.SyscallRel} (hsvc : SvcSimRel svc) :
    SvcSimRel (evalSvcRel svc) := by
  intro s1 s1' m2 ⟨sRaw1, sve1', hrel1, hvl1, hmp1, heq1⟩
  subst heq1
  rcases hsvc s1 sRaw1 m2 hrel1 with ⟨hoom, hback⟩ | ⟨sRaw2, hrel2, ⟨hoom2, hlt2⟩ | ⟨m2', heq2, hpm, hpmFwd⟩⟩
  · refine Or.inl ⟨hoom, fun hle => ?_⟩
    obtain ⟨sRaw2, hrel2, hoom2⟩ := hback hle
    exact ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, hmp1, rfl⟩, hoom2⟩
  · exact Or.inr ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, hmp1, rfl⟩, Or.inl ⟨hoom2, hlt2⟩⟩
  · refine Or.inr ⟨{ wrapSvcState (s1.setPhysMemAvail m2) sRaw2 with sve := sve1' },
      ⟨sRaw2, sve1', hrel2, hvl1, hmp1, rfl⟩, Or.inr ⟨m2', ?_, hpm, hpmFwd⟩⟩
    rw [heq2]; rfl

/-- Pure AArch64 instruction execution (`execInstPure`) commutes with `setPhysMemAvail`. -/
theorem execInstPure_setPhysMemAvail (inst : Instr) (s : State) (n : Nat) :
    execInstPure inst (s.setPhysMemAvail n) = (execInstPure inst s).setPhysMemAvail n :=
  physMemInv_execInst_noSyscalls inst s n

private theorem execInstCore_setPhysMemAvail {inst : Instr} {s s' : State} (n : Nat)
    (h : (execInstCore inst s).Rel s') :
    (execInstCore inst (s.setPhysMemAvail n)).Rel (s'.setPhysMemAvail n) ∧
      s'.physMemAvail = s.physMemAvail := by
  unfold execInstCore at h ⊢
  split at h
  · rename_i pn
    dsimp only at h ⊢
    rw [setPhysMemAvail_cpu]
    by_cases hsve : (!s.cpu.sve) = true
    · simp only [hsve, ↓reduceIte, ExecResult.Rel] at h ⊢
      subst h; exact ⟨rfl, rfl⟩
    · simp only [hsve, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hmono : Sve.isMonotonicPred (s.readPReg pn) = true
      · simp only [setPhysMemAvail_readPReg, hmono, ↓reduceIte, ExecResult.Rel] at h ⊢
        subst h; exact ⟨rfl, rfl⟩
      · simp only [setPhysMemAvail_readPReg, hmono, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at h ⊢
        rcases h with ⟨ffr', rfl⟩
        exact ⟨⟨ffr', rfl⟩, rfl⟩
  · dsimp only [ExecResult.Rel] at h ⊢
    subst h
    exact ⟨(execInstPure_setPhysMemAvail inst s n).symm,
      physMemInv_physMemAvail (physMemInv_execInst_noSyscalls inst) s⟩

/-- Mostly-functional AArch64 instruction execution (`execInst`, `ExecResult.Rel`) commutes with
    `setPhysMemAvail` and preserves `physMemAvail`. -/
theorem execInst_setPhysMemAvail {inst : Instr} {s s' : State} (n : Nat)
    (h : (execInst inst s).Rel s') :
    (execInst inst (s.setPhysMemAvail n)).Rel (s'.setPhysMemAvail n) ∧
      s'.physMemAvail = s.physMemAvail := by
  unfold execInst at h ⊢
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    simp only [setPhysMemAvail_sve, hmp] at h ⊢
    exact execInstCore_setPhysMemAvail n h
  | some mp =>
    simp only [setPhysMemAvail_sve, hmp] at h ⊢
    by_cases hval : Sve.isValidMovprfxTarget mp inst = true
    · simp only [hval, ↓reduceIte] at h ⊢
      exact execInstCore_setPhysMemAvail n h
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at h ⊢
      subst h; exact ⟨rfl, rfl⟩

/-- Single-threaded bidirectional physical-memory shift simulation for `Step Program.pureMem`. -/
theorem step_pureMem_physMem_sim {s1 s1' : State} (m2 : Nat)
    (hstep : Step Program.pureMem s1 s1') :
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', Step Program.pureMem (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', Step Program.pureMem (s1.setPhysMemAvail m2) s2' ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta) := by
  cases hstep with
  | exec h_run h_fetch h_not_svc h_exec =>
    obtain ⟨h_exec2, h_pm⟩ := execInst_setPhysMemAvail m2 h_exec
    exact Or.inr ⟨s1'.setPhysMemAvail m2, Step.exec h_run h_fetch h_not_svc h_exec2,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [h_pm, hd]⟩⟩
  | exec_svc h_run h_fetch h_no_mp h_svc =>
    rcases svcSimRel_evalSvcRel svcSimRel_standard s1 s1' m2 h_svc with
      ⟨hoom, hback⟩ | ⟨s2', hsvc2, ⟨hoom2, _⟩ | ⟨m2', heq2, hpm, _⟩⟩
    · refine Or.inl ⟨hoom, fun hle => ?_⟩
      obtain ⟨s2', hsvc2, hoom2⟩ := hback hle
      exact ⟨s2', Step.exec_svc h_run h_fetch h_no_mp hsvc2, hoom2⟩
    · exact Or.inr ⟨s2', Step.exec_svc h_run h_fetch h_no_mp hsvc2, Or.inl hoom2⟩
    · exact Or.inr ⟨s2', Step.exec_svc h_run h_fetch h_no_mp hsvc2, Or.inr ⟨m2', heq2, hpm⟩⟩
  | exec_svc_movprfx h_run h_fetch h_mp =>
    exact Or.inr ⟨_, Step.exec_svc_movprfx h_run h_fetch h_mp, Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩
  | halt_unmapped h_run h_fetch =>
    exact Or.inr ⟨_, Step.halt_unmapped h_run h_fetch, Or.inr ⟨m2, rfl, fun _ hd => hd⟩⟩

/-! ## 4. Unified `MtState` Physical-Memory Shift Simulation -/

@[simp] theorem mtSetPhysMemAvail_idem (ms : MtState) (m n : Nat) :
    (ms.setPhysMemAvail m).setPhysMemAvail n = ms.setPhysMemAvail n := rfl

@[simp] theorem mtSetPhysMemAvail_self (ms : MtState) :
    ms.setPhysMemAvail ms.shared.physMemAvail = ms := rfl

@[simp] theorem mtShared_physMemAvail_setPhysMemAvail (ms : MtState) (n : Nat) :
    (ms.setPhysMemAvail n).shared.physMemAvail = n := rfl

@[simp] theorem mtProcStatus_setPhysMemAvail (ms : MtState) (n : Nat) :
    (ms.setPhysMemAvail n).procStatus = ms.procStatus := rfl

theorem mtOutcome_ofOsState_setPhysMemAvail (code : BitVec 64) (ms : MtState) (n : Nat) :
    ProcessOutcome.ofOsState code (ms.setPhysMemAvail n).toLinuxOsState =
      ProcessOutcome.ofOsState code ms.toLinuxOsState := rfl

theorem mtOutcome_ofOsSignal_setPhysMemAvail (sig : BitVec 7) (ms : MtState) (n : Nat) :
    ProcessOutcome.ofOsSignal sig (ms.setPhysMemAvail n).toLinuxOsState =
      ProcessOutcome.ofOsSignal sig ms.toLinuxOsState := rfl

private theorem applyThreadSingle_procStatus {ms : MtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {inv : Bool}
    (h_proc : ms.shared.groupExit = none) :
    (ms.applyThreadSingle tid ts s' newMon inv).procStatus = s'.status := by
  dsimp only [MtState.applyThreadSingle, MtState.procStatus]
  cases hst : s'.status <;> simp [h_proc]

private theorem applyThreadSingle_setPhysMemAvail (ms : MtState) (tid : Tid) (ts : ThreadState)
    (s' : State) (newMon : Option ExclMonitor) (inv : Bool) (m1 m2 : Nat) :
    (ms.setPhysMemAvail m1).applyThreadSingle tid ts (s'.setPhysMemAvail m2) newMon inv =
      (ms.applyThreadSingle tid ts s' newMon inv).setPhysMemAvail m2 := rfl

private theorem applyThreadExec_setPhysMemAvail (ms : MtState) (tid : Tid) (ts : ThreadState)
    (inst : Instr) (s' : State) (m1 m2 : Nat) :
    applyThreadExec (ms.setPhysMemAvail m1) tid ts inst (s'.setPhysMemAvail m2) =
      (applyThreadExec ms tid ts inst s').setPhysMemAvail m2 := by
  unfold applyThreadExec
  cases inst <;> rfl

private theorem applyThreadExec_physMemAvail (ms : MtState) (tid : Tid) (ts : ThreadState)
    (inst : Instr) (s' : State) :
    (applyThreadExec ms tid ts inst s').shared.physMemAvail = s'.physMemAvail := rfl

private theorem execThreadPure_setPhysMemAvail (ms : MtState) (tid : Tid) (ts : ThreadState)
    (inst : Instr) (m2 : Nat) :
    execThreadPure (ms.setPhysMemAvail m2) tid ts inst =
      (execThreadPure ms tid ts inst).setPhysMemAvail m2 := by
  unfold execThreadPure
  have hto : (ms.setPhysMemAvail m2).toThreadSingle ts = (ms.toThreadSingle ts).setPhysMemAvail m2 := rfl
  rw [hto, physMemInv_execInst_noSyscalls]
  exact applyThreadExec_setPhysMemAvail ms tid ts inst _ m2 m2

private theorem execThreadPure_physMemAvail (ms : MtState) (tid : Tid) (ts : ThreadState)
    (inst : Instr) :
    (execThreadPure ms tid ts inst).shared.physMemAvail = ms.shared.physMemAvail := by
  have h := congrArg (fun x => x.shared.physMemAvail)
    (execThreadPure_setPhysMemAvail ms tid ts inst ms.shared.physMemAvail)
  simpa [mtSetPhysMemAvail_self] using h

private theorem mtSetPhysMemAvail_mem (ms : MtState) (n : Nat) :
    (ms.setPhysMemAvail n).shared.mem = ms.shared.mem := rfl

private theorem mtSetPhysMemAvail_threads (ms : MtState) (n : Nat) :
    (ms.setPhysMemAvail n).threads = ms.threads := rfl

private theorem mtSetPhysMemAvail_toThreadSingle (ms : MtState) (ts : ThreadState) (n : Nat) :
    (ms.setPhysMemAvail n).toThreadSingle ts = (ms.toThreadSingle ts).setPhysMemAvail n := rfl

private theorem ite_prop_imp {c : Prop} [inst : Decidable c] {P1 P2 Q1 Q2 : Prop}
    (h : if c then P1 else P2) (ht : P1 → Q1) (hf : P2 → Q2) :
    if c then Q1 else Q2 := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h ⊢; exact ht h
  | isFalse hc => simp only [hc, ↓reduceIte] at h ⊢; exact hf h

private theorem ite_prop_elim {c : Prop} [inst : Decidable c] {P1 P2 R : Prop}
    (h : if c then P1 else P2) (ht : P1 → R) (hf : P2 → R) : R := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h; exact ht h
  | isFalse hc => simp only [hc, ↓reduceIte] at h; exact hf h

private theorem mtCloneStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState} (m2 : Nat)
    (h : MtCloneStep ms tid ts ms') :
    MtCloneStep (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtCloneStep at h ⊢
  simp only [mtSetPhysMemAvail_toThreadSingle, setPhysMemAvail_readReg64,
    mtSetPhysMemAvail_mem, mtSetPhysMemAvail_threads]
  dsimp only at h ⊢
  refine ⟨?_, ?_⟩
  · refine ite_prop_imp h (fun h => by subst h; rfl) (fun ⟨sveParent', hvl, hmp, hrest⟩ =>
      ⟨sveParent', hvl, hmp, hrest.elim
        (fun ⟨err, herr, heq⟩ => Or.inl ⟨err, herr, by subst heq; rfl⟩)
        (fun ⟨childTid, hne0, hneMain, hlt, hfree, hrest⟩ =>
          Or.inr ⟨childTid, hne0, hneMain, hlt, hfree, ite_prop_imp hrest
            (fun h => by subst h; rfl)
            (fun ⟨ce, sc, hvlC, hmpC, heq⟩ => ⟨ce, sc, hvlC, hmpC, by subst heq; rfl⟩)⟩)⟩)
  · refine ite_prop_elim h (fun h => by subst h; rfl) (fun ⟨_, _, _, hrest⟩ =>
      hrest.elim
        (fun ⟨_, _, heq⟩ => by subst heq; rfl)
        (fun ⟨_, _, _, _, _, hrest⟩ => ite_prop_elim hrest
          (fun h => by subst h; rfl)
          (fun ⟨_, _, _, _, heq⟩ => by subst heq; rfl)))

private theorem ite_prop_both {c : Prop} [Decidable c] {P1 P2 Q1 Q2 R : Prop}
    (h : if c then P1 else P2) (h1 : P1 → Q1 ∧ R) (h2 : P2 → Q2 ∧ R) :
    (if c then Q1 else Q2) ∧ R := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact h1 h
  · simp only [hc, ↓reduceIte] at h ⊢; exact h2 h

private theorem mtExitThreadStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h : MtExitThreadStep ms tid ts ms') :
    MtExitThreadStep (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtExitThreadStep at h ⊢
  dsimp only [MtState.setPhysMemAvail] at h ⊢
  obtain ⟨isLast, sve', hvl, hmp, hlast, hrest⟩ := h
  refine (fun (hboth : _ ∧ _) => ⟨⟨isLast, sve', hvl, hmp, hlast, hboth.1⟩, hboth.2⟩) ?_
  refine ite_prop_both hrest (fun h => by subst h; exact ⟨rfl, rfl⟩) (fun hrest => ?_)
  cases isLast
  · cases hct : ts.clearChildTid with
    | none =>
      simp only [hct, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      subst hrest; exact ⟨rfl, rfl⟩
    | some ctid =>
      simp only [hct, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      by_cases hvw : validUserWrite4Addr ms.shared.mem ctid = true
      · simp only [hvw, ↓reduceIte] at hrest ⊢
        cases hfk : futexKeyCheck USER_VA_LIMIT (Mem.writeBytes ms.shared.mem ctid (leBytes32 0#32)) ctid false false with
        | trap msg =>
          rw [hfk] at hrest; dsimp only at hrest ⊢; subst hrest; exact ⟨rfl, rfl⟩
        | errno e =>
          rw [hfk] at hrest; dsimp only at hrest ⊢; subst hrest; exact ⟨rfl, rfl⟩
        | ok u =>
          cases u
          rw [hfk] at hrest; dsimp only at hrest ⊢
          obtain ⟨w, ws, hnd, hlen, hw, hms'⟩ := hrest
          subst hms'; exact ⟨⟨w, ws, hnd, hlen, hw, rfl⟩, rfl⟩
      · have hvw' : validUserWrite4Addr ms.shared.mem ctid = false := Bool.eq_false_iff.mpr hvw
        simp only [hvw', Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem ctid false false with
        | trap msg =>
          rw [hfk] at hrest; dsimp only at hrest ⊢; subst hrest; exact ⟨rfl, rfl⟩
        | errno e =>
          rw [hfk] at hrest; dsimp only at hrest ⊢; subst hrest; exact ⟨rfl, rfl⟩
        | ok u =>
          cases u
          rw [hfk] at hrest; dsimp only at hrest ⊢
          obtain ⟨w, ws, hnd, hlen, hw, hms'⟩ := hrest
          subst hms'; exact ⟨⟨w, ws, hnd, hlen, hw, rfl⟩, rfl⟩
  · simp only [↓reduceIte] at hrest ⊢
    subst hrest; exact ⟨rfl, rfl⟩

private theorem mtExitGroupStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h : MtExitGroupStep ms tid ts ms') :
    MtExitGroupStep (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtExitGroupStep at h ⊢
  dsimp only at h ⊢
  obtain ⟨sve', hvl, hmp, heq⟩ := h
  subst heq
  refine ⟨⟨sve', hvl, hmp, ?_⟩, rfl⟩
  simp only [mtSetPhysMemAvail_mem]
  rfl

private theorem mtFutexStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h : MtFutexStep ms tid ts ms') :
    MtFutexStep (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  let s := ms.toThreadSingle ts
  let uaddr := s.readReg64 Reg.x0
  let op := (s.readReg64 Reg.x1).truncate 32
  let uaddr2 := s.readReg64 Reg.x4
  let val3 := (s.readReg64 Reg.x5).truncate 32
  let isPrivate := (op &&& FUTEX_PRIVATE_FLAG) != 0#32
  have hfk1_eq : futexKeyCheck USER_VA_LIMIT (ms.setPhysMemAvail m2).shared.mem
      (((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x0)
      ((((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32)
      false = futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false := rfl
  have hfk2f_eq : futexKeyCheck USER_VA_LIMIT (ms.setPhysMemAvail m2).shared.mem
      (((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x4)
      ((((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32)
      false = futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate false := rfl
  have hfk2t_eq : futexKeyCheck USER_VA_LIMIT (ms.setPhysMemAvail m2).shared.mem
      (((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x4)
      ((((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32)
      true = futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate true := rfl
  have hdec_eq : futexWakeOpDecode ((((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x5).truncate 32) =
      futexWakeOpDecode val3 := rfl
  have hrd2_eq : (ms.setPhysMemAvail m2).shared.mem.read32 (((ms.setPhysMemAvail m2).toThreadSingle ts).readReg64 Reg.x4) =
      ms.shared.mem.read32 uaddr2 := rfl
  unfold MtFutexStep at h ⊢
  refine ite_prop_both h ?_
    (fun h => ite_prop_both h ?_
      (fun h => ite_prop_both h ?_
        (fun h => ite_prop_both h ?_
          (fun h => by subst h; exact ⟨rfl, rfl⟩))))
  · intro h
    refine ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) fun ⟨sve', hvl, hmp, h⟩ => ?_
    refine (ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) fun h => ?_).imp
      (fun hq => ⟨sve', hvl, hmp, hq⟩) id
    rw [hfk1_eq]
    cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
    | errno e => rw [hfk] at h; subst h; exact ⟨rfl, rfl⟩
    | trap m => rw [hfk] at h; subst h; exact ⟨rfl, rfl⟩
    | ok u =>
      cases u; rw [hfk] at h
      exact ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
        (fun h => ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
          (fun h => ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
            (fun h => by subst h; exact ⟨rfl, rfl⟩)))
  · rintro ⟨sve', hvl, hmp, h⟩
    refine (ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) fun h => ?_).imp
      (fun hq => ⟨sve', hvl, hmp, hq⟩) id
    rw [hfk1_eq]
    cases hfk : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
    | errno e => rw [hfk] at h; subst h; exact ⟨rfl, rfl⟩
    | trap m => rw [hfk] at h; subst h; exact ⟨rfl, rfl⟩
    | ok u =>
      cases u; rw [hfk] at h
      rcases h with ⟨woken, wokenSves, hnd, hlen, hw, rfl⟩
      exact ⟨⟨woken, wokenSves, hnd, hlen, hw, rfl⟩, rfl⟩
  · rintro ⟨sve', hvl, hmp, h⟩
    refine (ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) fun h => ?_).imp
      (fun hq => ⟨sve', hvl, hmp, hq⟩) id
    rw [hfk1_eq]
    cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
    | errno e => rw [hfk1] at h; subst h; exact ⟨rfl, rfl⟩
    | trap m => rw [hfk1] at h; subst h; exact ⟨rfl, rfl⟩
    | ok u1 =>
      cases u1; rw [hfk1] at h; dsimp only at h ⊢
      rw [hfk2f_eq]
      cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate false with
      | errno e => rw [hfk2] at h; subst h; exact ⟨rfl, rfl⟩
      | trap m => rw [hfk2] at h; subst h; exact ⟨rfl, rfl⟩
      | ok u2 =>
        cases u2; rw [hfk2] at h; dsimp only at h ⊢
        exact ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
          (fun h => ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
            (fun h => ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
              (fun ⟨w, r, ws, hnd1, hnd2, hdisj, hl1, hl2, hfull, hw, hreq, heq⟩ => by
                subst heq; exact ⟨⟨w, r, ws, hnd1, hnd2, hdisj, hl1, hl2, hfull, hw, hreq, rfl⟩, rfl⟩)))
  · rintro ⟨sve', hvl, hmp, h⟩
    suffices hstep : _ ∧ ms'.shared.physMemAvail = ms.shared.physMemAvail by
      exact ⟨⟨sve', hvl, hmp, hstep.1⟩, hstep.2⟩
    rw [hfk1_eq]
    cases hfk1 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
    | errno e => rw [hfk1] at h; subst h; exact ⟨rfl, rfl⟩
    | trap m => rw [hfk1] at h; subst h; exact ⟨rfl, rfl⟩
    | ok u1 =>
      cases u1; rw [hfk1] at h; dsimp only at h ⊢
      rw [hfk2t_eq]
      cases hfk2 : futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate true with
      | errno e => rw [hfk2] at h; subst h; exact ⟨rfl, rfl⟩
      | trap m => rw [hfk2] at h; subst h; exact ⟨rfl, rfl⟩
      | ok u2 =>
        cases u2; rw [hfk2] at h; dsimp only at h ⊢
        rw [hdec_eq]
        rcases hdec : futexWakeOpDecode val3 with ⟨opCode, cmpCode, oparg, cmparg⟩
        rw [hdec] at h; dsimp only at h ⊢
        cases hcomp : futexWakeOpCompute opCode 0#32 oparg with
        | none => rw [hcomp] at h; subst h; exact ⟨rfl, rfl⟩
        | some v =>
          rw [hcomp] at h; dsimp only at h ⊢
          refine ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
            (fun h => ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) fun h => ?_)
          rw [hrd2_eq]
          cases hcmp : futexWakeOpCmp cmpCode (ms.shared.mem.read32 uaddr2) cmparg with
          | none => rw [hcmp] at h; subst h; exact ⟨rfl, rfl⟩
          | some b =>
            rw [hcmp] at h
            rcases h with ⟨w1, w2, ws, hnd1, hnd2, hdisj, hl1, hl2, hw1, hw2, rfl⟩
            exact ⟨⟨w1, w2, ws, hnd1, hnd2, hdisj, hl1, hl2, hw1, hw2, rfl⟩, rfl⟩

private theorem mtApplySvcSim {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {s1' : State} (m2 : Nat)
    (h_proc : ms.shared.groupExit = none)
    (h_svc : evalSvcRel Syscall.standard (ms.toThreadSingle ts) s1')
    (heq : ms' = ms.applyThreadSingle tid ts s1' none true) :
    (ms'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms.shared.physMemAvail →
        ∃ ms2', (∃ s2', evalSvcRel Syscall.standard ((ms.setPhysMemAvail m2).toThreadSingle ts) s2' ∧
            ms2' = (ms.setPhysMemAvail m2).applyThreadSingle tid ts s2' none true) ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', (∃ s2', evalSvcRel Syscall.standard ((ms.setPhysMemAvail m2).toThreadSingle ts) s2' ∧
        ms2' = (ms.setPhysMemAvail m2).applyThreadSingle tid ts s2' none true) ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
          (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
  subst heq
  have h_proc2 : (ms.setPhysMemAvail m2).shared.groupExit = none := h_proc
  rcases svcSimRel_evalSvcRel svcSimRel_standard (ms.toThreadSingle ts) s1' m2 h_svc with
    ⟨hoom, hback⟩ | ⟨s2', hsvc2, ⟨hoom2, hlt2⟩ | ⟨m2', heq2, hpm, hpmFwd⟩⟩
  · refine Or.inl ⟨by rw [applyThreadSingle_procStatus h_proc, hoom], fun hle => ?_⟩
    obtain ⟨s2', hsvc2, hoom2⟩ := hback hle
    exact ⟨(ms.setPhysMemAvail m2).applyThreadSingle tid ts s2' none true,
      ⟨s2', hsvc2, rfl⟩,
      by rw [applyThreadSingle_procStatus h_proc2, hoom2]⟩
  · exact Or.inr ⟨(ms.setPhysMemAvail m2).applyThreadSingle tid ts s2' none true,
      ⟨s2', hsvc2, rfl⟩,
      Or.inl ⟨by rw [applyThreadSingle_procStatus h_proc2, hoom2], hlt2⟩⟩
  · refine Or.inr ⟨(ms.setPhysMemAvail m2).applyThreadSingle tid ts s2' none true,
      ⟨s2', hsvc2, rfl⟩,
      Or.inr ⟨m2', ?_, hpm, hpmFwd⟩⟩
    rw [heq2]
    exact applyThreadSingle_setPhysMemAvail ms tid ts s1' none true m2 m2'

private theorem mtRetVal_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {ret : BitVec 64} (m2 : Nat) (h : mtRetVal ms tid ts ret ms') :
    mtRetVal (ms.setPhysMemAvail m2) tid ts ret (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  obtain ⟨sve', hvl, hmp, heq⟩ := h
  subst heq
  exact ⟨⟨sve', hvl, hmp, rfl⟩, rfl⟩

private theorem mtTgkillStep_pureMem_physMem_sim {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h_proc : ms.shared.groupExit = none)
    (h : MtTgkillStep Program.pureMem ms tid ts ms') :
    (ms'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms.shared.physMemAvail →
        ∃ ms2', MtTgkillStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtTgkillStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
          (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
  have hret : ∀ {ret : BitVec 64}, mtRetVal ms tid ts ret ms' →
      (ms'.procStatus = .OutOfMemory ∧
        (m2 ≤ ms.shared.physMemAvail →
          ∃ ms2', mtRetVal (ms.setPhysMemAvail m2) tid ts ret ms2' ∧
            ms2'.procStatus = .OutOfMemory)) ∨
      ∃ ms2', mtRetVal (ms.setPhysMemAvail m2) tid ts ret ms2' ∧
        ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
          ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
            (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
            (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
    intro ret hr
    obtain ⟨hr2, hpm⟩ := mtRetVal_physMemInv m2 hr
    exact Or.inr ⟨ms'.setPhysMemAvail m2, hr2,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
  unfold MtTgkillStep at h ⊢
  dsimp (config := { zeta := false }) only [MtState.setPhysMemAvail] at h ⊢
  by_cases c1 : (((ts.regs.read 1#5).truncate 32).sle 0#32 || ((ts.regs.read 0#5).truncate 32).sle 0#32) = true
  · simp only [c1, ↓reduceIte] at h ⊢; exact hret h
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases c2 : ((ts.regs.read 0#5).truncate 32 != BitVec.ofNat 32 mainTid) = true
    · simp only [c2, ↓reduceIte] at h ⊢
      cases hth : ms.threads ((ts.regs.read 1#5).truncate 32).toNat with
      | none =>
        simp only [hth] at h ⊢
        by_cases c3 : ((ts.regs.read 1#5).truncate 32).toNat > AsmCore.PID_MAX_LIMIT
        · simp only [c3, ↓reduceIte] at h ⊢; exact hret h
        · simp only [c3, ↓reduceIte] at h ⊢
          subst h
          exact Or.inr ⟨_, rfl, Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
      | some tts =>
        simp only [hth] at h ⊢
        by_cases c3 : (tts.status == .Running) = true
        · simp only [c3, ↓reduceIte] at h ⊢; exact hret h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases c4 : ((ts.regs.read 1#5).truncate 32).toNat > AsmCore.PID_MAX_LIMIT
          · simp only [c4, ↓reduceIte] at h ⊢; exact hret h
          · simp only [c4, ↓reduceIte] at h ⊢
            subst h
            exact Or.inr ⟨_, rfl, Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hth : ms.threads ((ts.regs.read 1#5).truncate 32).toNat with
      | none =>
        simp only [hth] at h ⊢; exact hret h
      | some tts =>
        simp only [hth] at h ⊢
        by_cases c3 : (tts.status != .Running) = true
        · simp only [c3, ↓reduceIte] at h ⊢; exact hret h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases c4 : (((ts.regs.read 2#5).truncate 32).slt 0#32 || ((ts.regs.read 2#5).truncate 32).toNat > 64) = true
          · simp only [c4, ↓reduceIte] at h ⊢; exact hret h
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases c5 : ((ts.regs.read 2#5).truncate 32 == 0#32) = true
            · simp only [c5, ↓reduceIte] at h ⊢; exact hret h
            · simp only [c5, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases c6 : (((ts.regs.read 2#5).truncate 32 == LINUX_SIGABRT) && (tid == mainTid) &&
                  (((ts.regs.read 1#5).truncate 32).toNat == mainTid) &&
                  ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
                   (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
              · simp only [c6, ↓reduceIte] at h ⊢
                rcases h with ⟨hno, s1', hrel1, heq⟩ | ⟨hnot, hrest⟩
                · rcases mtApplySvcSim m2 h_proc hrel1 heq with
                    ⟨hoom, hback⟩ | ⟨ms2', hrel2, hrest⟩
                  · refine Or.inl ⟨hoom, fun hle => ?_⟩
                    obtain ⟨ms2', hrel2, hoom2⟩ := hback hle
                    exact ⟨ms2', Or.inl ⟨hno, hrel2⟩, hoom2⟩
                  · exact Or.inr ⟨ms2', Or.inl ⟨hno, hrel2⟩, hrest⟩
                · by_cases hign : (isSigIgnoredByAction ((ts.regs.read 2#5).truncate 32)
                      (ms.shared.sigActions ((ts.regs.read 2#5).truncate 32)) &&
                      (tts.sigMask &&& sigMaskBit ((ts.regs.read 2#5).truncate 32)) == 0#64) = true
                  · simp only [hign, ↓reduceIte] at hrest ⊢
                    obtain ⟨hr2, hpm⟩ := mtRetVal_physMemInv m2 hrest
                    exact Or.inr ⟨ms'.setPhysMemAvail m2, Or.inr ⟨hnot, hr2⟩,
                      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
                  · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                    obtain ⟨sve', hvl, hmp, heq⟩ := hrest
                    subst heq
                    exact Or.inr ⟨_, Or.inr ⟨hnot, ⟨sve', hvl, hmp, rfl⟩⟩,
                      Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
              · simp only [c6, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases c7 : isStdSig ((ts.regs.read 2#5).truncate 32) = true
                · simp only [c7, ↓reduceIte] at h ⊢
                  by_cases hign : (isSigIgnoredByAction ((ts.regs.read 2#5).truncate 32)
                      (ms.shared.sigActions ((ts.regs.read 2#5).truncate 32)) &&
                      (tts.sigMask &&& sigMaskBit ((ts.regs.read 2#5).truncate 32)) == 0#64) = true
                  · simp only [hign, ↓reduceIte] at h ⊢; exact hret h
                  · simp only [hign, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    obtain ⟨sve', hvl, hmp, heq⟩ := h
                    subst heq
                    refine Or.inr ⟨_, ⟨sve', hvl, hmp, rfl⟩, Or.inr ⟨m2, ?_, fun _ hd => ?_, fun _ hd => ?_⟩⟩
                    · split <;> rfl
                    · split <;> exact hd
                    · split <;> exact hd
                · simp only [c7, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  subst h
                  exact Or.inr ⟨_, rfl, Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩

private theorem mtRtSigprocmaskStep_pureMem_physMem_sim {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h_proc : ms.shared.groupExit = none)
    (h : MtRtSigprocmaskStep Program.pureMem ms tid ts ms') :
    (ms'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms.shared.physMemAvail →
        ∃ ms2', MtRtSigprocmaskStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtRtSigprocmaskStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
          (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
  by_cases c : (ms.shared.sharedSigPending == 0#64 &&
      (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
      ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
  · unfold MtRtSigprocmaskStep at h ⊢
    simp only [MtState.setPhysMemAvail, c, ↓reduceIte] at h ⊢
    obtain ⟨s1', hrel1, heq⟩ := h
    exact mtApplySvcSim m2 h_proc hrel1 heq
  · have hinv :
        MtRtSigprocmaskStep Program.pureMem (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) ∧
        ms'.shared.physMemAvail = ms.shared.physMemAvail := by
      unfold MtRtSigprocmaskStep at h ⊢
      simp only [MtState.setPhysMemAvail, c, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine ite_prop_both h (mtRetVal_physMemInv m2) (fun h =>
        ite_prop_both h (mtRetVal_physMemInv m2) (fun h =>
          ite_prop_both h (mtRetVal_physMemInv m2) (fun h =>
            ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) (fun h =>
              ite_prop_both h (mtRetVal_physMemInv m2) (fun h =>
                ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) (fun h =>
                  ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩)
                    (fun ⟨sve', hvl, hmp, heq⟩ => ⟨⟨sve', hvl, hmp, by subst heq; rfl⟩, by subst heq; rfl⟩)))))))
    exact Or.inr ⟨ms'.setPhysMemAvail m2, hinv.1,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hinv.2, hd], fun _ hd => by rw [hinv.2, hd]⟩⟩

private theorem forceSigsegvState_setPhysMemAvail (ms : MtState) (ts : ThreadState) (msg : String) (m2 : Nat) :
    (forceSigsegvState ms ts msg).setPhysMemAvail m2 = forceSigsegvState (ms.setPhysMemAvail m2) ts msg := by
  unfold forceSigsegvState MtState.setPhysMemAvail
  dsimp only
  split <;> rfl

private theorem forceSigsegvState_physMemAvail (ms : MtState) (ts : ThreadState) (msg : String) :
    (forceSigsegvState ms ts msg).shared.physMemAvail = ms.shared.physMemAvail := by
  unfold forceSigsegvState
  dsimp only
  split <;> rfl

private theorem mtSigReturnStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {fromTrampoline : Bool} (m2 : Nat) (h : MtSigReturnStep ms tid ts ms' fromTrampoline) :
    MtSigReturnStep (ms.setPhysMemAvail m2) tid ts (ms'.setPhysMemAvail m2) fromTrampoline ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtSigReturnStep at h ⊢
  dsimp only [MtState.setPhysMemAvail] at h ⊢
  refine ite_prop_both h (fun h => by subst h; exact ⟨forceSigsegvState_setPhysMemAvail .., forceSigsegvState_physMemAvail ..⟩) (fun h =>
    ite_prop_both h (fun h => by subst h; exact ⟨rfl, rfl⟩) (fun h => ?_))
  cases hd : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) with
  | none => rw [hd] at h; subst h; exact ⟨forceSigsegvState_setPhysMemAvail .., forceSigsegvState_physMemAvail ..⟩
  | some p =>
    rw [hd] at h
    cases hr : parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none with
    | badFrame => rw [hr] at h; subst h; exact ⟨forceSigsegvState_setPhysMemAvail .., forceSigsegvState_physMemAvail ..⟩
    | unmodeled msg => rw [hr] at h; subst h; exact ⟨rfl, rfl⟩
    | ok fpsr' fpcr' vregs' =>
      rw [hr] at h
      obtain ⟨sve', hvl, hmp, heq⟩ := h
      subst heq
      exact ⟨⟨sve', hvl, hmp, rfl⟩, rfl⟩

private theorem mtRtSigactionFlushStep_pureMem_physMem_sim {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (m2 : Nat) (h_proc : ms.shared.groupExit = none)
    (h : MtRtSigactionFlushStep Program.pureMem ms tid ts ms') :
    (ms'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms.shared.physMemAvail →
        ∃ ms2', MtRtSigactionFlushStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtRtSigactionFlushStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
          (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
  unfold MtRtSigactionFlushStep at h ⊢
  obtain ⟨s1', hrel1, heq⟩ := h
  let bit := sigMaskBit ((ts.regs.read 0#5).truncate 32)
  let flush : MtState → MtState := fun m =>
    { shared := { m.shared with sharedSigPending := m.shared.sharedSigPending &&& ~~~bit }
      threads := fun t => (m.threads t).map fun tts =>
        if tts.status == .Running then { tts with sigPending := tts.sigPending &&& ~~~bit } else tts }
  have hflush_proc : ∀ m, (flush m).procStatus = m.procStatus := fun _ => rfl
  have hflush_pm : ∀ m, (flush m).shared.physMemAvail = m.shared.physMemAvail := fun _ => rfl
  have hflush_set : ∀ m n, flush (m.setPhysMemAvail n) = (flush m).setPhysMemAvail n := fun _ _ => rfl
  rcases mtApplySvcSim m2 h_proc hrel1 rfl with
    ⟨hoom, hback⟩ | ⟨ms2_1, ⟨s2', hrel2, hms2_1⟩, ⟨hoom2, hlt2⟩ | ⟨m2', heq2, hpm, hpmFwd⟩⟩
  · refine Or.inl ⟨by rw [heq, hflush_proc]; exact hoom, fun hle => ?_⟩
    obtain ⟨ms2_1, ⟨s2', hrel2, hms2_1⟩, hoom2⟩ := hback hle
    exact ⟨flush ms2_1, ⟨s2', hrel2, by rw [hms2_1]⟩, by rw [hflush_proc]; exact hoom2⟩
  · exact Or.inr ⟨flush ms2_1, ⟨s2', hrel2, by rw [hms2_1]⟩,
      Or.inl ⟨by rw [hflush_proc]; exact hoom2, hlt2⟩⟩
  · refine Or.inr ⟨flush ms2_1, ⟨s2', hrel2, by rw [hms2_1]⟩,
      Or.inr ⟨m2', by rw [heq, heq2, hflush_set], fun d hd => by rw [heq, hflush_pm]; exact hpm d hd,
        fun d hd => by rw [heq, hflush_pm]; exact hpmFwd d hd⟩⟩

private theorem mtClockGettimeStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {ns : Nat} (m2 : Nat) (h : MtClockGettimeStep ms tid ts ns ms') :
    MtClockGettimeStep (ms.setPhysMemAvail m2) tid ts ns (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtClockGettimeStep at h ⊢
  dsimp only [MtState.setPhysMemAvail] at h ⊢
  exact ite_prop_both h (mtRetVal_physMemInv m2)
    (fun ⟨sve', hvl, hmp, heq⟩ => ⟨⟨sve', hvl, hmp, by subst heq; rfl⟩, by subst heq; rfl⟩)

private theorem mtDeliverSigStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (m2 : Nat) (h : MtDeliverSigStep ms tid ts sig ms') :
    MtDeliverSigStep (ms.setPhysMemAvail m2) tid ts sig (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtDeliverSigStep at h ⊢
  dsimp only [MtState.setPhysMemAvail] at h ⊢
  by_cases hkill : (sig == LINUX_SIGKILL) = true
  · simp only [hkill, ↓reduceIte] at h ⊢; subst h; exact ⟨rfl, rfl⟩
  · simp only [hkill, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hstop : (sig == LINUX_SIGSTOP) = true
    · simp only [hstop, ↓reduceIte] at h ⊢; subst h; exact ⟨rfl, rfl⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h ⊢
      let sa := ms.shared.sigActions sig
      by_cases hign : (sa.handler == SIG_IGN) = true
      · simp only [sa, hign, ↓reduceIte] at h ⊢; subst h; exact ⟨rfl, rfl⟩
      · simp only [sa, hign, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hdfl : (sa.handler == SIG_DFL) = true
        · simp only [sa, hdfl, ↓reduceIte] at h ⊢
          cases hd : defaultSigDisposition sig <;> (rw [hd] at h; dsimp only at h ⊢; subst h; exact ⟨rfl, rfl⟩)
        · simp only [sa, hdfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hsve : cpuHasExtraSigFrameRecords ms.shared.cpu = true
          · simp only [hsve, ↓reduceIte] at h ⊢; subst h; exact ⟨rfl, rfl⟩
          · simp only [hsve, Bool.false_eq_true, ↓reduceIte] at h ⊢
            let useAlt :=
              (sa.flags &&& SA_ONSTACK) != 0#64 &&
              ts.sigAltStack.size != 0#64 &&
              !ts.sigAltStack.onSigStack ts.sp
            let spTop := if useAlt then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp
            let nextFrame := (spTop - 16#64) &&& ~~~15#64
            let frameAddr := nextFrame - BitVec.ofNat 64 RT_SIGFRAME_SIZE
            let okBounds :=
              decide (frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
              decide (frameAddr.toNat ≤ spTop.toNat) &&
              ms.shared.mem.canWrite frameAddr RT_SIGFRAME_TOTAL_BYTES
            by_cases hok : (!okBounds) = true
            · simp only [sa, useAlt, spTop, nextFrame, frameAddr, okBounds, hok, ↓reduceIte] at h ⊢
              subst h
              exact ⟨forceSigsegvState_setPhysMemAvail .., forceSigsegvState_physMemAvail ..⟩
            · simp only [sa, useAlt, spTop, nextFrame, frameAddr, okBounds, hok, Bool.false_eq_true, ↓reduceIte] at h ⊢
              obtain ⟨sve', siPid, siUid, hvl, hmp, heq⟩ := h
              subst heq
              exact ⟨⟨sve', siPid, siUid, hvl, hmp, rfl⟩, rfl⟩

private theorem mtFutexSignalWakeStep_physMemInv {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {sig : BitVec 32} (m2 : Nat) (h : MtFutexSignalWakeStep ms tid ts sig ms') :
    MtFutexSignalWakeStep (ms.setPhysMemAvail m2) tid ts sig (ms'.setPhysMemAvail m2) ∧
      ms'.shared.physMemAvail = ms.shared.physMemAvail := by
  unfold MtFutexSignalWakeStep at h ⊢
  dsimp only [MtState.setPhysMemAvail] at h ⊢
  obtain ⟨sve', hvl, hmp, heq | ⟨h1, h2, h3, h4, h5, heq⟩⟩ := h
  · subst heq; exact ⟨⟨sve', hvl, hmp, Or.inl rfl⟩, rfl⟩
  · subst heq; exact ⟨⟨sve', hvl, hmp, Or.inr ⟨h1, h2, h3, h4, h5, rfl⟩⟩, rfl⟩

private theorem mtSvcStep_pureMem_physMem_sim {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (m2 : Nat) (h_proc : ms.shared.groupExit = none)
    (h_svc : MtSvcStep Program.pureMem ms tid ts ms') :
    (ms'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms.shared.physMemAvail →
        ∃ ms2', MtSvcStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtSvcStep Program.pureMem (ms.setPhysMemAvail m2) tid ts ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms'.setPhysMemAvail m2' ∧
          (∀ delta, ms.shared.physMemAvail = m2 + delta → ms'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms.shared.physMemAvail + delta → m2' = ms'.shared.physMemAvail + delta)) := by
  unfold MtSvcStep at h_svc ⊢
  dsimp only [Program.pureMem, Program.pureWithSvc] at h_svc ⊢
  have hign : isMtRtSigactionFlush ((ms.toThreadSingle ts).setPhysMemAvail m2) =
      isMtRtSigactionFlush (ms.toThreadSingle ts) := rfl
  have hmono : (ms.setPhysMemAvail m2).shared.monoNs = ms.shared.monoNs := rfl
  simp only [mtSetPhysMemAvail_toThreadSingle, setPhysMemAvail_readReg64, hign, hmono]
  by_cases hc : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_CLONE) = true
  · simp only [hc, ↓reduceIte] at h_svc ⊢
    obtain ⟨hclone, hpm⟩ := mtCloneStep_physMemInv m2 h_svc
    exact Or.inr ⟨ms'.setPhysMemAvail m2, hclone,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
    by_cases hc2 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_EXIT) = true
    · simp only [hc2, ↓reduceIte] at h_svc ⊢
      obtain ⟨hexit, hpm⟩ := mtExitThreadStep_physMemInv m2 h_svc
      exact Or.inr ⟨ms'.setPhysMemAvail m2, hexit,
        Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
      by_cases hc3 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_EXIT_GROUP) = true
      · simp only [hc3, ↓reduceIte] at h_svc ⊢
        obtain ⟨hexitg, hpm⟩ := mtExitGroupStep_physMemInv m2 h_svc
        exact Or.inr ⟨ms'.setPhysMemAvail m2, hexitg,
          Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
        by_cases hc4 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_GETTID) = true
        · simp only [hc4, ↓reduceIte] at h_svc ⊢
          obtain ⟨sve', hvl, hmp, heq⟩ := h_svc
          subst heq
          exact Or.inr ⟨_, ⟨sve', hvl, hmp, rfl⟩,
            Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
          by_cases hc5 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = true
          · simp only [hc5, ↓reduceIte] at h_svc ⊢
            obtain ⟨sve', hvl, hmp, heq⟩ := h_svc
            subst heq
            exact Or.inr ⟨_, ⟨sve', hvl, hmp, rfl⟩,
              Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
            by_cases hc6 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_FUTEX) = true
            · simp only [hc6, ↓reduceIte] at h_svc ⊢
              obtain ⟨hf, hpm⟩ := mtFutexStep_physMemInv m2 h_svc
              exact Or.inr ⟨ms'.setPhysMemAvail m2, hf,
                Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
            · simp only [hc6, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
              by_cases hc7 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_TGKILL) = true
              · simp only [hc7, ↓reduceIte] at h_svc ⊢
                exact mtTgkillStep_pureMem_physMem_sim m2 h_proc h_svc
              · simp only [hc7, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                by_cases hc8 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true
                · simp only [hc8, ↓reduceIte] at h_svc ⊢
                  exact mtRtSigprocmaskStep_pureMem_physMem_sim m2 h_proc h_svc
                · simp only [hc8, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                  by_cases hc9 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGRETURN) = true
                  · simp only [hc9, ↓reduceIte] at h_svc ⊢
                    obtain ⟨hsr, hpm⟩ := mtSigReturnStep_physMemInv m2 h_svc
                    exact Or.inr ⟨ms'.setPhysMemAvail m2, hsr,
                      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
                  · simp only [hc9, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                    by_cases hc10 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGACTION &&
                        isMtRtSigactionFlush (ms.toThreadSingle ts)) = true
                    · simp only [hc10, ↓reduceIte] at h_svc ⊢
                      exact mtRtSigactionFlushStep_pureMem_physMem_sim m2 h_proc h_svc
                    · simp only [hc10, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                      by_cases hc11 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_CLOCK_GETTIME &&
                          ms.shared.monoNs.isSome &&
                          isMonotonicClockId ((ts.regs.read 0#5).truncate 32)) = true
                      · simp only [hc11, ↓reduceIte] at h_svc ⊢
                        obtain ⟨hck, hpm⟩ := mtClockGettimeStep_physMemInv m2 h_svc
                        exact Or.inr ⟨ms'.setPhysMemAvail m2, hck,
                          Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
                      · simp only [hc11, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                        by_cases hc12 : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_TKILL) = true
                        · simp only [hc12, ↓reduceIte] at h_svc ⊢
                          rcases h_svc with ⟨hmain, hno, s1', hrel1, heq⟩ | ⟨hnot, heq⟩
                          · rcases mtApplySvcSim m2 h_proc hrel1 heq with
                              ⟨hoom, hback⟩ | ⟨ms2', hrel2, hrest⟩
                            · refine Or.inl ⟨hoom, fun hle => ?_⟩
                              obtain ⟨ms2', hrel2, hoom2⟩ := hback hle
                              exact ⟨ms2', Or.inl ⟨hmain, hno, hrel2⟩, hoom2⟩
                            · exact Or.inr ⟨ms2', Or.inl ⟨hmain, hno, hrel2⟩, hrest⟩
                          · subst heq
                            exact Or.inr ⟨_, Or.inr ⟨hnot, rfl⟩,
                              Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
                        · simp only [hc12, Bool.false_eq_true, ↓reduceIte] at h_svc ⊢
                          obtain ⟨s1', hrel1, heq⟩ := h_svc
                          exact mtApplySvcSim m2 h_proc hrel1 heq

/-- Unified bidirectional physical-memory shift simulation for labeled `MtStep Program.pureMem`. -/
theorem mtStep_pureMem_physMem_sim {ms1 ms1' : MtState} {tid : Tid} (m2 : Nat)
    (hstep : MtStep Program.pureMem ms1 tid ms1') :
    (ms1'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms1.shared.physMemAvail →
        ∃ ms2', MtStep Program.pureMem (ms1.setPhysMemAvail m2) tid ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtStep Program.pureMem (ms1.setPhysMemAvail m2) tid ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms1.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms1'.setPhysMemAvail m2' ∧
          (∀ delta, ms1.shared.physMemAvail = m2 + delta → ms1'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms1.shared.physMemAvail + delta → m2' = ms1'.shared.physMemAvail + delta)) := by
  cases hstep with
  | exec h_proc h_tid h_run h_awake h_fetch h_not_svc h_exec =>
    rename_i ts inst s'
    obtain ⟨h_exec2, h_pm⟩ := execInst_setPhysMemAvail m2 h_exec
    refine Or.inr ⟨applyThreadExec (ms1.setPhysMemAvail m2) tid ts inst (s'.setPhysMemAvail m2),
      MtStep.exec h_proc h_tid h_run h_awake h_fetch h_not_svc h_exec2,
      Or.inr ⟨m2, applyThreadExec_setPhysMemAvail ms1 tid ts inst s' m2 m2,
        fun _ hd => by rw [applyThreadExec_physMemAvail, h_pm]; exact hd,
        fun _ hd => by rw [applyThreadExec_physMemAvail, h_pm]; exact hd⟩⟩
  | exec_svc h_proc h_tid h_run h_awake h_fetch h_no_mp h_svc =>
    rcases mtSvcStep_pureMem_physMem_sim m2 h_proc h_svc with
      ⟨hoom, hback⟩ | ⟨ms2', hsvc2, hrest⟩
    · refine Or.inl ⟨hoom, fun hle => ?_⟩
      obtain ⟨ms2', hsvc2, hoom2⟩ := hback hle
      exact ⟨ms2', MtStep.exec_svc h_proc h_tid h_run h_awake h_fetch h_no_mp hsvc2, hoom2⟩
    · exact Or.inr ⟨ms2', MtStep.exec_svc h_proc h_tid h_run h_awake h_fetch h_no_mp hsvc2, hrest⟩
  | exec_svc_movprfx h_proc h_tid h_run h_awake h_fetch h_mp =>
    exact Or.inr ⟨_, MtStep.exec_svc_movprfx h_proc h_tid h_run h_awake h_fetch h_mp,
      Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
  | halt_unmapped h_proc h_tid h_run h_awake h_not_sigret h_fetch =>
    exact Or.inr ⟨_, MtStep.halt_unmapped h_proc h_tid h_run h_awake h_not_sigret h_fetch,
      Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
  | deliver_sig h_threads h_proc h_tid h_run h_awake h_no_mp h_sig h_deliver =>
    obtain ⟨hd2, hpm⟩ := mtDeliverSigStep_physMemInv m2 h_deliver
    exact Or.inr ⟨ms1'.setPhysMemAvail m2,
      MtStep.deliver_sig h_threads h_proc h_tid h_run h_awake h_no_mp h_sig hd2,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
  | exec_rt_sigreturn_trampoline h_threads h_proc h_tid h_run h_awake h_depth h_pc h_sigret =>
    obtain ⟨hsr2, hpm⟩ := mtSigReturnStep_physMemInv m2 h_sigret
    exact Or.inr ⟨ms1'.setPhysMemAvail m2,
      MtStep.exec_rt_sigreturn_trampoline h_threads h_proc h_tid h_run h_awake h_depth h_pc hsr2,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
  | futex_signal_wake h_threads h_proc h_tid h_run h_wait h_sig h_wake =>
    obtain ⟨hw2, hpm⟩ := mtFutexSignalWakeStep_physMemInv m2 h_wake
    exact Or.inr ⟨ms1'.setPhysMemAvail m2,
      MtStep.futex_signal_wake h_threads h_proc h_tid h_run h_wait h_sig hw2,
      Or.inr ⟨m2, rfl, fun _ hd => by rw [hpm, hd], fun _ hd => by rw [hpm, hd]⟩⟩
  | futex_spurious_wake h_proc h_tid h_run h_wait h_sve h_sve_mp =>
    exact Or.inr ⟨_, MtStep.futex_spurious_wake h_proc h_tid h_run h_wait h_sve h_sve_mp,
      Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩
  | futex_deadlock_stutter h_proc h_tid h_run h_wait h_none_runnable h_no_sig =>
    exact Or.inr ⟨_, MtStep.futex_deadlock_stutter h_proc h_tid h_run h_wait h_none_runnable h_no_sig,
      Or.inr ⟨m2, rfl, fun _ hd => hd, fun _ hd => hd⟩⟩

/-- Unified bidirectional physical-memory shift simulation for unlabeled `MtStepU Program.pureMem`. -/
theorem mtStepU_pureMem_physMem_sim {ms1 ms1' : MtState} (m2 : Nat)
    (hstep : MtStepU Program.pureMem ms1 ms1') :
    (ms1'.procStatus = .OutOfMemory ∧
      (m2 ≤ ms1.shared.physMemAvail →
        ∃ ms2', MtStepU Program.pureMem (ms1.setPhysMemAvail m2) ms2' ∧
          ms2'.procStatus = .OutOfMemory)) ∨
    ∃ ms2', MtStepU Program.pureMem (ms1.setPhysMemAvail m2) ms2' ∧
      ((ms2'.procStatus = .OutOfMemory ∧ m2 < ms1.shared.physMemAvail) ∨
        ∃ m2', ms2' = ms1'.setPhysMemAvail m2' ∧
          (∀ delta, ms1.shared.physMemAvail = m2 + delta → ms1'.shared.physMemAvail = m2' + delta) ∧
          (∀ delta, m2 = ms1.shared.physMemAvail + delta → m2' = ms1'.shared.physMemAvail + delta)) := by
  obtain ⟨tid, hs⟩ := hstep
  rcases mtStep_pureMem_physMem_sim m2 hs with ⟨hoom, hback⟩ | ⟨ms2', hs2, hrest⟩
  · refine Or.inl ⟨hoom, fun hle => ?_⟩
    obtain ⟨ms2', hs2, hoom2⟩ := hback hle
    exact ⟨ms2', ⟨tid, hs2⟩, hoom2⟩
  · exact Or.inr ⟨ms2', ⟨tid, hs2⟩, hrest⟩

/-- Forward upward physical-memory shift (`+ δ`) for a non-OOM `MtStep Program.pureMem`, preserving
    both the transition and its emitted `mtStepEffects`. -/
theorem mtStep_pureMem_physMem_add {ms ms' : MtState} {tid : Tid} (δ : Nat)
    (hstep : MtStep Program.pureMem ms tid ms')
    (hnoom : ms'.procStatus ≠ .OutOfMemory) :
    MtStep Program.pureMem (ms.setPhysMemAvail (ms.shared.physMemAvail + δ)) tid
      (ms'.setPhysMemAvail (ms'.shared.physMemAvail + δ)) ∧
    mtStepEffects Program.pureMem (ms.setPhysMemAvail (ms.shared.physMemAvail + δ)) tid
      (ms'.setPhysMemAvail (ms'.shared.physMemAvail + δ)) =
    mtStepEffects Program.pureMem ms tid ms' := by
  rcases mtStep_pureMem_physMem_sim (ms.shared.physMemAvail + δ) hstep with
    ⟨hoom, _⟩ | ⟨ms2', hstep2, ⟨_, hlt⟩ | ⟨m2', heq2, _, hfwd⟩⟩
  · exact absurd hoom hnoom
  · omega
  · have hm2' : m2' = ms'.shared.physMemAvail + δ := hfwd δ rfl
    subst hm2'; subst heq2
    exact ⟨hstep2, mtStepEffects_setPhysMemAvail Program.pureMem ms ms' tid _ _⟩

/-- Forward upward physical-memory shift (`+ δ`) for a non-OOM `MtStepU Program.pureMem`. -/
theorem mtStepU_pureMem_physMem_add {ms ms' : MtState} (δ : Nat)
    (hstep : MtStepU Program.pureMem ms ms')
    (hnoom : ms'.procStatus ≠ .OutOfMemory) :
    MtStepU Program.pureMem (ms.setPhysMemAvail (ms.shared.physMemAvail + δ))
      (ms'.setPhysMemAvail (ms'.shared.physMemAvail + δ)) := by
  obtain ⟨tid, hs⟩ := hstep
  exact ⟨tid, (mtStep_pureMem_physMem_add δ hs hnoom).1⟩

/-! ## 5. Unified `arm64Machine` Process & Whole-Binary Physical-Memory Shift Theorems -/

/-- `ElfImage.loadState` depends on `inputs.init.physMemAvail` solely by setting
    `s0.physMemAvail := inputs.init.physMemAvail`. -/
theorem loadState_with_physMemAvail (img : ElfImage) (inputs : ProcessInputs) (m : Nat)
    (cpu : CpuProfile := .baseline) :
    img.loadState { inputs with init := { inputs.init with physMemAvail := m } } cpu =
      (img.loadState inputs cpu).map (fun s0 => s0.setPhysMemAvail m) := by
  unfold ElfImage.loadState
  have hstk :
      buildInitialStack img { inputs with init := { inputs.init with physMemAvail := m } } =
        buildInitialStack img inputs := rfl
  have hfs :
      initFsState { inputs with init := { inputs.init with physMemAvail := m } } =
        initFsState inputs := rfl
  have hmap : ∀ sp,
      initialMappedStackBytes { inputs with init := { inputs.init with physMemAvail := m } } sp =
        initialMappedStackBytes inputs sp := fun _ => rfl
  dsimp only
  rw [hstk, hfs]
  by_cases h1 : (!img.WellFormed) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (inputs.dirs.any fun d => hasLeadingSlash d || hasDotDot d) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (inputs.files.any fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases buildInitialStack img inputs with
        | error _ => rfl
        | ok p =>
          dsimp only [bind, Except.bind, Pure.pure, Except.pure]
          rw [hmap]
          have hite : ∀ {α β} (b : Bool) (e : String) (f : α → β) (x : Except String α),
              Except.map f (if b = true then Except.error e else x) =
              (if b = true then Except.error e else Except.map f x) := by
            intro _ _ b _ _ _; cases b <;> rfl
          rw [hite, hite]
          rfl

/-- `arm64Machine.loadState` depends on `inputs.init.physMemAvail` solely by setting
    `ms0.shared.physMemAvail := inputs.init.physMemAvail`. -/
theorem mtLoadState_with_physMemAvail (img : ElfImage) (inputs : ProcessInputs) (m : Nat) :
    arm64Machine.loadState img { inputs with init := { inputs.init with physMemAvail := m } } =
      (arm64Machine.loadState img inputs).map (fun ms0 => ms0.setPhysMemAvail m) := by
  dsimp only [arm64Machine]
  rw [loadState_with_physMemAvail]
  cases img.loadState inputs <;> rfl

private theorem mtTerminated_setPhysMemAvail {ms : MtState} {out : ProcessOutcome} {n : Nat}
    (h : ProcessTerminatedOutcome ms out) :
    ProcessTerminatedOutcome (ms.setPhysMemAvail n) out := by
  rcases h with ⟨code, hst, hout⟩ | ⟨sig, hst, hout⟩
  · exact Or.inl ⟨code, hst, hout⟩
  · exact Or.inr ⟨sig, hst, hout⟩

private theorem mtTerminated_of_setPhysMemAvail {ms : MtState} {out : ProcessOutcome} {n : Nat}
    (h : ProcessTerminatedOutcome (ms.setPhysMemAvail n) out) :
    ProcessTerminatedOutcome ms out := by
  rcases h with ⟨code, hst, hout⟩ | ⟨sig, hst, hout⟩
  · exact Or.inl ⟨code, hst, hout⟩
  · exact Or.inr ⟨sig, hst, hout⟩

private theorem mtStepReachesTrace_not_oom {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace Program.pureMem (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ False)) ms tr) :
    ms.procStatus ≠ .OutOfMemory := by
  cases h with
  | here hdone =>
    intro hoom
    rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hfalse⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
        (dsimp only [arm64Machine] at hst; rw [hst] at hoom; cases hoom)
    · exact False.elim hfalse
  | step hrun _ _ =>
    intro hoom
    rw [hrun] at hoom; cases hoom

private theorem mtProcessRunsTo_of_physMem_shift_aux {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {msB : MtState} {tr : List Effect}
    (h : MtStepReachesTrace Program.pureMem (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ False)) msB tr) :
    ∀ (ms : MtState) (mB : Nat), msB = ms.setPhysMemAvail mB →
      MtStepReachesTrace Program.pureMem (fun sf tr =>
        (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
        (sf.procStatus = .OutOfMemory ∧ True)) ms tr := by
  induction h with
  | @here msB tr hdone =>
    intro ms mB heq
    subst heq
    rcases hdone with ⟨out, hterm, hpost, htr⟩ | ⟨_, hfalse⟩
    · exact .here (Or.inl ⟨out, mtTerminated_of_setPhysMemAvail hterm, hpost, htr⟩)
    · exact False.elim hfalse
  | @step msB tr hrunB hprogB hnextB ih =>
    intro ms mB heq
    subst heq
    refine .step hrunB ?_ ?_
    · obtain ⟨tid, msB', hstepB⟩ := hprogB
      have hsim := mtStep_pureMem_physMem_sim ms.shared.physMemAvail hstepB
      rw [mtSetPhysMemAvail_idem, mtSetPhysMemAvail_self] at hsim
      rcases hsim with ⟨hoomB, _⟩ | ⟨ms', hstep, _⟩
      · exact absurd hoomB (mtStepReachesTrace_not_oom (hnextB tid msB' hstepB))
      · exact ⟨tid, ms', hstep⟩
    · intro tid ms' hstep
      rcases mtStep_pureMem_physMem_sim mB hstep with
        ⟨hoom, _⟩ | ⟨msB', hstepB, ⟨hoomB, _⟩ | ⟨mB', heqB, _, _⟩⟩
      · exact .here (Or.inr ⟨hoom, trivial⟩)
      · exact absurd hoomB (mtStepReachesTrace_not_oom (hnextB tid msB' hstepB))
      · have heff :
            mtStepEffects Program.pureMem (ms.setPhysMemAvail mB) tid msB' =
              mtStepEffects Program.pureMem ms tid ms' := by
          rw [heqB]
          exact mtStepEffects_setPhysMemAvail Program.pureMem ms ms' tid mB mB'
        rw [← heff]
        exact ih tid msB' hstepB ms' mB' heqB

private theorem mtProcessRunsTo_of_physMem_add_aux {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} (delta : Nat)
    {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace Program.pureMem (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ False)) ms tr) :
    MtStepReachesTrace Program.pureMem (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.procStatus = .OutOfMemory ∧ False))
      (ms.setPhysMemAvail (ms.shared.physMemAvail + delta)) tr := by
  induction h with
  | @here ms tr hdone =>
    rcases hdone with ⟨out, hterm, hpost, htr⟩ | ⟨_, hfalse⟩
    · exact .here (Or.inl ⟨out, mtTerminated_setPhysMemAvail hterm, hpost, htr⟩)
    · exact False.elim hfalse
  | @step ms tr hrun hprog hnext ih =>
    refine .step hrun ?_ ?_
    · obtain ⟨tid, ms', hstep⟩ := hprog
      rcases mtStep_pureMem_physMem_sim (ms.shared.physMemAvail + delta) hstep with
        ⟨hoom, _⟩ | ⟨msHi', hstepHi, _⟩
      · exact absurd hoom (mtStepReachesTrace_not_oom (hnext tid ms' hstep))
      · exact ⟨tid, msHi', hstepHi⟩
    · intro tid msHi' hstepHi
      have hback := mtStep_pureMem_physMem_sim ms.shared.physMemAvail hstepHi
      rw [mtSetPhysMemAvail_idem, mtSetPhysMemAvail_self] at hback
      rcases hback with ⟨_, hoomBack⟩ | ⟨msLo', hstepLo, ⟨hoomLo, _⟩ | ⟨mLo', heqLo, hpm, _⟩⟩
      · obtain ⟨msLo', hstepLo, hoomLo⟩ := hoomBack (by dsimp; omega)
        exact absurd hoomLo (mtStepReachesTrace_not_oom (hnext tid msLo' hstepLo))
      · exact absurd hoomLo (mtStepReachesTrace_not_oom (hnext tid msLo' hstepLo))
      · have hpm' : msHi'.shared.physMemAvail = mLo' + delta := hpm delta rfl
        have hmsLo'_pm : msLo'.shared.physMemAvail = mLo' := by rw [heqLo]; rfl
        have hmsHi'_eq : msHi' = msLo'.setPhysMemAvail (msLo'.shared.physMemAvail + delta) := by
          rw [hmsLo'_pm, heqLo, mtSetPhysMemAvail_idem, ← hpm', mtSetPhysMemAvail_self]
        have heff :
            mtStepEffects Program.pureMem
              (ms.setPhysMemAvail (ms.shared.physMemAvail + delta)) tid msHi' =
              mtStepEffects Program.pureMem ms tid msLo' := by
          rw [hmsHi'_eq]
          exact mtStepEffects_setPhysMemAvail Program.pureMem ms msLo' tid _ _
        rw [heff, hmsHi'_eq]
        exact ih tid msLo' hstepLo

/-- Upward physical-memory monotonicity (`+ delta`) on unified `arm64Machine` for `Program.pureMem`,
    preserving arbitrary `tracePost`. -/
theorem mtProcessRunsTo_of_physMem_add {ms : MtState} {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} (delta : Nat)
    (h : ProcessRunsTo Program.pureMem ms post (fun _ => False) tracePost) :
    ProcessRunsTo Program.pureMem (ms.setPhysMemAvail (ms.shared.physMemAvail + delta)) post
      (fun _ => False) tracePost :=
  mtProcessRunsTo_of_physMem_add_aux delta h

/-- Upward physical-memory monotonicity (`ms.shared.physMemAvail ≤ m`) on unified `arm64Machine`
    for `Program.pureMem`, preserving arbitrary `tracePost`. -/
theorem mtProcessRunsTo_of_physMem_ge {ms : MtState} {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {m : Nat}
    (hle : ms.shared.physMemAvail ≤ m)
    (h : ProcessRunsTo Program.pureMem ms post (fun _ => False) tracePost) :
    ProcessRunsTo Program.pureMem (ms.setPhysMemAvail m) post (fun _ => False) tracePost := by
  have hm : m = ms.shared.physMemAvail + (m - ms.shared.physMemAvail) := by omega
  rw [hm]
  exact mtProcessRunsTo_of_physMem_add (m - ms.shared.physMemAvail) h

/-- Bidirectional physical-memory shift simulation on unified `arm64Machine` for `Program.pureMem`:
    if `ms.setPhysMemAvail B` runs to completion without OOM, then for **any** initial physical
    memory budget, `ms` either terminates with the same `(post, tracePost)` or stops cleanly with
    `.OutOfMemory`. -/
theorem mtProcessRunsTo_of_physMem_shift {ms : MtState} {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} (B : Nat)
    (h : ProcessRunsTo Program.pureMem (ms.setPhysMemAvail B) post (fun _ => False) tracePost) :
    ProcessRunsTo Program.pureMem ms post (fun _ => True) tracePost :=
  mtProcessRunsTo_of_physMem_shift_aux h ms B rfl

/-- Lift a budgeted OOM-free whole-binary theorem on unified `arm64Machine` (`ElfRunsTo` under
    `pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail` with `oom := fun _ _ => False`) to
    an unconditional-memory whole-binary theorem (`oom := fun _ _ => True`), preserving arbitrary
    `tracePost`. -/
theorem mtElfRunsTo_oomTrue_of_budgeted {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hbud : ElfRunsTo elfBytes
      (fun inputs => pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail)
      post (fun _ _ => False) Program.pureMem tracePost cpuPre)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } })
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs)
    (htr_eq : ∀ inputs m,
      tracePost { inputs with init := { inputs.init with physMemAvail := m } } =
        tracePost inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem tracePost cpuPre := by
  obtain ⟨img, hparse, hrun⟩ := hbud
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  let B := minPhysMem inputs
  let inputsB : ProcessInputs := { inputs with init := { inputs.init with physMemAvail := B } }
  have hpreB : pre inputsB := hpre_shift inputs B hpre
  have hminB : minPhysMem inputsB ≤ inputsB.init.physMemAvail := by
    change minPhysMem inputsB ≤ B
    rw [hmin_eq inputs B]
    exact Nat.le_refl B
  obtain ⟨s0B, hs0B, hrunsB⟩ := hrun cpu hcpu inputsB ⟨hpreB, hminB⟩ hauxv
  rw [show inputsB = { inputs with init := { inputs.init with physMemAvail := B } } from rfl,
      loadState_with_physMemAvail img inputs B cpu] at hs0B
  cases hs0 : img.loadState inputs cpu with
  | error _ =>
    rw [hs0] at hs0B
    simp only [Except.map] at hs0B
    cases hs0B
  | ok s0 =>
    rw [hs0] at hs0B
    simp only [Except.map] at hs0B
    injection hs0B with hs0B_eq
    subst hs0B_eq
    rw [hpost_eq inputs B, htr_eq inputs B] at hrunsB
    have hmt : MtState.ofSingle (s0.setPhysMemAvail B) = (MtState.ofSingle s0).setPhysMemAvail B := rfl
    rw [hmt] at hrunsB
    exact ⟨s0, rfl, mtProcessRunsTo_of_physMem_shift B hrunsB⟩

end Arm64.Process

end
