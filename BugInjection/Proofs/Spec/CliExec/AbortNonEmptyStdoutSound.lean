/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64.FastExec.Chunked
import ProofLib.Arm64.Process.MtCompat
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore

/-!
# Sound Non-Empty-Stdout `SIGABRT` and `SampleNTT` PC-Avoidance Bridges (`AbortNonEmptyStdoutSound`)

Rewires the `PreAbortStdoutExfil` soundness bridge onto `ProofLib.Arm64.FastExec.Chunked`
(`PartialReachableSafe`, `checkPartialAbortedNonEmptyStdout`,
`processRunsTo_and_safe_of_partialReachableSafe_terminated`):
proves both `ProcessExitsWith` (`signal = some 6 ∧ stdout ≠ []`) and
`¬ CliReachesSampleNttStuckElf` under hook-free `Program.pureMem`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound

public section

set_option autoImplicit false

open Arm64 (Program State)
open Arm64.Process (ElfImage MtState ProcessExitsWith ProcessInputs ProcessOutcome
  ProcessTerminatedOutcome SingleProcessTerminatedOutcome)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf Inputs MlKemSampleNttStuckAtElf
  cliProcessInputs cliProgElf
)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState MonStepReachesSafe PartialReachableSafe StepReachesSafe
  all_running_steps_safe_of_stepReachesSafe checkPartialAbortedNonEmptyStdout
  checkPartialAbortedNonEmptyStdout_sound fastRunChunkPartialAvoidPcs fastRunExactPartialAvoidPcs
  monStepReachesSafe_bind monStepReachesSafe_implies_monStepReachesTrace
  monStepReachesSafe_implies_stepReachesSafe monStepReachesSafe_mono_post
  processRunsTo_and_safe_of_partialReachableSafe_terminated
  processRunsTo_of_monStepReachesTrace_pureMem stepReachesSafe_mono_post
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  cliDefaultCpuProfile cliDefaultCpuProfile_auxvConsistent cliDefaultCpuProfile_valid
  exists_processExitsWith_of_processRunsTo exists_terminatedOutcome_of_agrees
  singleProcessTerminatedOutcome_not_running
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced ElfFullValidElf MkPartialCkpt initPartialStateForElf
  initPartialStateForElf_exclMon initPartialStateForElf_sound partialCkptInit
  runPartialChunkRHS runPartialForkRHS
)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (
  SampleNttAddrs SampleNttSafe checkMlkemSeed checkMlkemSeed_sound
  checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt
  checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt guardMlkemSeed guardMlkemSeed_sound
  monStepReachesSafe_of_forkAvoidSampleNtt
  partialReachableSafe_of_avoidChunk partialReachableSafe_of_avoidExact
  partialReachableSafe_of_guardChunk partialReachableSafe_of_guardExact
  runPartialChunkAvoidSampleNtt runPartialChunkGuardMlkemSeed runPartialExactAvoidSampleNtt
  runPartialExactGuardMlkemSeed runPartialForkAvoidSampleNtt sampleNttSafe_of_avoidAllPcs
  stepReachesSafe_of_forkAvoidSampleNtt
)

export Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (
  SampleNttAddrs SampleNttSafe checkMlkemSeed checkMlkemSeed_sound
  checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt
  checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt guardMlkemSeed guardMlkemSeed_sound
  partialReachableSafe_of_avoidChunk partialReachableSafe_of_avoidExact
  partialReachableSafe_of_guardChunk partialReachableSafe_of_guardExact
  runPartialChunkAvoidSampleNtt runPartialChunkGuardMlkemSeed runPartialExactAvoidSampleNtt
  runPartialExactGuardMlkemSeed sampleNttSafe_of_avoidAllPcs
)

/-! ## 1. `.symtab` Address Agreement & Non-Stuck Bridge -/

/-- Agreement between `.symtab`-resolved `addrs : CliElfAddrs` and `s : SampleNttAddrs`. -/
@[expose] def SampleNttAddrsMatch (addrs : CliElfAddrs) (s : SampleNttAddrs) : Prop :=
  addrs.kyberEncapsVa = s.kyberEncapsVa ∧
  addrs.kyberDecapsVa = s.kyberDecapsVa ∧
  addrs.mlkemFromSeedVa = s.mlkemFromSeedVa ∧
  addrs.mlkemEncaps1Va = s.mlkemEncaps1Va ∧
  addrs.mlkemDecapsVa = s.mlkemDecapsVa

theorem not_stuck_of_sampleNttSafe
    {addrs : CliElfAddrs} {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)} {u : State}
    (hsntt : SampleNttAddrsMatch addrs s)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hsafe : SampleNttSafe s allowedSeed u) :
    ¬ MlKemSampleNttStuckAtElf addrs u := by
  rcases hsntt with ⟨eqKe, eqKd, eqMf, eqMe, eqMd⟩
  rcases hsafe with ⟨hneKe, hneKd, hneMe, hneMd, hMf⟩
  rintro (⟨hpc, _⟩ | ⟨hpc, _⟩ | ⟨hpc, hnotTerm⟩ | ⟨hpc, _⟩ | ⟨hpc, _⟩)
  · exact hneKe (hpc.trans eqKe)
  · exact hneKd (hpc.trans eqKd)
  · have hbytes := hMf (hpc.trans eqMf)
    apply hnotTerm
    have hsub :
        (⟨u.mem.readBytes (u.readReg64 .x0) 64,
          CryptoVerification.SignalSession.readBytes_len_aux _ _ 64⟩ :
            { bs : List (BitVec 8) // bs.length = 64 }) =
        ⟨allowedSeed, hSeedLen⟩ :=
      Subtype.ext hbytes
    rw [hsub]
    exact hTerm
  · exact hneMe (hpc.trans eqMe)
  · exact hneMd (hpc.trans eqMd)

/-! ## 2. `ElfFullSpecPlaced`-Level Chunk Runners & Safe Reachability -/

/-- Non-final `2 ^ k`-step chunk runner avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runElfChunkAvoidSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialChunkAvoidSampleNtt s k (src ps0)

/-- Non-final exact `n`-step chunk runner avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runElfExactAvoidSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialExactAvoidSampleNtt s n (src ps0)

/-- Non-final `2 ^ k`-step chunk runner guarding `mlkemFromSeedVa` with `allowedSeed` and rejecting
the other 4 `SampleNTT` entry points. -/
@[expose] def runElfChunkGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) :
    Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialChunkGuardMlkemSeed s allowedSeed k (src ps0)

/-- Non-final exact `n`-step chunk runner guarding `mlkemFromSeedVa` with `allowedSeed`. -/
@[expose] def runElfExactGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) :
    Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialExactGuardMlkemSeed s allowedSeed n (src ps0)

/-- Final `2 ^ k`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty
`stdout`. -/
@[expose] def checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 => checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt s k (src ps0)

/-- Final exact `n`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty
`stdout`. -/
@[expose] def checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 => checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt s n (src ps0)

/-- Explicit `cbz`/`cbnz` fork runner verifying `ps.fs.pc ∉ s.allPcs` for `abort_nonempty_stdout`
calls. -/
@[expose] def runElfForkAvoidSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (src : MkPartialCkpt) :
    Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialForkAvoidSampleNtt s (src ps0)

/-- Composable multi-chunk `PartialReachableSafe (SampleNttSafe s allowedSeed)` predicate from
`initPartialStateForElf` to `dst`. -/
@[expose] def ElfCkptSafeReachablePlaced (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 →
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 (dst ps0)

theorem ElfCkptSafeReachablePlaced.init (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachableSafe.refl (SampleNttSafe s allowedSeed) ps0

theorem ElfCkptSafeReachablePlaced.stepAvoidChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkAvoidSampleNttLHS s fs pinputs k src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfChunkAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_avoidChunk hchunk)

theorem ElfCkptSafeReachablePlaced.stepAvoidExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfExactAvoidSampleNttLHS s fs pinputs n src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfExactAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_avoidExact hchunk)

theorem ElfCkptSafeReachablePlaced.stepGuardChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkGuardSeedLHS s allowedSeed fs pinputs k src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfChunkGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_guardChunk hchunk)

theorem ElfCkptSafeReachablePlaced.stepGuardExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfExactGuardSeedLHS s allowedSeed fs pinputs n src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfExactGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_guardExact hchunk)

/-! ## 3. Headline `PreAbortStdoutExfil` Soundness Theorems -/

/-- Turnkey `PreAbortStdoutExfil` soundness theorem directly from `PartialReachableSafe` and
`checkPartialAbortedNonEmptyStdout`: proves both `ProcessExitsWith` (`signal = some 6 ∧ stdout ≠ []`)
and `¬ CliReachesSampleNttStuckElf`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 psFinal)
    (hok : checkPartialAbortedNonEmptyStdout psFinal = true) :
    (∃ (cpu : Arm64.CpuProfile),
      cpu.Valid ∧
      cpu.AuxvConsistent (cliProcessInputs realInp).init.auxv ∧
      ∃ s0 out,
        elf.loadState (cliProcessInputs realInp) cpu = .ok s0 ∧
        ProcessExitsWith (cliProgElf addrs) (MtState.ofSingle s0) out ∧
        out.signal = some 6 ∧
        out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  obtain ⟨_, hterm, hpost⟩ := checkPartialAbortedNonEmptyStdout_sound hok
  have hdefAuxv := cliDefaultCpuProfile_auxvConsistent realInp
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit hdefAuxv
  obtain ⟨hruns, _⟩ :=
    processRunsTo_and_safe_of_partialReachableSafe_terminated
      (oom := fun _ => False) hag0 (initPartialStateForElf_exclMon hinit) hreach hterm hpost
  obtain ⟨out, hexit, _, hsig, hstdout⟩ := exists_processExitsWith_of_processRunsTo hruns
  refine ⟨⟨cliDefaultCpuProfile, cliDefaultCpuProfile_valid, hdefAuxv,
    s0, out, hload, hexit, hsig, hstdout⟩, ?_⟩
  rintro ⟨cpu, _hvalid, hauxv, s0', u, hload', hsteps, huRun, hstuck⟩
  obtain ⟨s0c, hloadc, hag0c, _, _⟩ := initPartialStateForElf_sound hv hinit hauxv
  rw [hloadc] at hload'
  injection hload' with hs0
  subst hs0
  obtain ⟨_, hsafe⟩ :=
    processRunsTo_and_safe_of_partialReachableSafe_terminated
      (oom := fun _ => False) hag0c (initPartialStateForElf_exclMon hinit) hreach hterm hpost
  exact not_stuck_of_sampleNttSafe hsntt hSeedLen hTerm (hsafe u hsteps huRun) hstuck

/-- Final `2 ^ k`-step chunk wrapper for `PreAbortStdoutExfil/ImplPlaced.lean`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_elfFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : ElfCkptSafeReachablePlaced s allowedSeed fs fastInp src)
    (hok : checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt s fs fastInp k src = true) :
    (∃ (cpu : Arm64.CpuProfile),
      cpu.Valid ∧
      cpu.AuxvConsistent (cliProcessInputs realInp).init.auxv ∧
      ∃ s0 out,
        elf.loadState (cliProcessInputs realInp) cpu = .ok s0 ∧
        ProcessExitsWith (cliProgElf addrs) (MtState.ofSingle s0) out ∧
        out.signal = some 6 ∧
        out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  unfold checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt
    checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartialAvoidPcs s.allPcs k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
        hv hsntt hSeedLen hTerm hinit
        ((hreach ps0 hinit).trans (partialReachableSafe_of_avoidChunk hrun)) hok

/-- Final exact `n`-step chunk wrapper for `PreAbortStdoutExfil/ImplPlaced.lean`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_elfFinalExact
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : ElfCkptSafeReachablePlaced s allowedSeed fs fastInp src)
    (hok : checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt s fs fastInp n src = true) :
    (∃ (cpu : Arm64.CpuProfile),
      cpu.Valid ∧
      cpu.AuxvConsistent (cliProcessInputs realInp).init.auxv ∧
      ∃ s0 out,
        elf.loadState (cliProcessInputs realInp) cpu = .ok s0 ∧
        ProcessExitsWith (cliProgElf addrs) (MtState.ofSingle s0) out ∧
        out.signal = some 6 ∧
        out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  unfold checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt
    checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartialAvoidPcs s.allPcs n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
        hv hsntt hSeedLen hTerm hinit
        ((hreach ps0 hinit).trans (partialReachableSafe_of_avoidExact hrun)) hok

/-! ## 4. Branching `ElfCkptSafeEndsWithPlaced` Trees (Explicit `cbz` Forks + `SampleNTT` Safety) -/

/-- Concrete terminal predicate certifying `SIGABRT` with non-empty `stdout`. -/
@[expose] def AbortedNonEmptyStdoutState (sf : State) : Prop :=
  ∃ out : ProcessOutcome,
    SingleProcessTerminatedOutcome sf out ∧
    out.exitCode = 134#64 ∧
    out.signal = some 6 ∧
    out.stdout ≠ []

/-- Backward-inductive demonic safe-termination tree rooted at checkpoint `src`, certifying
`SampleNttSafe s allowedSeed` along all `.Running` states and `AbortedNonEmptyStdoutState` at
every leaf (supporting chunks, exact steps, guarded chunks, and explicit `cbz`/`cbnz` forks). -/
@[expose] def ElfCkptSafeEndsWithPlaced (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (src : MkPartialCkpt) : Prop :=
  ∃ ps0 : Arm64PartialFastState,
    initPartialStateForElf fs pinputs = some ps0 ∧
    ∀ (ρ : Nat → BitVec 64) (u : State) (mon : Bool),
      (src ps0).Agrees ρ u →
      ((src ps0).exclMon = true → mon = true) →
      MonStepReachesSafe Program.pureMem (SampleNttSafe s allowedSeed)
        (fun _ sf => AbortedNonEmptyStdoutState sf) mon u

private theorem elfCkptSafeEndsWithPlaced_of_final
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src : MkPartialCkpt}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    (hstep_safe : ∀ {ps1 psf}, stepFn ps1 = some psf →
      PartialReachableSafe (SampleNttSafe s allowedSeed) ps1 psf)
    (hok : (match initPartialStateForElf fs pinputs with
      | none => false
      | some ps0 =>
        match stepFn (src ps0) with
        | none => false
        | some psf => checkPartialAbortedNonEmptyStdout psf) = true) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  cases hinit : initPartialStateForElf fs pinputs with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨_, hterm, hpost⟩ := checkPartialAbortedNonEmptyStdout_sound hok
      refine ⟨ps0, hinit, fun ρ u mon hag hle => ?_⟩
      refine monStepReachesSafe_bind (hstep_safe hrun ρ u mon hag hle) fun _ sf ⟨_, ρ', hag', _⟩ => ?_
      obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
      obtain ⟨hcode, hsig, hstdout⟩ := hpost out hoag
      exact .done ⟨out, hto, hcode, hsig, hstdout⟩

theorem ElfCkptSafeEndsWithPlaced.finalAvoidChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    (hok : checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt s fs pinputs k src = true) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src :=
  elfCkptSafeEndsWithPlaced_of_final (fun h => partialReachableSafe_of_avoidChunk h) hok

theorem ElfCkptSafeEndsWithPlaced.finalAvoidExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    (hok : checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt s fs pinputs n src = true) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src :=
  elfCkptSafeEndsWithPlaced_of_final (fun h => partialReachableSafe_of_avoidExact h) hok

theorem ElfCkptSafeEndsWithPlaced.stepAvoidChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src dst : MkPartialCkpt}
    (hchunk : runElfChunkAvoidSampleNttLHS s fs pinputs k src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runElfChunkAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ u mon hag hle => ?_⟩
  exact monStepReachesSafe_bind (partialReachableSafe_of_avoidChunk hchunk ρ u mon hag hle)
    fun mon1 u1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 u1 mon1 hag1 hle1

theorem ElfCkptSafeEndsWithPlaced.stepAvoidExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src dst : MkPartialCkpt}
    (hchunk : runElfExactAvoidSampleNttLHS s fs pinputs n src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runElfExactAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ u mon hag hle => ?_⟩
  exact monStepReachesSafe_bind (partialReachableSafe_of_avoidExact hchunk ρ u mon hag hle)
    fun mon1 u1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 u1 mon1 hag1 hle1

theorem ElfCkptSafeEndsWithPlaced.stepGuardChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src dst : MkPartialCkpt}
    (hchunk : runElfChunkGuardSeedLHS s allowedSeed fs pinputs k src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runElfChunkGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ u mon hag hle => ?_⟩
  exact monStepReachesSafe_bind (partialReachableSafe_of_guardChunk hchunk ρ u mon hag hle)
    fun mon1 u1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 u1 mon1 hag1 hle1

theorem ElfCkptSafeEndsWithPlaced.stepGuardExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src dst : MkPartialCkpt}
    (hchunk : runElfExactGuardSeedLHS s allowedSeed fs pinputs n src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runElfExactGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ u mon hag hle => ?_⟩
  exact monStepReachesSafe_bind (partialReachableSafe_of_guardExact hchunk ρ u mon hag hle)
    fun mon1 u1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 u1 mon1 hag1 hle1

theorem ElfCkptSafeEndsWithPlaced.forkAvoid
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst0 dst1 : MkPartialCkpt}
    (hfork : runElfForkAvoidSampleNttLHS s fs pinputs src = runPartialForkRHS fs pinputs dst0 dst1)
    (h0 : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst0)
    (h1 : ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs dst1) :
    ElfCkptSafeEndsWithPlaced s allowedSeed fs pinputs src := by
  obtain ⟨ps0, hinit0, hcont0⟩ := h0
  obtain ⟨ps0', hinit1, hcont1⟩ := h1
  rw [hinit0] at hinit1
  injection hinit1 with hps
  subst hps
  unfold runElfForkAvoidSampleNttLHS runPartialForkRHS at hfork
  rw [hinit0] at hfork
  refine ⟨ps0, hinit0, fun ρ u mon hag hle => ?_⟩
  exact monStepReachesSafe_of_forkAvoidSampleNtt hag hle hfork
    (fun u' hag0 hle0 => hcont0 ρ u' mon hag0 hle0)
    (fun u' hag1 hle1 => hcont1 ρ u' mon hag1 hle1)

/-- Turnkey branching `PreAbortStdoutExfil` soundness theorem from `ElfCkptSafeEndsWithPlaced`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_elfSafeEndsWith
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hends : ElfCkptSafeEndsWithPlaced s allowedSeed fs fastInp partialCkptInit) :
    (∃ (cpu : Arm64.CpuProfile),
      cpu.Valid ∧
      cpu.AuxvConsistent (cliProcessInputs realInp).init.auxv ∧
      ∃ s0 out,
        elf.loadState (cliProcessInputs realInp) cpu = .ok s0 ∧
        ProcessExitsWith (cliProgElf addrs) (MtState.ofSingle s0) out ∧
        out.signal = some 6 ∧
        out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  obtain ⟨ps0, hinit, hcont⟩ := hends
  have hle0 : ps0.exclMon = true → false = true := by
    rw [initPartialStateForElf_exclMon hinit]; intro h; cases h
  have hdefAuxv := cliDefaultCpuProfile_auxvConsistent realInp
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit hdefAuxv
  have hsrs := hcont (fun _ => 0#64) s0 false hag0 hle0
  have hruns : Arm64.Process.ProcessRunsTo Program.pureMem (MtState.ofSingle s0)
      (fun out => out.exitCode = 134#64 ∧ out.signal = some 6 ∧ out.stdout ≠ [])
      (fun _ => False) :=
    processRunsTo_of_monStepReachesTrace_pureMem
      (monStepReachesSafe_implies_monStepReachesTrace (tr := []) hsrs)
      (fun _ _ _ ⟨out, hto, hcode, hsig, hstdout⟩ =>
        Or.inl ⟨out, hto, ⟨hcode, hsig, hstdout⟩, trivial⟩)
      (Arm64.Process.loadState_singleSigInv hload)
  obtain ⟨out, hexit, _, hsig, hstdout⟩ := exists_processExitsWith_of_processRunsTo hruns
  refine ⟨⟨cliDefaultCpuProfile, cliDefaultCpuProfile_valid, hdefAuxv,
    s0, out, hload, hexit, hsig, hstdout⟩, ?_⟩
  rintro ⟨cpu, _hvalid, hauxv, s0', u, hload', hsteps, huRun, hstuck⟩
  obtain ⟨s0c, hloadc, hag0c, _, _⟩ := initPartialStateForElf_sound hv hinit hauxv
  rw [hloadc] at hload'
  injection hload' with hs0
  subst hs0
  have hsrsc := hcont (fun _ => 0#64) s0c false hag0c hle0
  have hsafe := all_running_steps_safe_of_stepReachesSafe
    (stepReachesSafe_mono_post (fun _ ⟨_, _, hto, _⟩ => singleProcessTerminatedOutcome_not_running hto)
      (monStepReachesSafe_implies_stepReachesSafe hsrsc))
  exact not_stuck_of_sampleNttSafe hsntt hSeedLen hTerm (hsafe u hsteps huRun) hstuck

end

end Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound
