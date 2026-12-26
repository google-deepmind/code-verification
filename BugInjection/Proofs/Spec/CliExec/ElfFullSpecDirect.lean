/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec

/-!
# Direct-ELF Descriptor Adapter & Partial Checkpoint Runners (`ElfFullSpecDirect`)

Compact `libsignal-cli` adapter over `ProofLib.Arm64.FastExec.{Runner,Chunked}`:
- `ElfFullSpecPlaced`: carries the pre-validated `FastElfCore.FastElfDesc`, raw ELF bytes, and
  static low-address ceiling (`staticLoEnd := 0x40000000`), replacing the legacy 16-shard
  `BinTree Line64` layout.
- `ElfFullValidElf`: ties `ElfFullSpecPlaced` to `(addrs, elf)` via `ElfImage.parse` and
  `FastElfCore.fastCheckElfDescFor`.
- Computable `initPartialStateForElf`, chunk runners (`runPartialChunkLHS`, `runPartialExactLHS`,
  `runPartialChunkRHS`), terminal checkers (`checkPartialFinalExited*`, `checkPartialFinalAborted*`),
  composable reachability (`ElfPartialReachable`, `ElfPartialReachableGuarded`), and turnkey
  `cliRunElf` soundness theorems.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect

public section

set_option autoImplicit false

open Arm64 (Program State StepReaches)
open Arm64.Process (ElfImage ProcessInputs)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome OutcomeMatchesProcess cliProcessInputs cliRunElf filesOf)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FastOutcomeAgrees GuardedStaticMapped PartialReachable PartialReachableGuarded
  checkPartialAbortedNonEmptyStdout fastRunChunkPartial fastRunChunkPartial_sound
  fastRunExactPartial fastRunExactPartial_sound initElfPartialState
  initElfPartialState_exists_loadState initElfPartialState_guardedStatic
  initElfPartialState_guardedStaticMapped isTerminatedStatus stepReaches_bind
  tryForkCbzPartial tryForkCbzPartial_sound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  CliTerminatesWith checkCliPartialAborted checkCliPartialAborted_sound
  checkCliPartialExited checkCliPartialExited_sound checkCliPartialExited0
  cliRunElf_of_partialReachable_aborted cliRunElf_of_partialReachable_exited
  cliRunElf_of_partialReachable_exited0 cliRunElf_of_stepReaches_cliTerminatesWith
  exists_terminatedOutcome_of_agrees
)

/-! ## 1. ELF Descriptor Bundle & Validity Predicate -/

/-- Descriptor-based ELF bundle for direct-ELF (`Program.pureMem`) partial execution. -/
structure ElfFullSpecPlaced where
  desc        : FastElfCore.FastElfDesc
  elfBytes    : List (BitVec 8)
  staticLoEnd : Nat := 0x40000000

/-- Validity invariant tying `fs : ElfFullSpecPlaced` to `(addrs, elf)` via `ElfImage.parse` and
`FastElfCore.fastCheckElfDescFor`. -/
@[expose] def ElfFullValidElf (_addrs : CliElfAddrs) (elf : ElfImage)
    (fs : ElfFullSpecPlaced) : Prop :=
  ElfImage.parse fs.elfBytes = .ok elf ∧
  FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg fs.elfBytes fs.desc = true

theorem elfFullValidElf_of_desc_ok {addrs : CliElfAddrs} {elf : ElfImage}
    {fs : ElfFullSpecPlaced}
    (hparse : ElfImage.parse fs.elfBytes = .ok elf)
    (hdesc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg fs.elfBytes fs.desc = true) :
    ElfFullValidElf addrs elf fs :=
  ⟨hparse, hdesc⟩

/-! ## 2. Computable Initializer & Partial Checkpoint Runners -/

/-- Partial checkpoint transformer mapping the initial `Arm64PartialFastState` to a checkpoint. -/
abbrev MkPartialCkpt : Type :=
  Arm64PartialFastState → Arm64PartialFastState

/-- Initial partial checkpoint (identity on `ps0`). -/
@[expose] def partialCkptInit : MkPartialCkpt :=
  fun ps0 => ps0

/-- Computably initialize an `Arm64PartialFastState` from `fs : ElfFullSpecPlaced` and `pinputs`. -/
@[expose] def initPartialStateForElf (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) :
    Option Arm64PartialFastState :=
  initElfPartialState fs.desc fs.elfBytes pinputs fs.staticLoEnd

theorem initPartialStateForElf_sound
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {ps0 : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs pinputs = some ps0) :
    ∃ s0 : State,
      elf.loadState pinputs = .ok s0 ∧
      ps0.Agrees (fun _ => 0#64) s0 ∧
      ps0.guardedStatic = [] ∧
      GuardedStaticMapped ps0 := by
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hv.2 hv.1 hinit
  exact ⟨s0, hload, hag0, initElfPartialState_guardedStatic hinit,
    initElfPartialState_guardedStaticMapped hinit⟩

/-- Run a `2 ^ k`-step partial chunk from checkpoint `src` (clearing `decCache`). -/
@[expose] def runPartialChunkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => fastRunChunkPartial k (src ps0)

/-- Run an exact `n`-step partial chunk (via binary doubling) from checkpoint `src`
(clearing `decCache`). -/
@[expose] def runPartialExactLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => fastRunExactPartial n (src ps0)

/-- Expected post-chunk checkpoint `dst` wrapped in `Option` for `rfl_kernel` matching. -/
@[expose] def runPartialChunkRHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => some (dst ps0)

/-- LHS of an explicit `cbz`/`cbnz` branch-fork equality check on checkpoint `src`. -/
@[expose] def runPartialForkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) : Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => tryForkCbzPartial (src ps0)

/-- Expected post-fork checkpoints `(dst0, dst1)` wrapped in `Option` for `rfl_kernel` matching. -/
@[expose] def runPartialForkRHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst0 dst1 : MkPartialCkpt) : Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => some (dst0 ps0, dst1 ps0)

/-! ## 3. Terminal Final-Chunk Checkers (Power-of-Two & Exact) -/

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited code` with exact `stdout`, empty
`stderr`, and regular files matching `outFiles`. -/
@[expose] def checkPartialFinalExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkCliPartialExited psf code outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited 0#64` outcome. -/
@[expose] def checkPartialFinalExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialFinalExited fs pinputs k src 0#64 outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `SIGABRT` panic outcome (empty `stdout` and
`stderr ∈ cliAbortStderrBanners`). -/
@[expose] def checkPartialFinalAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkCliPartialAborted psf

/-- Run a final `2 ^ k`-step partial chunk and check `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialFinalAbortedNonEmptyStdout (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkPartialAbortedNonEmptyStdout psf

/-- Run a final `n`-step partial chunk and check `.Exited code` outcome. -/
@[expose] def checkPartialFinalExactExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkCliPartialExited psf code outStdout outFiles

/-- Run a final `n`-step partial chunk and check `.Exited 0#64` outcome. -/
@[expose] def checkPartialFinalExactExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialFinalExactExited fs pinputs n src 0#64 outStdout outFiles

/-- Run a final `n`-step partial chunk and check `SIGABRT` panic outcome. -/
@[expose] def checkPartialFinalExactAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkCliPartialAborted psf

/-- Run a final `n`-step partial chunk and check `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialFinalExactAbortedNonEmptyStdout (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkPartialAbortedNonEmptyStdout psf

/-! ## 4. Composable Reachability & Turnkey `cliRunElf` Bridges -/

/-- Composable multi-chunk `PartialReachable` predicate from `initPartialStateForElf` to `dst`. -/
@[expose] def ElfPartialReachable (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 → PartialReachable ps0 (dst ps0)

/-- Guarded-static-preserving multi-chunk reachability predicate for Hoare-hook chains. -/
@[expose] def ElfPartialReachableGuarded (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 → PartialReachableGuarded ps0 (dst ps0)

theorem ElfPartialReachable.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfPartialReachable fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachable.refl ps0

theorem ElfPartialReachable.step_chunk {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfPartialReachable fs pinputs src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachable fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hchunk)

theorem ElfPartialReachable.step_exact {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfPartialReachable fs pinputs src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachable fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hchunk)

theorem ElfPartialReachableGuarded.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfPartialReachableGuarded fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachableGuarded.refl ps0

theorem ElfPartialReachableGuarded.step_chunk {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfPartialReachableGuarded fs pinputs src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachableGuarded fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachableGuarded.of_fastRunChunkPartial hchunk)

theorem ElfPartialReachableGuarded.step_exact {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfPartialReachableGuarded fs pinputs src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachableGuarded fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachableGuarded.of_fastRunExactPartial hchunk)

theorem ElfPartialReachableGuarded.toPartialReachable {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {dst : MkPartialCkpt}
    (h : ElfPartialReachableGuarded fs pinputs dst) :
    ElfPartialReachable fs pinputs dst :=
  fun ps0 hinit => (h ps0 hinit).toPartialReachable

theorem cliRunElf_of_partialReachable_exited_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState} {code : BitVec 64}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited psFinal code outStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) outStdout (filesOf outFiles)) := by
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit
  exact cliRunElf_of_partialReachable_exited hload hag0 hreach hchk

theorem cliRunElf_of_partialReachable_exited0_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited0 psFinal outStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 outStdout (filesOf outFiles)) :=
  cliRunElf_of_partialReachable_exited_valid hv hinit hreach hchk

theorem cliRunElf_of_partialReachable_aborted_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialAborted psFinal = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit
  exact cliRunElf_of_partialReachable_aborted hload hag0 hreach hchk

theorem cliRunElf_of_partialFinalExited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExited fs fastInp k src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  unfold checkPartialFinalExited at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartial k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_exited_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hrun)) hok

theorem cliRunElf_of_partialFinalExited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalAborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  unfold checkPartialFinalAborted at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartial k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_aborted_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hrun)) hok

theorem cliRunElf_of_partialFinalExactExited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactExited fs fastInp n src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  unfold checkPartialFinalExactExited at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartial n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_exited_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hrun)) hok

theorem cliRunElf_of_partialFinalExactExited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExactExited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalExactAborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactAborted fs fastInp n src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  unfold checkPartialFinalExactAborted at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartial n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_aborted_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hrun)) hok

/-! ## 5. Branching `ElfPartialEndsWith` Trees & Explicit `cbz` Fork Soundness -/

/-- Backward-inductive demonic termination tree rooted at checkpoint `src`: witnesses
`initPartialStateForElf fs pinputs = some ps0` and that every concrete state agreeing with
`src ps0` reaches `Q` under `Program.pureMem` (supporting chunks, exact steps, and explicit
binary `cbz`/`cbnz` branch forks). -/
@[expose] def ElfPartialEndsWith (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (Q : State → Prop) (src : MkPartialCkpt) : Prop :=
  ∃ ps0 : Arm64PartialFastState,
    initPartialStateForElf fs pinputs = some ps0 ∧
    ∀ (ρ : Nat → BitVec 64) (s : State),
      (src ps0).Agrees ρ s →
      StepReaches Program.pureMem Q s

private theorem elfPartialEndsWith_of_final
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src : MkPartialCkpt} {o : Outcome}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    {chkFn : Arm64PartialFastState → Bool}
    (hstep_sound : ∀ {ρ ps1 psf s}, ps1.Agrees ρ s → stepFn ps1 = some psf →
      StepReaches Program.pureMem
        (fun sf => ∃ ρ', psf.Agrees ρ' sf ∧ s.mem.KeepsFrozen sf.mem) s)
    (hchk_sound : ∀ {psf}, chkFn psf = true →
      isTerminatedStatus psf.fs.status = true ∧
      (∀ out, FastOutcomeAgrees psf out → OutcomeMatchesProcess o out))
    (hok : (match initPartialStateForElf fs pinputs with
      | none => false
      | some ps0 => match stepFn (src ps0) with | none => false | some psf => chkFn psf) = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith o) src := by
  cases hinit : initPartialStateForElf fs pinputs with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨hterm, hpost⟩ := hchk_sound hok
      refine ⟨ps0, hinit, fun ρ s hag => ?_⟩
      refine stepReaches_bind (hstep_sound hag hrun) fun sf ⟨ρ', hag', _⟩ => ?_
      obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
      exact .here ⟨out, hto, hpost out hoag⟩

theorem ElfPartialEndsWith.finalExited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited fs pinputs k src code outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited (code.toNat % 256) outStdout (filesOf outFiles))) src :=
  elfPartialEndsWith_of_final
    (fun hag hrun => fastRunChunkPartial_sound hag hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited0 fs pinputs k src outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited 0 outStdout (filesOf outFiles))) src :=
  ElfPartialEndsWith.finalExited hok

theorem ElfPartialEndsWith.finalAborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalAborted fs pinputs k src = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith .aborted) src :=
  elfPartialEndsWith_of_final
    (fun hag hrun => fastRunChunkPartial_sound hag hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExactExited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited fs pinputs n src code outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited (code.toNat % 256) outStdout (filesOf outFiles))) src :=
  elfPartialEndsWith_of_final
    (fun hag hrun => fastRunExactPartial_sound hag hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExactExited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited0 fs pinputs n src outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited 0 outStdout (filesOf outFiles))) src :=
  ElfPartialEndsWith.finalExactExited hok

theorem ElfPartialEndsWith.finalExactAborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalExactAborted fs pinputs n src = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith .aborted) src :=
  elfPartialEndsWith_of_final
    (fun hag hrun => fastRunExactPartial_sound hag hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {k : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialEndsWith fs pinputs Q dst) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ s hag => ?_⟩
  exact stepReaches_bind (fastRunChunkPartial_sound hag hchunk)
    fun s1 ⟨ρ1, hag1, _⟩ => hcont ρ1 s1 hag1

theorem ElfPartialEndsWith.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {n : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialEndsWith fs pinputs Q dst) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ s hag => ?_⟩
  exact stepReaches_bind (fastRunExactPartial_sound hag hchunk)
    fun s1 ⟨ρ1, hag1, _⟩ => hcont ρ1 s1 hag1

theorem ElfPartialEndsWith.fork
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {src dst0 dst1 : MkPartialCkpt}
    (hfork : runPartialForkLHS fs pinputs src = runPartialForkRHS fs pinputs dst0 dst1)
    (h0 : ElfPartialEndsWith fs pinputs Q dst0)
    (h1 : ElfPartialEndsWith fs pinputs Q dst1) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit0, hcont0⟩ := h0
  obtain ⟨ps0', hinit1, hcont1⟩ := h1
  rw [hinit0] at hinit1
  injection hinit1 with hps
  subst hps
  unfold runPartialForkLHS runPartialForkRHS at hfork
  rw [hinit0] at hfork
  refine ⟨ps0, hinit0, fun ρ s hag => ?_⟩
  exact tryForkCbzPartial_sound hag hfork
    (fun s' hag0 _ => hcont0 ρ s' hag0)
    (fun s' hag1 _ => hcont1 ρ s' hag1)

theorem cliRunElf_of_partialEndsWith_core
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {o : Outcome}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hends : ElfPartialEndsWith fs fastInp (CliTerminatesWith o) partialCkptInit) :
    cliRunElf elf addrs realInp = some o := by
  subst hinp
  obtain ⟨ps0, hinit, hcont⟩ := hends
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit
  exact cliRunElf_of_stepReaches_cliTerminatesWith hload (hcont (fun _ => 0#64) s0 hag0)

theorem cliRunElf_of_partialEndsWith_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialEndsWith fs fastInp
      (CliTerminatesWith (.exited (code.toNat % 256) fastStdout (filesOf outFiles))) partialCkptInit)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hstd hcode
  exact cliRunElf_of_partialEndsWith_core hv hinp hends

theorem cliRunElf_of_partialEndsWith_exited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialEndsWith fs fastInp
      (CliTerminatesWith (.exited 0 fastStdout (filesOf outFiles))) partialCkptInit) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) := by
  subst hstd
  exact cliRunElf_of_partialEndsWith_core hv hinp hends

theorem cliRunElf_of_partialEndsWith_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hends : ElfPartialEndsWith fs fastInp (CliTerminatesWith .aborted) partialCkptInit) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRunElf_of_partialEndsWith_core hv hinp hends

end

end Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect
