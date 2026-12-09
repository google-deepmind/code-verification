/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore

/-!
# Spec-Free Partial & Relocatable-`mmap` ELF Checkpoint Runners (`PartialCkptCore`)

Image-free, 100% spec-free checkpoint runner definitions over `ElfFullSpecPlaced` and
`PartialFastState`, mirroring `ElfFullSpecPlacedCore` for carved multi-chunk proofs that interleave
`fastRunChunkPartial` / `fastRunExactPartial` chunks with verified Hoare-hook transitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialCkptCore

open Arm64 Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced PrebuiltElfPlaced initFastStateFromBasePlacedProcess
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
  initFastStateFromBasePlacedProcess_congr
)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (PartialFastState)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (
  initPartialState initPartialStateFromBasePlacedProcess
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (
  FastReachablePartial fastRunChunkPartial fastRunChunkPartial_eq
  fastRunExactPartial fastRunExactPartial_reachable
  checkPartialExited checkPartialExited0 checkPartialAborted
)

/-- Checkpoint builder transforming `(pb, ps0)` into a `PartialFastState` checkpoint. -/
abbrev MkPartialCkpt : Type := PrebuiltElfPlaced → PartialFastState → PartialFastState

/-- Initial checkpoint builder (identity on `ps0`). -/
def partialCkptInit : MkPartialCkpt := fun _ ps0 => ps0

/-- Initialize `PartialFastState` for `fs : ElfFullSpecPlaced` and `pinputs : ProcessInputs`. -/
def initPartialStateForElf (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) :
    Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs

theorem initPartialStateFromBasePlacedProcess_congr {e1 e2 : ElfImage} (pb : PrebuiltElfPlaced)
    (pinputs : ProcessInputs)
    (hentry : e1.entry = e2.entry) (hphdr : e1.phdrVaddr = e2.phdrVaddr)
    (hphent : e1.phent = e2.phent) (hphnum : e1.phnum = e2.phnum)
    (hbrk : e1.brkStart = e2.brkStart) :
    initPartialStateFromBasePlacedProcess e1 pb pinputs =
      initPartialStateFromBasePlacedProcess e2 pb pinputs := by
  unfold initPartialStateFromBasePlacedProcess
  rw [initFastStateFromBasePlacedProcess_congr pb pinputs hentry hphdr hphent hphnum hbrk]

/-- Run a `2 ^ k`-step partial chunk from checkpoint `src`. -/
def runElfChunkPartialLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 => fastRunChunkPartial pb.prog k (src pb ps0)

/-- Run an arbitrary `n`-step partial chunk (via binary doubling) from checkpoint `src`. -/
def runElfExactPartialLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 => fastRunExactPartial pb.prog n (src pb ps0)

/-- Expected post-chunk checkpoint `dst` wrapped in `Option` for `rfl_kernel` matching. -/
def runElfChunkPartialRHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 => some (dst pb ps0)

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited 0#64` outcome. -/
def checkElfFinalChunkPartialExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial pb.prog k (src pb ps0) with
    | none => false
    | some psf => checkPartialExited0 psf outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited code` outcome. -/
def checkElfFinalChunkPartialExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial pb.prog k (src pb ps0) with
    | none => false
    | some psf => checkPartialExited psf code outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `SIGABRT` panic outcome. -/
def checkElfFinalChunkPartialAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial pb.prog k (src pb ps0) with
    | none => false
    | some psf => checkPartialAborted psf

/-- Run a final `n`-step partial chunk and check `.Exited 0#64` outcome. -/
def checkElfFinalExactPartialExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial pb.prog n (src pb ps0) with
    | none => false
    | some psf => checkPartialExited0 psf outStdout outFiles

/-- Run a final `n`-step partial chunk and check `.Exited code` outcome. -/
def checkElfFinalExactPartialExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial pb.prog n (src pb ps0) with
    | none => false
    | some psf => checkPartialExited psf code outStdout outFiles

/-- Run a final `n`-step partial chunk and check `SIGABRT` panic outcome. -/
def checkElfFinalExactPartialAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial pb.prog n (src pb ps0) with
    | none => false
    | some psf => checkPartialAborted psf

/-- Pure chunk-only reachability from `ps0` to `dst (prebuiltOfFullPlaced fs) ps0`. -/
def ElfPartialChunkReachable (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Prop :=
  ∀ ps0 : PartialFastState,
    initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some ps0 →
    FastReachablePartial (prebuiltOfFullPlaced fs).prog ps0
      (dst (prebuiltOfFullPlaced fs) ps0)

theorem ElfPartialChunkReachable.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfPartialChunkReachable fs pinputs partialCkptInit := by
  intro ps0 _
  exact .refl ps0

theorem ElfPartialChunkReachable.step_chunk {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfPartialChunkReachable fs pinputs src)
    (hchunk : runElfChunkPartialLHS fs pinputs k src = runElfChunkPartialRHS fs pinputs dst) :
    ElfPartialChunkReachable fs pinputs dst := by
  intro ps0 hinit
  have h1 := hprev ps0 hinit
  unfold runElfChunkPartialLHS runElfChunkPartialRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact .trans h1 (.pow2 k (fastRunChunkPartial_eq hchunk))

theorem ElfPartialChunkReachable.step_exact {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfPartialChunkReachable fs pinputs src)
    (hchunk : runElfExactPartialLHS fs pinputs n src = runElfChunkPartialRHS fs pinputs dst) :
    ElfPartialChunkReachable fs pinputs dst := by
  intro ps0 hinit
  have h1 := hprev ps0 hinit
  unfold runElfExactPartialLHS runElfChunkPartialRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact .trans h1 (fastRunExactPartial_reachable hchunk)

end Symbolic.BugInjection.Proofs.CliExec.PartialCkptCore

end
