/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep

/-!
# Lightweight Executable Relocatable Chunk & Checkpoint Combinators (`Reloc.ElfRunCore`)

Defines `MkRelocCkpt`, `relocCkptInit`, `runElfChunkRelocLHS`/`RHS`, `runElfForkRelocLHS`/`RHS`,
`checkElfForkReloc`, and `checkElfFinalChunkReloc*` without importing `LibsignalBinary.Specifications.*`,
`Mathlib`, `VCVio`, `DY`, or `Symbolic`, keeping generated `Ckpt*.lean` and `C*.lean` leaf modules
small and fast to load.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunCore

public section

set_option autoImplicit false

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  PrebuiltElfPlaced checkFastAborted checkFastExited checkFastExited0
  initFastStateFromBasePlacedProcess
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (relocStateEq)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocForkStep relocRunChunkCached
)

/-- Image-free checkpoint transformer mapping `(prebuilt, initRelocState)` to an intermediate
`RelocState`. -/
abbrev MkRelocCkpt : Type := PrebuiltElfPlaced → RelocState → RelocState

/-- Initial relocatable checkpoint (`RelocState.ofFast fs0`). -/
@[expose] def relocCkptInit : MkRelocCkpt := fun _ st0 => st0

/-- LHS of a `2 ^ k`-step relocatable chunk equality check. -/
@[expose] def runElfChunkRelocLHS (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat)
    (src : MkRelocCkpt) : Option RelocState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 => relocRunChunkCached pb.prog k (src pb (RelocState.ofFast fs0))

/-- RHS of a `2 ^ k`-step relocatable chunk equality check. -/
@[expose] def runElfChunkRelocRHS (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (dst : MkRelocCkpt) :
    Option RelocState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 => some (dst pb (RelocState.ofFast fs0))

/-- LHS of an explicit `cbz` branch-fork equality check. -/
@[expose] def runElfForkRelocLHS (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (src : MkRelocCkpt) :
    Option (RelocState × RelocState) :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 => relocForkStep pb.prog (src pb (RelocState.ofFast fs0))

/-- RHS of an explicit `cbz` branch-fork equality check. -/
@[expose] def runElfForkRelocRHS (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (dst0 dst1 : MkRelocCkpt) :
    Option (RelocState × RelocState) :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    let st0 := RelocState.ofFast fs0
    some (dst0 pb st0, dst1 pb st0)

/-- Boolean checker verifying that `src` forks via `relocForkStep` into `(dst0, dst1)`. -/
@[expose] def checkElfForkReloc (fs : ElfFullSpecPlaced) (inp : ProcessInputs)
    (src dst0 dst1 : MkRelocCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    let st0 := RelocState.ofFast fs0
    match relocForkStep pb.prog (src pb st0) with
    | none => false
    | some (b0, b1) => relocStateEq b0 (dst0 pb st0) && relocStateEq b1 (dst1 pb st0)

/-- Final `2 ^ k`-step chunk checker for `.Exited code` with expected stdout and output files. -/
@[expose] def checkElfFinalChunkRelocExited (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat)
    (src : MkRelocCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match relocRunChunkCached pb.prog k (src pb (RelocState.ofFast fs0)) with
    | none => false
    | some stf => checkFastExited stf.fs code outStdout outFiles

/-- Final `2 ^ k`-step chunk checker for `.Exited 0#64` with expected stdout and output files. -/
@[expose] def checkElfFinalChunkRelocExited0 (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat)
    (src : MkRelocCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match relocRunChunkCached pb.prog k (src pb (RelocState.ofFast fs0)) with
    | none => false
    | some stf => checkFastExited0 stf.fs outStdout outFiles

/-- Final `2 ^ k`-step chunk checker for `SIGABRT` with empty stdout and canonical abort banner. -/
@[expose] def checkElfFinalChunkRelocAborted (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat)
    (src : MkRelocCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match relocRunChunkCached pb.prog k (src pb (RelocState.ofFast fs0)) with
    | none => false
    | some stf => checkFastAborted stf.fs

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunCore
