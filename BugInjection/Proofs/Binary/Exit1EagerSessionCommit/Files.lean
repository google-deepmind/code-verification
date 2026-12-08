/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `Exit1EagerSessionCommit`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.FastInputs (
  eescFastKgInpARaw eescFastKgInpBRaw eescFastInp0Raw eescFastInp1Raw eescFastInp2Raw
  eescFastInp3Raw
)

export Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.FastInputs (
  eescKgFilesA eescKgFilesB eescFiles0 eescFiles1 eescFastOut1 eescFiles2 eescFiles3
  eescFastOut3
)

def eescFastKgInpA : Inputs := toCliInputs eescFastKgInpARaw
def eescFastKgInpB : Inputs := toCliInputs eescFastKgInpBRaw
def eescFastInp0 : Inputs := toCliInputs eescFastInp0Raw
def eescFastInp1 : Inputs := toCliInputs eescFastInp1Raw
def eescFastInp2 : Inputs := toCliInputs eescFastInp2Raw
def eescFastInp3 : Inputs := toCliInputs eescFastInp3Raw

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files
