/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.ImplicitRejectMac.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `ImplicitRejectMac`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.FastInputs (
  irFastKgInpARaw irFastKgInpBRaw irFastInp0Raw irFastInp1Raw irFastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.FastInputs (
  irKgFilesA irKgFilesB irFiles0 irFiles1 irFastOut1 irFiles2
)

def irFastKgInpA : Inputs := toCliInputs irFastKgInpARaw
def irFastKgInpB : Inputs := toCliInputs irFastKgInpBRaw
def irFastInp0 : Inputs := toCliInputs irFastInp0Raw
def irFastInp1 : Inputs := toCliInputs irFastInp1Raw
def irFastInp2 : Inputs := toCliInputs irFastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Files
