/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.VerifyMacSkip.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `VerifyMacSkip`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.FastInputs (
  vmsFastKgInpARaw vmsFastKgInpBRaw vmsFastInp0Raw vmsFastInp1Raw vmsFastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.FastInputs (
  vmsKgFilesA vmsKgFilesB vmsFiles0 vmsFiles1 vmsFastOut1 vmsFiles2 vmsFastOut2
)

def vmsFastKgInpA : Inputs := toCliInputs vmsFastKgInpARaw
def vmsFastKgInpB : Inputs := toCliInputs vmsFastKgInpBRaw
def vmsFastInp0 : Inputs := toCliInputs vmsFastInp0Raw
def vmsFastInp1 : Inputs := toCliInputs vmsFastInp1Raw
def vmsFastInp2 : Inputs := toCliInputs vmsFastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files
