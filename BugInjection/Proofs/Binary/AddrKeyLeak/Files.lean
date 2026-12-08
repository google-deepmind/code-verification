/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.AddrKeyLeak.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `AddrKeyLeak`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.FastInputs (
  akFastKgInpARaw akFastKgInpBRaw akFastInp0Raw akFastInp1Raw
)

export Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.FastInputs (
  akKgFilesA akKgFilesB akFiles0 akFiles1 akFastOut1
)

def akFastKgInpA : Inputs := toCliInputs akFastKgInpARaw
def akFastKgInpB : Inputs := toCliInputs akFastKgInpBRaw
def akFastInp0 : Inputs := toCliInputs akFastInp0Raw
def akFastInp1 : Inputs := toCliInputs akFastInp1Raw

end Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Files
