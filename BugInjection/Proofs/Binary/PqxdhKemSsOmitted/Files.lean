/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `PqxdhKemSsOmitted`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.FastInputs (
  pqFastKgInpARaw pqFastKgInpBRaw pqFastInp0Raw pqFastInp1Raw pqFastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.FastInputs (
  pqKgFilesA pqKgFilesB pqFiles0 pqFiles1 pqFastOut1 pqFiles2 pqFastOut2
)

def pqFastKgInpA : Inputs := toCliInputs pqFastKgInpARaw
def pqFastKgInpB : Inputs := toCliInputs pqFastKgInpBRaw
def pqFastInp0 : Inputs := toCliInputs pqFastInp0Raw
def pqFastInp1 : Inputs := toCliInputs pqFastInp1Raw
def pqFastInp2 : Inputs := toCliInputs pqFastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Files
