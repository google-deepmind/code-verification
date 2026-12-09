/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.KeepOpk.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `KeepOpk`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.FastInputs (
  koFastKgInpARaw koFastKgInpBRaw koFastInp0Raw koFastInp1Raw koFastInp2Raw koFastInp3Raw
  koFastInp4Raw koFastInp5Raw
)

export Symbolic.BugInjection.Disproofs.Impl.KeepOpk.FastInputs (
  koKgFilesA koKgFilesB koFiles0 koFiles1 koFastOut1 koFiles2 koFastOut2 koFiles3 koFiles4
  koFastOut4 koFiles5 koFastOut5
)

def koFastKgInpA : Inputs := toCliInputs koFastKgInpARaw
def koFastKgInpB : Inputs := toCliInputs koFastKgInpBRaw
def koFastInp0 : Inputs := toCliInputs koFastInp0Raw
def koFastInp1 : Inputs := toCliInputs koFastInp1Raw
def koFastInp2 : Inputs := toCliInputs koFastInp2Raw
def koFastInp3 : Inputs := toCliInputs koFastInp3Raw
def koFastInp4 : Inputs := toCliInputs koFastInp4Raw
def koFastInp5 : Inputs := toCliInputs koFastInp5Raw

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files
