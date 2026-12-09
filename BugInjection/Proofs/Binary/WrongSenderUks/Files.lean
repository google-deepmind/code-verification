/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.WrongSenderUks.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `WrongSenderUks`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.FastInputs (
  wsuFastKgInpARaw wsuFastKgInpBRaw wsuFastInp0Raw wsuFastInp1Raw
)

export Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.FastInputs (
  wsuKgFilesA wsuKgFilesB wsuFiles0 wsuFiles1 wsuFastOut1
)

def wsuFastKgInpA : Inputs := toCliInputs wsuFastKgInpARaw
def wsuFastKgInpB : Inputs := toCliInputs wsuFastKgInpBRaw
def wsuFastInp0 : Inputs := toCliInputs wsuFastInp0Raw
def wsuFastInp1 : Inputs := toCliInputs wsuFastInp1Raw

end Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Files
