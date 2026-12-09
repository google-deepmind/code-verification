/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `RecvChainPrivRetained`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.FastInputs (
  rcprFastKgInpARaw rcprFastKgInpBRaw rcprFastInp0Raw rcprFastInp1Raw rcprFastInp2Raw
  rcprFastInp3Raw rcprFastInp4Raw rcprFastInp5Raw
)

export Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.FastInputs (
  rcprKgFilesA rcprKgFilesB rcprFiles0 rcprFiles1 rcprFastOut1 rcprFiles2 rcprFastOut2
  rcprFiles3 rcprFastOut3 rcprFiles4 rcprFastOut4 rcprFiles5
)

def rcprFastKgInpA : Inputs := toCliInputs rcprFastKgInpARaw
def rcprFastKgInpB : Inputs := toCliInputs rcprFastKgInpBRaw
def rcprFastInp0 : Inputs := toCliInputs rcprFastInp0Raw
def rcprFastInp1 : Inputs := toCliInputs rcprFastInp1Raw
def rcprFastInp2 : Inputs := toCliInputs rcprFastInp2Raw
def rcprFastInp3 : Inputs := toCliInputs rcprFastInp3Raw
def rcprFastInp4 : Inputs := toCliInputs rcprFastInp4Raw
def rcprFastInp5 : Inputs := toCliInputs rcprFastInp5Raw

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files
