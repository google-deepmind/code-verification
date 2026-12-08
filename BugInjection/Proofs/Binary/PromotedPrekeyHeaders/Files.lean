/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `PromotedPrekeyHeaders`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.FastInputs (
  pphFastKgInpARaw pphFastKgInpBRaw pphFastInp0Raw pphFastInp1Raw pphFastInp2Raw
  pphFastInp3Raw pphFastInp4Raw
)

export Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.FastInputs (
  pphKgFilesA pphKgFilesB pphFiles0 pphFiles1 pphFastOut1 pphFiles2 pphFastOut2 pphFiles3
  pphFastOut3 pphFiles4 pphFastOut4
)

def pphFastKgInpA : Inputs := toCliInputs pphFastKgInpARaw
def pphFastKgInpB : Inputs := toCliInputs pphFastKgInpBRaw
def pphFastInp0 : Inputs := toCliInputs pphFastInp0Raw
def pphFastInp1 : Inputs := toCliInputs pphFastInp1Raw
def pphFastInp2 : Inputs := toCliInputs pphFastInp2Raw
def pphFastInp3 : Inputs := toCliInputs pphFastInp3Raw
def pphFastInp4 : Inputs := toCliInputs pphFastInp4Raw

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files
