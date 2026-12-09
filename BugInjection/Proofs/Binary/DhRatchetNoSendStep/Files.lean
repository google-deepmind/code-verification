/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `DhRatchetNoSendStep`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.FastInputs (
  dhFastKgInpARaw dhFastKgInpBRaw dhFastInp0Raw dhFastInp1Raw dhFastInp2Raw dhFastInp3Raw
  dhFastInp4Raw
)

export Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.FastInputs (
  dhKgFilesA dhKgFilesB dhFiles0 dhFiles1 dhFastOut1 dhFiles2 dhFastOut2 dhFiles3 dhFastOut3
  dhFiles4 dhFastOut4
)

def dhFastKgInpA : Inputs := toCliInputs dhFastKgInpARaw
def dhFastKgInpB : Inputs := toCliInputs dhFastKgInpBRaw
def dhFastInp0 : Inputs := toCliInputs dhFastInp0Raw
def dhFastInp1 : Inputs := toCliInputs dhFastInp1Raw
def dhFastInp2 : Inputs := toCliInputs dhFastInp2Raw
def dhFastInp3 : Inputs := toCliInputs dhFastInp3Raw
def dhFastInp4 : Inputs := toCliInputs dhFastInp4Raw

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files
