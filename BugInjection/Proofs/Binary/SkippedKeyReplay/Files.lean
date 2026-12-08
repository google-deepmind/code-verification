/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.SkippedKeyReplay.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `SkippedKeyReplay`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.FastInputs (
  skrFastKgInpARaw skrFastKgInpBRaw skrFastInp0Raw skrFastInp1Raw skrFastInp2Raw
  skrFastInp3Raw skrFastInp4Raw skrFastInp5Raw
)

export Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.FastInputs (
  skrKgFilesA skrKgFilesB skrFiles0 skrFiles1 skrFastOut1 skrFiles2 skrFastOut2 skrFiles3
  skrFastOut3 skrFiles4 skrFastOut4 skrFiles5 skrFastOut5
)

def skrFastKgInpA : Inputs := toCliInputs skrFastKgInpARaw
def skrFastKgInpB : Inputs := toCliInputs skrFastKgInpBRaw
def skrFastInp0 : Inputs := toCliInputs skrFastInp0Raw
def skrFastInp1 : Inputs := toCliInputs skrFastInp1Raw
def skrFastInp2 : Inputs := toCliInputs skrFastInp2Raw
def skrFastInp3 : Inputs := toCliInputs skrFastInp3Raw
def skrFastInp4 : Inputs := toCliInputs skrFastInp4Raw
def skrFastInp5 : Inputs := toCliInputs skrFastInp5Raw

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files
