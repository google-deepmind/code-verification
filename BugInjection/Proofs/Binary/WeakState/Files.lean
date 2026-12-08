/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.WeakState.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `WeakState`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.FastInputs (
  wsFastKgInpARaw wsFastKgInpBRaw wsFastInp0Raw wsFastInp1Raw wsFastInp2Raw wsFastInp3Raw
  wsFastInp4Raw wsFastInp5Raw wsFastInp6Raw
)

export Symbolic.BugInjection.Disproofs.Impl.WeakState.FastInputs (
  wsKgFilesA wsKgFilesB wsFiles0 wsFiles1 wsFastOut1 wsFiles2 wsFastOut2 wsFiles3 wsFastOut3
  wsFiles4 wsFiles5 wsFastOut5 wsFiles6 wsFastOut6
)

def wsFastKgInpA : Inputs := toCliInputs wsFastKgInpARaw
def wsFastKgInpB : Inputs := toCliInputs wsFastKgInpBRaw
def wsFastInp0 : Inputs := toCliInputs wsFastInp0Raw
def wsFastInp1 : Inputs := toCliInputs wsFastInp1Raw
def wsFastInp2 : Inputs := toCliInputs wsFastInp2Raw
def wsFastInp3 : Inputs := toCliInputs wsFastInp3Raw
def wsFastInp4 : Inputs := toCliInputs wsFastInp4Raw
def wsFastInp5 : Inputs := toCliInputs wsFastInp5Raw
def wsFastInp6 : Inputs := toCliInputs wsFastInp6Raw

end Symbolic.BugInjection.Disproofs.Impl.WeakState.Files
