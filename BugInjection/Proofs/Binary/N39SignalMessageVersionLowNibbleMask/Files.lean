/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N39SignalMessageVersionLowNibbleMask`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.FastInputs (
  n39FastKgInpARaw n39FastKgInpBRaw n39FastInp0Raw n39FastInp1Raw n39FastInp2Raw
  n39FastInp3Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.FastInputs (
  n39KgFilesA n39KgFilesB n39Files0 n39Files1 n39FastOut1 n39Files2 n39FastOut2 n39Files3
  n39FastOut3
)

def n39FastKgInpA : Inputs := toCliInputs n39FastKgInpARaw
def n39FastKgInpB : Inputs := toCliInputs n39FastKgInpBRaw
def n39FastInp0 : Inputs := toCliInputs n39FastInp0Raw
def n39FastInp1 : Inputs := toCliInputs n39FastInp1Raw
def n39FastInp2 : Inputs := toCliInputs n39FastInp2Raw
def n39FastInp3 : Inputs := toCliInputs n39FastInp3Raw

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files
