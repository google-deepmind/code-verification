/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N08PrekeyVersionLtBound`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.FastInputs (
  n08FastKgInpARaw n08FastKgInpBRaw n08FastInp0Raw n08FastInp1Raw n08FastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.FastInputs (
  n08KgFilesA n08KgFilesB n08Files0 n08Files1 n08FastOut1 n08Files2 n08FastOut2
)

def n08FastKgInpA : Inputs := toCliInputs n08FastKgInpARaw
def n08FastKgInpB : Inputs := toCliInputs n08FastKgInpBRaw
def n08FastInp0 : Inputs := toCliInputs n08FastInp0Raw
def n08FastInp1 : Inputs := toCliInputs n08FastInp1Raw
def n08FastInp2 : Inputs := toCliInputs n08FastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Files
