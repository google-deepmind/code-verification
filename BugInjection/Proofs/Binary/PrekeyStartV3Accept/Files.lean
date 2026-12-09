/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.PrekeyStartV3Accept.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `PrekeyStartV3Accept`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.FastInputs (
  v3FastKgInpARaw v3FastKgInpBRaw v3FastInp0Raw v3FastInp1Raw v3FastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.FastInputs (
  v3KgFilesA v3KgFilesB v3Files0 v3Files1 v3FastOut1 v3Files2 v3FastOut2
)

def v3FastKgInpA : Inputs := toCliInputs v3FastKgInpARaw
def v3FastKgInpB : Inputs := toCliInputs v3FastKgInpBRaw
def v3FastInp0 : Inputs := toCliInputs v3FastInp0Raw
def v3FastInp1 : Inputs := toCliInputs v3FastInp1Raw
def v3FastInp2 : Inputs := toCliInputs v3FastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Files
