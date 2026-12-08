/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N19RootKeyCreateChainOmitsPriorRootSalt`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.FastInputs (
  n19FastKgInpARaw n19FastKgInpBRaw n19FastInp0Raw n19FastInp1Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.FastInputs (
  n19KgFilesA n19KgFilesB n19Files0 n19Files1 n19FastOut1
)

def n19FastKgInpA : Inputs := toCliInputs n19FastKgInpARaw
def n19FastKgInpB : Inputs := toCliInputs n19FastKgInpBRaw
def n19FastInp0 : Inputs := toCliInputs n19FastInp0Raw
def n19FastInp1 : Inputs := toCliInputs n19FastInp1Raw

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Files
