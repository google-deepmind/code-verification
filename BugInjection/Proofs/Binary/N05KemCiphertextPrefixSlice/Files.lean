/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N05KemCiphertextPrefixSlice`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.FastInputs (
  n05FastKgInpARaw n05FastKgInpBRaw n05FastInp0Raw n05FastInp1Raw n05FastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.FastInputs (
  n05KgFilesA n05KgFilesB n05Files0 n05Files1 n05FastOut1 n05Files2 n05FastOut2
)

def n05FastKgInpA : Inputs := toCliInputs n05FastKgInpARaw
def n05FastKgInpB : Inputs := toCliInputs n05FastKgInpBRaw
def n05FastInp0 : Inputs := toCliInputs n05FastInp0Raw
def n05FastInp1 : Inputs := toCliInputs n05FastInp1Raw
def n05FastInp2 : Inputs := toCliInputs n05FastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files
