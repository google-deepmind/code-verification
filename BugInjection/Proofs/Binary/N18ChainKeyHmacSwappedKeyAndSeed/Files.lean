/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N18ChainKeyHmacSwappedKeyAndSeed`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.FastInputs (
  n18FastKgInpARaw n18FastKgInpBRaw n18FastInp0Raw n18FastInp1Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.FastInputs (
  n18KgFilesA n18KgFilesB n18Files0 n18Files1 n18FastOut1
)

def n18FastKgInpA : Inputs := toCliInputs n18FastKgInpARaw
def n18FastKgInpB : Inputs := toCliInputs n18FastKgInpBRaw
def n18FastInp0 : Inputs := toCliInputs n18FastInp0Raw
def n18FastInp1 : Inputs := toCliInputs n18FastInp1Raw

end Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Files
