/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N03PqxdhCanonicalityWrongKey`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.FastInputs (
  n03FastKgInpARaw n03FastKgInpBRaw n03FastInp0Raw n03FastInp1Raw n03FastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.FastInputs (
  n03KgFilesA n03KgFilesB n03Files0 n03Files1 n03FastOut1 n03Files2 n03FastOut2
)

def n03FastKgInpA : Inputs := toCliInputs n03FastKgInpARaw
def n03FastKgInpB : Inputs := toCliInputs n03FastKgInpBRaw
def n03FastInp0 : Inputs := toCliInputs n03FastInp0Raw
def n03FastInp1 : Inputs := toCliInputs n03FastInp1Raw
def n03FastInp2 : Inputs := toCliInputs n03FastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Files
