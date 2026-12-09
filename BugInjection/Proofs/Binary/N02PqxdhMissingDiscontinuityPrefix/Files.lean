/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N02PqxdhMissingDiscontinuityPrefix.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N02PqxdhMissingDiscontinuityPrefix`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N02PqxdhMissingDiscontinuityPrefix.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N02PqxdhMissingDiscontinuityPrefix.FastInputs (
  n02FastKgInpARaw n02FastKgInpBRaw n02FastInp0Raw n02FastInp1Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N02PqxdhMissingDiscontinuityPrefix.FastInputs (
  n02KgFilesA n02KgFilesB n02Files0 n02Files1 n02FastOut1
)

def n02FastKgInpA : Inputs := toCliInputs n02FastKgInpARaw
def n02FastKgInpB : Inputs := toCliInputs n02FastKgInpBRaw
def n02FastInp0 : Inputs := toCliInputs n02FastInp0Raw
def n02FastInp1 : Inputs := toCliInputs n02FastInp1Raw

end Symbolic.BugInjection.Disproofs.Impl.N02PqxdhMissingDiscontinuityPrefix.Files
