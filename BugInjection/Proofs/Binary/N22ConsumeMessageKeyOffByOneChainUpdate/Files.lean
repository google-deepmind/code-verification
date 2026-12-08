/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N22ConsumeMessageKeyOffByOneChainUpdate`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.FastInputs (
  n22FastKgInpARaw n22FastKgInpBRaw n22FastInp0Raw n22FastInp1Raw n22FastInp2Raw
  n22FastInp3Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.FastInputs (
  n22KgFilesA n22KgFilesB n22Files0 n22Files1 n22FastOut1 n22Files2 n22FastOut2 n22Files3
)

def n22FastKgInpA : Inputs := toCliInputs n22FastKgInpARaw
def n22FastKgInpB : Inputs := toCliInputs n22FastKgInpBRaw
def n22FastInp0 : Inputs := toCliInputs n22FastInp0Raw
def n22FastInp1 : Inputs := toCliInputs n22FastInp1Raw
def n22FastInp2 : Inputs := toCliInputs n22FastInp2Raw
def n22FastInp3 : Inputs := toCliInputs n22FastInp3Raw

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files
