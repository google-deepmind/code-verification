/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N20SkippedMessageKeyFindWithoutRemove`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.FastInputs (
  n20FastKgInpARaw n20FastKgInpBRaw n20FastInp0Raw n20FastInp1Raw n20FastInp2Raw
  n20FastInp3Raw n20FastInp4Raw n20FastInp5Raw
)

export Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.FastInputs (
  n20KgFilesA n20KgFilesB n20Files0 n20Files1 n20FastOut1 n20Files2 n20FastOut2 n20Files3
  n20FastOut3 n20Files4 n20FastOut4 n20Files5
)

def n20FastKgInpA : Inputs := toCliInputs n20FastKgInpARaw
def n20FastKgInpB : Inputs := toCliInputs n20FastKgInpBRaw
def n20FastInp0 : Inputs := toCliInputs n20FastInp0Raw
def n20FastInp1 : Inputs := toCliInputs n20FastInp1Raw
def n20FastInp2 : Inputs := toCliInputs n20FastInp2Raw
def n20FastInp3 : Inputs := toCliInputs n20FastInp3Raw
def n20FastInp4 : Inputs := toCliInputs n20FastInp4Raw
def n20FastInp5 : Inputs := toCliInputs n20FastInp5Raw

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files
