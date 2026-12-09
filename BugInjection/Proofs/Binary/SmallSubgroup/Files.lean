/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.SmallSubgroup.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `SmallSubgroup`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.FastInputs (
  ssFastKgInpARaw ssFastKgInpBRaw ssFastInp0Raw ssFastInp1Raw ssFastInp2Raw
)

export Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.FastInputs (
  ssKgFilesA ssKgFilesB ssFiles0 ssFiles1 ssFastOut1 ssFiles2 ssFastOut2
)

def ssFastKgInpA : Inputs := toCliInputs ssFastKgInpARaw
def ssFastKgInpB : Inputs := toCliInputs ssFastKgInpBRaw
def ssFastInp0 : Inputs := toCliInputs ssFastInp0Raw
def ssFastInp1 : Inputs := toCliInputs ssFastInp1Raw
def ssFastInp2 : Inputs := toCliInputs ssFastInp2Raw

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files
