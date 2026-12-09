/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `SignalMsgCanonicalMac`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.FastInputs (
  smFastKgInpARaw smFastKgInpBRaw smFastInp0Raw smFastInp1Raw smFastInp2Raw smFastInp3Raw
  smFastInp4Raw
)

export Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.FastInputs (
  smKgFilesA smKgFilesB smFiles0 smFiles1 smFastOut1 smFiles2 smFastOut2 smFiles3 smFastOut3
  smFiles4 smFastOut4
)

def smFastKgInpA : Inputs := toCliInputs smFastKgInpARaw
def smFastKgInpB : Inputs := toCliInputs smFastKgInpBRaw
def smFastInp0 : Inputs := toCliInputs smFastInp0Raw
def smFastInp1 : Inputs := toCliInputs smFastInp1Raw
def smFastInp2 : Inputs := toCliInputs smFastInp2Raw
def smFastInp3 : Inputs := toCliInputs smFastInp3Raw
def smFastInp4 : Inputs := toCliInputs smFastInp4Raw

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files
