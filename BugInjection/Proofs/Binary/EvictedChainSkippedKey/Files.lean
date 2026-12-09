/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `EvictedChainSkippedKey`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files

open CryptoVerification.SignalSession (Inputs)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastKgInpARaw evFastKgInpBRaw evFastInp0Raw evFastInp1Raw evFastInp2Raw evFastInp3Raw
  evFastInp4Raw evFastInp5Raw evFastInp6Raw evFastInp7Raw evFastInp8Raw evFastInp9Raw
  evFastInp10Raw evFastInp11Raw evFastInp12Raw evFastInp13Raw evFastInp14Raw evFastInp15Raw
  evFastInp16Raw evFastInp17Raw evFastInp18Raw evFastInp19Raw evFastInp20Raw evFastInp21Raw
  evFastInp22Raw evFastInp23Raw evFastInp24Raw
)

export Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evKgFilesA evKgFilesB evFiles0 evFiles1 evFastOut1 evFiles2 evFastOut2 evFiles3 evFastOut3
  evFiles4 evFastOut4 evFiles5 evFastOut5 evFiles6 evFastOut6 evFiles7 evFastOut7 evFiles8
  evFastOut8 evFiles9 evFastOut9 evFiles10 evFastOut10 evFiles11 evFastOut11 evFiles12
  evFastOut12 evFiles13 evFastOut13 evFiles14 evFastOut14 evFiles15 evFastOut15 evFiles16
  evFastOut16 evFiles17 evFastOut17 evFiles18 evFastOut18 evFiles19 evFastOut19 evFiles20
  evFastOut20 evFiles21 evFastOut21 evFiles22 evFastOut22 evFiles23 evFastOut23 evFiles24
  evFastOut24
)

def evFastKgInpA : Inputs := toCliInputs evFastKgInpARaw
def evFastKgInpB : Inputs := toCliInputs evFastKgInpBRaw
def evFastInp0 : Inputs := toCliInputs evFastInp0Raw
def evFastInp1 : Inputs := toCliInputs evFastInp1Raw
def evFastInp2 : Inputs := toCliInputs evFastInp2Raw
def evFastInp3 : Inputs := toCliInputs evFastInp3Raw
def evFastInp4 : Inputs := toCliInputs evFastInp4Raw
def evFastInp5 : Inputs := toCliInputs evFastInp5Raw
def evFastInp6 : Inputs := toCliInputs evFastInp6Raw
def evFastInp7 : Inputs := toCliInputs evFastInp7Raw
def evFastInp8 : Inputs := toCliInputs evFastInp8Raw
def evFastInp9 : Inputs := toCliInputs evFastInp9Raw
def evFastInp10 : Inputs := toCliInputs evFastInp10Raw
def evFastInp11 : Inputs := toCliInputs evFastInp11Raw
def evFastInp12 : Inputs := toCliInputs evFastInp12Raw
def evFastInp13 : Inputs := toCliInputs evFastInp13Raw
def evFastInp14 : Inputs := toCliInputs evFastInp14Raw
def evFastInp15 : Inputs := toCliInputs evFastInp15Raw
def evFastInp16 : Inputs := toCliInputs evFastInp16Raw
def evFastInp17 : Inputs := toCliInputs evFastInp17Raw
def evFastInp18 : Inputs := toCliInputs evFastInp18Raw
def evFastInp19 : Inputs := toCliInputs evFastInp19Raw
def evFastInp20 : Inputs := toCliInputs evFastInp20Raw
def evFastInp21 : Inputs := toCliInputs evFastInp21Raw
def evFastInp22 : Inputs := toCliInputs evFastInp22Raw
def evFastInp23 : Inputs := toCliInputs evFastInp23Raw
def evFastInp24 : Inputs := toCliInputs evFastInp24Raw

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files
