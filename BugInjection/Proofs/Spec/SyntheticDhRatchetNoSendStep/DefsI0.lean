/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug11.Witness

/-!
# Witness Plaintext and Real-Primitive Pinned `fits` Predicate (`DefsI0.lean`)

Defines `dhAesPt0` and `CliSetupMatchesRealPinned` for `DhRatchetNoSendStepCli`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ProtocolSetup leBytes secretBytes)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup fillFresh)

def dhAesPt0 : HwBytes := leBytes 19 0x6f6c6c65682d6c616974696e692d6563696c61

/-- Real-primitive pinned `fits` predicate: `CliSetupMatchesReal w iw r` together with the
three unrecorded 64-byte setup secrets (`secretBytes r 3, 4, 5`) and participant names
(`r.alice = "alice" ∧ r.bob = "bob"`), satisfied by `compRecordsReal interp w`. -/
def CliSetupMatchesRealPinned (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CliHooks)
    (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
    (secretBytes r 3 = fillFresh 11 64 ∧
      secretBytes r 4 = fillFresh 16 64 ∧
      secretBytes r 5 = fillFresh 17 64) ∧
    (r.alice = "alice" ∧ r.bob = "bob")

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
