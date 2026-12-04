/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CompFitsPin -- proof-setup: allow-public-import
public import BugInjection.Mutants.Synthetic.Bug08.Witness

/-!
# Real-Primitive Setup Compatibility Predicate for `EvictedChainSkippedKeyCli`

Defines the pinned real-primitive setup predicate `evictedCompFitsReal` (`CliSetupMatchesReal`
conjoined with canonical party names `"alice"`, `"bob"` and the three unrecorded 64-byte setup
signing/PQ nonces) shared across `ImplTraceReal`, `PtNoCollisionReal`, `NoFullExplainsReal`,
`RecvNoCollisionReal`, and `Top`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal

open DY.Libsignal.Composed.Refinement (ProtocolSetup secretBytes)
open Symbolic.BugInjection (CliSetupMatchesReal cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (setup)

public section

set_option autoImplicit false

/-- Real-primitive setup predicate pairing `CliSetupMatchesReal setup` with canonical party names
and the three 64-byte setup fresh nonces (`11`, `16`, `17`). -/
@[expose] def evictedCompFitsReal : cliCompShape.Interp → ProtocolSetup → Prop :=
  fun iw r =>
    CliSetupMatchesReal setup iw r ∧
    r.alice = "alice" ∧ r.bob = "bob" ∧
    secretBytes r 3 = fillFresh 11 64 ∧
    secretBytes r 4 = fillFresh 16 64 ∧
    secretBytes r 5 = fillFresh 17 64

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal
