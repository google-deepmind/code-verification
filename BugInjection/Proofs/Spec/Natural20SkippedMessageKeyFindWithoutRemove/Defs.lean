/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision

/-!
# Real-Primitive Definitions & Prefix Collision Discharge for `natural-20-skipped-message-key-find-without-remove`

Reuses the shared `setup_seed = 23209, rng_seed = 43` setup and Calls `0..4` (`ev0..ev4`) from
`SyntheticSkippedKeyReplay` (`RealStep1` and `RealStep2`) to prove:
* `cliSetupMatchesRealPinned_satisfiable` and `coinsFresh_real`;
* `cliSetupMatchesRealPinned_to_skr` (definitional agreement of `CliSetupMatchesRealPinned` across
  `setup` and `skrSetup`, since `CliSetupMatchesReal` clears `kyberCts`);
* `not_collisionAfterExplainedPrefix_trace_real` across all 8 events (`ev0..ev4`, the 2 Bob
  `KeyInRecord` `.env (.leak ...)` steps, and the stopping exit-`1` `recv ""` `evStop`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (OpaqueSymbolSemantics ProtocolSetup)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh CollisionAfterExplainedPrefix RealSpqrMatch)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShape hexBytes)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (ev0 ev1 ev2 ev3 ev4 fitsPins_of_realPinned not_nextEventCollides_ev1_real
   not_nextEventCollides_ev2_real not_nextEventCollides_ev3_real not_nextEventCollides_ev4_real)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (nextEventCollides_AutoFalse not_collisionAfterExplainedPrefix_of_from not_collision_nil
   not_collision_step_env not_collision_step_run)

abbrev setup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli.setup

abbrev trace : List CliEvent :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli.trace

abbrev skrSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup

/-- Satisfiability of `CliSetupMatchesRealPinned setup` (`setup_seed = 23209`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- Coin freshness for `N20SkippedMessageKeyFindWithoutRemoveCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

@[expose] def leakSeed0 : HwBytes :=
  hexBytes "04cbfe3649d99fc19291fc939c355b4f11c6194e926e3ade585f32d73846661b"

@[expose] def leakSpqr : HwBytes :=
  hexBytes "127208011a4a0a2212206f583be3bb5ced751ac44a45e1d0b63a7156a9e08812527c64973a8a19d0c69b122408021220462cdee466be55f60b8d2a01fe0e0b35c6b892c66e5154ecb8900b2c84fd44b622201392ab06b598c5700a5fe3becfc5658595dbae70ec9f8e48ceadb659c97b57be32001af40132f1010a48080112440a208df9a6c612dbe14941bb0dd2016a938fce596241c7d603781e50ccc6665dcab41220fb3bb31127313a5f3b234b4ea127370d0c953439d747222fbcd878ccf93195da12a401083010101a08000071d6000186021a080000b8720001e5c41a08000073540001b4081a08000013d10001554b1a080000bcb9000107c71a080000aa630001d3581a08000069380001fb0d1a080000b24b000106221a08000048120001578d1a080000a7e80001fb951a08000000620001d6af1a08000087260001c2a91a08000044bb0001df5a1a080000494a0001ac081a0800009146000137a51a08000038b00001dfc5"

@[expose] def evStop : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := hexBytes ""
    coins := hexBytes "875c643f976e46bd0352b10ccc9f5a8794c795e846b51ea20213b4dbc9346496"
    exit := some (1, hexBytes "") }

theorem trace_eq :
    trace =
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4,
       .env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop] := rfl

/-- `setup` and `skrSetup` share all setup keys/IDs and differ only on `kyberCts`, which
`CliSetupMatchesReal` clears to `[]`. -/
private theorem cliSetupMatchesRealPinned_to_skr {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r) :
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.CliSetupMatchesRealPinned skrSetup iw r :=
  hf

/-- Real-primitive collision refutation across all prefixes of
`N20SkippedMessageKeyFindWithoutRemoveCli.trace`. -/
theorem not_collisionAfterExplainedPrefix_trace_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r) :
    ∀ S : OpaqueSymbolSemantics, RealSpqrMatch S → ¬ CollisionAfterExplainedPrefix iw.1 r S trace := by
  intro S hSpqr
  have hf_skr := cliSetupMatchesRealPinned_to_skr hf
  have hp := fitsPins_of_realPinned hf_skr
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  rw [trace_eq]
  apply not_collisionAfterExplainedPrefix_of_from
  apply not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse)
  apply not_collision_step_run (fun _ _ _ hex => not_nextEventCollides_ev1_real hc hReal hp.hwf hex)
  apply not_collision_step_run (fun _ _ _ hex => not_nextEventCollides_ev2_real hc hReal hp.hwf hex)
  apply not_collision_step_run (fun _ _ _ hex => not_nextEventCollides_ev3_real hf_skr hSpqr hex)
  apply not_collision_step_run (fun _ _ _ hex => not_nextEventCollides_ev4_real hf_skr hSpqr hex)
  apply not_collision_step_env
  apply not_collision_step_env
  apply not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse)
  exact not_collision_nil

end Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
