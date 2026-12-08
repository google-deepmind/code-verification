/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixInv78b
public import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection

attribute [local irreducible] Symbolic.BugInjection.hexBytes

abbrev CliSetupMatchesPinned := Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable.CliSetupMatchesPinned

theorem coinSplit_nonRng_cons {e : MachineEvent} {σ τ : List MachineEvent}
    (hne : ∀ c, e ≠ .rng c) (hcs : CoinSplit (e :: σ) τ) :
    ∃ τ', τ = e :: τ' ∧ CoinSplit σ τ' := by
  cases hcs with
  | keep _ hrest => exact ⟨_, rfl, hrest⟩
  | split => exfalso; exact hne _ rfl

theorem coinSplit_rng_cons {c : HwBytes} {σ τ : List MachineEvent}
    (hcs : CoinSplit (.rng c :: σ) τ) :
    ∃ (pieces : List HwBytes) (τ' : List MachineEvent),
      (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: c ∧
      τ = pieces.map MachineEvent.rng ++ τ' ∧ CoinSplit σ τ' := by
  cases hcs with
  | keep hne _ => exact absurd rfl (hne c)
  | split hne hpref hrest => exact ⟨_, _, hne, hpref, rfl, hrest⟩

private theorem map_rng_kind {pieces : List HwBytes} :
    ∀ e ∈ pieces.map MachineEvent.rng, eventKind e = .rng := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

@[simp] private theorem length_append_entry {T : Type} [ExecTraceTypes.Has T] (tr : ExecTrace) (x : T) :
    (tr.append x).length = tr.length + 1 :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq tr x

open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace in
def rngAt (n : Nat) : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[n]? : Option MachineEvent) with
  | some (.rng b) => b | _ => []

def acceptAt (n : Nat) : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[n]? : Option MachineEvent) with
  | some (.accept b) => b | _ => []

def cliCoins0 : HwBytes :=
  hexBytes "88ef4feb90ec69ba4b03602e8598de9c67586885aa24c66e7fabfd4b50fe9fd4ff91d5721bf86f00fecbae95097de418882e165dddb43f523ab6a064d0532ae296ac2db9bfb580a6d27dfe1834fd212e60f6c946b15100bfd1f8edb4ba40bf1ed23026698c9c94e50d3c44d7dd6de1b16b8ef87ab00d185968c0ea13679592542dc069155c69f909d7890acd2148bd09c81f2ef6641feb397c9d9022a1bb8ef7252906877bd8902b3e109ef6a906769994a821adacd827f6f247ecc436154612"

def cliCoins2 : HwBytes :=
  hexBytes "6769f5a26b972ffcb5ecbcdb5cb25773bc2f2bad93f90ac95a0837b831dbc22bfd086eb731e0656977e48159f273359cb6521870f8270d31c7e8fc0ad6c72a27"

def cliCoins4 : HwBytes :=
  hexBytes "1296715b07f2295cb62053e3bf6dee627f02179ee7f00e5c99fdfd9602e6627f875c643f976e46bd0352b10ccc9f5a8794c795e846b51ea20213b4dbc9346496bf684447dba0f3036fa0b5d52584140ae4cef975bfc469c0e4f438ed8b928e5672619eaa23c74d70ca07937f309599090546d9a22250f118aef790bf0955e53d2dcff3e1e5c6abe9d2348295d30d5558df6dc1422cf3d6a65eeb77456758934a1be22b43f4760cb125c052270befcc37a8c178def1c55b9f5e550520c2e90de4"

open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull

def cliTrace : List MachineEvent :=
  [ .recv (wireAt 0), .rng cliCoins0,
    .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
    .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40),
    .recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42),
    .recv (wireAt 43), .rng cliCoins4,
    .pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80),
    .recv (wireAt 81), .rng (rngAt 82), .accept (acceptAt 83) ]


end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge
