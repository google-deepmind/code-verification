/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Composed-Trace Preservation of `SpqrInitA2BKdf`

Proves `spqrInitA2BKdf_of_getLocalState`: every stored `TRState` snapshot retrieved along
`runTraceMoves r₀ ms` satisfies `SpqrInitA2BKdf st.spqr`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR hiding newRandoms_append_rnd runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc setupTr1 setupTr2 setupTr3 setupTr4 setupTr5 setupTrace_eq

cref_open

open DY.Libsignal.TripleRatchet (SessionInfo KeyComponent kdfCk setRecvChain createChain)
open DY.Libsignal.TripleRatchet
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvHistStep2

abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent

private abbrev PKdf (st : TRState) : Prop := SendRetCoinsCliPure.SpqrInitA2BKdf st.spqr

private theorem spqrInitA2BKdf_spqrInit_a2b {pqr : DY.Bytes} (ho : ∃ s m, pqr = DY.KdfExtract.kdfExtract s m) :
    SendRetCoinsCliPure.SpqrInitA2BKdf (DY.Spqr.spqrInit pqr spqrA2B) := by
  intro a p hview
  unfold DY.Spqr.spqrInit at hview
  rw [DY.BytesView.view_pack] at hview
  injection hview with hview; cases hview
  exact ⟨rfl, ho⟩

private theorem spqrInitA2BKdf_spqrSend_fst (st coins : DY.Bytes) :
    SendRetCoinsCliPure.SpqrInitA2BKdf (DY.Spqr.spqrSend st coins).1 := by
  intro _ _ hview
  unfold DY.Spqr.spqrSend at hview
  dsimp only at hview
  rw [DY.BytesView.view?_pack_eq_none _ _] at hview
  cases hview

private theorem spqrInitA2BKdf_of_spqrRecv {st msg spqr' key : DY.Bytes} {idx : UInt32}
    (h : DY.Spqr.spqrRecv st msg idx = some (spqr', key)) :
    SendRetCoinsCliPure.SpqrInitA2BKdf spqr' := by
  have hst' := DY.Spqr.spqrRecv_state st msg idx (spqr', key) h
  dsimp only at hst'; subst hst'
  intro _ _ hview
  rw [DY.BytesView.view?_pack_eq_none _ _] at hview
  cases hview

theorem traceStatesP_kdf_move_next (m : Move) (tr : ExecTrace)
    (htr : TraceStatesP (fun st => SendRetCoinsCliPure.SpqrInitA2BKdf st.spqr) tr) :
    TraceStatesP (fun st => SendRetCoinsCliPure.SpqrInitA2BKdf st.spqr) (m.next tr) :=
  traceStatesP_move_next (P := PKdf) (fun _ _ _ _ _ _ _ _ ho => spqrInitA2BKdf_spqrInit_a2b ho)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hspqr => spqrInitA2BKdf_of_spqrRecv hspqr)
    (fun st coins _ => spqrInitA2BKdf_spqrSend_fst st.spqr coins) (fun _ _ _ _ _ hst _ _ => hst)
    (fun _ _ _ _ _ _ _ hspqr => spqrInitA2BKdf_of_spqrRecv hspqr)
    (fun _ _ _ _ _ _ hspqr => spqrInitA2BKdf_of_spqrRecv hspqr)
    m tr htr

/-- Every `st` retrieved via `getLocalState p stateIdx` on `runTraceMoves r₀ ms` satisfies
`SendRetCoinsCliPure.SpqrInitA2BKdf st.spqr`. -/
theorem spqrInitA2BKdf_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    SendRetCoinsCliPure.SpqrInitA2BKdf st.spqr :=
  traceStatesP_of_getLocalState (traceStatesP_runTraceMoves traceStatesP_kdf_move_next r₀ ms) hst

end Symbolic.Swarm.CREF.CliPure.TR
