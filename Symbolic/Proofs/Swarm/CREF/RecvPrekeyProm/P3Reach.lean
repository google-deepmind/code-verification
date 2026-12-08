/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.PersistentLocalState
import DY.Actions.Random
public import Mathlib.Tactic.Basic
public import Symbolic.Specifications.Concrete.SessionRecord
import Mathlib.Tactic.SplitIfs
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Reachability of Non-Empty Receiver Chains

Proves `allStoredRecvNonEmpty_runTrace`: every Triple Ratchet state stored along `runTraceMoves r₀ ms`
has `st.recv ≠ []`, so any `RecordRec` matching `st.recv.length` also has non-empty `receiverChains`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY DY.Libsignal
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Rust
open DY.Libsignal.TripleRatchet (TRState RecvChain findRecvChain setRecvChain recvChainFor
  maxReceiverChains pushRecvChain dhRatchetStep ensureReceiverChain)
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.CREF.TR.RecvHistStep2

abbrev PRecv (st : TRState) : Prop := st.recv ≠ []

/-- Every stored `(Participant × TRState)` entry in `tr` satisfies `st.recv ≠ []`. -/
def AllStoredRecvNonEmpty (tr : ExecTrace) : Prop :=
  ∀ (p : Participant) (st : TRState) (idx : Nat), TRStateStoredAt p st idx tr → PRecv st

/-- Lifts `AllStoredRecvNonEmpty` preservation to a `Traceful` computation with postcondition `Q`. -/
def TracefulPRecv {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr, AllStoredRecvNonEmpty tr → AllStoredRecvNonEmpty (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

private theorem setRecvChain_ne_nil {recv : List RecvChain} {c' : RecvChain}
    (h : recv ≠ []) : setRecvChain recv c' ≠ [] := by
  cases recv with
  | nil => exact False.elim (h rfl)
  | cons _ _ => intro hnil; cases hnil

private theorem pushRecvChain_ne_nil (l : List RecvChain) (c : RecvChain) : pushRecvChain l c ≠ [] := by
  unfold pushRecvChain
  have hm : maxReceiverChains = 5 := rfl
  rw [List.ne_nil_iff_length_pos, List.length_drop, List.length_append, List.length_singleton, hm]
  omega

private theorem traceStatesP_recv_move_next (m : Move) (tr : ExecTrace) (htr : TraceStatesP PRecv tr) :
    TraceStatesP PRecv (m.next tr) :=
  traceStatesP_move_next (P := PRecv) (fun _ _ _ _ _ _ _ _ _ => List.cons_ne_nil _ _)
    (fun _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ => setRecvChain_ne_nil (pushRecvChain_ne_nil [] c)) (fun _ _ h => h)
    (fun st _ _ _ c _ _ _ => pushRecvChain_ne_nil st.recv c) (fun _ _ _ _ _ _ h _ => setRecvChain_ne_nil h)
    (fun _ _ _ _ _ h _ => h)
    m tr htr

theorem recv_ne_nil_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    st.recv ≠ [] :=
  traceStatesP_of_getLocalState (traceStatesP_runTraceMoves traceStatesP_recv_move_next r₀ ms) hst

theorem receiverChains_ne_nil_of_length_eq {st : TRState} {rr : RecordRec} (hrecv : st.recv ≠ [])
    (hlen : rr.current.receiverChains.length = st.recv.length) :
    rr.current.receiverChains ≠ [] := by
  intro hnil
  rw [hnil, List.length_nil] at hlen
  exact hrecv (List.eq_nil_of_length_eq_zero hlen.symm)

theorem receiverChains_ne_nil_of_getLocalState_length {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState} {rr : RecordRec}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st)
    (hlen : rr.current.receiverChains.length = st.recv.length) :
    rr.current.receiverChains ≠ [] :=
  receiverChains_ne_nil_of_length_eq (recv_ne_nil_of_getLocalState hst) hlen

end Symbolic.Swarm.CREF
