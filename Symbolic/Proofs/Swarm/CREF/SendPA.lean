/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Alice Identity-Key Trace Invariant

Proves `alice_myIk_of_getLocalState`: every stored `TRState` snapshot for `r₀.alice` along any
`ModelRun r₀ ms` satisfies `st.myIk = serializedIk (setupPublic r₀ 0)`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.AliceIk

cref_open
open DY DY.Comparse DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding SignalMsg MessageKeys lit litByte hmac hkdfBlock1
  hkdfBlock2 hkdfBlock3 x25519LowOrder zeroSalt messageVersion maxForwardJumps u32Max
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

def AliceTRIk (a : Participant) (ls : PersistentLocalState.LocalState TRState) : Prop :=
  ls.participant = a → ls.state.myIk = serializedIk (dhPk (randTerm 0 32))

def AlicePQIk (a : Participant) (ls : PersistentLocalState.LocalState PQXDHState) : Prop :=
  ls.participant = a → ls.state.kind = .identity → ls.state.sk = randTerm 0 32

private def aliceSpec (a : Participant) : EntrySpec where
  Bound _ := True
  PTR _ _ p st := AliceTRIk a ⟨p, st⟩
  PPQ _ _ p st := AlicePQIk a ⟨p, st⟩
  PEv _ _ _ := True
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

def TraceAliceIk (a : Participant) (tr : ExecTrace) : Prop := (aliceSpec a).TraceOk tr

private theorem aliceHooks (a₀ : Participant) : MoveHooks (aliceSpec a₀) :=
  { nonReg := fun _ _ _ _ => trivial
    aliceStart := fun _ a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ _ _ => trivial) a b idStateIdx regIdxB bh
        fun _ _ _ o _ _ _ hppq _ _ _ _ _ hikA _ _ _ _ _ _ _ ha => by
          have h := hppq ha rfl; dsimp only at h
          show serializedIk o.ikA = serializedIk (dhPk (randTerm 0 32))
          rw [hikA, h]
    bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ _ _ _ _ o _ _ _ _ _ _ _ _ _ _ hppq_ik _ _ _ _ _ _ _ _ _ _ hikB _ _ _ _ _ _ _ _ _ _ _ hb => by
          have h := hppq_ik hb rfl; dsimp only at h
          show serializedIk o.ikB = serializedIk (dhPk (randTerm 0 32))
          rw [hikB, h]
    encrypt := fun _ _ _ _ _ _ _ hst _ _ hp => hst hp
    noRatchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ hp => hst hp
    ratchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ _ hp => hst hp
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ hp => hst hp }

private theorem traceAliceIk_setupTrace (r₀ : ProtocolSetup) (hNe : r₀.alice ≠ r₀.bob) :
    TraceAliceIk r₀.alice (setupTrace r₀) := by
  have htr1 : TraceAliceIk r₀.alice (TR.setupTr1 r₀.alice) := by
    have h := (TracefulAt.registerIdentity_of (S := aliceSpec r₀.alice) r₀.alice
      (fun _ _ _ => trivial) (fun _ _ _ _ _ => by rw [DY.Trace.length_eq_1])
      (EntrySpec.TraceOk.nil (aliceSpec r₀.alice)) trivial).1
    rwa [(runs_registerIdentity_a r₀.alice).2] at h
  have htr2 : TraceAliceIk r₀.alice (TR.setupTr2 r₀.alice r₀.bob) := by
    have h := (TracefulAt.registerIdentity_of (S := aliceSpec r₀.alice) r₀.bob
      (fun _ _ _ => trivial) (fun _ _ _ hba _ => False.elim (hNe hba.symm)) htr1 trivial).1
    rwa [(runs_registerIdentity_b hNe).2] at h
  have htr3 : TraceAliceIk r₀.alice (TR.setupTr3 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genSignedPrekey_of (S := aliceSpec r₀.alice) r₀.bob 9
      (fun _ _ _ => trivial) (fun _ _ _ hba _ => False.elim (hNe hba.symm)) htr2 trivial).1
    rwa [(runs_genSignedPrekey r₀.alice r₀.bob).2] at h
  have htr4 : TraceAliceIk r₀.alice (TR.setupTr4 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genPQPrekey_of (S := aliceSpec r₀.alice) r₀.bob 9
      (fun _ _ _ => trivial) (fun _ _ _ hba _ => False.elim (hNe hba.symm)) htr3 trivial).1
    rwa [(runs_genPQPrekey r₀.alice r₀.bob).2] at h
  have htr5 : TraceAliceIk r₀.alice (TR.setupTr5 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genOneTimePrekey_of (S := aliceSpec r₀.alice) r₀.bob
      (fun _ _ _ => trivial) (fun _ _ _ hba _ => False.elim (hNe hba.symm)) htr4 trivial).1
    rwa [(runs_genOneTimePrekey r₀.alice r₀.bob).2] at h
  rw [setupTrace_eq r₀ hNe]; cases r₀.withOpk <;> assumption

theorem alice_myIk_of_getLocalState {r₀ : ProtocolSetup} (hNe : r₀.alice ≠ r₀.bob) {ms : List Move}
    {stateIdx : Nat} {st : TRState} (hrun : ModelRun r₀ ms)
    (hst : ((PersistentLocalState.getLocalState r₀.alice stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st) :
    st.myIk = serializedIk (setupPublic r₀ 0) := by
  have htr_ik : TraceAliceIk r₀.alice (runTraceMoves r₀ ms) := by
    rw [runTraceMoves, runMoves, setupMove_next_nil]
    exact (aliceSpec r₀.alice).runMoves_nonSetup_of
      (fun _ _ hm h _ => (aliceHooks r₀.alice).move_next_nonSetup hm h trivial)
      ms (setupTrace r₀) hrun.2.1 (traceAliceIk_setupTrace r₀ hNe) trivial
  have hik := ((TracefulAt.getLocalState_tr (S := aliceSpec r₀.alice) r₀.alice stateIdx
    htr_ik trivial).2 st hst).2.2 rfl
  rwa [(setupPublic_eq r₀ hNe).1, (setupSecret_eq r₀ hNe).1]

end Symbolic.Swarm.CREF.AliceIk
