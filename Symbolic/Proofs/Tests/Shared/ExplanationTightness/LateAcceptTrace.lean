/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Init.Data.String.Defs
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.KdfExtract

/-!
# Late-Accept Tightness Witness

Constructs the reachable, single-session, non-replay late-accept trace `trLateAccept` separating
the existential root-compromise predicate `HandshakeRootCompromised_old_alice` from the
session-scoped universal `HandshakeRootCompromised`. Alice completes her handshake and sends
message 0 before Alice's identity key is compromised and Bob accepts, so Bob's handshake is
excused while Alice's earlier handshake is unexcused.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.LateAcceptTrace

open Symbolic.Proofs.DyWP.ComposedWP (append2_ev_at at?_mono evIdxOf evIdxOf_append_ev evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk le_append2 mem_evIdxOf not_logged_of_evIdxOf x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (coins0 dhsA evIdx_t4_false ikA ikB key0
  keys1 kh1 m0 mh1 o1 pqm0 pqskB recv8 seedB0_eq spkB stA0 stB00 t1 t1_eq t1_length t2 t2_eq
  t2_length t3 t3_eq t3_length t4 t4_eq t4_facts t4_length t5 t5_aliceDone_at t5_length t6 t6_length
  t6_reach)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.bind
  Runs.bobStart Runs.genPQPrekey Runs.genSignedPrekey Runs.getKey Runs.logEvent
  Runs.registerIdentity Runs.sendMessage StP StT aliceTr aliceTrOpt aliceTrOpt_le aliceTr_ct_at
  aliceTr_ek_at bobAgreement_honest bobSt0 bobStart_reachable compromiseIK_reachable dec_ok encMsg
  encSig encTr encTr_le encTr_mk_at encTr_msg_at encTr_pq_at evIdxOf_aliceTrOpt_false
  evIdxOf_encTr_pq genPQPrekeyTr genSignedPrekeyTr mac_ok parse_encMsg ratchetState reach_of_runs
  recvSt registerIdentityTr rnd runs_cast skipTr skipTr_zero)

open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (RecvChain SessionInfo kdfCk createChain setRecvChain TRState
  TREvent spqrB2A DerivesChain DerivesMsgKey)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys HandshakeKeysAt HandshakeWasCompromisedAt
  AliceHandshakeWasCompromised BobHandshakeWasCompromised LoggedBefore)
open DY.Libsignal.TripleRatchet.Cheval (HandshakeRootCompromised CompromisedKey)

/-! ## Late-accept trace construction -/

def tLate1 : ExecTrace := (t6.append (EvP (.CompromisedIK "alice" (dhPk ikA)))).append (NetE ikA)

theorem tLate1_length : tLate1.length = 40 := by dsimp only [tLate1]; simp only [dylean_trace_simps, t6_length]

theorem tLate1_runs : Runs (DY.Libsignal.PQXDH.compromiseIK "alice" 4) t6 39 tLate1 := by
  have ha4 : t6.at? 4 = some (StP "alice" { kind := .identity, sk := ikA }) :=
    at?_mono (Trace.le_trans t4 t5 t6 (aliceTrOpt_le _ _ _ _ _ _ _ _) (encTr_le _ _ _ _ _)) t4_facts.2.1
  unfold DY.Libsignal.PQXDH.compromiseIK
  exact runs_cast (Runs.bind (Runs.getKey ha4) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))
    (by simp only [dylean_trace_simps, t6_length]) rfl

theorem tLate1_reach : tLate1.Reachable reachability := reach_of_runs tLate1_runs (compromiseIK_reachable t6_reach)

abbrev dhsBLate : Bytes := rnd 40 32
def stBLate0' : TRState := (ratchetState stB00 (dhPk dhsA) dhsBLate).1
def cBLate : RecvChain := (ratchetState stB00 (dhPk dhsA) dhsBLate).2
def cBLate' : RecvChain := { cBLate with chainKey := (kdfCk cBLate.chainKey).1, index := 1 }
def seedBLate0 : Bytes := (kdfCk cBLate.chainKey).2
def stBLate1 : TRState := { stBLate0' with recv := [cBLate'], spqr := recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

def trLateAccept : ExecTrace :=
  let tr1 := (tLate1.append (RndE 32)).append (NetE key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsBLate)))).append
      (EvT (.HonestDH (stBLate0'.sessionInfo "bob") dhsBLate 0))).append
      (EvC (.HandshakeSession (stBLate0'.sessionInfo "bob") 42))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (stBLate0'.sessionInfo "bob") .receiver seedBLate0 key0 0 2 48))).append (StT "bob" stBLate1)

theorem trLateAccept_length : trLateAccept.length = 49 := by dsimp only [trLateAccept]; simp only [dylean_trace_simps, tLate1_length]

theorem trLateAccept_runs :
    Runs (DY.Libsignal.Composed.bobStart "bob" "alice" kh1 1 mh1 33 1) tLate1 48 trLateAccept := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have h6L : t6 ≤ tLate1 := by dsimp only [tLate1]; dy_le
  have h5L : t5 ≤ tLate1 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h6L
  have h4L : t4 ≤ tLate1 := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h5L
  have hset : setRecvChain stBLate0'.recv cBLate' = [cBLate'] := by
    simp [setRecvChain, stBLate0', ratchetState, cBLate', cBLate, stB00, bobSt0, DY.Libsignal.TripleRatchet.maxReceiverChains]
  exact runs_cast (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1)
    (msg := encSig stA0 coins0 key0 m0) (t := encMsg stA0 coins0 key0 m0)
    (st' := stBLate0') (c := cBLate) (c' := cBLate') (seed := seedBLate0) (pq := key0) (m := m0)
    (at?_mono h4L hb9) (at?_mono h4L hs13) (at?_mono h4L hp19) rfl (at?_mono h4L ha1)
    (at?_mono h5L (aliceTr_ek_at t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (by rw [t4_length]; rfl)))
    (at?_mono h5L (aliceTr_ct_at t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (by rw [t4_length]; rfl)))
    (isCanonicalKey_dhPk _) (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    (at?_mono h6L (encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length]; rfl)))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [tLate1_length]; rfl) rfl recv8
    (at?_mono (le_append2 h6L _ _) (encTr_pq_at t5 "alice" 30 stA0 key0 key0 (by rw [t5_length]; rfl) (by rw [t5_length])))
    (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stBLate1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, tLate1_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [trLateAccept]; simp only [dylean_trace_simps, tLate1_length]; rfl)

theorem trLateAccept_reach : trLateAccept.Reachable reachability := reach_of_runs trLateAccept_runs (bobStart_reachable tLate1_reach)

/-! ## Event positions and index enumerations on `trLateAccept` -/

private theorem tLate1_le_trLateAccept : tLate1 ≤ trLateAccept := by dsimp only [trLateAccept]; dy_le

theorem trLateAccept_aliceDone_at :
    trLateAccept.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (Trace.le_trans _ _ _ (by dsimp only [tLate1]; dy_le) tLate1_le_trLateAccept)) t5_aliceDone_at

theorem trLateAccept_compIK_at : trLateAccept.EventLoggedAt (PQXDHEvent.CompromisedIK "alice" (dhPk ikA)) 38 :=
  eventLoggedAt_mono tLate1_le_trLateAccept (append2_ev_at _ _ _ t6_length)

theorem trLateAccept_bobDone_at :
    trLateAccept.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 42 :=
  eventLoggedAt_of_at? (by dsimp only [trLateAccept]; dy_at [tLate1_length])

theorem trLateAccept_messageKeyA_at :
    trLateAccept.EventLoggedAt (TREvent.MessageKey (stA0.sessionInfo "alice") .sender (kdfCk stA0.cks).2 key0 stA0.ns stA0.rIdx 30) 35 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ (by dsimp only [tLate1]; dy_le) tLate1_le_trLateAccept)
    (eventLoggedAt_of_at? (encTr_mk_at t5 "alice" 30 stA0 key0 _ rfl (by rw [t5_length])))

private theorem loggedAt_unique {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {tr : ExecTrace} {e₁ e₂ : E} {i : Nat} (h₁ : tr.EventLoggedAt e₁ i) (h₂ : tr.EventLoggedAt e₂ i) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

private def isDoneEv : PQXDHEvent → Bool | .AliceDone .. | .BobDone .. => true | _ => false
private def isBobIKorDH : PQXDHEvent → Bool | .CompromisedIK p _ => p == "bob" | .BrokenDH => true | _ => false
private def isExposedEv : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. => true | _ => false

private theorem trLateAccept_done_idx : evIdxOf PQXDHEvent trLateAccept isDoneEv = [27, 42] := by
  dsimp only [trLateAccept]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl]; dy_ev_peel
  dsimp only [tLate1]; dy_ev_peel; dsimp only [t6]; rw [evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isDoneEv = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [dylean_trace_simps, t4_length]; rfl

private theorem trLateAccept_bobIKorDH_idx : evIdxOf PQXDHEvent trLateAccept isBobIKorDH = [] := by
  dsimp only [trLateAccept]; dy_ev_peel; dsimp only [tLate1]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem trLateAccept_exposed_idx : evIdxOf TREvent trLateAccept isExposedEv = [] := by
  dsimp only [trLateAccept, tLate1, t6, encTr, t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil _ _

/-! ## Separation of `HandshakeRootCompromised` and `HandshakeRootCompromised_old_alice` -/

def HandshakeRootCompromised_old_alice (tr : ExecTrace) (k : Bytes) : Prop :=
  ∃ keys j, HandshakeKeysAt tr j keys ∧ HandshakeWasCompromisedAt tr j ∧ (k = keys.rk ∨ k = keys.ck)

theorem handshakeKeysAt_trLateAccept {j : Nat} {keys : HandshakeKeys}
    (h : HandshakeKeysAt trLateAccept j keys) : keys = keys1 := by
  rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;>
  · have hm := mem_evIdxOf (p := isDoneEv) h rfl
    rw [trLateAccept_done_idx] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · cases loggedAt_unique h trLateAccept_aliceDone_at; try rfl
    · cases loggedAt_unique h trLateAccept_bobDone_at; try rfl

theorem handshakeKeysAt_trLateAccept_27 : HandshakeKeysAt trLateAccept 27 keys1 := ⟨_, _, _, _, _, _, _, .inl ⟨_, _, trLateAccept_aliceDone_at⟩⟩
theorem handshakeKeysAt_trLateAccept_42 : HandshakeKeysAt trLateAccept 42 keys1 := ⟨_, _, _, _, _, _, _, .inr ⟨_, _, trLateAccept_bobDone_at⟩⟩
theorem excused_trLateAccept_42 : HandshakeWasCompromisedAt trLateAccept 42 := .inr ⟨_, _, _, _, _, _, _, _, _, _, trLateAccept_bobDone_at, .inl (.inl ⟨38, trLateAccept_compIK_at, by decide⟩)⟩

theorem not_excused_trLateAccept_27 : ¬ HandshakeWasCompromisedAt trLateAccept 27 := by
  rintro (⟨_, _, _, _, _, _, _, _, _, _, halice, hx⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hbob, _⟩)
  · cases loggedAt_unique halice trLateAccept_aliceDone_at
    rcases hx with ⟨j, hj, _⟩ | ⟨j, hj, _⟩
    · exact not_logged_of_evIdxOf trLateAccept_bobIKorDH_idx (by decide) ⟨j, hj⟩
    · exact not_logged_of_evIdxOf trLateAccept_bobIKorDH_idx rfl ⟨j, hj⟩
  · cases loggedAt_unique hbob trLateAccept_aliceDone_at

theorem handshakeRootCompromised_old_alice_trLateAccept : HandshakeRootCompromised_old_alice trLateAccept keys1.rk :=
  ⟨keys1, 42, handshakeKeysAt_trLateAccept_42, excused_trLateAccept_42, .inl rfl⟩

theorem not_handshakeRootCompromised_trLateAccept_any (k : Bytes) : ¬ HandshakeRootCompromised trLateAccept k := by
  rintro ⟨⟨keys, _, hkj, hkc⟩, hall⟩; have hkeq := handshakeKeysAt_trLateAccept hkj; subst hkeq
  exact not_excused_trLateAccept_27 (hall keys1 27 handshakeKeysAt_trLateAccept_27 hkc)

theorem not_handshakeRootCompromised_trLateAccept : ¬ HandshakeRootCompromised trLateAccept keys1.rk :=
  not_handshakeRootCompromised_trLateAccept_any keys1.rk

theorem not_compromised_trLateAccept (k : Bytes) : ¬ CompromisedKey trLateAccept k := by
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | hhrc | ⟨_, hbdh⟩)
  · exact not_logged_of_evIdxOf trLateAccept_exposed_idx rfl h
  · exact not_logged_of_evIdxOf trLateAccept_exposed_idx rfl h
  · exact not_logged_of_evIdxOf trLateAccept_exposed_idx rfl h
  · exact not_logged_of_evIdxOf trLateAccept_exposed_idx rfl h
  · exact not_logged_of_evIdxOf trLateAccept_exposed_idx rfl h
  · exact not_handshakeRootCompromised_trLateAccept_any k hhrc
  · exact not_logged_of_evIdxOf trLateAccept_bobIKorDH_idx rfl hbdh

theorem lateAccept_hrc_strict :
    trLateAccept.Reachable reachability ∧ HandshakeRootCompromised_old_alice trLateAccept keys1.rk ∧ ¬ HandshakeRootCompromised trLateAccept keys1.rk :=
  ⟨trLateAccept_reach, handshakeRootCompromised_old_alice_trLateAccept, not_handshakeRootCompromised_trLateAccept⟩

theorem derivesChain_stA0 : DerivesChain keys1.rk stA0.cks := ⟨keys1.rk, dhPk spkB, dhsA, .refl, rfl⟩
theorem derivesMsgKey_stA0 : DerivesMsgKey stA0.cks (kdfCk stA0.cks).2 := ⟨0, rfl⟩

theorem not_fsQueryExcuse_trLateAccept (mk : Bytes) : ¬ (CompromisedKey trLateAccept mk ∨
        (∃ ck, DerivesMsgKey ck mk ∧ CompromisedKey trLateAccept ck) ∨
        (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ CompromisedKey trLateAccept rk)) := by
  rintro (hc | ⟨_, _, hc⟩ | ⟨_, _, _, _, hc⟩) <;> exact not_compromised_trLateAccept _ hc

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.LateAcceptTrace
