/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Prekey-Replay Witness Trace for Handshake-Root Compromise

Constructs a reachable composed trace `fTr` extending `HonestSession.t8` with a post-session
`compromiseSPK "bob"` step (`tC`) followed by a replayed `bobStart` on Alice's initial message.
The replayed responder handshake at index 58 derives the same `HandshakeKeys` (`keys1`) as the
honest initiator handshake at index 27 and satisfies `HandshakeWasCompromisedAt` via
`CompromisedSPK`, whereas Alice's handshake at index 27 remains uncompromised.
-/

public section

set_option autoImplicit false

open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (TestTracePredicates mkTestTracePredicates FSQueryP PCSQueryP fsQuery_iff_test pcsQuery_iff_test)

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.Trace

open Symbolic.Proofs.DyWP.ComposedWP (append2_ev_at at?_mono evIdxOf_append_ev evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (cB cB' coins0 dhsA evIdx_t4_false ikA ikB
  key0 keys1 kh1 m0 mh1 o1 pqm0 pqskB recv8 seedB0 seedB0_eq spkB stA0 stB00 t1_eq t2_eq t3_eq t4
  t4_eq t4_facts t4_length t5 t5_handshakeSessionA_at t5_length t6 t6_length t7 t7_length t8
  t8_aliceDone_at t8_bobDone_at t8_length t8_reach)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.bind Runs.bobStart
  Runs.getKey Runs.logEvent Runs.sendMessage StP StT aliceTr aliceTrOpt aliceTrOpt_le
  bobAgreement_honest bobSt0 bobStart_reachable compromiseSPK_reachable dec_ok encMsg encSig encTr
  encTr_le encTr_msg_at encTr_pq_at evIdxOf_encTr_pq genPQPrekeyTr genSignedPrekeyTr mac_ok
  parse_encMsg ratchetState reach_of_runs recvSt registerIdentityTr rnd runs_cast skipTr skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (RecvChain SessionInfo kdfCk chainKeyAt createChain
  setRecvChain TRState TREvent spqrB2A DerivesChain DerivesMsgKey RootDescends)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys HandshakeKeysAt HandshakeWasCompromisedAt
  AliceHandshakeWasCompromised BobHandshakeWasCompromised LoggedBefore)
open DY.Libsignal.TripleRatchet.Cheval (HandshakeRootCompromised)

/-! ## Signed-prekey compromise extension -/

private theorem t_le_t8 : t4 ≤ t8 ∧ t5 ≤ t8 ∧ t6 ≤ t8 ∧ t7 ≤ t8 := by
  have h78 : t7 ≤ t8 := by dsimp only [t8]; dy_le
  have h68 : t6 ≤ t8 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h78
  have h58 : t5 ≤ t8 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h68
  exact ⟨Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h58, h58, h68, h78⟩

/-- Trace `t8` extended by `compromiseSPK "bob" 13`. -/
@[expose] def tC : ExecTrace :=
  (t8.append (EvP (.CompromisedSPK "bob" (dhPk spkB)))).append (NetE spkB)

theorem tC_length : tC.length = 56 := by dsimp only [tC]; simp only [dylean_trace_simps, t8_length]

theorem tC_runs : Runs (DY.Libsignal.PQXDH.compromiseSPK "bob" 13) t8 55 tC := by
  unfold DY.Libsignal.PQXDH.compromiseSPK
  refine Runs.bind (Runs.getKey (sk := spkB) (at?_mono t_le_t8.1 t4_facts.2.2.2.2.1)) ?_
  refine Runs.bind (Runs.logEvent _ _) ?_
  exact runs_cast (Runs.sendMessage _ _) (by simp only [dylean_trace_simps, t8_length]) rfl

theorem tC_reach : tC.Reachable reachability := reach_of_runs tC_runs (compromiseSPK_reachable t8_reach)

/-! ## Replayed responder handshake -/

abbrev dhsR : Bytes := rnd 56 32

/-- Responder state after the DH ratchet step of the replayed session; its receiving chain `cB`
coincides with the honest session's. -/
@[expose] def stR' : TRState := (ratchetState stB00 (dhPk dhsA) dhsR).1
@[expose] def stR1 : TRState :=
  { stR' with recv := [cB'], spqr := recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

theorem recvR : Spqr.spqrRecv stR'.spqr pqm0 1 = some (recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0, key0) := recv8

/-- Reachable witness trace extending `tC` with a replayed `bobStart` on Alice's initial message. -/
@[expose] def fTr : ExecTrace :=
  let tr1 := (tC.append (RndE 32)).append (NetE key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsR)))).append
      (EvT (.HonestDH (stR'.sessionInfo "bob") dhsR 0))).append
      (EvC (.HandshakeSession (stR'.sessionInfo "bob") 58))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (stR'.sessionInfo "bob") .receiver seedB0 key0 0 2 64))).append
    (StT "bob" stR1)

theorem fTr_length : fTr.length = 65 := by dsimp only [fTr]; simp only [dylean_trace_simps, tC_length]

theorem fTr_runs : Runs (DY.Libsignal.Composed.bobStart "bob" "alice" kh1 1 mh1 33 1) tC 64 fTr := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  obtain ⟨h48, h58, h68, _⟩ := t_le_t8
  have h8C : t8 ≤ tC := by dsimp only [tC]; dy_le
  have h4C : t4 ≤ tC := Trace.le_trans _ _ _ h48 h8C
  have h5C : t5 ≤ tC := Trace.le_trans _ _ _ h58 h8C
  have h6C : t6 ≤ tC := Trace.le_trans _ _ _ h68 h8C
  have hset : setRecvChain stR'.recv cB' = [cB'] := by
    simp [setRecvChain, stR', ratchetState, cB', cB, stB00, bobSt0, DY.Libsignal.TripleRatchet.maxReceiverChains]
  have hmsg : tC.at? 37 = some (NetE (encMsg stA0 coins0 key0 m0)) :=
    at?_mono h6C (encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length]))
  have hpq : ((tC.append (RndE 32)).append (NetE key0)).at? 33 = some (NetE key0) :=
    at?_mono (by dy_le) (at?_mono h6C (encTr_pq_at t5 "alice" 30 stA0 key0 key0 (by rw [t5_length]; rfl) (by rw [t5_length])))
  exact runs_cast (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1)
    (msg := encSig stA0 coins0 key0 m0) (t := encMsg stA0 coins0 key0 m0)
    (st' := stR') (c := cB) (c' := cB') (seed := seedB0) (pq := key0) (m := m0)
    (at?_mono h4C hb9) (at?_mono h4C hs13) (at?_mono h4C hp19) rfl (at?_mono h4C ha1)
    (at?_mono h5C (by dsimp only [t5, aliceTr, aliceTrOpt, mh1]; dy_at [t4_length]))
    (at?_mono h5C (by dsimp only [t5, aliceTr, aliceTrOpt, mh1]; dy_at [t4_length])) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [tC_length]; rfl) rfl recvR hpq
    (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stR1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; try simp only [dylean_trace_simps, tC_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [fTr]; simp only [dylean_trace_simps, tC_length]; rfl)

theorem fTr_reach : fTr.Reachable reachability := reach_of_runs fTr_runs (bobStart_reachable tC_reach)

/-! ## Logged events on `fTr` -/

private theorem t_le_fTr : t5 ≤ fTr ∧ t6 ≤ fTr ∧ t8 ≤ fTr ∧ tC ≤ fTr := by
  have hCf : tC ≤ fTr := by dsimp only [fTr]; dy_le
  have h8f : t8 ≤ fTr := Trace.le_trans _ _ _ (by dsimp only [tC]; dy_le) hCf
  exact ⟨Trace.le_trans _ _ _ t_le_t8.2.1 h8f, Trace.le_trans _ _ _ t_le_t8.2.2.1 h8f, h8f, hCf⟩

theorem fTr_aliceDone_at : fTr.EventLoggedAt
      (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none
        o1.ek o1.ct keys1) 27 := eventLoggedAt_mono t_le_fTr.2.2.1 t8_aliceDone_at

theorem fTr_bobDone_at : fTr.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none
        o1.ek o1.ct keys1) 47 := eventLoggedAt_mono t_le_fTr.2.2.1 t8_bobDone_at

theorem fTr_bobReplay_at : fTr.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none
        o1.ek o1.ct keys1) 58 :=
  eventLoggedAt_of_at? (by dsimp only [fTr]; dy_at [tC_length])

theorem fTr_compSPK_at :
    fTr.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 54 :=
  eventLoggedAt_mono t_le_fTr.2.2.2 (append2_ev_at t8 _ _ t8_length)

theorem fTr_handshakeSessionA_at :
    fTr.EventLoggedAt (ComposedEvent.HandshakeSession (stA0.sessionInfo "alice") 27) 29 :=
  eventLoggedAt_mono t_le_fTr.1 t5_handshakeSessionA_at

theorem fTr_messageKeyA_at : fTr.EventLoggedAt
      (TREvent.MessageKey (stA0.sessionInfo "alice") .sender (kdfCk stA0.cks).2 key0
        stA0.ns stA0.rIdx 30) 35 :=
  eventLoggedAt_of_at? (at?_mono t_le_fTr.2.1 (by dsimp only [t6, encTr]; dy_at [t5_length]))

/-! ## Event index census -/

abbrev evIdxOf (E : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)] (tr : ExecTrace)
    (p : E → Bool) : List Nat :=
  Symbolic.Proofs.DyWP.ComposedWP.evIdxOf E tr p

theorem mem_evIdxOf {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {tr : ExecTrace} {p : E → Bool} {e : E} {i : Nat}
    (h : tr.EventLoggedAt e i) (hp : p e = true) : i ∈ evIdxOf E tr p :=
  Symbolic.Proofs.DyWP.ComposedWP.mem_evIdxOf h hp

theorem not_logged_of_evIdxOf {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {tr : ExecTrace} {p : E → Bool} (hidx : evIdxOf E tr p = []) {e : E} (hp : p e = true) :
    ¬ tr.EventLogged e :=
  Symbolic.Proofs.DyWP.ComposedWP.not_logged_of_evIdxOf hidx hp

theorem loggedAt_unique {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {tr : ExecTrace} {e₁ e₂ : E} {i : Nat} (h₁ : tr.EventLoggedAt e₁ i) (h₂ : tr.EventLoggedAt e₂ i) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

def isDoneEv : PQXDHEvent → Bool
  | .AliceDone .. | .BobDone .. => true
  | _ => false

@[expose] def isIKorDH : PQXDHEvent → Bool
  | .CompromisedIK .. | .BrokenDH => true
  | _ => false

@[expose] def isExposedEv : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. => true
  | _ => false

theorem fTr_done_idx : evIdxOf PQXDHEvent fTr isDoneEv = [27, 47, 58] := by
  dsimp only [evIdxOf, fTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, tC_length]
  dy_ev_peel; dsimp only [tC]; dy_ev_peel
  dsimp only [t8]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, t7_length]
  dy_ev_peel; dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, t4_length]
  dy_ev_peel
  rw [show Symbolic.Proofs.DyWP.ComposedWP.evIdxOf PQXDHEvent t4 isDoneEv = [] from
    evIdx_t4_false isDoneEv (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

theorem fTr_ikOrDH_idx : evIdxOf PQXDHEvent fTr isIKorDH = [] := by
  dsimp only [evIdxOf, fTr]; dy_ev_peel
  dsimp only [tC]; dy_ev_peel
  dsimp only [t8]; dy_ev_peel
  dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  exact evIdx_t4_false isIKorDH (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem fTr_exposed_idx : evIdxOf TREvent fTr isExposedEv = [] := by
  have henc : ∀ tr me stH st pq, Symbolic.Proofs.DyWP.ComposedWP.evIdxOf TREvent (encTr tr me stH st pq) isExposedEv = Symbolic.Proofs.DyWP.ComposedWP.evIdxOf TREvent tr isExposedEv := by
    intro tr me stH st pq; dsimp only [encTr]; dy_ev_peel
  dsimp only [evIdxOf, fTr]; dy_ev_peel
  dsimp only [tC]; dy_ev_peel
  dsimp only [t8]; dy_ev_peel
  dsimp only [t7, t6]; rw [henc, henc]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil TREvent isExposedEv

theorem fTr_no_ikOrDH {e : PQXDHEvent} (hl : fTr.EventLogged e) (hp : isIKorDH e = true) : False :=
  not_logged_of_evIdxOf fTr_ikOrDH_idx hp hl

theorem fTr_no_exposed {e : TREvent} (hl : fTr.EventLogged e) (hp : isExposedEv e = true) : False :=
  not_logged_of_evIdxOf fTr_exposed_idx hp hl

/-! ## Handshake compromise asymmetry -/

theorem handshakeKeysAt_fTr {j : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt fTr j keys) : keys = keys1 := by
  rcases h with ⟨a, b, ikA', ikB', spk, pqpk, opk, ⟨ek, ct, h⟩ | ⟨ek, ct, h⟩⟩
  · have hm := mem_evIdxOf (p := isDoneEv) h rfl
    rw [fTr_done_idx] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · cases loggedAt_unique h fTr_aliceDone_at; rfl
    · cases loggedAt_unique h fTr_bobDone_at
    · cases loggedAt_unique h fTr_bobReplay_at
  · have hm := mem_evIdxOf (p := isDoneEv) h rfl
    rw [fTr_done_idx] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · cases loggedAt_unique h fTr_aliceDone_at
    · cases loggedAt_unique h fTr_bobDone_at; rfl
    · cases loggedAt_unique h fTr_bobReplay_at; rfl

theorem handshakeKeysAt_fTr_27 : HandshakeKeysAt fTr 27 keys1 := ⟨_, _, _, _, _, _, _, .inl ⟨_, _, fTr_aliceDone_at⟩⟩

theorem handshakeKeysAt_fTr_58 : HandshakeKeysAt fTr 58 keys1 := ⟨_, _, _, _, _, _, _, .inr ⟨_, _, fTr_bobReplay_at⟩⟩

theorem not_excused_27 : ¬ HandshakeWasCompromisedAt fTr 27 := by
  rintro (⟨a, b, ikA', ikB', spk, pqpk, opk, ek, ct, keys, _, hx⟩ |
      ⟨b, a, ikB', ikA', spk, pqpk, opk, ek, ct, keys, h, _⟩)
  · rcases hx with ⟨j, hj, _⟩ | ⟨j, hj, _⟩ <;> exact fTr_no_ikOrDH ⟨j, hj⟩ rfl
  · cases loggedAt_unique h fTr_aliceDone_at

theorem excused_58 : HandshakeWasCompromisedAt fTr 58 :=
  Or.inr ⟨"bob", "alice", dhPk ikB, dhPk ikA, dhPk spkB, kemPk pqskB, none, o1.ek, o1.ct,
    keys1, fTr_bobReplay_at, .inl (.inr (.inl ⟨54, fTr_compSPK_at, by decide⟩))⟩

/-- Existential variant of `HandshakeRootCompromised` requiring only some compromised handshake
at `j` with matching keys instead of all handshakes deriving those keys. -/
@[expose] def HandshakeRootCompromised_old (tr : ExecTrace) (k : Bytes) : Prop :=
  ∃ keys j, HandshakeKeysAt tr j keys ∧ HandshakeWasCompromisedAt tr j ∧ (k = keys.rk ∨ k = keys.ck)

theorem handshakeRootCompromised_old_fTr : HandshakeRootCompromised_old fTr keys1.rk :=
  ⟨keys1, 58, handshakeKeysAt_fTr_58, excused_58, Or.inl rfl⟩

theorem derivesChain_stA0 : DerivesChain keys1.rk stA0.cks := ⟨keys1.rk, dhPk spkB, dhsA, .refl, rfl⟩

theorem derivesMsgKey_stA0 : DerivesMsgKey stA0.cks (kdfCk stA0.cks).2 := ⟨0, rfl⟩

end Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.Trace
