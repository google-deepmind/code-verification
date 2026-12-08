/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.Adversary -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

public section

set_option autoImplicit false

/-!
# PQXDH Secrecy Tightness Witness Traces

Defines the split-compromise witness trace `trR2` (where `compromiseIK "bob"` precedes `BobDone`
and `compromiseSPK "bob"` and `compromisePQSPK "bob"` occur afterward) together with generic
singleton event-index lemmas for PQXDH secrecy tightness tests.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHSecrecyTraces

open Symbolic.Proofs.DyWP.ComposedWP (append1_ev_at append2_ev_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk isCurrentSnapshot_append_self x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (ak_aliceAgreement_block_of_responderSecrets
  ak_net compIkTr compIkTr_reach compPqTr compPqTr_reach compSpkTr compSpkTr_reach isAnyTRExposure
  not_sessionStateExposed_of_no_trExposure trEvIdx)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (bh1 evIdx evIdx_t4_false ikA ikB
  isCompromise kh1 mem_evIdx pqNonce pqskB spkB spkNonce t1_eq t2_eq t3_eq t4 t4_eq t4_facts
  t4_ikA_at t4_length t4_reach)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.aliceStart
  Runs.bobStart Runs.messageEncrypt StP StT aliceOut aliceSt aliceStart_reachable aliceTr
  aliceTrOpt aliceTrOpt_le bobAgreement_honest bobSt0 bobStart_reachable createChain_comm dec_ok
  encMsg encSig encTr encTr_le encTr_msg_at encTr_pq_at encTr_pq_pre evIdxOf_aliceTrOpt_false
  evIdxOf_encTr_pq genPQPrekeyTr genSignedPrekeyTr mac_ok messageEncrypt_reachable parse_encMsg
  ratchetState reach_of_runs recvSt registerIdentityTr rnd runs_cast skipTr skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (RecvChain TRState TREvent kdfCk createChain setRecvChain maxReceiverChains spqrB2A)
open PQXDH (PQXDHEvent HandshakeKeys PreKeyMsgHandles AliceHandshakeOut IsHandshakeBlock
  LoggedBefore SessionStateExposed)

/-! ## Split-compromise witness trace `trR2` -/

@[expose] def trR2_1 : ExecTrace := compIkTr t4 "bob" ikB
@[expose] def trR2_2 : ExecTrace := aliceTr trR2_1 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)

abbrev trR2_out : AliceHandshakeOut := aliceOut trR2_1 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev trR2_keys : HandshakeKeys := trR2_out.keys
abbrev trR2_dhsA : Bytes := rnd 26 32
@[expose] def trR2_stA0 : TRState := aliceSt "bob" trR2_out trR2_dhsA

abbrev trR2_m0 : Bytes := rnd 33 32
abbrev trR2_coins0 : Bytes := rnd 34 32
@[expose] def trR2_key0 : Bytes := (Spqr.spqrSend trR2_stA0.spqr trR2_coins0).2.1
@[expose] def trR2_pqm0 : Bytes := (Spqr.spqrSend trR2_stA0.spqr trR2_coins0).2.2
@[expose] def trR2_3 : ExecTrace := encTr trR2_2 "alice" 32 trR2_stA0 trR2_key0

def trR2_mh : PreKeyMsgHandles := { ek := 27, ct := 28, msg := 39 }
abbrev trR2_dhsB1 : Bytes := rnd 40 32
def trR2_stB00 : TRState :=
  bobSt0 "alice" ikB spkB (dhPk ikA) trR2_keys (encSig trR2_stA0 trR2_coins0 trR2_key0 trR2_m0)
@[expose] def trR2_stB0' : TRState := (ratchetState trR2_stB00 (dhPk trR2_dhsA) trR2_dhsB1).1
def trR2_cB : RecvChain := (ratchetState trR2_stB00 (dhPk trR2_dhsA) trR2_dhsB1).2
def trR2_cB' : RecvChain := { trR2_cB with chainKey := (kdfCk trR2_cB.chainKey).1, index := 1 }
@[expose] def trR2_seedB0 : Bytes := (kdfCk trR2_cB.chainKey).2
@[expose] def trR2_stB1 : TRState :=
  { trR2_stB0' with
    recv := [trR2_cB'], spqr := recvSt (Spqr.spqrInit trR2_keys.pqr spqrB2A) trR2_pqm0 }

@[expose] def trR2_4 : ExecTrace :=
  let tr1 := (trR2_3.append (RndE 32)).append (NetE trR2_key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none trR2_out.ek trR2_out.ct trR2_keys))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk trR2_dhsA) (dhPk trR2_dhsB1)))).append
      (EvT (.HonestDH (trR2_stB0'.sessionInfo "bob") trR2_dhsB1 0))).append
      (EvC (.HandshakeSession (trR2_stB0'.sessionInfo "bob") 42))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk trR2_dhsA) 0 trR2_m0))).append
    (EvT (.MessageKey (trR2_stB0'.sessionInfo "bob") .receiver trR2_seedB0
      trR2_key0 0 2 48))).append
    (StT "bob" trR2_stB1)

@[expose] def trR2_5 : ExecTrace := compSpkTr trR2_4 "bob" spkB
@[expose] def trR2 : ExecTrace := compPqTr trR2_5 "bob" pqskB

private theorem trR2_1_len : trR2_1.length = 24 := by simp only [trR2_1, compIkTr, dylean_trace_simps, t4_length]
private theorem trR2_2_len : trR2_2.length = 33 := by simp only [trR2_2, aliceTr, aliceTrOpt, dylean_trace_simps, trR2_1_len]
private theorem trR2_3_len : trR2_3.length = 40 := by simp only [trR2_3, encTr, dylean_trace_simps, trR2_2_len]
private theorem trR2_4_len : trR2_4.length = 49 := by simp only [trR2_4, dylean_trace_simps, trR2_3_len]
private theorem trR2_5_len : trR2_5.length = 51 := by simp only [trR2_5, compSpkTr, dylean_trace_simps, trR2_4_len]

theorem trR2_seedB0_eq : (kdfCk trR2_stA0.cks).2 = trR2_seedB0 := by
  show (kdfCk (createChain trR2_keys.rk (dhPk spkB) trR2_dhsA).2).2 =
    (kdfCk (createChain trR2_keys.rk (dhPk trR2_dhsA) spkB).2).2
  rw [createChain_comm trR2_keys.rk trR2_dhsA spkB]

theorem trR2_reach : trR2.Reachable reachability := by
  obtain ⟨ha1, ha4, hb6, hb9, hs13, hs14, hs15, hp19, hp20, hp21⟩ := t4_facts
  have h01 : t4 ≤ trR2_1 := by dsimp only [trR2_1, compIkTr]; dy_le
  have h12 : trR2_1 ≤ trR2_2 := aliceTrOpt_le _ _ _ _ _ _ _ _
  have h23 : trR2_2 ≤ trR2_3 := encTr_le _ _ _ _ _
  have h34 : trR2_3 ≤ trR2_4 := by dsimp only [trR2_4]; dy_le
  have h45 : trR2_4 ≤ trR2_5 := by dsimp only [trR2_5, compSpkTr]; dy_le
  have h03 : t4 ≤ trR2_3 := Trace.le_trans _ _ _ h01 (Trace.le_trans _ _ _ h12 h23)
  have r1 : trR2_1.Reachable reachability := compIkTr_reach (idx := 9) t4_reach hb9
  have r2 : trR2_2.Reachable reachability := reach_of_runs
    (Runs.aliceStart (idH := 4) (regB := 6) (h := bh1) (honest := true)
      (at?_mono h01 ha4) (at?_mono h01 hb6) (at?_mono h01 hs14) (at?_mono h01 hs15)
      (at?_mono h01 hp20) (at?_mono h01 hp21) (Signature.verify_sign _ _ _)
      (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk spkB))
    (aliceStart_reachable r1)
  have h32 : trR2_2.at? 32 = some (StT "alice" trR2_stA0) := by
    dsimp only [trR2_2, aliceTr, aliceTrOpt, trR2_stA0, trR2_dhsA]
    rw [show rnd (trR2_1.length + 2) 32 = rnd 26 32 by rw [trR2_1_len]]; dy_at [trR2_1_len]
  have r3 : trR2_3.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := trR2_2) (stH := 32) (pqH := 35) (st := trR2_stA0) (pq := trR2_key0)
      h32 (by decide) (encTr_pq_pre trR2_2 trR2_stA0 trR2_key0 (by rw [trR2_2_len]; rfl) (by rw [trR2_2_len])))
    (messageEncrypt_reachable r2 (by
      dsimp only [trR2_2, aliceTr, aliceTrOpt]
      exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, trR2_1_len])))
  have hset : setRecvChain trR2_stB0'.recv trR2_cB' = [trR2_cB'] := by
    simp [setRecvChain, trR2_stB0', ratchetState, trR2_cB', trR2_cB, trR2_stB00, bobSt0, maxReceiverChains]
  have hrecv : Spqr.spqrRecv trR2_stB0'.spqr trR2_pqm0 1 =
      some (recvSt (Spqr.spqrInit trR2_keys.pqr spqrB2A) trR2_pqm0, trR2_key0) :=
    spqrRecv_init_agree trR2_keys.pqr trR2_coins0 trR2_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _)
  have hcan : PQXDH.isCanonicalKey trR2_out.ek = true := isCanonicalKey_dhPk _
  have hagree : PQXDH.bobAgreement ikB spkB pqskB none (dhPk ikA) trR2_out.ek trR2_out.ct = some trR2_keys := by
    dsimp only [trR2_keys, trR2_out, aliceOut,
      _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [trR2_1_len]; exact bobAgreement_honest ikA (rnd 24 32) ikB spkB pqskB (rnd 25 32)
  have hmsg : trR2_3.at? 39 = some (NetE (encMsg trR2_stA0 trR2_coins0 trR2_key0 trR2_m0)) :=
    encTr_msg_at trR2_2 "alice" 32 trR2_stA0 trR2_coins0 trR2_key0 trR2_m0 (by rw [trR2_2_len]) (by rw [trR2_2_len]) (by rw [trR2_2_len])
  have hpq : ((trR2_3.append (RndE 32)).append (NetE trR2_key0)).at? 35 = some (NetE trR2_key0) :=
    at?_mono (by dy_le) (encTr_pq_at trR2_2 "alice" 32 trR2_stA0 trR2_key0 trR2_key0 (by rw [trR2_2_len]; rfl) (by rw [trR2_2_len]))
  have r4 : trR2_4.Reachable reachability := reach_of_runs (runs_cast
    (Runs.bobStart (kh := kh1) (mh := trR2_mh) (keys := trR2_keys)
      (msg := encSig trR2_stA0 trR2_coins0 trR2_key0 trR2_m0)
      (t := encMsg trR2_stA0 trR2_coins0 trR2_key0 trR2_m0)
      (st' := trR2_stB0') (c := trR2_cB) (c' := trR2_cB') (seed := trR2_seedB0) (pq := trR2_key0) (m := trR2_m0)
      (at?_mono h03 hb9) (at?_mono h03 hs13) (at?_mono h03 hp19) rfl (at?_mono h03 ha1)
      (at?_mono h23 (by dsimp only [trR2_2, aliceTr, aliceTrOpt, trR2_mh]; dy_at [trR2_1_len]))
      (at?_mono h23 (by dsimp only [trR2_2, aliceTr, aliceTrOpt, trR2_mh]; dy_at [trR2_1_len]))
      hcan hagree hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk trR2_dhsA)
      (by rw [trR2_3_len]; rfl) rfl hrecv hpq
      (mac_ok trR2_seedB0_eq rfl rfl) (dec_ok trR2_seedB0_eq) (stOut := trR2_stB1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; try simp only [dylean_trace_simps, trR2_3_len])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [trR2_4]; simp only [dylean_trace_simps, trR2_3_len]; rfl))
    (bobStart_reachable r3)
  have r5 : trR2_5.Reachable reachability :=
    compSpkTr_reach (idx := 13) r4 (at?_mono (Trace.le_trans _ _ _ h03 h34) hs13)
  exact compPqTr_reach (idx := 19) r5 (at?_mono (Trace.le_trans _ _ _ h03 (Trace.le_trans _ _ _ h34 h45)) hp19)

theorem trR2_bobDone : trR2.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB)
        none trR2_out.ek trR2_out.ct trR2_keys) 42 :=
  eventLoggedAt_of_at? (by dsimp only [trR2, compPqTr, trR2_5, compSpkTr, trR2_4]; dy_at [trR2_3_len])

theorem trR2_compIK :
    trR2.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk ikB)) 22 :=
  eventLoggedAt_mono (by
    dsimp only [trR2, compPqTr, trR2_5, compSpkTr, trR2_4, trR2_3, encTr, trR2_2, aliceTr, aliceTrOpt,
      trR2_1, compIkTr]; dy_le) (append1_ev_at t4 _ t4_length)

theorem trR2_compSPK :
    trR2.EventLoggedAt (PQXDHEvent.CompromisedSPK "bob" (dhPk spkB)) 49 :=
  eventLoggedAt_of_at? (by dsimp only [trR2, compPqTr, trR2_5, compSpkTr]; dy_at [trR2_4_len])

theorem trR2_compPQ :
    trR2.EventLoggedAt (PQXDHEvent.CompromisedPQSPK "bob" (kemPk pqskB)) 51 :=
  append2_ev_at trR2_5 _ _ trR2_5_len

theorem trR2_compromise_indices : evIdx trR2 isCompromise = [22, 49, 51] := by
  dsimp only [evIdx, trR2, compPqTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isCompromise _ = true from rfl, Bool.cond_true, trR2_5_len]
  dsimp only [trR2_5, compSpkTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isCompromise _ = true from rfl, Bool.cond_true, trR2_4_len]
  dsimp only [trR2_4]; dy_ev_peel
  dsimp only [trR2_3]; rw [evIdxOf_encTr_pq]
  dsimp only [trR2_2, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [trR2_1, compIkTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isCompromise _ = true from rfl, Bool.cond_true, t4_length]
  rw [show evIdxOf PQXDHEvent t4 isCompromise = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

theorem trR2_trExposure_indices : trEvIdx trR2 isAnyTRExposure = [] := by
  dsimp only [trEvIdx, trR2, compPqTr, trR2_5, compSpkTr, trR2_4]; dy_ev_peel
  dsimp only [trR2_3, encTr]; dy_ev_peel
  dsimp only [trR2_2, aliceTr, aliceTrOpt]; dy_ev_peel
  dsimp only [trR2_1, compIkTr]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil TREvent isAnyTRExposure

theorem trR2_no_sessionStateExposed (k : Bytes) : ¬ SessionStateExposed trR2 trR2_keys k :=
  not_sessionStateExposed_of_no_trExposure trR2_trExposure_indices _ k

theorem trR2_knows_block {k : Bytes} (hk : IsHandshakeBlock trR2_keys k) : k.AttackerKnows trR2 := by
  have h26 : trR2_2 ≤ trR2 := by dsimp only [trR2, compPqTr, trR2_5, compSpkTr, trR2_4, trR2_3, encTr]; dy_le
  have h16 : trR2_1 ≤ trR2 := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h26
  have h06 : t4 ≤ trR2 := Trace.le_trans _ _ _ (by dsimp only [trR2_1, compIkTr]; dy_le) h16
  exact ak_aliceAgreement_block_of_responderSecrets (opkSk := none) (ak_net (i := 2) (at?_mono h06 t4_ikA_at))
    (ak_net (i := 27) (at?_mono h26 (by dsimp only [trR2_2, aliceTr, aliceTrOpt]; dy_at [trR2_1_len])))
    (ak_net (i := 23) (at?_mono h16 (by dsimp only [trR2_1, compIkTr]; dy_at [t4_length])))
    (ak_net (i := 50) (by dsimp only [trR2, compPqTr, trR2_5, compSpkTr]; dy_at [trR2_4_len]))
    (ak_net (i := 52) (by dsimp only [trR2, compPqTr]; dy_at [trR2_5_len]))
    trivial
    (ak_net (i := 28) (at?_mono h26 (by dsimp only [trR2_2, aliceTr, aliceTrOpt]; dy_at [trR2_1_len]))) hk

/-! ## Singleton event-index lemmas -/

theorem not_gap_lt_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {g i j k : Nat} (hj : tr.EventLoggedAt e j) (hidx : evIdx tr p = [k])
    (hp : p e = true) (hg : i - k ≤ g) : ¬ j + g < i := by
  have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_atOrAfter_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {i j k : Nat} (hj : tr.EventLoggedAt e j) (hidx : evIdx tr p = [k])
    (hp : p e = true) (hki : k < i) : ¬ i ≤ j := by
  have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHSecrecyTraces
