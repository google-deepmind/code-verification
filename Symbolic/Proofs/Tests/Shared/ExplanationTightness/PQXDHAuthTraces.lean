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
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# PQXDH Authentication Tightness Witness Traces

Constructs execution traces and event-absence lemmas for PQXDH `Authentication` tightness tests:
`r3aTrace` (Bob's signed prekey re-encoded as an X25519 torsion variant and re-signed after
`compromiseIK "bob"`) and `r3bTrace` (Bob's unsigned one-time prekey re-encoded without key
compromise), together with event-filter facts on shared compromise traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces

open Symbolic.Proofs.DyWP.ComposedWP (at?_append_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev evIdxOf_append_ev_false eventLoggedAt_of_at? isCanonicalKey_dhPk isCurrentSnapshot_append_self someEventB_of_evIdxOf_nil x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (advIkA advSetup advSpkB advSpkNonce
  ak_concat ak_lit ak_net ak_sign breakDHTr compIkTr compIkTr_reach compSpkTr forgedBobStartTr
  forgedPreKeyPrefix forgedPreKeyStage2 invertTr isBrokenDH isCompIK isCompIkOf isCompSPK
  not_loggedBefore_of_none regCorruptTr sendAttacker_reach trAlias trAlias1 trAlias2 trAlias3
  trAlias4 trBrokenDHB trBrokenDHB_pre trIKA trIKA_pre trSPKB trSPKB_pre)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (evIdx evIdx_t4_false ikA ikB isCompromise
  kh1 khOpk mem_evIdx not_logged opkB pqNonce pqskB spkB spkNonce t4 t4Opk t4Opk_length t4Opk_reach
  t4_facts t4_length t4_reach t5 t6 t7 t8)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.aliceStart
  Runs.aliceStartOpk Runs.bobStart Runs.bobStartOpk Runs.messageEncrypt StP StT aliceOut aliceOutOpk
  aliceSt aliceStart_reachable aliceTr aliceTrOpk aliceTrOpt aliceTrOpt_le bobAgreement_honest
  bobAgreement_honest_opk bobSt0 bobStart_reachable createChain_comm dec_ok encMsg encSig encTr
  encTr_le encTr_msg_at encTr_pq_at encTr_pq_pre evIdxOf_aliceTrOpt_false evIdxOf_encTr_pq
  genOneTimePrekeyTr mac_ok messageEncrypt_reachable parse_encMsg ratchetState reach_of_runs recvSt
  rnd runs_cast skipTr skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (RecvChain SessionInfo KeyDir KeyComponent SignalMsg hmac kdfCk chainKeyAt
  createChain x25519LowOrder computeMac messageVersion maxReceiverChains maxForwardJumps u32Max
  lit litByte hkdfBlock1 hkdfBlock2 hkdfBlock3 zeroSalt consumeMessageKey
  findRecvChain setRecvChain recvChainFor TRState TREvent TRSignalMsg spqrA2B spqrB2A trMsgKeys
  trHonestWireMsg parseTrSignalMsg)
open PQXDH (PQXDHState PQXDHEvent KeyKind HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles serializedIk AliceHandshakeOut BobHandshakeOut aliceAgreement bobAgreement
  pqxdhKdf pqxdhIkm pqxdhLabel discontinuity agree isCanonicalKey encodeEC encodeKEM NoCompromise
  HonestRun KeyKnown IsHandshakeBlock LoggedBefore SessionStateExposed errToOption)

/-! ## X25519 public-key re-encoding helpers -/

theorem ak_x25519Variant1 {tr : ExecTrace} {k : Bytes} (hk : k.AttackerKnows tr) :
    (X25519.x25519TorsionVariant k 1 0).AttackerKnows tr :=
  Bytes.AttackerKnows.prove X25519.x25519Variant.attackerKnowledge _ tr ⟨k, 1, 0, rfl, hk⟩

theorem dhPk_view_variant_none (sk : Bytes) : (dhPk sk).view? X25519.Variant.SubF = none :=
  DY.BytesView.view?_pack_eq_none _ _

theorem x25519Key_dhPk (sk : Bytes) : X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
  simp [X25519.normalizeX25519Key, dhPk_view_variant_none]

theorem x25519Key_variant1_dhPk (sk : Bytes) :
    X25519.normalizeX25519Key (X25519.x25519TorsionVariant (dhPk sk) 1 0) = dhPk sk := by
  simp [X25519.x25519TorsionVariant, X25519.normalizeX25519Key, BytesView.view_pack, dhPk_view_variant_none]

theorem x25519Variant1_ne_dhPk (sk : Bytes) : X25519.x25519TorsionVariant (dhPk sk) 1 0 ≠ dhPk sk := by
  intro h
  have h1 : (X25519.x25519TorsionVariant (dhPk sk) 1 0).view? X25519.Variant.SubF =
      some { key := dhPk sk, variation := 1, torsion := 0 } := by
    simp [X25519.x25519TorsionVariant, BytesView.view_pack, x25519Key_dhPk]
  rw [h, dhPk_view_variant_none] at h1; cases h1

theorem agree_variant1_dhPk (sk other : Bytes) :
    agree (X25519.x25519TorsionVariant (dhPk sk) 1 0) other = agree (dhPk sk) other := by
  simp only [agree, x25519Key_variant1_dhPk, x25519Key_dhPk]

theorem createChain_variant1_dhPk (rk sk other : Bytes) :
    createChain rk (X25519.x25519TorsionVariant (dhPk sk) 1 0) other = createChain rk (dhPk sk) other := by
  simp only [createChain, DY.X25519.agree, x25519Key_variant1_dhPk, x25519Key_dhPk]

theorem x25519LowOrder_variant1_dhPk (sk : Bytes) :
    x25519LowOrder (X25519.x25519TorsionVariant (dhPk sk) 1 0) = false := by
  have h := x25519LowOrder_dhPk sk
  simp only [x25519LowOrder, x25519Key_variant1_dhPk, x25519Key_dhPk] at h ⊢; exact h

theorem x25519LowOrder_some_variant1_dhPk (sk : Bytes) :
    ((some (X25519.x25519TorsionVariant (dhPk sk) 1 0)).all (!x25519LowOrder ·)) = true := by
  simp only [Option.all, x25519LowOrder_variant1_dhPk]; rfl

private theorem evIdx_aliceTrOpt_true (tr : ExecTrace) (a b : Participant)
    (ikA ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) (p : PQXDHEvent → Bool)
    (hp : ∀ ikA' ikB' spk' pq' opk' ek' ct' ks', p (.AliceDone a b ikA' ikB' spk' pq' opk' ek' ct' ks') = true) :
    evIdx (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) p = evIdx tr p ++ [tr.length + 5] := by
  dsimp only [evIdx, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, hp, Bool.cond_true]; dy_ev_peel
  simp only [dylean_trace_simps]

private theorem ev_unique {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e₁ e₂ : Ev} {i : Nat} (h₁ : tr.EventLoggedAt e₁ i) (h₂ : tr.EventLoggedAt e₂ i) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-! ## Signed-prekey re-encoding trace `r3aTrace` -/

abbrev spkVar : Bytes := X25519.x25519TorsionVariant (dhPk spkB) 1 0
abbrev spkVarSig : Bytes := Signature.sign ikB advSpkNonce (encodeEC spkVar)

@[expose] def r3aTr1 : ExecTrace := compIkTr t4 "bob" ikB
@[expose] def r3aTr2 : ExecTrace := (r3aTr1.append (NetE spkVar)).append (NetE spkVarSig)
def r3aBh : BundleHandles := { spk := 24, spkSig := 25, pqpk := 20, pqpkSig := 21, opk := none }
@[expose] def r3aTr3 : ExecTrace := aliceTr r3aTr2 "alice" "bob" ikA (dhPk ikB) spkVar (kemPk pqskB)

abbrev r3a_out : AliceHandshakeOut := aliceOut r3aTr2 ikA (dhPk ikB) spkVar (kemPk pqskB)
abbrev r3a_keys : HandshakeKeys := r3a_out.keys
abbrev r3a_dhsA : Bytes := rnd 28 32
def r3a_stA0 : TRState := aliceSt "bob" r3a_out r3a_dhsA

abbrev r3a_m0 : Bytes := rnd 35 32
abbrev r3a_coins0 : Bytes := rnd 36 32
@[expose] def r3a_key0 : Bytes := (Spqr.spqrSend r3a_stA0.spqr r3a_coins0).2.1
def r3a_pqm0 : Bytes := (Spqr.spqrSend r3a_stA0.spqr r3a_coins0).2.2
@[expose] def r3aTr4 : ExecTrace := encTr r3aTr3 "alice" 34 r3a_stA0 r3a_key0

def r3a_mh : PreKeyMsgHandles := { ek := 29, ct := 30, msg := 41 }
abbrev r3a_dhsB1 : Bytes := rnd 42 32
def r3a_stB00 : TRState :=
  bobSt0 "alice" ikB spkB (dhPk ikA) r3a_keys (encSig r3a_stA0 r3a_coins0 r3a_key0 r3a_m0)
@[expose] def r3a_stB0' : TRState := (ratchetState r3a_stB00 (dhPk r3a_dhsA) r3a_dhsB1).1
def r3a_cB : RecvChain := (ratchetState r3a_stB00 (dhPk r3a_dhsA) r3a_dhsB1).2
def r3a_cB' : RecvChain := { r3a_cB with chainKey := (kdfCk r3a_cB.chainKey).1, index := 1 }
@[expose] def r3a_seedB0 : Bytes := (kdfCk r3a_cB.chainKey).2
@[expose] def r3a_stB1 : TRState :=
  { r3a_stB0' with
    recv := [r3a_cB'], spqr := recvSt (Spqr.spqrInit r3a_keys.pqr spqrB2A) r3a_pqm0 }

@[expose] def r3aTrace : ExecTrace :=
  let tr1 := (r3aTr4.append (RndE 32)).append (NetE r3a_key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none r3a_out.ek r3a_out.ct r3a_keys))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk r3a_dhsA) (dhPk r3a_dhsB1)))).append
      (EvT (.HonestDH (r3a_stB0'.sessionInfo "bob") r3a_dhsB1 0))).append
      (EvC (.HandshakeSession (r3a_stB0'.sessionInfo "bob") 44))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk r3a_dhsA) 0 r3a_m0))).append
    (EvT (.MessageKey (r3a_stB0'.sessionInfo "bob") .receiver r3a_seedB0
      r3a_key0 0 2 50))).append
    (StT "bob" r3a_stB1)

private theorem r3aTr1_len : r3aTr1.length = 24 := by simp only [r3aTr1, compIkTr, dylean_trace_simps, t4_length]
private theorem r3aTr2_len : r3aTr2.length = 26 := by simp only [r3aTr2, dylean_trace_simps, r3aTr1_len]
private theorem r3aTr3_len : r3aTr3.length = 35 := by simp only [r3aTr3, aliceTr, aliceTrOpt, dylean_trace_simps, r3aTr2_len]
private theorem r3aTr4_len : r3aTr4.length = 42 := by simp only [r3aTr4, encTr, dylean_trace_simps, r3aTr3_len]

theorem r3a_aliceAgreement_eq : aliceAgreement ikA (rnd 26 32) (dhPk ikB) spkVar (kemPk pqskB) none (rnd 27 32) =
      aliceAgreement ikA (rnd 26 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none (rnd 27 32) := by
  simp only [aliceAgreement, spkVar, agree_variant1_dhPk]

theorem r3a_bobAgreement : bobAgreement ikB spkB pqskB none (dhPk ikA) r3a_out.ek r3a_out.ct = some r3a_keys := by
  dsimp only [r3a_keys, r3a_out, aliceOut, _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [r3aTr2_len, show (26 : Nat) + 1 = 27 from rfl]; erw [r3a_aliceAgreement_eq]
  exact bobAgreement_honest ikA (rnd 26 32) ikB spkB pqskB (rnd 27 32)

theorem r3a_seedB0_eq : (kdfCk r3a_stA0.cks).2 = r3a_seedB0 := by
  show (kdfCk (createChain r3a_keys.rk spkVar r3a_dhsA).2).2 =
    (kdfCk (createChain r3a_keys.rk (dhPk r3a_dhsA) spkB).2).2
  rw [createChain_variant1_dhPk, createChain_comm r3a_keys.rk r3a_dhsA spkB]

theorem r3aTrace_reach : r3aTrace.Reachable reachability := by
  obtain ⟨ha1, ha4, hb6, hb9, hs13, hs14, _, hp19, hp20, hp21⟩ := t4_facts
  have h4_1 : t4 ≤ r3aTr1 := by dsimp only [r3aTr1, compIkTr]; dy_le
  have h1_2 : r3aTr1 ≤ r3aTr2 := by dsimp only [r3aTr2]; dy_le
  have h4_2 : t4 ≤ r3aTr2 := Trace.le_trans _ _ _ h4_1 h1_2
  have h2_3 : r3aTr2 ≤ r3aTr3 := aliceTrOpt_le _ _ _ _ _ _ _ _
  have h3_4 : r3aTr3 ≤ r3aTr4 := encTr_le _ _ _ _ _
  have h4_4 : t4 ≤ r3aTr4 := Trace.le_trans _ _ _ h4_2 (Trace.le_trans _ _ _ h2_3 h3_4)
  have r1 : r3aTr1.Reachable reachability := compIkTr_reach (idx := 9) t4_reach hb9
  have r1a : (r3aTr1.append (NetE spkVar)).Reachable reachability :=
    sendAttacker_reach r1 (ak_x25519Variant1 (ak_net (i := 14) (at?_mono h4_1 hs14)))
  have r2 : r3aTr2.Reachable reachability :=
    sendAttacker_reach r1a (ak_sign
      (ak_net (i := 23) (at?_mono (Trace.append_le _ _) (by dsimp only [r3aTr1, compIkTr]; dy_at [t4_length])))
      (ak_lit _)
      (ak_concat (ak_lit _) (ak_net (i := 24) (at?_append_at r3aTr1 _ r3aTr1_len))))
  have h24 : r3aTr2.at? 24 = some (NetE spkVar) := by dsimp only [r3aTr2]; dy_at [r3aTr1_len]
  have h25 : r3aTr2.at? 25 = some (NetE spkVarSig) := by dsimp only [r3aTr2]; dy_at [r3aTr1_len]
  have r3 : r3aTr3.Reachable reachability := reach_of_runs
    (Runs.aliceStart (idH := 4) (regB := 6) (h := r3aBh) (honest := true)
      (at?_mono h4_2 ha4) (at?_mono h4_2 hb6) h24 h25 (at?_mono h4_2 hp20) (at?_mono h4_2 hp21)
      (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_variant1_dhPk spkB))
    (aliceStart_reachable r2)
  have h34 : r3aTr3.at? 34 = some (StT "alice" r3a_stA0) := by
    dsimp only [r3aTr3, aliceTr, aliceTrOpt, r3a_stA0, r3a_dhsA]
    rw [show rnd (r3aTr2.length + 2) 32 = rnd 28 32 by rw [r3aTr2_len]]; dy_at [r3aTr2_len]
  have r4 : r3aTr4.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := r3aTr3) (stH := 34) (pqH := 37) (st := r3a_stA0) (pq := r3a_key0)
      h34 (by decide) (encTr_pq_pre r3aTr3 r3a_stA0 r3a_key0 (by rw [r3aTr3_len]; rfl) (by rw [r3aTr3_len])))
    (messageEncrypt_reachable r3 (by
      dsimp only [r3aTr3, aliceTr, aliceTrOpt]
      exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, r3aTr2_len])))
  have hset : setRecvChain r3a_stB0'.recv r3a_cB' = [r3a_cB'] := by
    simp [setRecvChain, r3a_stB0', ratchetState, r3a_cB', r3a_cB, r3a_stB00, bobSt0, maxReceiverChains]
  have hrecv : Spqr.spqrRecv r3a_stB0'.spqr r3a_pqm0 1 =
      some (recvSt (Spqr.spqrInit r3a_keys.pqr spqrB2A) r3a_pqm0, r3a_key0) :=
    spqrRecv_init_agree r3a_keys.pqr r3a_coins0 r3a_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _)
  have hcan : isCanonicalKey r3a_out.ek = true := isCanonicalKey_dhPk _
  have hmsg : r3aTr4.at? 41 = some (NetE (encMsg r3a_stA0 r3a_coins0 r3a_key0 r3a_m0)) :=
    encTr_msg_at r3aTr3 "alice" 34 r3a_stA0 r3a_coins0 r3a_key0 r3a_m0 (by rw [r3aTr3_len]) (by rw [r3aTr3_len]) (by rw [r3aTr3_len])
  have hpq : ((r3aTr4.append (RndE 32)).append (NetE r3a_key0)).at? 37 = some (NetE r3a_key0) :=
    at?_mono (by dy_le) (encTr_pq_at r3aTr3 "alice" 34 r3a_stA0 r3a_key0 r3a_key0 (by rw [r3aTr3_len]; rfl) (by rw [r3aTr3_len]))
  refine reach_of_runs (runs_cast (Runs.bobStart (kh := kh1) (mh := r3a_mh) (keys := r3a_keys)
      (msg := encSig r3a_stA0 r3a_coins0 r3a_key0 r3a_m0)
      (t := encMsg r3a_stA0 r3a_coins0 r3a_key0 r3a_m0)
      (st' := r3a_stB0') (c := r3a_cB) (c' := r3a_cB') (seed := r3a_seedB0) (pq := r3a_key0) (m := r3a_m0)
      (at?_mono h4_4 hb9) (at?_mono h4_4 hs13) (at?_mono h4_4 hp19) rfl (at?_mono h4_4 ha1)
      (at?_mono h3_4 (by dsimp only [r3aTr3, aliceTr, aliceTrOpt, r3a_mh]; dy_at [r3aTr2_len]))
      (at?_mono h3_4 (by dsimp only [r3aTr3, aliceTr, aliceTrOpt, r3a_mh]; dy_at [r3aTr2_len]))
      hcan r3a_bobAgreement hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk r3a_dhsA)
      (by rw [r3aTr4_len]; rfl) rfl hrecv hpq
      (mac_ok r3a_seedB0_eq rfl rfl) (dec_ok r3a_seedB0_eq) (stOut := r3a_stB1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; try simp only [dylean_trace_simps, r3aTr4_len])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [r3aTrace]; simp only [dylean_trace_simps, r3aTr4_len]; rfl))
    (bobStart_reachable r4)

theorem r3aTrace_bobDone : r3aTrace.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB)
        none r3a_out.ek r3a_out.ct r3a_keys) 44 :=
  eventLoggedAt_of_at? (by dsimp only [r3aTrace]; dy_at [r3aTr4_len])

private theorem evIdx_r3aTrace (p : PQXDHEvent → Bool) (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone "bob" "alice" ikB' ikA' spk' pq' opk' ek' ct' ks') = false) :
    evIdx r3aTrace p = evIdx r3aTr3 p := by
  dsimp only [evIdx, r3aTrace, r3aTr4]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel; exact evIdxOf_encTr_pq _ _ _ _ _ _

theorem r3aTrace_compromise_indices : evIdx r3aTrace isCompromise = [22] := by
  rw [evIdx_r3aTrace _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, r3aTr3, aliceTr, r3aTr2, r3aTr1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  rw [evIdxOf_append_ev, show isCompromise (.CompromisedIK "bob" (dhPk ikB)) = true from rfl,
    Bool.cond_true, t4_length]
  rw [show evIdxOf PQXDHEvent t4 isCompromise = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

abbrev isAliceDoneAny : PQXDHEvent → Bool := fun | .AliceDone .. => true | _ => false

theorem r3aTrace_aliceDone_indices : evIdx r3aTrace isAliceDoneAny = [31] := by
  rw [evIdx_r3aTrace _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [r3aTr3, aliceTr]
  rw [evIdx_aliceTrOpt_true _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl), r3aTr2_len]
  dsimp only [evIdx, r3aTr2, r3aTr1, compIkTr]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isAliceDoneAny = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

theorem r3aTrace_aliceDone_spk_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat} (h : r3aTrace.EventLoggedAt
      (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    spk' = spkVar := by
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [r3aTrace_aliceDone_indices, List.mem_singleton] at hm; subst hm
  have h31 : r3aTrace.EventLoggedAt
      (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) spkVar (kemPk pqskB)
        none r3a_out.ek r3a_out.ct r3a_keys) 31 :=
    eventLoggedAt_of_at? (at?_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dsimp only [r3aTrace]; dy_le))
      (by dsimp only [r3aTr3, aliceTr, aliceTrOpt]; dy_at [r3aTr2_len]))
  cases ev_unique h31 h; rfl

/-! ## One-time-prekey re-encoding trace `r3bTrace` -/

abbrev opkVar : Bytes := X25519.x25519TorsionVariant (dhPk opkB) 1 0

@[expose] def r3bTr1 : ExecTrace := t4Opk.append (NetE opkVar)
@[expose] def r3bBh : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := some 26 }
@[expose] def r3bTr2 : ExecTrace :=
  aliceTrOpk r3bTr1 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkVar

abbrev r3b_out : AliceHandshakeOut := aliceOutOpk r3bTr1 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkVar
abbrev r3b_keys : HandshakeKeys := r3b_out.keys
abbrev r3b_dhsA : Bytes := rnd 29 32
@[expose] def r3b_stA0 : TRState := aliceSt "bob" r3b_out r3b_dhsA

abbrev r3b_m0 : Bytes := rnd 36 32
abbrev r3b_coins0 : Bytes := rnd 37 32
@[expose] def r3b_key0 : Bytes := (Spqr.spqrSend r3b_stA0.spqr r3b_coins0).2.1
@[expose] def r3b_pqm0 : Bytes := (Spqr.spqrSend r3b_stA0.spqr r3b_coins0).2.2
@[expose] def r3bTr3 : ExecTrace := encTr r3bTr2 "alice" 35 r3b_stA0 r3b_key0

def r3b_mh : PreKeyMsgHandles := { ek := 30, ct := 31, msg := 42 }
abbrev r3b_dhsB1 : Bytes := rnd 43 32
def r3b_stB00 : TRState :=
  bobSt0 "alice" ikB spkB (dhPk ikA) r3b_keys (encSig r3b_stA0 r3b_coins0 r3b_key0 r3b_m0)
@[expose] def r3b_stB0' : TRState := (ratchetState r3b_stB00 (dhPk r3b_dhsA) r3b_dhsB1).1
def r3b_cB : RecvChain := (ratchetState r3b_stB00 (dhPk r3b_dhsA) r3b_dhsB1).2
def r3b_cB' : RecvChain := { r3b_cB with chainKey := (kdfCk r3b_cB.chainKey).1, index := 1 }
@[expose] def r3b_seedB0 : Bytes := (kdfCk r3b_cB.chainKey).2
@[expose] def r3b_stB1 : TRState :=
  { r3b_stB0' with
    recv := [r3b_cB'], spqr := recvSt (Spqr.spqrInit r3b_keys.pqr spqrB2A) r3b_pqm0 }

@[expose] def r3bTrace : ExecTrace :=
  let tr1 := ((r3bTr3.append (RndE 32)).append (NetE r3b_key0)).append (EvP (.OPKUsed "bob" (dhPk opkB)))
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) r3b_out.ek r3b_out.ct r3b_keys))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk r3b_dhsA) (dhPk r3b_dhsB1)))).append
      (EvT (.HonestDH (r3b_stB0'.sessionInfo "bob") r3b_dhsB1 0))).append
      (EvC (.HandshakeSession (r3b_stB0'.sessionInfo "bob") 46))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk r3b_dhsA) 0 r3b_m0))).append
    (EvT (.MessageKey (r3b_stB0'.sessionInfo "bob") .receiver r3b_seedB0
      r3b_key0 0 2 52))).append
    (StT "bob" r3b_stB1)

private theorem r3bTr1_len : r3bTr1.length = 27 := by simp only [r3bTr1, dylean_trace_simps, t4Opk_length]
private theorem r3bTr2_len : r3bTr2.length = 36 := by simp only [r3bTr2, aliceTrOpk, aliceTrOpt, dylean_trace_simps, r3bTr1_len]
private theorem r3bTr3_len : r3bTr3.length = 43 := by simp only [r3bTr3, encTr, dylean_trace_simps, r3bTr2_len]

theorem r3b_aliceAgreement_eq :
    aliceAgreement ikA (rnd 27 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some opkVar) (rnd 28 32) =
      aliceAgreement ikA (rnd 27 32) (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) (rnd 28 32) := by
  simp only [aliceAgreement, Option.map, opkVar, agree_variant1_dhPk]

theorem r3b_bobAgreement :
    bobAgreement ikB spkB pqskB (some opkB) (dhPk ikA) r3b_out.ek r3b_out.ct = some r3b_keys := by
  dsimp only [r3b_keys, r3b_out, aliceOutOpk,
    _root_.Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [r3bTr1_len, show (27 : Nat) + 1 = 28 from rfl]; erw [r3b_aliceAgreement_eq]
  exact bobAgreement_honest_opk ikA (rnd 27 32) ikB spkB pqskB opkB (rnd 28 32)

theorem r3b_seedB0_eq : (kdfCk r3b_stA0.cks).2 = r3b_seedB0 := by
  show (kdfCk (createChain r3b_keys.rk (dhPk spkB) r3b_dhsA).2).2 =
    (kdfCk (createChain r3b_keys.rk (dhPk r3b_dhsA) spkB).2).2
  rw [createChain_comm r3b_keys.rk r3b_dhsA spkB]

theorem r3bTrace_reach : r3bTrace.Reachable reachability := by
  obtain ⟨ha1, ha4, hb6, hb9, hs13, hs14, hs15, hp19, hp20, hp21⟩ := t4_facts
  have h4_opk : t4 ≤ t4Opk := by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le
  have hopk_1 : t4Opk ≤ r3bTr1 := Trace.append_le _ _
  have h4_1 : t4 ≤ r3bTr1 := Trace.le_trans _ _ _ h4_opk hopk_1
  have h1_2 : r3bTr1 ≤ r3bTr2 := aliceTrOpt_le _ _ _ _ _ _ _ _
  have h2_3 : r3bTr2 ≤ r3bTr3 := encTr_le _ _ _ _ _
  have hopk_3 : t4Opk ≤ r3bTr3 := Trace.le_trans _ _ _ hopk_1 (Trace.le_trans _ _ _ h1_2 h2_3)
  have h4_3 : t4 ≤ r3bTr3 := Trace.le_trans _ _ _ h4_opk hopk_3
  have hopk24 : t4Opk.at? 24 = some (StP "bob" { kind := .oneTimePrekey, sk := opkB }) := by
    dsimp only [t4Opk, genOneTimePrekeyTr]; rw [show rnd t4.length 32 = opkB by rw [t4_length]]; dy_at [t4_length]
  have hopk25 : t4Opk.at? 25 = some (NetE (dhPk opkB)) := by
    dsimp only [t4Opk, genOneTimePrekeyTr]; rw [show rnd t4.length 32 = opkB by rw [t4_length]]; dy_at [t4_length]
  have r1 : r3bTr1.Reachable reachability :=
    sendAttacker_reach t4Opk_reach (ak_x25519Variant1 (ak_net (i := 25) hopk25))
  have r2 : r3bTr2.Reachable reachability := reach_of_runs
    (Runs.aliceStartOpk (idH := 4) (regB := 6) (oi := 26) (h := r3bBh) (honest := true)
      (at?_mono h4_1 ha4) (at?_mono h4_1 hb6) (at?_mono h4_1 hs14) (at?_mono h4_1 hs15)
      (at?_mono h4_1 hp20) (at?_mono h4_1 hp21) (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _)
      rfl (at?_append_at t4Opk _ t4Opk_length) (x25519LowOrder_dhPk spkB) (x25519LowOrder_some_variant1_dhPk opkB))
    (aliceStart_reachable r1)
  have h35 : r3bTr2.at? 35 = some (StT "alice" r3b_stA0) := by
    dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt, r3b_stA0, r3b_dhsA]
    rw [show rnd (r3bTr1.length + 2) 32 = rnd 29 32 by rw [r3bTr1_len]]; dy_at [r3bTr1_len]
  have r3 : r3bTr3.Reachable reachability := reach_of_runs
    (Runs.messageEncrypt (tr := r3bTr2) (stH := 35) (pqH := 38) (st := r3b_stA0) (pq := r3b_key0)
      h35 (by decide) (encTr_pq_pre r3bTr2 r3b_stA0 r3b_key0 (by rw [r3bTr2_len]; rfl) (by rw [r3bTr2_len])))
    (messageEncrypt_reachable r2 (by
      dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt]
      exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, r3bTr1_len])))
  have hset : setRecvChain r3b_stB0'.recv r3b_cB' = [r3b_cB'] := by
    simp [setRecvChain, r3b_stB0', ratchetState, r3b_cB', r3b_cB, r3b_stB00, bobSt0, maxReceiverChains]
  have hrecv : Spqr.spqrRecv r3b_stB0'.spqr r3b_pqm0 1 =
      some (recvSt (Spqr.spqrInit r3b_keys.pqr spqrB2A) r3b_pqm0, r3b_key0) :=
    spqrRecv_init_agree r3b_keys.pqr r3b_coins0 r3b_pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _)
  have hcan : isCanonicalKey r3b_out.ek = true := isCanonicalKey_dhPk _
  have hopkUnused :
      (!PQXDH.opkUsedB ((r3bTr3.append (RndE 32)).append (NetE r3b_key0)) "bob" (dhPk opkB)) = true := by
    simp only [Bool.not_eq_true']; refine someEventB_of_evIdxOf_nil ?_
    dsimp only [r3bTr3, r3bTr2, aliceTrOpk, r3bTr1, t4Opk, genOneTimePrekeyTr]
    dy_ev_peel; rw [evIdxOf_encTr_pq, evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
    dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hmsg : r3bTr3.at? 42 = some (NetE (encMsg r3b_stA0 r3b_coins0 r3b_key0 r3b_m0)) :=
    encTr_msg_at r3bTr2 "alice" 35 r3b_stA0 r3b_coins0 r3b_key0 r3b_m0 (by rw [r3bTr2_len]) (by rw [r3bTr2_len]) (by rw [r3bTr2_len])
  have hpq : ((r3bTr3.append (RndE 32)).append (NetE r3b_key0)).at? 38 = some (NetE r3b_key0) :=
    at?_mono (by dy_le) (encTr_pq_at r3bTr2 "alice" 35 r3b_stA0 r3b_key0 r3b_key0 (by rw [r3bTr2_len]; rfl) (by rw [r3bTr2_len]))
  refine reach_of_runs (runs_cast (Runs.bobStartOpk (kh := khOpk) (mh := r3b_mh) (keys := r3b_keys)
      (msg := encSig r3b_stA0 r3b_coins0 r3b_key0 r3b_m0)
      (t := encMsg r3b_stA0 r3b_coins0 r3b_key0 r3b_m0)
      (st' := r3b_stB0') (c := r3b_cB) (c' := r3b_cB') (seed := r3b_seedB0) (pq := r3b_key0) (m := r3b_m0)
      (at?_mono h4_3 hb9) (at?_mono h4_3 hs13) (at?_mono h4_3 hp19) rfl (at?_mono hopk_3 hopk24)
      (at?_mono h4_3 ha1)
      (at?_mono h2_3 (by dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt, r3b_mh]; dy_at [r3bTr1_len]))
      (at?_mono h2_3 (by dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt, r3b_mh]; dy_at [r3bTr1_len]))
      hcan r3b_bobAgreement hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk r3b_dhsA)
      (by rw [r3bTr3_len]; rfl) rfl hrecv hpq
      (mac_ok r3b_seedB0_eq rfl rfl) (dec_ok r3b_seedB0_eq) hopkUnused (stOut := r3b_stB1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; try simp only [dylean_trace_simps, r3bTr3_len])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [r3bTrace]; simp only [dylean_trace_simps, r3bTr3_len]; rfl))
    (bobStart_reachable r3)

theorem r3bTrace_bobDone : r3bTrace.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB)
        (some (dhPk opkB)) r3b_out.ek r3b_out.ct r3b_keys) 46 :=
  eventLoggedAt_of_at? (by dsimp only [r3bTrace]; dy_at [r3bTr3_len])

private theorem evIdx_r3bTrace (p : PQXDHEvent → Bool) (hopk : ∀ b k, p (.OPKUsed b k) = false)
    (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone "bob" "alice" ikB' ikA' spk' pq' opk' ek' ct' ks') = false) :
    evIdx r3bTrace p = evIdx r3bTr2 p := by
  dsimp only [evIdx, r3bTrace, r3bTr3]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hopk _ _)]
  dy_ev_peel; exact evIdxOf_encTr_pq _ _ _ _ _ _

theorem r3bTrace_compromise_indices : evIdx r3bTrace isCompromise = [] := by
  rw [evIdx_r3bTrace _ (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, r3bTr2, aliceTrOpk, r3bTr1, t4Opk, genOneTimePrekeyTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem r3bTrace_aliceDone_indices : evIdx r3bTrace isAliceDoneAny = [32] := by
  rw [evIdx_r3bTrace _ (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [r3bTr2, aliceTrOpk]
  rw [evIdx_aliceTrOpt_true _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl), r3bTr1_len]
  dsimp only [evIdx, r3bTr1, t4Opk, genOneTimePrekeyTr]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isAliceDoneAny = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

theorem r3bTrace_aliceDone_opk_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat} (h : r3bTrace.EventLoggedAt
      (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    opk' = some opkVar := by
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [r3bTrace_aliceDone_indices, List.mem_singleton] at hm; subst hm
  have h32 : r3bTrace.EventLoggedAt
      (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB)
        (some opkVar) r3b_out.ek r3b_out.ct r3b_keys) 32 :=
    eventLoggedAt_of_at? (at?_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dsimp only [r3bTrace]; dy_le))
      (by dsimp only [r3bTr2, aliceTrOpk, aliceTrOpt]; dy_at [r3bTr1_len]))
  cases ev_unique h32 h; rfl

/-! ## Event-absence lemmas on compromise traces -/

theorem no_thm8Agreement_of_no_aliceDone {tr : ExecTrace} (hidx : evIdx tr isAliceDoneAny = [])
    {a : Participant} {spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    ¬ PQXDH.ResponderSessionAgreement a spk pqpk opk i tr := by
  rintro ⟨b', ikA', ikB', spk', opk', ek', ct', keys', j, hEv, _⟩
  exact not_logged hidx (p := isAliceDoneAny) rfl ⟨j, hEv⟩

theorem trIKA_no_aliceDone : evIdx trIKA isAliceDoneAny = [] := by
  dsimp only [evIdx, trIKA, trIKA_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trSPKB_no_aliceDone : evIdx trSPKB isAliceDoneAny = [] := by
  dsimp only [evIdx, trSPKB, trSPKB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trBrokenDHB_no_aliceDone : evIdx trBrokenDHB isAliceDoneAny = [] := by
  dsimp only [evIdx, trBrokenDHB, trBrokenDHB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trIKA_no_thm8Agreement (a : Participant) (spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) :
    ¬ PQXDH.ResponderSessionAgreement a spk pqpk opk i trIKA :=
  no_thm8Agreement_of_no_aliceDone trIKA_no_aliceDone

theorem trSPKB_no_thm8Agreement (a : Participant) (spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) :
    ¬ PQXDH.ResponderSessionAgreement a spk pqpk opk i trSPKB :=
  no_thm8Agreement_of_no_aliceDone trSPKB_no_aliceDone

theorem trBrokenDHB_no_thm8Agreement (a : Participant) (spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) :
    ¬ PQXDH.ResponderSessionAgreement a spk pqpk opk i trBrokenDHB :=
  no_thm8Agreement_of_no_aliceDone trBrokenDHB_no_aliceDone

theorem trIKA_no_compSPK : evIdx trIKA isCompSPK = [] := by
  dsimp only [evIdx, trIKA, trIKA_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trIKA_no_brokenDH : evIdx trIKA isBrokenDH = [] := by
  dsimp only [evIdx, trIKA, trIKA_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trSPKB_no_compIK : evIdx trSPKB isCompIK = [] := by
  dsimp only [evIdx, trSPKB, trSPKB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trSPKB_no_brokenDH : evIdx trSPKB isBrokenDH = [] := by
  dsimp only [evIdx, trSPKB, trSPKB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trBrokenDHB_no_compIK : evIdx trBrokenDHB isCompIK = [] := by
  dsimp only [evIdx, trBrokenDHB, trBrokenDHB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trBrokenDHB_no_compSPK : evIdx trBrokenDHB isCompSPK = [] := by
  dsimp only [evIdx, trBrokenDHB, trBrokenDHB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Case-indexed form of `PQXDH.HandshakeAuthWasCompromised` indexed by `Fin 3`. -/
@[expose] def Thm8Case (b a : Participant) (ikA spk : Bytes) (i : Nat) (tr : ExecTrace) : Fin 3 → Prop
  | 0 => PQXDH.LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr
  | 1 => PQXDH.LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr
  | 2 => PQXDH.LoggedBefore PQXDHEvent.BrokenDH i tr

theorem handshakeAuthWasCompromised_iff_exists_thm8Case
    (b a : Participant) (ikA spk : Bytes) (i : Nat) (tr : ExecTrace) :
    PQXDH.HandshakeAuthWasCompromised b a ikA spk i tr ↔ ∃ k : Fin 3, Thm8Case b a ikA spk i tr k :=
  ⟨fun | .inl h => ⟨0, h⟩ | .inr (.inl h) => ⟨1, h⟩ | .inr (.inr h) => ⟨2, h⟩,
   fun | ⟨0, h⟩ => .inl h | ⟨1, h⟩ => .inr (.inl h) | ⟨2, h⟩ => .inr (.inr h)⟩

theorem trIKA_not_other_thm8Case (k : Fin 3) (hk : k ≠ 0) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trIKA k :=
  match k with
  | 0 => absurd rfl hk
  | 1 => not_loggedBefore_of_none trIKA_no_compSPK rfl
  | 2 => not_loggedBefore_of_none trIKA_no_brokenDH rfl

theorem trSPKB_not_other_thm8Case (k : Fin 3) (hk : k ≠ 1) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trSPKB k :=
  match k with
  | 0 => not_loggedBefore_of_none trSPKB_no_compIK rfl
  | 1 => absurd rfl hk
  | 2 => not_loggedBefore_of_none trSPKB_no_brokenDH rfl

theorem trBrokenDHB_not_other_thm8Case (k : Fin 3) (hk : k ≠ 2) :
    ¬ Thm8Case "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trBrokenDHB k :=
  match k with
  | 0 => not_loggedBefore_of_none trBrokenDHB_no_compIK rfl
  | 1 => not_loggedBefore_of_none trBrokenDHB_no_compSPK rfl
  | 2 => absurd rfl hk

private theorem evIdx_trAlias (p : PQXDHEvent → Bool) (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone "bob" "alice" ikB' ikA' spk' pq' opk' ek' ct' ks') = false) :
    evIdx trAlias p = evIdx trAlias3 p := by
  dsimp only [evIdx, trAlias, trAlias4]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel; exact evIdxOf_encTr_pq _ _ _ _ _ _

theorem trAlias_no_compIKA : evIdx trAlias (isCompIkOf "alice") = [] := by
  rw [evIdx_trAlias _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, trAlias3, aliceTr, trAlias2, regCorruptTr, trAlias1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trAlias_no_compSPK : evIdx trAlias isCompSPK = [] := by
  rw [evIdx_trAlias _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, trAlias3, aliceTr, trAlias2, regCorruptTr, trAlias1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trAlias_no_brokenDH : evIdx trAlias isBrokenDH = [] := by
  rw [evIdx_trAlias _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, trAlias3, aliceTr, trAlias2, regCorruptTr, trAlias1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trAlias_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 44 trAlias := by
  rintro (hk | hk | hk)
  · exact not_loggedBefore_of_none trAlias_no_compIKA (by simp [isCompIkOf]) hk
  · exact not_loggedBefore_of_none trAlias_no_compSPK rfl hk
  · exact not_loggedBefore_of_none trAlias_no_brokenDH rfl hk

theorem r3aTrace_no_compIKA : evIdx r3aTrace (isCompIkOf "alice") = [] := by
  rw [evIdx_r3aTrace _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, r3aTr3, aliceTr, r3aTr2, r3aTr1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem r3aTrace_no_compSPK : evIdx r3aTrace isCompSPK = [] := by
  rw [evIdx_r3aTrace _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, r3aTr3, aliceTr, r3aTr2, r3aTr1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem r3aTrace_no_brokenDH : evIdx r3aTrace isBrokenDH = [] := by
  rw [evIdx_r3aTrace _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [evIdx, r3aTr3, aliceTr, r3aTr2, r3aTr1, compIkTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]; dy_ev_peel
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem r3aTrace_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 44 r3aTrace := by
  rintro (hk | hk | hk)
  · exact not_loggedBefore_of_none r3aTrace_no_compIKA (by simp [isCompIkOf]) hk
  · exact not_loggedBefore_of_none r3aTrace_no_compSPK rfl hk
  · exact not_loggedBefore_of_none r3aTrace_no_brokenDH rfl hk

theorem r3bTrace_no_thm8Excuse :
    ¬ PQXDH.HandshakeAuthWasCompromised "bob" "alice" (dhPk ikA) (dhPk spkB) 46 r3bTrace := by
  rintro (hk | hk | hk) <;> exact not_loggedBefore_of_none r3bTrace_compromise_indices rfl hk

private theorem evIdx_t8 (p : PQXDHEvent → Bool) (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone "bob" "alice" ikB' ikA' spk' pq' opk' ek' ct' ks') = false) :
    evIdx t8 p = evIdx t5 p := by
  dsimp only [evIdx, t8, t7, t6]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel
  rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]

theorem t8_no_thm8Case (k : Fin 3) :
    ¬ Thm8Case "bob" "alice" (dhPk ikA) (dhPk spkB) 47 t8 k := by
  have hnc : evIdx t8 isCompromise = [] := by
    rw [evIdx_t8 _ (fun _ _ _ _ _ _ _ _ => rfl)]
    dsimp only [evIdx, t5, aliceTr]
    rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
    exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  match k with
  | 0 | 1 | 2 => exact not_loggedBefore_of_none hnc rfl

theorem t8_aliceDone_indices : evIdx t8 isAliceDoneAny = [27] := by
  rw [evIdx_t8 _ (fun _ _ _ _ _ _ _ _ => rfl)]
  dsimp only [t5, aliceTr]
  rw [evIdx_aliceTrOpt_true _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl), t4_length,
    evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl), List.nil_append]

theorem t8_aliceDone_idx_eq {a b' : Participant} {ikA' ikB' spk' pqpk' : Bytes}
    {opk' : Option Bytes} {ek' ct' : Bytes} {keys' : HandshakeKeys} {j : Nat} (h : t8.EventLoggedAt
      (PQXDHEvent.AliceDone a b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') j) :
    j = 27 := by
  have hm := mem_evIdx h (p := isAliceDoneAny) rfl
  rw [t8_aliceDone_indices, List.mem_singleton] at hm; exact hm

theorem not_loggedBefore_gap_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {i k gap : Nat} (hidx : evIdx tr p = [k]) (hp : p e = true)
    (hik : i ≤ k + gap) : ∀ j, tr.EventLoggedAt e j → ¬ (j + gap < i) := by
  intro j hj hlt
  have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces
