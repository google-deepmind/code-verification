/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Network
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDataReal
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefsReal

/-!
# Real-Primitive Certified DAG Walk, Representation Membership, and Collision-Freedom (`MemoCheck.lean`)

Proves for `m = 2` (`ev 2`) and `m = 5` (`ev 5`) under any `keepOpkCompFitsRealPinned iw r`
(`RealPrimsMatch iw.1`) and `RealSpqrMatch S`:
1. `cleanPreKeyRep_2_mem` and `cleanPreKeyRep_5_mem` (`cleanPreKeyRep cls m ∈ preKeyRepresentationsOn ...`).
2. `not_bobStartCollides_2` / `not_bobStartCollidesC2_2` and
   `not_bobStartCollides_5` / `not_bobStartCollidesC2_5`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Trace ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH
  (PQXDHState serializedIk agree pqxdhIkm pqxdhKdf pqxdhLabel discontinuity)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain lit litByte createChain kdfRk kdfCk
   trMsgKeys computeMac trHonestWireMsg messageVersion spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   PreKeyFields PreKeyRep TrialCtx randTerm litOf gamma gamma'
   secretBytes runTrace stepView
   gRandom node concretizeRandom
   nextBundleIds RunRejected RunMatches MatchesEventsAt Explains
   preKeyRepresentationsOn honestSaltsOf storedStates storedSecrets
   principalTerms plaintextTerms prefixTerms bobTrials trialTerms
   MacTagForgeryOrCollision BobSessionStartCollidesOrImplicitRejectsOn)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_random)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig encSt parse_encMsg recvSt createChain_comm NetE)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk cB'Opk t4Opk t5Opk t4Opk_length t5Opk_length t7Opk_length)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (serialize_local_pqxdh_eq_bridge slowString_serialize_eq slowNat_serialize_succ
   slowNat_serialize_zero concatPrefixes_cons concatPrefixes_nil
   alice_utf8_sizes bob_utf8_sizes spqrHeaded_computeMac_bridge)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup
  (keepOpkCompFitsRealPinned pubBytes_real_aliceId)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (RealSpqrMatch gamma_spqrChainKey_real_ko)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 trace_eq_evs ev ev_not_rejected ev1_to_ev2 ev4_to_ev5
   ev0Coins_eq ev1In_eq ev1Coins_eq ev2Coins_eq ev3Coins_eq ev4In_eq ev4Coins_eq
   ev0KyberEnt_eq ev3KyberEnt_eq p2 p5 parse_ev2 parse_ev5
   aliceBobAddrBytes serializeAddresses_alice_bob_eq)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens append_len le_append_of_le at?_mono at?_append_at
   setupTrace_eq_t4Opk setupPublic_eqs
   s0Clean s1Clean s2Clean s3Clean s4Clean ssClean
   pt0Clean coins0Clean key0Clean pqm0Clean stA1Clean m0Clean trClean2
   stB1Clean trClean3 o2Clean keys2Clean dhsA2Clean stA2_0Clean trClean4
   pt1Clean coins1Clean key1Opk key1Clean pqm1Clean stA2_1Clean m1Clean trClean5
   key0Clean_eq key1Clean_eq trClean3_length trClean4_length
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok
   runTrace_ssClean_eqs honestSaltsOf_2 honestSaltsOf_5
   storedStatesClean2 storedStatesClean5 storedStates_2 storedStates_5
   storedSecretsOpk storedSecrets_2 storedSecrets_5
   cleanPreKeyRep bobCtx2 bobCtx5 bobTrials_2 bobTrials_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean stepView_s1 stepView_s4 sendTerms_visClean_2 sendTerms_visClean_5
   plaintextTerms_visClean_2 plaintextTerms_visClean_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit gClean
   gClean_sigma_lt26 gClean_sigma_26 gClean_sigma_27 gClean_sigma_28
   gClean_sigma_35 gClean_sigma_36 gClean_sigma_42
   gClean_sigma_52 gClean_sigma_53 gClean_sigma_54
   gClean_sigma_61 gClean_sigma_62 gClean_addr
   not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs (DagOp randTerm_eq_dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
  (SafeMemoR TermAtR SafeMemo2R
   spqrSend_shapesR encMsg_pins_pqMsg_of_ct
   safeMemoR_lit_short safeMemoR_plaintext safeMemoR_toSafeMemo2R
   termAtR_lit termAtR_rand termAtR_concat
   termAtR_dhPk termAtR_dh termAtR_kdf termAtR_symEncPt termAtR_trWire
   termAtR_kemEncap termAtR_of_opaque
   safeMemoR_kemPk safeMemoR_spqrInit safeMemoR_recvSt safeMemoR_spqrSend
   termAtR_computeMac termAtR_trMsgKeys safeMemoR_trialTerms
   safeMemo2R_trState_of_dr not_memoCollisionOn_of_safeMemo2R)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal
  (dagBytesReal dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100)

attribute [local irreducible] WitnessParse.ev

public abbrev BobSessionStartCollidesOrImplicitRejectsOnC2 :=
  BobSessionStartCollidesOrImplicitRejectsOn

/-! ## 1. Extracting `gamma` of `m0Clean` / `m1Clean` -/

private theorem matchesEventsAt_cons_party {interp : ExternInterpretation}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {u : Step} {us : List Step}
    {e : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hcls : u.cls = .party) (hnrej : ¬ RunRejected e)
    (hm : MatchesEventsAt interp r S g initIds tr (u :: us) (.run e :: evs) vis) :
    ∃ v vs, vis = v ++ vs ∧
      RunMatches interp r S g tr u e v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds e) (u.next tr) us evs vs := by
  generalize hss : (u :: us) = ss_all at hm
  generalize hevs : (CliEvent.run e :: evs) = evs_all at hm
  cases hm with
  | nil _ | env _ _ _ => cases hevs
  | run0 _ hrej _ =>
    injection hevs with he1 _; injection he1 with he_eq; subst he_eq; exact absurd hrej hnrej
  | @run1 _ _ pre s ss ev' evs' v vs hinv hrm hrest =>
    injection hevs with he1 he2; injection he1 with he_eq; subst he_eq he2
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hss
      obtain ⟨rfl, rfl⟩ := hss; exact ⟨v, vs, rfl, hrm, hrest⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hss
      obtain ⟨rfl, _⟩ := hss
      exact absurd (hcls.symm.trans (hinv u List.mem_cons_self)) (by decide)

private theorem getLast?_append_singleton {α : Type} :
    ∀ (l : List α) (x : α), (l ++ [x]).getLast? = some x
  | [], _ | [_], _ => rfl
  | _ :: b :: rest, x => getLast?_append_singleton (b :: rest) x

private theorem gamma_send_of_runMatches {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {evS evR : RunEvent} {v : List VisEntry}
    {initIds : Option BundlePreKeyIds} {ek ct msg : Bytes} {p : PreKeyFields}
    {pre : List VisEntry}
    (hrm : RunMatches interp r S g tr s evS v initIds)
    (hsv : stepView s tr true = pre ++ [⟨.send, [ek, ct, msg], .preKeySend, none⟩])
    (hwrap : DY.Libsignal.Composed.Refinement.runWrapped evS = true)
    (heq : evS.exit = some (0, evR.input))
    (hcmd : ∃ peer, evS.cmd = .send peer)
    (hlen : evR.input.length < 2 ^ 63)
    (hp : DY.Libsignal.Composed.Refinement.parsePreKeyWire evR.input = some p) :
    gamma interp S g msg = p.message := by
  obtain ⟨_, _, _, _, _, _, hv_eq, inp, drs, outs, hv_split, _, _, houts, _, _⟩ := hrm
  obtain ⟨peer, hcmd⟩ := hcmd
  rw [hwrap, hsv] at hv_eq
  unfold DY.Libsignal.Composed.Refinement.OutputsMatch at houts
  rw [heq, hcmd] at houts
  obtain ⟨w_out, hw_outs, hmatch⟩ := houts
  have hlast : v.getLast? = some w_out := by
    rw [hv_split, hw_outs, ← List.cons_append]; exact getLast?_append_singleton _ _
  rw [hv_eq, getLast?_append_singleton] at hlast
  have hw_eq := Option.some.inj hlast
  rw [← hw_eq] at hmatch
  obtain ⟨_, _, _, _, _, hm_eq⟩ := hmatch
  exact (parsePreKeyWire_preKeyWire_inv hm_eq hlen hp).2.2.2.symm

private theorem m0Clean_eq_of_explains_2 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2)
      (visClean r cls 2) (trace0.take 2)) :
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message := by
  have hf := r_facts_of_fit hfit
  have hm := hex.2.2.2; rw [trace_eq_evs] at hm
  dsimp only [List.take, DY.Libsignal.Composed.Refinement.MatchesEvents,
    ssClean, CleanTrace.cleanCallSteps] at hm
  rw [setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq] at hm
  obtain ⟨_, _, _, _, hm1⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 0 (by decide)) hm
  rw [s0_next_ok.1] at hm1
  obtain ⟨_, _, _, hrm1, _⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 1 (by decide)) hm1
  exact gamma_send_of_runMatches hrm1
    (by rw [stepView_s1, ← List.cons_append])
    (by unfold DY.Libsignal.Composed.Refinement.runWrapped; rw [WitnessParse.ev1_facts.2.1, ev1_to_ev2, WitnessParse.ev2In_eq]; decide +kernel)
    ev1_to_ev2 ⟨_, WitnessParse.ev1_facts.2.1⟩ (by rw [WitnessParse.ev2In_eq]; decide) parse_ev2

private theorem m0_and_m1_eq_of_explains_5 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5)
      (visClean r cls 5) (trace0.take 5)) :
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message ∧
    gamma iw.1 S (gClean r cls) (m1Clean cls) = p5.message := by
  have hf := r_facts_of_fit hfit
  have hm := hex.2.2.2; rw [trace_eq_evs] at hm
  dsimp only [List.take, DY.Libsignal.Composed.Refinement.MatchesEvents,
    ssClean, CleanTrace.cleanCallSteps] at hm
  rw [setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq] at hm
  obtain ⟨_, _, _, _, hm1⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 0 (by decide)) hm
  rw [s0_next_ok.1] at hm1
  obtain ⟨_, _, _, hrm1, hm2⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 1 (by decide)) hm1
  rw [(s1_next_ok cls).1] at hm2
  obtain ⟨_, _, _, _, hm3⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 2 (by decide)) hm2
  rw [(s2_next_ok cls).1] at hm3
  obtain ⟨_, _, _, _, hm4⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 3 (by decide)) hm3
  rw [(s3_next_ok cls).1] at hm4
  obtain ⟨_, _, _, hrm4, _⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 4 (by decide)) hm4
  exact ⟨gamma_send_of_runMatches hrm1
      (by rw [stepView_s1, ← List.cons_append])
      (by unfold DY.Libsignal.Composed.Refinement.runWrapped; rw [WitnessParse.ev1_facts.2.1, ev1_to_ev2, WitnessParse.ev2In_eq]; decide +kernel)
      ev1_to_ev2 ⟨_, WitnessParse.ev1_facts.2.1⟩ (by rw [WitnessParse.ev2In_eq]; decide) parse_ev2,
    gamma_send_of_runMatches hrm4
      (by rw [stepView_s4, ← List.cons_append])
      (by unfold DY.Libsignal.Composed.Refinement.runWrapped; rw [WitnessParse.ev4_facts.2.1, ev4_to_ev5, WitnessParse.ev5In_eq]; decide +kernel)
      ev4_to_ev5 ⟨_, WitnessParse.ev4_facts.2.1⟩ (by rw [WitnessParse.ev5In_eq]; decide) parse_ev5⟩

/-! ## 2. Concise `TermAtR` Helpers -/

private theorem TermAtR.gamma_eq {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {b : Bytes} {id : Nat} (h : TermAtR interp dagSize dagOp dagBytesReal S g pts b id) :
    gamma interp S g b = dagBytesReal id := h.2.1

private theorem termAtR_strLit {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {s : String} {id : Nat} (hid : id < dagSize)
    (hop : dagOp id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode)) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtR_lit dag_real_nodes_ok hid (by rw [hs]; exact hop)

private theorem termAtR_dh_r {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hid : id < dagSize) (hs1_lt : s1 < dagSize) (hs2_lt : s2 < dagSize)
    (hd : dagOp id = .dh pk1 s2) (hpk1 : dagOp pk1 = .dhPk s1) (hpk2 : dagOp pk2 = .dhPk s2)
    (hr1 : dagOp s1 = .rand ts1 32) (hr2 : dagOp s2 = .rand ts2 32)
    (hs1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (rnd ts1 32) s1)
    (hp1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts1 32)) pk1)
    (hs2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (rnd ts2 32) s2)
    (hp2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) id :=
  termAtR_dh hReal dag_real_nodes_ok hid hd hpk1 hpk2
    (randTerm_eq_dagShape dag_nodes_ok hs1_lt hr1)
    (randTerm_eq_dagShape dag_nodes_ok hs2_lt hr2) hs1 hp1 hs2 hp2

private theorem safeMemoR_rand_zero {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    (ts : Nat) : SafeMemoR interp dagSize dagOp dagBytesReal S g pts (rnd ts 0) := by
  have hg := ms_pack_random interp S g ⟨ts, 0⟩
  change gamma' interp S g (rnd ts 0) = _ at hg
  intro x hx; rw [hg] at hx; dsimp only [gRandom, concretizeRandom, node] at hx
  simp only [↓reduceIte] at hx; cases hx

private theorem safeMemoR_spqrA2B {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts spqrA2B :=
  safeMemoR_lit_short (ba := ⟨#[DY.Spqr.Direction.a2b.toByte]⟩) (by decide)

private theorem safeMemoR_spqrB2A {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts spqrB2A :=
  safeMemoR_lit_short (ba := ⟨#[DY.Spqr.Direction.b2a.toByte]⟩) (by decide)

private theorem norm_dhPk (a : Bytes) : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
  dsimp only [DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk, DY.DiffieHellman.instCanDHBytes]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

private theorem agree_dhPk (pkSk sk : Bytes) :
    agree (dhPk pkSk) sk = DY.DiffieHellman.dh (dhPk pkSk) sk := by
  unfold agree; rw [norm_dhPk]

private theorem createChain_dhPk (rk pkSk sk : Bytes) :
    createChain rk (dhPk pkSk) sk = kdfRk rk (DY.DiffieHellman.dh (dhPk pkSk) sk) := by
  unfold createChain; rw [agree_dhPk]

private theorem bool_ser_false :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false = [litByte 0] := by
  obtain ⟨ba, _, hba, hser⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head false
  subst hba; exact hser

private theorem bool_ser_true :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true = [litByte 1] := by
  obtain ⟨ba, _, hba, hser⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head true
  subst hba; exact hser

/-! ## 3. Setup Nodes and `storedSecretsOpk` -/

private structure SetupDag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) : Prop where
  b0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 0) id_b0
  b1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 1) id_b1
  b2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 2) id_b2
  b3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 3) id_b3
  b5 : TermAtR interp dagSize dagOp dagBytesReal S g pts (litByte 5) id_b5
  discont : TermAtR interp dagSize dagOp dagBytesReal S g pts discontinuity id_discont
  zeroK : TermAtR interp dagSize dagOp dagBytesReal S g pts zeroKey id_zeroKey
  pqInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 1)) id_pqInfo1
  pqInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 2)) id_pqInfo2
  pqInfo3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat pqxdhLabel (litByte 3)) id_pqInfo3
  wrInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)) id_wrInfo1
  wrInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)) id_wrInfo2
  wmkInfo1 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) id_wmkInfo1
  wmkInfo2 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) id_wmkInfo2
  wmkInfo3 : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) id_wmkInfo3
  ikA : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA id_ikA
  ikB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB id_ikB
  spkB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB id_spkB
  pqskB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB id_pqskB
  opkB : TermAtR interp dagSize dagOp dagBytesReal S g pts _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB id_opkB
  ikAPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_ikAPk
  ikBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB) id_ikBPk
  spkBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB) id_spkBPk
  opkBPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB) id_opkBPk
  ikASer : TermAtR interp dagSize dagOp dagBytesReal S g pts (serializedIk (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA)) id_ikASer
  ikBSer : TermAtR interp dagSize dagOp dagBytesReal S g pts (serializedIk (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB)) id_ikBSer
  pqpkB : TermAtR interp dagSize dagOp dagBytesReal S g pts (kemPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB) id_pqpkB
  dh_spk_ikA : TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.DiffieHellman.dh (dhPk _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB) _root_.Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_dh_spkB_ikA
  secrets_sm : ∀ t ∈ storedSecretsOpk, SafeMemoR interp dagSize dagOp dagBytesReal S g pts t

private theorem termAtR_concat_chain {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {id : Nat} {a b : Bytes} {la rb : Nat} (ha : TermAtR interp dagSize dagOp dagBytesReal S g pts a la) (hb : TermAtR interp dagSize dagOp dagBytesReal S g pts b rb)
    (hid : id < dagSize := by decide) (hop : dagOp id = .concat la rb := by rfl) :
    TermAtR interp dagSize dagOp dagBytesReal S g pts (DY.Concat.concat a b) id :=
  termAtR_concat dag_real_nodes_ok hid hop ha hb

private theorem setupDag_of_fit {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hfit : keepOpkCompFitsRealPinned iw r) (hgsm : DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup iw.1 r S (gClean r cls)) :
    SetupDag iw.1 S (gClean r cls) pts := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit; have hrandAt := setupRandomsAt_of_fit hfit
  have hsec_eq : ∀ {k ts sz id}, ts < 26 → (secretBytes r k = r.fresh ts sz) → secretBytes r k = dagBytes id → (gClean r cls).σ ts sz = dagBytes id :=
    fun hlt h1 h2 => by rw [gClean_sigma_lt26 r cls hlt, ← h1, h2]
  have hs0 := hsec_eq (k := 0) (ts := 0) (sz := 32) (id := id_ikA) (by decide) (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec0_eq]; decide +kernel)
  have hs5 := hsec_eq (k := 1) (ts := 5) (sz := 32) (id := id_ikB) (by decide) (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec1_eq]; decide +kernel)
  have hs10 := hsec_eq (k := 2) (ts := 10) (sz := 32) (id := id_spkB) (by decide) (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec2_eq]; decide +kernel)
  have hs16 := hsec_eq (k := 4) (ts := 16) (sz := 64) (id := id_pqskB) (by decide) (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec4_eq]; decide +kernel)
  have hs22 := hsec_eq (k := 6) (ts := 22) (sz := 32) (id := id_opkB) (by decide) (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec6_eq]; decide +kernel)
  have tb0 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (litByte 0) id_b0 := termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb1 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (litByte 1) id_b1 := termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb2 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (litByte 2) id_b2 := termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb3 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (litByte 3) id_b3 := termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb5 : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (litByte 5) id_b5 := termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tdisc : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts discontinuity id_discont := termAtR_lit dag_real_nodes_ok (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tzK : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts zeroKey id_zeroKey := termAtR_lit dag_real_nodes_ok (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tpql := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") (id := id_pqLabel) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have twrl := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := "WhisperRatchet") (id := id_wrLabel) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have twmkl := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := "WhisperMessageKeys") (id := id_wmkLabel) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have talice := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := "alice") (id := id_alice) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tbob := termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := "bob") (id := id_bob) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tikA : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts ikA id_ikA := termAtR_rand dag_real_nodes_ok (by decide) rfl hs0
  have tikB : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts ikB id_ikB := termAtR_rand dag_real_nodes_ok (by decide) rfl hs5
  have tspkB : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts spkB id_spkB := termAtR_rand dag_real_nodes_ok (by decide) rfl hs10
  have tpqskB : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts pqskB id_pqskB := termAtR_rand dag_real_nodes_ok (by decide) rfl hs16
  have topkB : TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts opkB id_opkB := termAtR_rand dag_real_nodes_ok (by decide) rfl hs22
  have tikAPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_ikAPk) (by decide) rfl tikA
  have tikBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_ikBPk) (by decide) rfl tikB
  have tspkBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_spkBPk) (by decide) rfl tspkB
  have topkBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_opkBPk) (by decide) rfl topkB
  have hpqpk_bs : gamma iw.1 S (gClean r cls) (kemPk pqskB) = dagBytes id_pqpkB :=
    (congrArg (gamma iw.1 S (gClean r cls)) (setupPublic_eqs hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.1.symm).trans
      ((hgsm.2.1 r.pqpkPubTerm (by simp)).trans (hf.pub6_eq.trans (by decide +kernel)))
  have hpqpk_sh : (gamma' iw.1 S (gClean r cls) (kemPk pqskB)).shape = litOf (dagBytes id_pqpkB) := by
    have hg := hpqpk_bs; unfold gamma at hg; unfold gamma' at hg ⊢; dsimp only [DY.PQKem.kemPk, DY.PQKem.instCanPQKemBytes] at hg ⊢
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) (DY.Libsignal.Composed.Refinement.concretizeAll iw.1 S (gClean r cls))] at hg ⊢
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk, DY.Libsignal.Composed.Refinement.opaqueNode, DY.Libsignal.Composed.Refinement.node] at hg ⊢; rw [hg]
  have hbob_sec : ∀ {k sk s0 s1 s2 s3 s4 s5 s6 b0id b1id skid},
      (DY.Libsignal.PQXDH.KeyKind.toBits k = (b0id == id_b1, b1id == id_b1)) →
      TermAtR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts sk skid →
      (b0id = id_b0 ∨ b0id = id_b1) → (b1id = id_b0 ∨ b1id = id_b1) →
      (s0 < dagSize ∧ dagOp s0 = .concat b1id skid) → (s1 < dagSize ∧ dagOp s1 = .concat b0id s0) →
      (s2 < dagSize ∧ dagOp s2 = .concat id_bob s1) → (s3 < dagSize ∧ dagOp s3 = .concat id_b0 s2) →
      (s4 < dagSize ∧ dagOp s4 = .concat id_b1 s3) → (s5 < dagSize ∧ dagOp s5 = .concat id_b1 s4) →
      (s6 < dagSize ∧ dagOp s6 = .concat id_b1 s5) →
      SafeMemoR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts (DY.Comparse.serialize (⟨"bob", { kind := k, sk := sk }⟩ : DY.PersistentLocalState.LocalState PQXDHState)) := by
    intro k sk s0 s1 s2 s3 s4 s5 s6 b0id b1id skid hbits tsk hb0 hb1 h0 h1 h2 h3 h4 h5 h6
    rw [serialize_local_pqxdh_eq_bridge, hbits, slowString_serialize_eq, bob_utf8_sizes.1]
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    · simp only [BEq.rfl, show (id_b0 == id_b1) = false from rfl, slowNat_serialize_succ, slowNat_serialize_zero,
        bool_ser_false, bool_ser_true, List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
      exact (termAtR_concat dag_real_nodes_ok h6.1 h6.2 tb1 (termAtR_concat dag_real_nodes_ok h5.1 h5.2 tb1
        (termAtR_concat dag_real_nodes_ok h4.1 h4.2 tb1 (termAtR_concat dag_real_nodes_ok h3.1 h3.2 tb0
          (termAtR_concat dag_real_nodes_ok h2.1 h2.2 tbob (termAtR_concat dag_real_nodes_ok h1.1 h1.2 (by first | exact tb0 | exact tb1)
            (termAtR_concat dag_real_nodes_ok h0.1 h0.2 (by first | exact tb0 | exact tb1) tsk))))))).2.2.2
  have hsecs : ∀ t ∈ storedSecretsOpk, SafeMemoR iw.1 dagSize dagOp dagBytesReal S (gClean r cls) pts t := fun t ht => by
    simp only [storedSecretsOpk, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]; rw [slowString_serialize_eq, alice_utf8_sizes.1]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true, List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
      exact (termAtR_concat_chain (id := id_sec_ikA) tb1 (termAtR_concat_chain (id := id_sec_ikA_7) tb1 (termAtR_concat_chain (id := id_sec_ikA_6) tb1
        (termAtR_concat_chain (id := id_sec_ikA_5) tb1 (termAtR_concat_chain (id := id_sec_ikA_4) tb1 (termAtR_concat_chain (id := id_sec_ikA_3) tb0
          (termAtR_concat_chain (id := id_sec_ikA_2) talice (termAtR_concat_chain (id := id_sec_ikA_1) tb0 (termAtR_concat_chain (id := id_sec_ikA_0) tb0 tikA))))))))).2.2.2
    · exact hbob_sec (s0 := id_sec_ikB_0) (s1 := id_sec_ikB_1) (s2 := id_sec_ikB_2) (s3 := id_sec_ikB_3) (s4 := id_sec_ikB_4) (s5 := id_sec_ikB_5) (s6 := id_sec_ikB) rfl tikB (Or.inl rfl) (Or.inl rfl) ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    · exact hbob_sec (s0 := id_sec_spkB_0) (s1 := id_sec_spkB_1) (s2 := id_sec_spkB_2) (s3 := id_sec_spkB_3) (s4 := id_sec_spkB_4) (s5 := id_sec_spkB_5) (s6 := id_sec_spkB) rfl tspkB (Or.inl rfl) (Or.inr rfl) ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    · exact hbob_sec (s0 := id_sec_pqskB_0) (s1 := id_sec_pqskB_1) (s2 := id_sec_pqskB_2) (s3 := id_sec_pqskB_3) (s4 := id_sec_pqskB_4) (s5 := id_sec_pqskB_5) (s6 := id_sec_pqskB) rfl tpqskB (Or.inr rfl) (Or.inl rfl) ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
    · exact hbob_sec (s0 := id_sec_opkB_0) (s1 := id_sec_opkB_1) (s2 := id_sec_opkB_2) (s3 := id_sec_opkB_3) (s4 := id_sec_opkB_4) (s5 := id_sec_opkB_5) (s6 := id_sec_opkB) rfl topkB (Or.inr rfl) (Or.inr rfl) ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
  exact ⟨tb0, tb1, tb2, tb3, tb5, tdisc, tzK,
    termAtR_concat_chain (id := id_pqInfo1) tpql tb1, termAtR_concat_chain (id := id_pqInfo2) tpql tb2, termAtR_concat_chain (id := id_pqInfo3) tpql tb3,
    termAtR_concat_chain (id := id_wrInfo1) twrl tb1, termAtR_concat_chain (id := id_wrInfo2) twrl tb2,
    termAtR_concat_chain (id := id_wmkInfo1) twmkl tb1, termAtR_concat_chain (id := id_wmkInfo2) twmkl tb2, termAtR_concat_chain (id := id_wmkInfo3) twmkl tb3,
    tikA, tikB, tspkB, tpqskB, topkB, tikAPk, tikBPk, tspkBPk, topkBPk,
    termAtR_concat_chain (id := id_ikASer) tb5 tikAPk, termAtR_concat_chain (id := id_ikBSer) tb5 tikBPk,
    termAtR_of_opaque dag_real_nodes_ok (id := id_pqpkB) (by decide) rfl hpqpk_bs hpqpk_sh (safeMemoR_kemPk tpqskB.2.2.2),
    termAtR_dh_r hReal (id := id_dh_spkB_ikA) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl tspkB tspkBPk tikA tikAPk, hsecs⟩

/-! ## 4. Unified Session DAG Walk (Session 1 & Session 2) + Bob State -/

private structure SessIds : Type where
  (tsEk tsE tsDhs tsPt tsCoins idEk idE idDhs idEkPk idDhsPk idCt idSs
   idDh2 idDh3 idDh4 idIkm4 idIkm3 idIkm2 idIkm1 idIkm idPrk idRk0 idCRk0 idCk0 idCCk0 idPqr
   idDhRat idRatPrk idStRk idCStRk idStCks idStSid idNck idSeed idCoins32 idCoins64 idSalt idPqm
   idCt0 idWire idMac idWmac : Nat)
  trow : TrialRow

private abbrev sess1Ids : SessIds :=
  { tsEk := 26, tsE := 27, tsDhs := 28, tsPt := 35, tsCoins := 36, idEk := id_s1_ek, idE := id_s1_e, idDhs := id_s1_dhsA,
    idEkPk := id_s1_ekPk, idDhsPk := id_s1_dhsAPk, idCt := id_s1_ct, idSs := id_s1_ss, idDh2 := id_s1_dh2, idDh3 := id_s1_dh3, idDh4 := id_s1_dh4,
    idIkm4 := id_s1_ikm4, idIkm3 := id_s1_ikm3, idIkm2 := id_s1_ikm2, idIkm1 := id_s1_ikm1, idIkm := id_s1_ikm,
    idPrk := id_s1_prk, idRk0 := id_s1_rk0, idCRk0 := id_s1_c_rk0, idCk0 := id_s1_ck0, idCCk0 := id_s1_c_ck0, idPqr := id_s1_pqr,
    idDhRat := id_s1_dh_rat, idRatPrk := id_s1_rat_prk, idStRk := id_s1_st_rk, idCStRk := id_s1_c_st_rk, idStCks := id_s1_st_cks, idStSid := id_s1_st_sid,
    idNck := id_nck0, idSeed := id_seed0, idCoins32 := id_coins0_32, idCoins64 := id_coins0_64, idSalt := id_salt0, idPqm := id_pqm0,
    idCt0 := id_ct0, idWire := id_wire0, idMac := id_m0m_mac, idWmac := id_wmac0, trow := trow2_s0 }

private abbrev sess2Ids : SessIds :=
  { tsEk := 52, tsE := 53, tsDhs := 54, tsPt := 61, tsCoins := 62, idEk := id_s2_ek, idE := id_s2_e, idDhs := id_s2_dhsA,
    idEkPk := id_s2_ekPk, idDhsPk := id_s2_dhsAPk, idCt := id_s2_ct, idSs := id_s2_ss, idDh2 := id_s2_dh2, idDh3 := id_s2_dh3, idDh4 := id_s2_dh4,
    idIkm4 := id_s2_ikm4, idIkm3 := id_s2_ikm3, idIkm2 := id_s2_ikm2, idIkm1 := id_s2_ikm1, idIkm := id_s2_ikm,
    idPrk := id_s2_prk, idRk0 := id_s2_rk0, idCRk0 := id_s2_c_rk0, idCk0 := id_s2_ck0, idCCk0 := id_s2_c_ck0, idPqr := id_s2_pqr,
    idDhRat := id_s2_dh_rat, idRatPrk := id_s2_rat_prk, idStRk := id_s2_st_rk, idCStRk := id_s2_c_st_rk, idStCks := id_s2_st_cks, idStSid := id_s2_st_sid,
    idNck := id_nck1, idSeed := id_seed1, idCoins32 := id_coins1_32, idCoins64 := id_coins1_64, idSalt := id_salt1, idPqm := id_pqm1,
    idCt0 := id_ct1, idWire := id_wire1, idMac := id_m1m_mac, idWmac := id_wmac1, trow := trow5_s1 }

private def sessIdsOk (I : SessIds) (ptBs : HwBytes) : Prop :=
  (I.idEk < dagSize ∧ dagOp I.idEk = .rand I.tsEk 32) ∧ (I.idE < dagSize ∧ dagOp I.idE = .rand I.tsE 32) ∧
  (I.idDhs < dagSize ∧ dagOp I.idDhs = .rand I.tsDhs 32) ∧ (I.idEkPk < dagSize ∧ dagOp I.idEkPk = .dhPk I.idEk) ∧
  (I.idDhsPk < dagSize ∧ dagOp I.idDhsPk = .dhPk I.idDhs) ∧ (I.idCt < dagSize ∧ dagOp I.idCt = .kemEncap id_pqpkB I.idE) ∧
  (I.idSs < dagSize ∧ dagOp I.idSs = .kemSS id_pqpkB I.idE) ∧ (I.idDh2 < dagSize ∧ dagOp I.idDh2 = .dh id_ikBPk I.idEk) ∧
  (I.idDh3 < dagSize ∧ dagOp I.idDh3 = .dh id_spkBPk I.idEk) ∧ (I.idDh4 < dagSize ∧ dagOp I.idDh4 = .dh id_opkBPk I.idEk) ∧
  (I.idIkm4 < dagSize ∧ dagOp I.idIkm4 = .concat I.idDh4 I.idSs) ∧ (I.idIkm3 < dagSize ∧ dagOp I.idIkm3 = .concat I.idDh3 I.idIkm4) ∧
  (I.idIkm2 < dagSize ∧ dagOp I.idIkm2 = .concat I.idDh2 I.idIkm3) ∧ (I.idIkm1 < dagSize ∧ dagOp I.idIkm1 = .concat id_dh_spkB_ikA I.idIkm2) ∧
  (I.idIkm < dagSize ∧ dagOp I.idIkm = .concat id_discont I.idIkm1) ∧ (I.idPrk < dagSize ∧ dagOp I.idPrk = .kdf id_zeroKey I.idIkm) ∧
  (I.idRk0 < dagSize ∧ dagOp I.idRk0 = .kdf I.idPrk id_pqInfo1) ∧ (I.idCRk0 < dagSize ∧ dagOp I.idCRk0 = .concat I.idRk0 id_pqInfo2) ∧
  (I.idCk0 < dagSize ∧ dagOp I.idCk0 = .kdf I.idPrk I.idCRk0) ∧ (I.idCCk0 < dagSize ∧ dagOp I.idCCk0 = .concat I.idCk0 id_pqInfo3) ∧
  (I.idPqr < dagSize ∧ dagOp I.idPqr = .kdf I.idPrk I.idCCk0) ∧ (I.idDhRat < dagSize ∧ dagOp I.idDhRat = .dh id_spkBPk I.idDhs) ∧
  (I.idRatPrk < dagSize ∧ dagOp I.idRatPrk = .kdf I.idRk0 I.idDhRat) ∧ (I.idStRk < dagSize ∧ dagOp I.idStRk = .kdf I.idRatPrk id_wrInfo1) ∧
  (I.idCStRk < dagSize ∧ dagOp I.idCStRk = .concat I.idStRk id_wrInfo2) ∧ (I.idStCks < dagSize ∧ dagOp I.idStCks = .kdf I.idRatPrk I.idCStRk) ∧
  (I.idStSid < dagSize ∧ dagOp I.idStSid = .concat I.idDhsPk I.idRk0) ∧ (I.idNck < dagSize ∧ dagOp I.idNck = .kdf I.idStCks id_b2) ∧
  (I.idSeed < dagSize ∧ dagOp I.idSeed = .kdf I.idStCks id_b1) ∧ (I.idCoins32 < dagSize ∧ dagOp I.idCoins32 = .rand I.tsCoins 32) ∧
  (I.idCoins64 < dagSize ∧ dagOp I.idCoins64 = .rand I.tsCoins 64) ∧ (I.idSalt < dagSize ∧ dagOp I.idSalt = .lit (dagBytesReal I.idSalt)) ∧
  (I.idPqm < dagSize ∧ dagOp I.idPqm = .lit (dagBytesReal I.idPqm)) ∧
  (I.idCt0 < dagSize ∧ dagOp I.idCt0 = .symEncPt I.trow.ck I.trow.iv I.tsPt ptBs ∧ ptBs.length < 8) ∧
  (I.idWire < dagSize ∧ dagOp I.idWire = .trWire messageVersion I.idDhsPk 0 0 I.idCt0 I.idPqm aliceBobAddrBytes) ∧
  (I.idWmac < dagSize ∧ dagOp I.idWmac = .concat I.idWire I.idMac) ∧ TrialRowOk id_ikASer id_ikBSer I.idWire I.trow ∧
  (I.trow.salt = I.idSalt ∧ I.trow.seed = I.idSeed ∧ I.trow.mac = I.idMac) ∧
  (dagBytesReal I.idSalt = dagBytes I.idSalt ∧ dagBytesReal I.idPqm = dagBytes I.idPqm ∧ dagBytesReal I.idDhsPk = dagBytes I.idDhsPk ∧ dagBytesReal I.idCt0 = dagBytes I.idCt0) ∧
  (dagBytes I.idWire = DY.Libsignal.Composed.Refinement.trWireBytes aliceBobAddrBytes DY.TrWire.canonicalVariation
    ⟨messageVersion.toNat, dagBytes I.idDhsPk, 0, 0, dagBytes I.idCt0⟩ (dagBytes I.idPqm) ∧ (dagBytes I.idMac).length = 8 ∧ (dagBytes I.idWire).length < 2048)

private structure SessionDag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes)
    (I : SessIds) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (dhsA : Bytes)
    (stA0 stA1 : TRState) (coins key keyOpk pqm pt m : Bytes) : Prop where
  tdhsA : TermAtR interp dagSize dagOp dagBytesReal S g pts dhsA I.idDhs
  ekPk : TermAtR interp dagSize dagOp dagBytesReal S g pts o.ek I.idEkPk
  dhsAPk : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk dhsA) I.idDhsPk
  ct : TermAtR interp dagSize dagOp dagBytesReal S g pts o.ct I.idCt
  rk0 : TermAtR interp dagSize dagOp dagBytesReal S g pts o.keys.rk I.idRk0
  ck0 : TermAtR interp dagSize dagOp dagBytesReal S g pts o.keys.ck I.idCk0
  pqr : TermAtR interp dagSize dagOp dagBytesReal S g pts o.keys.pqr I.idPqr
  st_rk : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0.rk I.idStRk
  st_cks : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0.cks I.idStCks
  st_sid : TermAtR interp dagSize dagOp dagBytesReal S g pts stA0.sid I.idStSid
  nck : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA0.cks).1 I.idNck
  seed : TermAtR interp dagSize dagOp dagBytesReal S g pts (kdfCk stA0.cks).2 I.idSeed
  salt : TermAtR interp dagSize dagOp dagBytesReal S g pts key I.idSalt
  salt_opk : TermAtR interp dagSize dagOp dagBytesReal S g pts keyOpk I.idSalt
  pqm : TermAtR interp dagSize dagOp dagBytesReal S g pts pqm I.idPqm
  ct0 : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0 coins key pt).ciphertext I.idCt0
  wire : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0 coins key pt).wire I.idWire
  mac : TermAtR interp dagSize dagOp dagBytesReal S g pts (encSig stA0 coins key pt).mac I.idMac
  wmac : TermAtR interp dagSize dagOp dagBytesReal S g pts m I.idWmac
  stA0_sm2 : SafeMemo2R interp dagSize dagOp dagBytesReal S g pts
    (DY.Comparse.serialize ({ participant := "alice", state := stA0 } :
      DY.PersistentLocalState.LocalState TRState))
  stA1_sm2 : SafeMemo2R interp dagSize dagOp dagBytesReal S g pts
    (DY.Comparse.serialize ({ participant := "alice", state := stA1 } :
      DY.PersistentLocalState.LocalState TRState))

private theorem aliceState_sm2 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    (sd : SetupDag interp S g pts) {st : TRState} {ck0 : Bytes}
    (hpart : st.peer = "bob" ∧ st.myIk = serializedIk (dhPk ikA) ∧ st.peerIk = serializedIk (dhPk ikB) ∧
      st.recv = [{ ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 }])
    (hspqr : SafeMemoR interp dagSize dagOp dagBytesReal S g pts st.spqr)
    (hrk : SafeMemoR interp dagSize dagOp dagBytesReal S g pts st.rk)
    (hdhs : SafeMemoR interp dagSize dagOp dagBytesReal S g pts st.dhs)
    (hcks : SafeMemoR interp dagSize dagOp dagBytesReal S g pts st.cks)
    (hsid : SafeMemoR interp dagSize dagOp dagBytesReal S g pts st.sid)
    (hck0 : SafeMemoR interp dagSize dagOp dagBytesReal S g pts ck0) :
    SafeMemo2R interp dagSize dagOp dagBytesReal S g pts
      (DY.Comparse.serialize ({ participant := "alice", state := st } :
        DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨hpeer, hmy, hpeerIk, hrecv⟩ := hpart
  refine safeMemo2R_trState_of_dr (ls₀ := { participant := "alice", state := st })
    (cLast := { ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 })
    rfl rfl (Or.inl rfl) (Or.inr hpeer) hspqr ?_ ?_ (by simp [hrecv]) (Nat.le_refl 1)
  · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hmy]; exact sd.ikASer.2.2.2
    · rw [hpeerIk]; exact sd.ikBSer.2.2.2
    · exact hrk
    · exact hdhs
    · exact hcks
    · exact hsid
  · intro c hc; rw [hrecv, List.mem_singleton] at hc; subst hc
    exact ⟨sd.spkBPk.2.2.2, hck0⟩

private theorem sessionDag_of_m {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S (gClean r cls) pts)
    {I : SessIds} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {dhsA : Bytes}
    {stA0 stA1 : TRState} {cl : Nat} {key keyOpk pqm m : Bytes} {ptBs : HwBytes}
    (hok : sessIdsOk I ptBs)
    (hcl : cl = 0 ∨ cl = 32 ∨ cl = 64)
    (hpt_mem : rnd I.tsPt 32 ∈ pts)
    (hsEk : (gClean r cls).σ I.tsEk 32 = dagBytesReal I.idEk)
    (hsE : (gClean r cls).σ I.tsE 32 = dagBytesReal I.idE)
    (hsDhs : (gClean r cls).σ I.tsDhs 32 = dagBytesReal I.idDhs)
    (hsPt : (gClean r cls).σ I.tsPt 32 = ptBs)
    (hsC32 : (gClean r cls).σ I.tsCoins 32 = dagBytesReal I.idCoins32)
    (hsC64 : (gClean r cls).σ I.tsCoins 64 = dagBytesReal I.idCoins64)
    (hdhs_eq : dhsA = rnd I.tsDhs 32)
    (hek_eq : o.ek = dhPk (rnd I.tsEk 32))
    (hct_eq : o.ct = (kemEncap (kemPk pqskB) (rnd I.tsE 32)).1)
    (hkeys_eq : o.keys = pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (dhPk spkB) ikA) (DY.DiffieHellman.dh (dhPk ikB) (rnd I.tsEk 32))
      (DY.DiffieHellman.dh (dhPk spkB) (rnd I.tsEk 32))
      (some (DY.DiffieHellman.dh (dhPk opkB) (rnd I.tsEk 32)))
      (kemEncap (kemPk pqskB) (rnd I.tsE 32)).2))
    (hstA0_eq : stA0 = Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt "bob" o dhsA)
    (hspk_eq : o.spk = dhPk spkB)
    (hikA_eq : o.ikA = dhPk ikA) (hikB_eq : o.ikB = dhPk ikB)
    (hstA1_eq : stA1 = encSt stA0 (rnd I.tsCoins cl))
    (hkey_def : key = (spqrSend stA0.spqr (rnd I.tsCoins cl)).2.1)
    (hpqm_def : pqm = (spqrSend stA0.spqr (rnd I.tsCoins cl)).2.2)
    (hkey_opk : key = keyOpk)
    (hkey_bs : gamma interp S (gClean r cls) o.keys.pqr = dagBytesReal I.idPqr →
      gamma interp S (gClean r cls) key = dagBytes I.idSalt)
    (hm_def : m = encMsg stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32))
    (hm_eq : gamma interp S (gClean r cls) m = dagBytes I.idWire ++ dagBytes I.idMac) :
    SessionDag interp S (gClean r cls) pts I o dhsA stA0 stA1 (rnd I.tsCoins cl) key keyOpk pqm (rnd I.tsPt 32) m := by
  obtain ⟨hEk, hE, hDhs, hEkPk, hDhsPk, hCt, hSs, hDh2, hDh3, hDh4,
    hIkm4, hIkm3, hIkm2, hIkm1, hIkm, hPrk, hRk0, hCRk0, hCk0, hCCk0, hPqr,
    hDhRat, hRatPrk, hStRk, hCStRk, hStCks, hStSid, hNck, hSeed, hC32, hC64,
    hSalt, hPqm, ⟨hCt0_lt, hCt0_op, hPt_lt8⟩, hWire, hWmac, hTrow,
    ⟨htSalt, htSeed, htMac⟩, ⟨hbSalt, hbPqm, hbDhsPk, hbCt0⟩,
    ⟨hWireBytes, hMac8, hWireLt⟩⟩ := hok
  have tek : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (rnd I.tsEk 32) I.idEk :=
    termAtR_rand dag_real_nodes_ok hEk.1 hEk.2 hsEk
  have te : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (rnd I.tsE 32) I.idE :=
    termAtR_rand dag_real_nodes_ok hE.1 hE.2 hsE
  have tdhsA0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (rnd I.tsDhs 32) I.idDhs :=
    termAtR_rand dag_real_nodes_ok hDhs.1 hDhs.2 hsDhs
  have tdhsA : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts dhsA I.idDhs := hdhs_eq ▸ tdhsA0
  have tekPk0 := termAtR_dhPk hReal dag_real_nodes_ok hEkPk.1 hEkPk.2 tek
  have tekPk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o.ek I.idEkPk := hek_eq ▸ tekPk0
  have tdhsAPk0 := termAtR_dhPk hReal dag_real_nodes_ok hDhsPk.1 hDhsPk.2 tdhsA0
  have tdhsAPk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (dhPk dhsA) I.idDhsPk := hdhs_eq ▸ tdhsAPk0
  have hkem := termAtR_kemEncap hReal dag_real_nodes_ok hCt.1 hCt.2 hSs.1 hSs.2 sd.pqpkB te
  have tct : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o.ct I.idCt := hct_eq ▸ hkem.1
  have tdh2 := termAtR_dh_r hReal hDh2.1 (by decide) hEk.1 hDh2.2 rfl hEkPk.2 rfl hEk.2 sd.ikB sd.ikBPk tek tekPk0
  have tdh3 := termAtR_dh_r hReal hDh3.1 (by decide) hEk.1 hDh3.2 rfl hEkPk.2 rfl hEk.2 sd.spkB sd.spkBPk tek tekPk0
  have tdh4 := termAtR_dh_r hReal hDh4.1 (by decide) hEk.1 hDh4.2 rfl hEkPk.2 rfl hEk.2 sd.opkB sd.opkBPk tek tekPk0
  have tikm := termAtR_concat dag_real_nodes_ok hIkm.1 hIkm.2 sd.discont
    (termAtR_concat dag_real_nodes_ok hIkm1.1 hIkm1.2 sd.dh_spk_ikA
      (termAtR_concat dag_real_nodes_ok hIkm2.1 hIkm2.2 tdh2
        (termAtR_concat dag_real_nodes_ok hIkm3.1 hIkm3.2 tdh3
          (termAtR_concat dag_real_nodes_ok hIkm4.1 hIkm4.2 tdh4 hkem.2))))
  have tprk := termAtR_kdf hReal dag_real_nodes_ok hPrk.1 hPrk.2 sd.zeroK tikm
  have trk0_raw := termAtR_kdf hReal dag_real_nodes_ok hRk0.1 hRk0.2 tprk sd.pqInfo1
  have tck0_raw := termAtR_kdf hReal dag_real_nodes_ok hCk0.1 hCk0.2 tprk
    (termAtR_concat dag_real_nodes_ok hCRk0.1 hCRk0.2 trk0_raw sd.pqInfo2)
  have tpqr_raw := termAtR_kdf hReal dag_real_nodes_ok hPqr.1 hPqr.2 tprk
    (termAtR_concat dag_real_nodes_ok hCCk0.1 hCCk0.2 tck0_raw sd.pqInfo3)
  have trk0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o.keys.rk I.idRk0 := hkeys_eq ▸ trk0_raw
  have tck0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o.keys.ck I.idCk0 := hkeys_eq ▸ tck0_raw
  have tpqr : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts o.keys.pqr I.idPqr := hkeys_eq ▸ tpqr_raw
  have tdh_rat := termAtR_dh_r hReal hDhRat.1 (by decide) hDhs.1 hDhRat.2 rfl hDhsPk.2 rfl hDhs.2 sd.spkB sd.spkBPk tdhsA0 tdhsAPk0
  have trat_prk := termAtR_kdf hReal dag_real_nodes_ok hRatPrk.1 hRatPrk.2 trk0 tdh_rat
  have tst_rk_raw := termAtR_kdf hReal dag_real_nodes_ok hStRk.1 hStRk.2 trat_prk sd.wrInfo1
  have tst_cks_raw := termAtR_kdf hReal dag_real_nodes_ok hStCks.1 hStCks.2 trat_prk
    (termAtR_concat dag_real_nodes_ok hCStRk.1 hCStRk.2 tst_rk_raw sd.wrInfo2)
  have hcc : createChain o.keys.rk o.spk dhsA = kdfRk o.keys.rk (DY.DiffieHellman.dh (dhPk spkB) (rnd I.tsDhs 32)) := by
    rw [hspk_eq, hdhs_eq]; exact createChain_dhPk o.keys.rk spkB (rnd I.tsDhs 32)
  have tst_rk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0.rk I.idStRk := by
    rw [hstA0_eq]; change TermAtR _ _ _ _ _ _ _ (createChain o.keys.rk o.spk dhsA).1 _; rw [hcc]; exact tst_rk_raw
  have tst_cks : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0.cks I.idStCks := by
    rw [hstA0_eq]; change TermAtR _ _ _ _ _ _ _ (createChain o.keys.rk o.spk dhsA).2 _; rw [hcc]; exact tst_cks_raw
  have tst_sid : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0.sid I.idStSid := by
    rw [hstA0_eq]; exact termAtR_concat dag_real_nodes_ok hStSid.1 hStSid.2 tdhsAPk trk0
  have tnck := termAtR_kdf hReal dag_real_nodes_ok hNck.1 hNck.2 tst_cks sd.b2
  have tseed := termAtR_kdf hReal dag_real_nodes_ok hSeed.1 hSeed.2 tst_cks sd.b1
  have hcoins_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (rnd I.tsCoins cl) := by
    rcases hcl with rfl | rfl | rfl
    · exact safeMemoR_rand_zero I.tsCoins
    · exact (termAtR_rand (interp := interp) (S := S) (pts := pts) dag_real_nodes_ok hC32.1 hC32.2 hsC32).2.2.2
    · exact (termAtR_rand (interp := interp) (S := S) (pts := pts) dag_real_nodes_ok hC64.1 hC64.2 hsC64).2.2.2
  have hspqrA0_sm : SafeMemoR interp dagSize dagOp dagBytesReal S (gClean r cls) pts stA0.spqr := by
    rw [hstA0_eq]; exact safeMemoR_spqrInit tpqr.2.2.2 safeMemoR_spqrA2B
  obtain ⟨hspqrA1_sm, hkey_sm, hpqm_sm⟩ := safeMemoR_spqrSend hspqrA0_sm hcoins_sm
  obtain ⟨hsh_k, hsh_pqm⟩ := spqrSend_shapesR interp S (gClean r cls) stA0.spqr (rnd I.tsCoins cl)
  have hkey_bs' := hkey_bs tpqr.gamma_eq
  have tsalt : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts key I.idSalt :=
    termAtR_of_opaque dag_real_nodes_ok hSalt.1 hSalt.2 (hkey_bs'.trans hbSalt.symm)
      (by rw [hkey_def, hsh_k, ← hkey_def, hkey_bs', hbSalt]) (hkey_def ▸ hkey_sm)
  have tsalt_opk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts keyOpk I.idSalt := hkey_opk ▸ tsalt
  obtain ⟨hprk, hck, hc2, hmk, hc3, hiv, hcm1, hcm2, hhm, hmac⟩ := hTrow
  obtain ⟨tm_ck, tm_mk, tm_iv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3 hprk hck hc2 hmk hc3 hiv (htSalt ▸ tsalt) (htSeed ▸ tseed)
  have tct0 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).ciphertext I.idCt0 :=
    termAtR_symEncPt hReal dag_real_nodes_ok hCt0_lt hCt0_op tm_ck tm_iv hpt_mem hsPt hPt_lt8
  have hpqm_bs : gamma interp S (gClean r cls) pqm = dagBytes I.idPqm := by
    have hpin := encMsg_pins_pqMsg_of_ct (st := stA0) (coins := rnd I.tsCoins cl) (pq := key)
      (pt := rnd I.tsPt 32) (rk₀ := dagBytes I.idDhsPk) (addr₀ := aliceBobAddrBytes)
      (pqm₀ := dagBytes I.idPqm) (ct₀ := dagBytes I.idCt0) (wire₀ := dagBytes I.idWire)
      (mac₀ := dagBytes I.idMac) (hm_def ▸ hm_eq) hMac8
      (by rw [hstA0_eq]; exact tdhsAPk.2.1.trans hbDhsPk) (tct0.2.1.trans hbCt0)
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
      (by rw [hstA0_eq]; exact hWireBytes.symm) hWireLt
    exact hpqm_def ▸ hpin
  have tpqm : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts pqm I.idPqm :=
    termAtR_of_opaque dag_real_nodes_ok hPqm.1 hPqm.2 (hpqm_bs.trans hbPqm.symm)
      (by rw [hpqm_def, hsh_pqm, ← hpqm_def, hpqm_bs, hbPqm]) (hpqm_def ▸ hpqm_sm)
  have twire : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire I.idWire := by
    have h1 := termAtR_trWire dag_real_nodes_ok hWire.1 hWire.2 (cnt := 0) (prev := 0)
      tdhsAPk tct0 tpqm ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
    have heq_w : (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire =
        trHonestWireMsg (dhPk dhsA) 0 0 (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).ciphertext pqm := by
      rw [hpqm_def, hstA0_eq]; rfl
    exact heq_w ▸ h1
  have tmac : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).mac I.idMac := by
    have h1 := termAtR_computeMac hReal dag_real_nodes_ok hcm1 hcm2 hhm hmac tm_mk sd.ikASer sd.ikBSer twire
    have heq_m : (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).mac =
        computeMac (trMsgKeys key (kdfCk stA0.cks).2).macKey (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB))
          (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire := by
      rw [hstA0_eq]; unfold encSig Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      dsimp only; rw [hikA_eq, hikB_eq]
    exact heq_m ▸ (htMac ▸ h1)
  have twmac : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts m I.idWmac :=
    hm_def ▸ termAtR_concat dag_real_nodes_ok hWmac.1 hWmac.2 twire tmac
  have hstA0_sm2 := aliceState_sm2 (st := stA0) sd
    (by rw [hstA0_eq]; unfold Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt; dsimp only; rw [hikA_eq, hikB_eq, hspk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩)
    hspqrA0_sm tst_rk.2.2.2 (by rw [hstA0_eq]; exact tdhsA.2.2.2) tst_cks.2.2.2 tst_sid.2.2.2 tck0.2.2.2
  have hstA1_sm2 := aliceState_sm2 (st := stA1) sd
    (by rw [hstA1_eq, hstA0_eq]; unfold encSt Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt; dsimp only; rw [hikA_eq, hikB_eq, hspk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (by rw [hstA1_eq]; exact hspqrA1_sm) (by rw [hstA1_eq]; exact tst_rk.2.2.2)
    (by rw [hstA1_eq, hstA0_eq]; exact tdhsA.2.2.2) (by rw [hstA1_eq]; exact tnck.2.2.2)
    (by rw [hstA1_eq]; exact tst_sid.2.2.2) tck0.2.2.2
  exact ⟨tdhsA, tekPk, tdhsAPk, tct, trk0, tck0, tpqr, tst_rk, tst_cks, tst_sid,
    tnck, tseed, tsalt, tsalt_opk, tpqm, tct0, twire, tmac, twmac, hstA0_sm2, hstA1_sm2⟩

private theorem sess1Ids_ok : sessIdsOk sess1Ids WitnessParse.ev1InF :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl, by decide⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, trow2_s0_ok, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide, by decide⟩⟩

private theorem sess2Ids_ok : sessIdsOk sess2Ids WitnessParse.ev4InF :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl, by decide⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, trow5_s1_ok, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨by decide +kernel, by decide, by decide⟩⟩

private theorem session1Dag_of_m0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S) (sd : SetupDag interp S (gClean r cls) pts)
    (hcl0 : cls 0 = 0 ∨ cls 0 = 32 ∨ cls 0 = 64) (hpt0_mem : pt0Clean ∈ pts)
    (hm0 : gamma interp S (gClean r cls) (m0Clean cls) = p2.message) :
    SessionDag interp S (gClean r cls) pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls) (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls) :=
  sessionDag_of_m hReal sd sess1Ids_ok hcl0 hpt0_mem
    (by rw [gClean_sigma_26, ev0Coins_eq]; decide +kernel) (by rw [gClean_sigma_27, ev0KyberEnt_eq]; decide +kernel)
    (by rw [gClean_sigma_28, ev0Coins_eq]; decide +kernel) ((gClean_sigma_35 r cls 32).trans ev1In_eq)
    (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel) (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel)
    rfl (by dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]; rw [t4Opk_length]; rfl)
    (by dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]; rw [t4Opk_length]; rfl)
    (by dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]; rw [t4Opk_length]; dsimp only [Option.map]; rw [agree_dhPk, agree_dhPk, agree_dhPk, agree_dhPk]; rfl)
    rfl rfl rfl rfl rfl rfl rfl (key0Clean_eq cls)
    (fun hpqr_bs => by rw [key0Clean_eq cls, ← CleanTrace.spqrChainKey_keysOpk_eq, gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, hpqr_bs]; unfold spqrA2B; rw [Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]; decide +kernel)
    rfl (hm0.trans wire0_append_mac0_eq_p2.symm)

private theorem session2Dag_of_m1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S) (sd : SetupDag interp S (gClean r cls) pts)
    (hcl1 : cls 1 = 0 ∨ cls 1 = 32 ∨ cls 1 = 64) (hpt1_mem : pt1Clean ∈ pts)
    (hm1 : gamma interp S (gClean r cls) (m1Clean cls) = p5.message) :
    SessionDag interp S (gClean r cls) pts sess2Ids o2Clean dhsA2Clean stA2_0Clean (stA2_1Clean cls) (coins1Clean cls) (key1Clean cls) key1Opk (pqm1Clean cls) pt1Clean (m1Clean cls) :=
  sessionDag_of_m hReal sd sess2Ids_ok hcl1 hpt1_mem
    (by rw [gClean_sigma_52, ev3Coins_eq]; decide +kernel) (by rw [gClean_sigma_53, ev3KyberEnt_eq]; decide +kernel)
    (by rw [gClean_sigma_54, ev3Coins_eq]; decide +kernel) ((gClean_sigma_61 r cls 32).trans ev4In_eq)
    (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel) (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel)
    rfl (by dsimp only [o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]; rw [t7Opk_length]; rfl)
    (by dsimp only [o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]; rw [t7Opk_length]; rfl)
    (by dsimp only [o2Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]; rw [t7Opk_length]; dsimp only [Option.map]; rw [agree_dhPk, agree_dhPk, agree_dhPk, agree_dhPk]; rfl)
    rfl rfl rfl rfl rfl rfl rfl (key1Clean_eq cls)
    (fun hpqr_bs => by rw [key1Clean_eq cls]; unfold key1Opk keys2Clean spqrA2B; rw [gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, hpqr_bs, Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]; decide +kernel)
    rfl (hm1.trans wire1_append_mac1_eq_p5.symm)

private theorem stB1Clean_sm2 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes} (sd : SetupDag interp S (gClean r cls) pts)
    (s1 : SessionDag interp S (gClean r cls) pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls) (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls)) :
    SafeMemo2R interp dagSize dagOp dagBytesReal S (gClean r cls) pts (DY.Comparse.serialize ({ participant := "bob", state := stB1Clean cls } : DY.PersistentLocalState.LocalState TRState)) := by
  have tdhsB1 : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts dhsB1Opk id_dhsB1 :=
    termAtR_rand dag_real_nodes_ok (by decide) rfl (by rw [gClean_sigma_42, ev2Coins_eq]; decide +kernel)
  have tdhsB1Pk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_dhsB1Pk) (by decide) rfl tdhsB1
  have tdh_b1 := termAtR_dh_r hReal (id := id_dh_b1) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl s1.tdhsA s1.dhsAPk tdhsB1 tdhsB1Pk
  have tb1_prk := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_prk) (by decide) rfl s1.st_rk tdh_b1
  have tb1_rk_raw := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_rk) (by decide) rfl tb1_prk sd.wrInfo1
  have tb1_cks_raw := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_cks) (by decide) rfl tb1_prk (termAtR_concat_chain (id := id_c_b1_rk) tb1_rk_raw sd.wrInfo2)
  have hcomm := createChain_comm keysOpk.rk dhsAOpk spkB; have hcc_b1 := createChain_dhPk stA0Opk.rk dhsAOpk dhsB1Opk
  have tb1_rk : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (stB1Clean cls).rk id_b1_rk := by
    change TermAtR _ _ _ _ _ _ _ (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).1 _
    rw [congrArg Prod.fst hcomm, show (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1 = stA0Opk.rk from rfl, hcc_b1]; exact tb1_rk_raw
  have tb1_cks : TermAtR interp dagSize dagOp dagBytesReal S (gClean r cls) pts (stB1Clean cls).cks id_b1_cks := by
    change TermAtR _ _ _ _ _ _ _ (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).2 _
    rw [congrArg Prod.fst hcomm, show (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1 = stA0Opk.rk from rfl, hcc_b1]; exact tb1_cks_raw
  have hb1_sid : (stB1Clean cls).sid = stA0Opk.sid := by change DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsAOpk)) keysOpk.rk = _; rw [norm_dhPk]; rfl
  have hcB'_ck : cB'Opk.chainKey = (kdfCk stA0Opk.cks).1 := by change (kdfCk (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2).1 = _; rw [congrArg Prod.snd hcomm]; rfl
  refine safeMemo2R_trState_of_dr (ls₀ := { participant := "bob", state := stB1Clean cls }) (cLast := cB'Opk) rfl rfl (Or.inr rfl) (Or.inl rfl)
    (safeMemoR_recvSt (safeMemoR_spqrInit s1.pqr.2.2.2 safeMemoR_spqrB2A) s1.pqm.2.2.2) (fun u hu => ?_) (fun c hc => ?_) rfl (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sd.ikBSer.2.2.2
    · exact sd.ikASer.2.2.2
    · exact tb1_rk.2.2.2
    · exact tdhsB1.2.2.2
    · exact tb1_cks.2.2.2
    · rw [hb1_sid]; exact s1.st_sid.2.2.2
  · change c ∈ [cB'Opk] at hc; rw [List.mem_singleton] at hc; subst hc; exact ⟨s1.dhsAPk.2.2.2, hcB'_ck ▸ s1.nck.2.2.2⟩

/-! ## 5. Trial Row Expansion, Membership & Collision-Freedom at `m = 2` and `m = 5` -/

private theorem safeMemoR_of_trialRowOk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {salt seed pIk mIk wire : Bytes} {pIk_id mIk_id wire_id : Nat} {row : TrialRow}
    (sd : SetupDag interp S g pts) (hok : TrialRowOk pIk_id mIk_id wire_id row)
    (hsalt : TermAtR interp dagSize dagOp dagBytesReal S g pts salt row.salt) (hseed : TermAtR interp dagSize dagOp dagBytesReal S g pts seed row.seed)
    (hpIk : TermAtR interp dagSize dagOp dagBytesReal S g pts pIk pIk_id) (hmIk : TermAtR interp dagSize dagOp dagBytesReal S g pts mIk mIk_id)
    (hwire : TermAtR interp dagSize dagOp dagBytesReal S g pts wire wire_id) :
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).cipherKey ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).macKey ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (trMsgKeys salt seed).iv ∧
    SafeMemoR interp dagSize dagOp dagBytesReal S g pts (computeMac (trMsgKeys salt seed).macKey pIk mIk wire) := by
  obtain ⟨hprk, hck, hc2, hmk, hc3, hiv, hcm1, hcm2, hhm, hmac⟩ := hok
  obtain ⟨tck, tmk, tiv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3 hprk hck hc2 hmk hc3 hiv hsalt hseed
  exact ⟨tck.2.2.2, tmk.2.2.2, tiv.2.2.2, (termAtR_computeMac hReal dag_real_nodes_ok hcm1 hcm2 hhm hmac tmk hpIk hmIk hwire).2.2.2⟩

private theorem not_macTagForgeryOrCollision_singleton {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {honest : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx} {ownSalt : Bytes}
    (hown : ctx.ownSalts = [ownSalt]) (hmem : ownSalt ∈ honest) : ¬ MacTagForgeryOrCollision interp S g known honest msg [ctx] := by
  rintro (⟨c, hc, _, _, k, hk, _, _, hneq⟩ | ⟨c, hc, _, hseed, _, _, _, c₀, hc₀, _, hseed₀, hne, _⟩)
  · rw [List.mem_singleton] at hc; subst hc; rw [hown, List.mem_singleton] at hk; subst hk; exact hneq k hmem rfl
  · rw [List.mem_singleton] at hc hc₀; subst hc hc₀; rw [hseed] at hseed₀; injection hseed₀ with h_eq; subst h_eq; exact hne rfl

private theorem attackerKnows_of_at_net {tr : ExecTrace} {idx : Nat} {t : Bytes} (hat : tr.at? idx = some (NetE t)) : t.AttackerKnows tr :=
  Trace.MessageSentAt_implies_AttackerKnows tr t idx ((DY.Trace.MessageSentAt_eq_1 tr t idx).mpr hat)

public theorem cleanPreKeyRep_2_mem {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2) (visClean r cls 2) (trace0.take 2)) :
    cleanPreKeyRep cls 2 ∈ preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 2)) (ev 2).input := by
  have hf := r_facts_of_fit hfit
  have s1 := session1Dag_of_m0 hfit.1.2.2 hSpqr (setupDag_of_fit (pts := [pt0Clean]) hfit hex.1) hv.1 List.mem_cons_self (m0Clean_eq_of_explains_2 hfit hex)
  rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1]
  have h5_2 : t5Opk ≤ trClean2 cls := CleanTrace.encTrGen_le ..
  have hak_ek : oOpk.ek.AttackerKnows (trClean2 cls) := attackerKnows_of_at_net (idx := 29) (at?_mono h5_2 (by
    dsimp only [t5Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _) _) (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))))
  have hak_ct : oOpk.ct.AttackerKnows (trClean2 cls) := attackerKnows_of_at_net (idx := 30) (at?_mono h5_2 (by
    dsimp only [t5Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _) (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))))
  have hak_msg : (m0Clean cls).AttackerKnows (trClean2 cls) := attackerKnows_of_at_net (idx := 41) (by
    dsimp only [trClean2, CleanTrace.encTrGen, m0Clean]
    rw [show rnd t5Opk.length 32 = pt0Clean by rw [t5Opk_length]; rfl, show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, t5Opk_length]))
  have hrep2 : cleanPreKeyRep cls 2 = { ek := oOpk.ek, ct := oOpk.ct, msg := m0Clean cls } := rfl
  rw [hrep2]
  exact ⟨hak_ek, hak_ct, hak_msg,
    ⟨p2, parse_ev2, by rw [s1.ekPk.gamma_eq]; decide +kernel, by rw [s1.ct.gamma_eq]; decide +kernel, by rw [s1.wmac.gamma_eq]; decide +kernel,
     by decide +kernel, by rw [hf.spkId_eq]; decide +kernel, by rw [hf.kpkId_eq]; decide +kernel,
     by unfold ProtocolSetup.ikASecBytes; rw [hf.sec0_eq, pubBytes_real_aliceId hfit.1.2.2]; decide +kernel,
     ⟨true, p2, parse_ev2, by rw [hf.opkId_eq, hf.withOpk_eq]; exact ⟨by decide +kernel, rfl⟩⟩⟩,
    p2, parse_ev2,
    ⟨encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean, parse_encMsg _ _ _ _,
     by rw [s1.wire.gamma_eq]; decide +kernel, by rw [s1.mac.gamma_eq]; decide +kernel, spqrHeaded_computeMac_bridge _ _ _ _,
     by rw [s1.ct0.gamma_eq]; decide +kernel, by change gamma _ _ _ (dhPk dhsAOpk) = _; rw [s1.dhsAPk.gamma_eq]; decide +kernel,
     by change gamma _ _ _ (pqm0Clean cls) = _; rw [s1.pqm.gamma_eq]; decide +kernel,
     by dsimp only [encSig, stA0Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]; decide +kernel, by dsimp only [encSig]; decide +kernel⟩⟩

public theorem not_bobStartCollides_2 {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2) (visClean r cls 2) (trace0.take 2)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 2)) (visClean r cls 2)
        (honestSaltsOf r (ssClean cls 2)) p2 (cleanPreKeyRep cls 2) := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit
  set pts := plaintextTerms (visClean r cls 2) ++ ([] : List Bytes)
  have hpt0_mem : pt0Clean ∈ pts := (show pts = [pt0Clean] by dsimp only [pts]; rw [List.append_nil, plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]) ▸ List.mem_cons_self
  have sd := setupDag_of_fit (pts := pts) hfit hex.1
  have s1 := session1Dag_of_m0 hReal hSpqr sd hv.1 hpt0_mem (m0Clean_eq_of_explains_2 hfit hex)
  have hbt2 := bobTrials_2 cls (runTrace r (ssClean cls 2)) hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq
  rintro (hkm | hbc)
  · exact not_kyberMismatchOn_2 p2 hfit hkm
  revert hbc
  have hrep2 : cleanPreKeyRep cls 2 = { ek := oOpk.ek, ct := oOpk.ct, msg := encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean } := rfl
  rw [hrep2] at hbt2 ⊢; dsimp only; rw [parse_encMsg]; dsimp only
  rintro (hmemo | hmac_coll)
  · refine not_memoCollisionOn_of_safeMemo2R dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100 (fun t ht => ?_) (fun t ht => ?_) hmemo
    · unfold prefixTerms principalTerms at ht
      rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1, sendTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq,
          storedStates_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq, storedSecrets_2 cls, plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
      rcases List.mem_append.mp ht with hp | hpt
      · rcases List.mem_append.mp hp with hs_st | hsec
        · rcases List.mem_append.mp hs_st with hsend | hst
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
            rcases hsend with rfl | rfl | rfl
            · exact safeMemoR_toSafeMemo2R s1.ekPk.2.2.2
            · exact safeMemoR_toSafeMemo2R s1.ct.2.2.2
            · exact safeMemoR_toSafeMemo2R s1.wmac.2.2.2
          · simp only [storedStatesClean2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl; exact s1.stA0_sm2; exact s1.stA1_sm2
        · exact safeMemoR_toSafeMemo2R (sd.secrets_sm t hsec)
      · rw [List.mem_singleton] at hpt; subst hpt
        exact safeMemoR_toSafeMemo2R (safeMemoR_plaintext hpt0_mem (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel))
    · have ht_full : t ∈ [oOpk.ek, oOpk.ct, encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean] ++
          ([bobCtx2]).flatMap (trialTerms (honestSaltsOf r (ssClean cls 2)) (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean)) := by
        rcases hbt2 with hbt | hbt <;> rw [hbt] at ht
        · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
        · exact ht
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at ht_full
      rcases ht_full with rfl | rfl | rfl | ht_trial
      · exact safeMemoR_toSafeMemo2R s1.ekPk.2.2.2
      · exact safeMemoR_toSafeMemo2R s1.ct.2.2.2
      · exact safeMemoR_toSafeMemo2R s1.wmac.2.2.2
      · refine safeMemoR_toSafeMemo2R (safeMemoR_trialTerms (fun u hu => ?_) s1.ct0.2.2.2 (fun seed hseed salt hsalt => ?_) t ht_trial)
        · simp only [bobCtx2, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact s1.rk0.2.2.2
          · exact s1.ck0.2.2.2
          · exact s1.pqr.2.2.2
          · exact s1.st_cks.2.2.2
          · exact s1.nck.2.2.2
        · change some (kdfCk stA0Opk.cks).2 = some seed at hseed; injection hseed with h_eq; subst h_eq
          rw [honestSaltsOf_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl
          · exact safeMemoR_of_trialRowOk hReal sd trow2_zero_ok sd.zeroK s1.seed sd.ikASer sd.ikBSer s1.wire
          · exact safeMemoR_of_trialRowOk hReal sd trow2_s0_ok s1.salt_opk s1.seed sd.ikASer sd.ikBSer s1.wire
  · rcases hbt2 with hbt | hbt <;> rw [hbt] at hmac_coll
    · rcases hmac_coll with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · rw [honestSaltsOf_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hmac_coll
      exact not_macTagForgeryOrCollision_singleton rfl (by simp) hmac_coll

public theorem not_bobStartCollidesC2_2 {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2) (visClean r cls 2) (trace0.take 2)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnC2 iw.1 r S (gClean r cls) (runTrace r (ssClean cls 2)) (visClean r cls 2)
        (honestSaltsOf r (ssClean cls 2)) p2 (cleanPreKeyRep cls 2) :=
  not_bobStartCollides_2 hfit hSpqr hv hex

public theorem cleanPreKeyRep_5_mem {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5) (visClean r cls 5) (trace0.take 5)) :
    cleanPreKeyRep cls 5 ∈ preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 5)) (ev 5).input := by
  have hf := r_facts_of_fit hfit
  have s2 := session2Dag_of_m1 hfit.1.2.2 hSpqr (setupDag_of_fit (pts := [pt1Clean]) hfit hex.1) hv.2 List.mem_cons_self (m0_and_m1_eq_of_explains_5 hfit hex).2
  rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2]
  have h4_5 : trClean4 cls ≤ trClean5 cls := CleanTrace.encTrGen_le ..; have hao := CleanTrace.aliceOutOpk_trClean3_eq cls
  have hak_ek : o2Clean.ek.AttackerKnows (trClean5 cls) := attackerKnows_of_at_net (idx := 55) (at?_mono h4_5 (by
    dsimp only [trClean4, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
    rw [show Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt (trClean3 cls) ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) = o2Clean from hao]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _) _) (at?_append_at _ _ (by simp only [append_len, trClean3_length]))))
  have hak_ct : o2Clean.ct.AttackerKnows (trClean5 cls) := attackerKnows_of_at_net (idx := 56) (at?_mono h4_5 (by
    dsimp only [trClean4, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
    rw [show Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt (trClean3 cls) ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) = o2Clean from hao]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _) (at?_append_at _ _ (by simp only [append_len, trClean3_length]))))
  have hak_msg : (m1Clean cls).AttackerKnows (trClean5 cls) := attackerKnows_of_at_net (idx := 67) (by
    dsimp only [trClean5, CleanTrace.encTrGen, m1Clean]
    rw [show rnd (trClean4 cls).length 32 = pt1Clean by rw [trClean4_length]; rfl, show rnd ((trClean4 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean4_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, trClean4_length]))
  have hrep5 : cleanPreKeyRep cls 5 = { ek := o2Clean.ek, ct := o2Clean.ct, msg := m1Clean cls } := rfl
  rw [hrep5]
  exact ⟨hak_ek, hak_ct, hak_msg,
    ⟨p5, parse_ev5, by rw [s2.ekPk.gamma_eq]; decide +kernel, by rw [s2.ct.gamma_eq]; decide +kernel, by rw [s2.wmac.gamma_eq]; decide +kernel,
     by decide +kernel, by rw [hf.spkId_eq]; decide +kernel, by rw [hf.kpkId_eq]; decide +kernel,
     by unfold ProtocolSetup.ikASecBytes; rw [hf.sec0_eq, pubBytes_real_aliceId hfit.1.2.2]; decide +kernel,
     ⟨true, p5, parse_ev5, by rw [hf.opkId_eq, hf.withOpk_eq]; exact ⟨by decide +kernel, rfl⟩⟩⟩,
    p5, parse_ev5,
    ⟨encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean, parse_encMsg _ _ _ _,
     by rw [s2.wire.gamma_eq]; decide +kernel, by rw [s2.mac.gamma_eq]; decide +kernel, spqrHeaded_computeMac_bridge _ _ _ _,
     by rw [s2.ct0.gamma_eq]; decide +kernel, by change gamma _ _ _ (dhPk dhsA2Clean) = _; rw [s2.dhsAPk.gamma_eq]; decide +kernel,
     by change gamma _ _ _ (pqm1Clean cls) = _; rw [s2.pqm.gamma_eq]; decide +kernel,
     by dsimp only [encSig, stA2_0Clean, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]; decide +kernel, by dsimp only [encSig]; decide +kernel⟩⟩

public theorem not_bobStartCollides_5 {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5) (visClean r cls 5) (trace0.take 5)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 5)) (visClean r cls 5)
        (honestSaltsOf r (ssClean cls 5)) p5 (cleanPreKeyRep cls 5) := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit; obtain ⟨hm0, hm1⟩ := m0_and_m1_eq_of_explains_5 hfit hex
  set pts := plaintextTerms (visClean r cls 5) ++ ([] : List Bytes)
  have hpts_eq : pts = [pt0Clean, pt1Clean] := by dsimp only [pts]; rw [List.append_nil, plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]
  have hpt0_mem : pt0Clean ∈ pts := hpts_eq ▸ List.mem_cons_self
  have hpt1_mem : pt1Clean ∈ pts := hpts_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have sd := setupDag_of_fit (pts := pts) hfit hex.1
  have s1 := session1Dag_of_m0 hReal hSpqr sd hv.1 hpt0_mem hm0; have sb1 := stB1Clean_sm2 hReal sd s1
  have s2 := session2Dag_of_m1 hReal hSpqr sd hv.2 hpt1_mem hm1
  have hbt5 := bobTrials_5 cls (runTrace r (ssClean cls 5)) hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq
  rintro (hkm | hbc)
  · exact not_kyberMismatchOn_5 p5 hfit hkm
  revert hbc
  have hrep5 : cleanPreKeyRep cls 5 = { ek := o2Clean.ek, ct := o2Clean.ct, msg := encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean } := rfl
  rw [hrep5] at hbt5 ⊢; dsimp only; rw [parse_encMsg]; dsimp only
  rintro (hmemo | hmac_coll)
  · refine not_memoCollisionOn_of_safeMemo2R dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100 (fun t ht => ?_) (fun t ht => ?_) hmemo
    · unfold prefixTerms principalTerms at ht
      rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2, sendTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq,
          storedStates_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq, storedSecrets_5 cls, plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
      rcases List.mem_append.mp ht with hp | hpt
      · rcases List.mem_append.mp hp with hs_st | hsec
        · rcases List.mem_append.mp hs_st with hsend | hst
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
            rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl
            · exact safeMemoR_toSafeMemo2R s1.ekPk.2.2.2
            · exact safeMemoR_toSafeMemo2R s1.ct.2.2.2
            · exact safeMemoR_toSafeMemo2R s1.wmac.2.2.2
            · exact safeMemoR_toSafeMemo2R s2.ekPk.2.2.2
            · exact safeMemoR_toSafeMemo2R s2.ct.2.2.2
            · exact safeMemoR_toSafeMemo2R s2.wmac.2.2.2
          · simp only [storedStatesClean5, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl | rfl | rfl
            · exact s1.stA0_sm2
            · exact s1.stA1_sm2
            · exact sb1
            · exact s2.stA0_sm2
            · exact s2.stA1_sm2
        · exact safeMemoR_toSafeMemo2R (sd.secrets_sm t hsec)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
        rcases hpt with rfl | rfl
        · exact safeMemoR_toSafeMemo2R (safeMemoR_plaintext hpt0_mem (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel))
        · exact safeMemoR_toSafeMemo2R (safeMemoR_plaintext hpt1_mem (by rw [gClean_sigma_61, ev4In_eq]; decide +kernel))
    · have ht_full : t ∈ [o2Clean.ek, o2Clean.ct, encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean] ++
          ([bobCtx5]).flatMap (trialTerms (honestSaltsOf r (ssClean cls 5)) (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean)) := by
        rcases hbt5 with hbt | hbt <;> rw [hbt] at ht
        · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
        · exact ht
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at ht_full
      rcases ht_full with rfl | rfl | rfl | ht_trial
      · exact safeMemoR_toSafeMemo2R s2.ekPk.2.2.2
      · exact safeMemoR_toSafeMemo2R s2.ct.2.2.2
      · exact safeMemoR_toSafeMemo2R s2.wmac.2.2.2
      · refine safeMemoR_toSafeMemo2R (safeMemoR_trialTerms (fun u hu => ?_) s2.ct0.2.2.2 (fun seed hseed salt hsalt => ?_) t ht_trial)
        · simp only [bobCtx5, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact s2.rk0.2.2.2
          · exact s2.ck0.2.2.2
          · exact s2.pqr.2.2.2
          · exact s2.st_cks.2.2.2
          · exact s2.nck.2.2.2
        · change some (kdfCk stA2_0Clean.cks).2 = some seed at hseed; injection hseed with h_eq; subst h_eq
          rw [honestSaltsOf_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeMemoR_of_trialRowOk hReal sd trow5_zero_ok sd.zeroK s2.seed sd.ikASer sd.ikBSer s2.wire
          · exact safeMemoR_of_trialRowOk hReal sd trow5_s0_ok s1.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire
          · exact safeMemoR_of_trialRowOk hReal sd trow5_s1_ok s2.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire
  · rcases hbt5 with hbt | hbt <;> rw [hbt] at hmac_coll
    · rcases hmac_coll with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · rw [honestSaltsOf_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hmac_coll
      exact not_macTagForgeryOrCollision_singleton rfl (by simp) hmac_coll

public theorem not_bobStartCollidesC2_5 {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5) (visClean r cls 5) (trace0.take 5)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnC2 iw.1 r S (gClean r cls) (runTrace r (ssClean cls 5)) (visClean r cls 5)
        (honestSaltsOf r (ssClean cls 5)) p5 (cleanPreKeyRep cls 5) :=
  not_bobStartCollides_5 hfit hSpqr hv hex

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck
