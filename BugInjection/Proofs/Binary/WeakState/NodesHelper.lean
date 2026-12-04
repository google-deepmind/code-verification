/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
public import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Binary.WeakState.NodesCert
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscDefs
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscVals
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc81
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Auxiliary lemmas for the `keygen` specification half of `Cheval26WeakStateIdx1Cli`:
1. Bridge from `WeakState.setup` to `SkippedKeyReplay.setup` / `FitsPins`, reusing Calls 0–3.
2. Single-ghost `¬ MemoCollisionOn` at Call 5 (`ev5`, `"other"`) via `RealPtDead.not_pt_cli_13_self_real`.
3. 6-step clean prefix `(gClean6 g, ss6WsClean, vis6WsClean)` explaining `ev0..ev5`, extending
   `ss4Clean 64 64` with `s4WsClean` (`aliceStart`) and `s5WsClean` (`messageEncrypt`).
4. Real-primitive `S1Covers` + `S2Covers` bundle for `gClean6 g`, certifying:
   - `x81Clean ∈ preKeyRepresentationsOn ... tr6WsClean (wireAt 81)`,
   - `¬ BobSessionStartCollidesOrImplicitRejectsOn` for `x81Clean` via `RealBsc81.noCandCollision_81_cert`,
   - `ExtraLeavesDisjoint` for `x81Clean` + `bobTrials` against `shiftExtraLeavesKg keygenSetup false`,
   - `ShiftTermOk` / `DhFlipKeysOk` and `DhKeysDisjoint` for all Call-6 terms, sends, stored states, and plaintexts.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk kdfRk
   maxForwardJumps messageVersion parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn BytesMatchEntry DrawsMatch EventMatchesEntry
   Explains FaithfulInner Ghost GhostAndSemMatchSetup GhostWF MatchesEvents MatchesEventsAt
   MemoCollisionOn OpaqueSymbolSemantics OutputsMatch PathFaithfulAt PreKeyRecvMatches PreKeyRep
   ProtocolSetup ReadsFaithfully RunMatches SendMatches Step StepsStateFaithful StepsWF VisEntry
   bobChain bobDoneBaseKeys bobKeys bobTerms bobTrials bundlePreKeyIds encDraws encSendEntry
   gamma gamma' honestKeysOf honestSaltsOf kyberCoinEntries lastSent newRandoms pendingPreKey
   plaintextTerms preKeyRepresentationsOn prefixTerms principalTerms ptEntryOfNextEncrypt
   pubBytes randTerm received rngEntry runSteps runTrace runTraceMoves runWrapped
   sessionHandshakeEvents sessionHasDecrypted setupPublic setupSecret setupTrace stepView
   storedSecrets storedStates trWireBytes trialTerms)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberCt2_length compKyberE1 compKyberE2 compKyberPk
   compKyberPk_length compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_kemPk gamma'_literalToBytes gamma'_randTerm_nz gamma'_sign gamma'_trWireMsg
   gamma'_trunc8 gamma'_vk gamma_dhPk_real gamma_randTerm_nz interp_x25519Pub_real
   x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers candPairSafe listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.Common443.CompExcuse
  (bobTrials_eq_nil_or_raw bobTrials_flatMap_trialTerms_sub_bobTerms
   memoCollisionOn_bobTrials_to_bobTerms memoCollisionOn_mono_new)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wire40Fast wire81Fast wireAt wireAt40_eq_fast wireAt40_parses wireAt81_eq_fast wireAt81_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
  (sendAt80_eq_fast sendAt80_parses wire80Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
  (compKyberE2_length compKyberRow2_encaps_decaps)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
  (anchorSfxs81 baseVals81 newCs81 newVals81 noCandCollision_81_cert proxyCs81)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert
  (dhCandsWs8 ws81DhCerts ws81Extra_cert)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc
  (not_readCollisionCliClassical_take5_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead
  (not_pt_cli_13_self_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (FitsPins cleanAddrBs cleanAddrBs_eq_serializeAddresses cleanPts cleanTmplBundle_of_fits
   coins1Clean coins2Clean ev0InFast explains_clean_ev0123_real filterMap_newIndices_trSt_append
   filterMap_range_pqSt_append fitsPins_of_realPinned gClean
   ghostWF_gClean_vis4Clean ikAPkClean ikASkClean ikBPkClean ikBSkClean length_append_entry
   localAliceStartState localAliceStartTr localEncMsg localEncState localEncTr m1Clean m2Clean
   messageEncrypt_clean_runs msg1Clean msg2Clean oClean parse_m1Clean pqm1Clean pqm2Clean
   pqpkBClean pqskBClean r0 recvChainB3Clean runTrace_ss4Clean s0Clean s0Clean_runs s1Clean
   s1Clean_runs s2Clean s2Clean_runs s3Clean s3Clean_runs salt1Clean salt2Clean
   setupPublic_eq_of_fits setupPublic_r0_5 setupPublic_r0_6 setupPublic_r0_7
   setupRandomsAt_eq_of_fits setupRandomsAt_r0_eq setupTrace_eq_of_fits setupTrace_r0_eq
   setupTrace_r0_len spkBPkClean
   spkBSkClean spqrA1Clean spqrB0Clean spqrB3Clean ss4Clean stA0Clean stA1Clean stA2Clean
   stB3Clean stepView_s0Clean_eq stepView_s1Clean_eq stepView_s2Clean_eq stepView_s3Clean_eq
   stepsWF_ss4Clean storedSecrets_tr3Clean_eq storedSecrets_tr4Clean_eq storedStates_tr4Clean_eq
   tr1Clean tr1Clean_len tr2Clean tr2Clean_len tr3Clean tr3Clean_len tr4Clean tr4Clean_len
   vis3Clean vis4Clean
   aliceVis_localAliceStartTr at?_append_eq_of_eq at?_append_other_eq bobDoneBaseKeys_tr3Clean_nil
   exposures_localAliceStartTr exposures_localEncTr getEventAt_pq_localAliceStartTr hat37_tr4Clean
   isCurrentSnapshot_tr1Clean isCurrentSnapshot_tr2Clean lastSent_localEncTr localOk_s1Clean
   localOk_s2Clean newRandoms_localEncTr setupTr0 setupTr1 setupTr2 setupTr3)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (dhFlipKeysOk6_proxyRoots_all dhKeysSkr6 noPostPqSt_tr4Clean shiftTermOk_proxyRoots_all)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesDisjointBool
   shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
   dhFlipKeysOk_concat dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2
   dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemPk
   dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_mono dhFlipKeysOk_pqxdhIkm
   dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk dhFlipKeysOk_spqrChainKey
   dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSend dhFlipKeysOk_sym
   dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots
   shiftTermOk_agree_of_transparent shiftTermOk_computeMac shiftTermOk_concat
   shiftTermOk_createChain_of_transparent shiftTermOk_dhPk shiftTermOk_kdfCk shiftTermOk_kemEncap
   shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit shiftTermOk_pqxdhIkm
   shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk
   shiftTermOk_spqrChainKey shiftTermOk_spqrInit shiftTermOk_spqrRecvSt shiftTermOk_spqrSend
   shiftTermOk_sym shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys
   shiftTermOk_trStateProxyRoots)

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

/-! ## 1. Setup Bridge (`WeakState` ↔ `SkippedKeyReplay`) & Call 5 Send Refutation -/

theorem ws_setup_to_skr {interp : ExternInterpretation} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r) :
    CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup
      (interp, realCliHooks) r := by
  rcases hf with ⟨⟨hsm, hec, hreal⟩, hs345, hab⟩
  rcases hsm with
    ⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec, hlaws, hcan, hkyb⟩
  refine ⟨⟨⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec,
    hlaws, hcan, fun ct hct => hkyb ct ?_⟩, hec, hreal⟩, hs345, hab⟩
  cases hct

theorem fitsPins_of_ws {interp : ExternInterpretation} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r) : FitsPins r :=
  fitsPins_of_realPinned (ws_setup_to_skr hf)

section
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem not_memoCollisionOn_ev5_ws_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hex : Explains interp r S g ss vis
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4])
    (hpt : g.σ (runTrace r ss).length 32 =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5.input) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  intro hmemo
  have hbf : Symbolic.Proofs.Swarm.UA.ClassicalBridge.BreakFree
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4] := by
    simp [Symbolic.Proofs.Swarm.UA.ClassicalBridge.BreakFree]
  have hex_cl := Symbolic.Proofs.Swarm.UA.ClassicalBridge.explainsClassical_of hex hbf
  have hnrc := not_readCollisionCliClassical_take5_real hf hex_cl
  have hsched := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.schedFits_prefix_cliEvents
    (evs₁ := [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
              .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
              .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
              .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
              .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4])
    (evs₂ := [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5,
              .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev6]) rfl
  obtain ⟨τ, ms, hex_cli, _, hnb, htr, _, hpre, hpt_vis⟩ :=
    Symbolic.BugInjection.Proofs.Common443.CliEventBridge.xlate_inv_with_noBrk
      hf.1.1.1 hsched hex_cl hnrc
  have hflat13 : Symbolic.Proofs.Swarm.UA.Defs.flatEvents
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4] =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.cliTrace.take 13 := rfl
  rw [hflat13] at hex_cli
  have hem : EventMatchesEntry interp r S g
      (.pt (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop.ptAt 78))
      (ptEntryOfNextEncrypt r ms) := by
    refine ⟨rfl, ?_⟩
    simp only [ptEntryOfNextEncrypt, DY.Libsignal.Composed.Refinement.eventBytes,
      List.map_cons, List.map_nil]
    rw [gamma_randTerm_nz interp S g (by decide), htr]
    exact congrArg (fun x => [x]) hpt
  have hmemo' : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (DY.Libsignal.Composed.Refinement.runVis r ms)
      (ptEntryOfNextEncrypt r ms).terms
      (ptEntryOfNextEncrypt r ms).terms := by
    have hsub : ∀ u ∈ prefixTerms r (runTrace r ss) vis,
        u ∈ prefixTerms r (runTrace r ss) (DY.Libsignal.Composed.Refinement.runVis r ms) := by
      intro u hu; rwa [hpre]
    have hm1 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.memoCollisionOn_mono_prefixTerms
      hsub hpt_vis hmemo
    rw [← htr] at hm1
    exact hm1
  exact not_pt_cli_13_self_real hf hnb hex_cli hem hmemo'
end

/-! ## 2. Clean 6-Step Ghost `gClean6` and `< 55` Term Agreement -/

def gClean6 (g : Ghost) : Ghost where
  σ t n :=
    if t < 55 then (gClean g).σ t n
    else if t = 55 ∧ n = 32 then rng44Fast
    else if t = 56 ∧ n = 32 then compKyberE2
    else if t = 57 ∧ n = 32 then rng77Fast
    else if t = 64 ∧ n = 32 then pt78Fast
    else if t = 65 then rng79Fast.take n
    else List.replicate n 0
  addr _ := cleanAddrBs

private theorem gClean6_σ_lt55 (g : Ghost) {t n : Nat} (ht : t < 55) :
    (gClean6 g).σ t n = (gClean g).σ t n := by
  unfold gClean6; simp [ht]

private theorem gClean6_55 (g : Ghost) : (gClean6 g).σ 55 32 = rng44Fast := by
  unfold gClean6; simp
private theorem gClean6_56 (g : Ghost) : (gClean6 g).σ 56 32 = compKyberE2 := by
  unfold gClean6; simp
private theorem gClean6_57 (g : Ghost) : (gClean6 g).σ 57 32 = rng77Fast := by
  unfold gClean6; simp
private theorem gClean6_64 (g : Ghost) : (gClean6 g).σ 64 32 = pt78Fast := by
  unfold gClean6; simp
private theorem gClean6_65 (g : Ghost) (n : Nat) : (gClean6 g).σ 65 n = rng79Fast.take n := by
  unfold gClean6; simp

private def AgreesG6 (t : DY.Bytes) : Prop :=
  ∀ interp S g, gamma' interp S (gClean6 g) t = gamma' interp S (gClean g) t

private theorem gamma_gClean6_eq_gClean (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t : DY.Bytes} (h : AgreesG6 t) :
    gamma interp S (gClean6 g) t = gamma interp S (gClean g) t :=
  congrArg (·.bytes) (h interp S g)

private theorem agreesG6_randTerm {ts sz : Nat} (h : ts < 55) : AgreesG6 (randTerm ts sz) := by
  intro interp S g
  by_cases h0 : sz = 0
  · subst h0
    unfold gamma' randTerm
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom (gClean6 g)),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom (gClean g))]
    rfl
  · rw [gamma'_randTerm_nz interp S (gClean6 g) h0, gamma'_randTerm_nz interp S (gClean g) h0,
        gClean6_σ_lt55 g h]

private theorem agreesG6_lit (ba : ByteArray) : AgreesG6 (DY.Literal.literalToBytes ba) := by
  intro interp S g
  rw [gamma'_literalToBytes, gamma'_literalToBytes]

private theorem agreesG6_concat {a b : DY.Bytes} (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (DY.Concat.concat a b) := by
  intro interp S g
  rw [gamma'_concat, gamma'_concat, ha interp S g, hb interp S g]

private theorem agreesG6_dhPk {sk : DY.Bytes} (hsk : AgreesG6 sk) :
    AgreesG6 (DY.DiffieHellman.dhPk sk) := by
  intro interp S g
  unfold gamma'
  change ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec _) =
         ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec _)
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk]
  have := hsk interp S g; unfold gamma' at this; rw [this]

private theorem agreesG6_agree_dhPk {a b : DY.Bytes} (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b) := by
  intro interp S g
  have hnorm : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b =
      if b ≤ a then
        ({ pk := DY.DiffieHellman.dhPk a, sk := b } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk b, sk := a } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    unfold DY.Libsignal.PQXDH.agree
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    rw [show (DY.DiffieHellman.dhPk a).view? DY.DiffieHellman.DhPk.SubF = some ⟨a⟩ from
      DY.BytesView.view_pack _]
    rfl
  rw [hnorm]
  split
  · unfold gamma'
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDh interp),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDh interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDh]
    have h1 := agreesG6_dhPk ha interp S g; have h2 := hb interp S g
    unfold gamma' at h1 h2; rw [h1, h2]
  · unfold gamma'
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDh interp),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDh interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDh]
    have h1 := agreesG6_dhPk hb interp S g; have h2 := ha interp S g
    unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_hmac {k d : DY.Bytes} (hk : AgreesG6 k) (hd : AgreesG6 d) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hmac k d) := by
  intro interp S g
  unfold gamma' DY.Libsignal.TripleRatchet.hmac
  change ((({ salt := k, ikm := d } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec _) =
         ((({ salt := k, ikm := d } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec _)
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKdf interp),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKdf interp)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKdf]
  have h1 := hk interp S g; have h2 := hd interp S g
  unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_symEnc {k iv m : DY.Bytes}
    (hk : AgreesG6 k) (hiv : AgreesG6 iv) (hm : AgreesG6 m) :
    AgreesG6 (DY.SymEnc.symEnc k iv m) := by
  intro interp S g
  unfold gamma'
  change ((({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack).rec _) =
         ((({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack).rec _)
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym]
  have h1 := hk interp S g; have h2 := hiv interp S g; have h3 := hm interp S g
  unfold gamma' at h1 h2 h3; rw [h1, h2, h3]

private theorem agreesG6_trunc8 {a : DY.Bytes} (ha : AgreesG6 a) :
    AgreesG6 (DY.Trunc.trunc8 a) := by
  intro interp S g
  rw [gamma'_trunc8, gamma'_trunc8, ha interp S g]

private theorem agreesG6_trWireMsg {v : UInt8} {rk ct pq : DY.Bytes} {c pc : UInt32}
    {ev : DY.TrWire.EncodingVariation}
    (hrk : AgreesG6 rk) (hct : AgreesG6 ct) (hpq : AgreesG6 pq) :
    AgreesG6 (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  intro interp S g
  rw [gamma'_trWireMsg, gamma'_trWireMsg, hrk interp S g, hct interp S g, hpq interp S g]
  rfl

private theorem agreesG6_kemPk {sk : DY.Bytes} (hsk : AgreesG6 sk) :
    AgreesG6 (DY.PQKem.kemPk sk) := by
  intro interp S g
  rw [gamma'_kemPk, gamma'_kemPk, hsk interp S g]

private theorem agreesG6_kemEncap {pk e : DY.Bytes} (hpk : AgreesG6 pk) (he : AgreesG6 e) :
    AgreesG6 (DY.PQKem.kemEncap pk e).1 ∧ AgreesG6 (DY.PQKem.kemEncap pk e).2 := by
  refine ⟨fun interp S g => ?_, fun interp S g => ?_⟩
  · unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec _) =
           ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec _)
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]
    have h1 := hpk interp S g; have h2 := he interp S g
    unfold gamma' at h1 h2; simp only [h1, h2]
  · unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec _) =
           ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec _)
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]
    have h1 := hpk interp S g; have h2 := he interp S g
    unfold gamma' at h1 h2; simp only [h1, h2]

private theorem agreesG6_sign {sk n m : DY.Bytes}
    (hsk : AgreesG6 sk) (hn : AgreesG6 n) (hm : AgreesG6 m) :
    AgreesG6 (DY.Signature.sign sk n m) := by
  intro interp S g
  rw [gamma'_sign, gamma'_sign]
  unfold gamma
  rw [hsk interp S g, hn interp S g, hm interp S g]

private theorem agreesG6_spqrInit {a p : DY.Bytes} (ha : AgreesG6 a) (hp : AgreesG6 p) :
    AgreesG6 (DY.Spqr.spqrInit a p) := by
  intro interp S g
  unfold gamma' DY.Spqr.spqrInit
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit]
  have h1 := ha interp S g; have h2 := hp interp S g
  unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_spqrChainKey {a p i : DY.Bytes}
    (ha : AgreesG6 a) (hp : AgreesG6 p) (hi : AgreesG6 i) :
    AgreesG6 (DY.Spqr.spqrChainKey a p i) := by
  intro interp S g
  unfold gamma' DY.Spqr.spqrChainKey
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey]
  have h1 := ha interp S g; have h2 := hp interp S g; have h3 := hi interp S g
  unfold gamma' at h1 h2 h3; rw [h1, h2, h3]

private theorem agreesG6_spqrSend_init {a p c : DY.Bytes}
    (ha : AgreesG6 a) (hp : AgreesG6 p) (hc : AgreesG6 c) :
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).1 ∧
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).2.1 ∧
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).2.2 := by
  have hst := agreesG6_spqrInit ha hp
  refine ⟨fun interp S g => ?_, ?_, fun interp S g => ?_⟩
  · unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState]
    have h1 := hst interp S g; have h2 := hc interp S g; unfold gamma' at h1 h2; rw [h1, h2]
  · unfold DY.Spqr.spqrSend DY.Spqr.spqrInit
    dsimp only
    rw [DY.BytesView.view_pack]
    exact agreesG6_spqrChainKey ha hp (agreesG6_lit _)
  · unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg]
    have h1 := hst interp S g; have h2 := hc interp S g; unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_spqrSend_step {st c : DY.Bytes}
    (hnone : st.view? DY.Spqr.InitState.SubF = none)
    (hst : AgreesG6 st) (hc : AgreesG6 c) :
    AgreesG6 (DY.Spqr.spqrSend st c).1 ∧
    AgreesG6 (DY.Spqr.spqrSend st c).2.1 ∧
    AgreesG6 (DY.Spqr.spqrSend st c).2.2 := by
  refine ⟨fun interp S g => ?_, fun interp S g => ?_, fun interp S g => ?_⟩
  · unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState]
    have h1 := hst interp S g; have h2 := hc interp S g; unfold gamma' at h1 h2; rw [h1, h2]
  · unfold gamma' DY.Spqr.spqrSend
    dsimp only
    rw [hnone]
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey]
    have h1 := hst interp S g; have h2 := hc interp S g; unfold gamma' at h1 h2; rw [h1, h2]
  · unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg]
    have h1 := hst interp S g; have h2 := hc interp S g; unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_hkdfBlock1 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock1 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat hl (agreesG6_lit _))

private theorem agreesG6_hkdfBlock2 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock2 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat (agreesG6_hkdfBlock1 hp hl) (agreesG6_concat hl (agreesG6_lit _)))

private theorem agreesG6_hkdfBlock3 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock3 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat (agreesG6_hkdfBlock2 hp hl) (agreesG6_concat hl (agreesG6_lit _)))

private theorem agreesG6_createChain_dhPk {rk a b : DY.Bytes}
    (hrk : AgreesG6 rk) (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    AgreesG6 (createChain rk (DY.DiffieHellman.dhPk a) b).2 := by
  have hp := agreesG6_hmac hrk (agreesG6_agree_dhPk ha hb)
  exact ⟨agreesG6_hkdfBlock1 hp (agreesG6_lit _), agreesG6_hkdfBlock2 hp (agreesG6_lit _)⟩

private theorem agreesG6_trMsgKeys {salt seed : DY.Bytes}
    (hs : AgreesG6 salt) (hd : AgreesG6 seed) :
    AgreesG6 (trMsgKeys salt seed).cipherKey ∧
    AgreesG6 (trMsgKeys salt seed).macKey ∧
    AgreesG6 (trMsgKeys salt seed).iv := by
  have hp := agreesG6_hmac hs hd
  exact ⟨agreesG6_hkdfBlock1 hp (agreesG6_lit _),
    agreesG6_hkdfBlock2 hp (agreesG6_lit _),
    agreesG6_hkdfBlock3 hp (agreesG6_lit _)⟩

private theorem agreesG6_computeMac {mk a b w : DY.Bytes}
    (hmk : AgreesG6 mk) (ha : AgreesG6 a) (hb : AgreesG6 b) (hw : AgreesG6 w) :
    AgreesG6 (computeMac mk a b w) :=
  agreesG6_trunc8 (agreesG6_hmac hmk (agreesG6_concat ha (agreesG6_concat hb hw)))

private theorem gClean6_σ_lt22 (g : Ghost) {t n : Nat} (ht : t < 22) :
    (gClean6 g).σ t n = g.σ t n := by
  rw [gClean6_σ_lt55 g (by omega)]
  unfold gClean; simp [ht]

private theorem gamma'_gClean6_rand_lt22 (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' interp S (gClean6 g) (randTerm t n) = gamma' interp S g (randTerm t n) := by
  by_cases h0 : n = 0
  · subst h0
    unfold gamma' randTerm
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom (gClean6 g)),
        DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g)]
    rfl
  · rw [gamma'_randTerm_nz interp S (gClean6 g) h0, gamma'_randTerm_nz interp S g h0,
        gClean6_σ_lt22 g ht]

private theorem gamma'_gClean6_dhPk_lt22 (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk (randTerm t n)) =
      gamma' interp S g (DY.DiffieHellman.dhPk (randTerm t n)) := by
  unfold gamma'
  change ((({ sk := randTerm t n } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec _) =
         ((({ sk := randTerm t n } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec _)
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk]
  have := gamma'_gClean6_rand_lt22 (n := n) interp S g ht; unfold gamma' at this; rw [this]

private theorem ghostAndSemMatchSetup_gClean6_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean6 g) := by
  refine ⟨?_, ?_, hsetup.2.2⟩
  · intro p hp_mem
    have hp_r0 : p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
      rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at hp_mem
    have hlt : p.1 < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_r0
      rcases hp_r0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [gClean6_σ_lt22 g hlt]
    exact hsetup.1 p hp_mem
  · intro t ht
    have h1 := hsetup.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    suffices hEq : gamma' interp S (gClean6 g) t = gamma' interp S g t by
      unfold gamma at h1 ⊢; rw [hEq]; exact h1
    rcases ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm
      rw [setupPublic_eq_of_fits hp 5, setupPublic_r0_5]
      have hmsg : gamma' interp S (gClean6 g) (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) =
          gamma' interp S g (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) := by
        unfold DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
        rw [gamma'_concat, gamma'_concat, gamma'_literalToBytes, gamma'_literalToBytes,
            gamma'_gClean6_dhPk_lt22 interp S g (by decide)]
      rw [gamma'_sign, gamma'_sign]
      unfold gamma
      rw [gamma'_gClean6_rand_lt22 interp S g (by decide),
          gamma'_gClean6_rand_lt22 interp S g (by decide), hmsg]
    · unfold ProtocolSetup.pqpkPubTerm
      rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
      rw [gamma'_kemPk, gamma'_kemPk, gamma'_gClean6_rand_lt22 interp S g (by decide)]
    · unfold ProtocolSetup.pqpkSigTerm
      rw [setupPublic_eq_of_fits hp 7, setupPublic_r0_7]
      have hmsg : gamma' interp S (gClean6 g) (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) =
          gamma' interp S g (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
        unfold DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
        rw [gamma'_concat, gamma'_concat, gamma'_literalToBytes, gamma'_literalToBytes,
            gamma'_kemPk, gamma'_kemPk, gamma'_gClean6_rand_lt22 interp S g (by decide)]
      rw [gamma'_sign, gamma'_sign]
      unfold gamma
      rw [gamma'_gClean6_rand_lt22 interp S g (by decide),
          gamma'_gClean6_rand_lt22 interp S g (by decide), hmsg]

/-! ## 3. Steps `s4WsClean`, `s5WsClean`, Traces `tr5WsClean`, `tr6WsClean`, and Pure Forms -/

@[expose] def s4WsClean : Step := s0Clean

@[expose] def s5WsClean : Step := .messageEncrypt "alice" 63 64 66

@[expose] def ss6WsClean : List Step :=
  [s0Clean, s1Clean 64, s2Clean 64, s3Clean, s4WsClean, s5WsClean]

noncomputable def o2WsClean : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  Symbolic.Swarm.COMPOSED.CompTrace.aliceOut (tr4Clean 64 64)
    ikASkClean ikBPkClean spkBPkClean pqpkBClean none

noncomputable def stA2WsClean : TRState :=
  localAliceStartState (tr4Clean 64 64) "bob" o2WsClean

noncomputable def tr5WsClean : ExecTrace :=
  localAliceStartTr (tr4Clean 64 64) "alice" "bob" o2WsClean

noncomputable def salt5WsClean : DY.Bytes :=
  (DY.Spqr.spqrSend stA2WsClean.spqr (randTerm 65 64)).2.1

noncomputable def stA2'WsClean : TRState :=
  localEncState stA2WsClean (randTerm 65 64)

noncomputable def m5WsClean : DY.Bytes :=
  localEncMsg stA2WsClean (randTerm 65 64) salt5WsClean (randTerm 64 32)

noncomputable def tr6WsClean : ExecTrace :=
  localEncTr tr5WsClean "alice" 63 64 stA2WsClean salt5WsClean

noncomputable def vis6WsClean : List VisEntry :=
  vis4Clean 64 64 ++
    stepView s4WsClean (tr4Clean 64 64)
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4) ++
    stepView s5WsClean tr5WsClean
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5)

noncomputable def x81Clean : PreKeyRep :=
  ⟨o2WsClean.ek, o2WsClean.ct, m1Clean 64⟩

theorem x81Clean_msg : x81Clean.msg = m1Clean 64 := by unfold x81Clean; rfl

-- Self-contained pure computable counterparts (concrete trace lengths 22, 55, 64)
private def o1Pure : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  let ek := randTerm 22 32
  let e := randTerm 23 32
  let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e
  { ikA := DY.DiffieHellman.dhPk ikASkClean, ikB := ikBPkClean, spk := spkBPkClean,
    pqpk := pqpkBClean, opk := none, ek := DY.DiffieHellman.dhPk ek, ct, keys }

private def stA0Pure : TRState :=
  let dhsA := randTerm 24 32
  let (rkA, cksA) := createChain o1Pure.keys.rk o1Pure.spk dhsA
  { peer := "bob", myIk := DY.Libsignal.PQXDH.serializedIk o1Pure.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk o1Pure.ikB,
    rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o1Pure.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o1Pure.spk, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B }

private def salt1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 64)).2.1
private def stA1Pure : TRState := localEncState stA0Pure (randTerm 32 64)
private def msg1Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA0Pure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def m1Pure : DY.Bytes := localEncMsg stA0Pure (randTerm 32 64) salt1Pure (randTerm 31 32)

private def salt2Pure : DY.Bytes := (DY.Spqr.spqrSend stA1Pure.spqr (randTerm 39 64)).2.1
private def msg2Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)
private def m2Pure : DY.Bytes := localEncMsg stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)

private def o2WsPure : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  let ek := randTerm 55 32
  let e := randTerm 56 32
  let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e
  { ikA := DY.DiffieHellman.dhPk ikASkClean, ikB := ikBPkClean, spk := spkBPkClean,
    pqpk := pqpkBClean, opk := none, ek := DY.DiffieHellman.dhPk ek, ct, keys }

private def stA2WsPure : TRState :=
  let dhsA := randTerm 57 32
  let (rkA, cksA) := createChain o2WsPure.keys.rk o2WsPure.spk dhsA
  { peer := "bob", myIk := DY.Libsignal.PQXDH.serializedIk o2WsPure.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk o2WsPure.ikB,
    rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o2WsPure.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o2WsPure.spk, chainKey := o2WsPure.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit o2WsPure.keys.pqr spqrA2B }

private def salt5WsPure : DY.Bytes :=
  (DY.Spqr.spqrSend stA2WsPure.spqr (randTerm 65 64)).2.1

private def stA2'WsPure : TRState :=
  localEncState stA2WsPure (randTerm 65 64)

private def m5WsPure : DY.Bytes :=
  localEncMsg stA2WsPure (randTerm 65 64) salt5WsPure (randTerm 64 32)

private theorem o1_eq_pure : oClean = o1Pure := by
  unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut Symbolic.Swarm.COMPOSED.CompTrace.mkRand o1Pure
  rw [setupTrace_r0_len]; rfl

private theorem stA0_eq_pure : stA0Clean = stA0Pure := by
  unfold stA0Clean localAliceStartState stA0Pure; rw [setupTrace_r0_len, o1_eq_pure]

private theorem salt1_eq_pure : salt1Clean 64 = salt1Pure := by
  unfold salt1Clean salt1Pure coins1Clean; rw [stA0_eq_pure]

private theorem stA1_eq_pure : stA1Clean 64 = stA1Pure := by
  unfold stA1Clean stA1Pure coins1Clean; rw [stA0_eq_pure]

private theorem msg1_eq_pure : msg1Clean 64 = msg1Pure := by
  unfold msg1Clean msg1Pure coins1Clean; rw [stA0_eq_pure, salt1_eq_pure]

private theorem m1_eq_pure : m1Clean 64 = m1Pure := by
  unfold m1Clean m1Pure coins1Clean; rw [stA0_eq_pure, salt1_eq_pure]

private theorem salt2_eq_pure : salt2Clean 64 64 = salt2Pure := by
  unfold salt2Clean salt2Pure spqrA1Clean coins1Clean coins2Clean; rw [stA0_eq_pure]; rfl

private theorem msg2_eq_pure : msg2Clean 64 64 = msg2Pure := by
  unfold msg2Clean msg2Pure coins2Clean; rw [stA1_eq_pure, salt2_eq_pure]

private theorem m2_eq_pure : m2Clean 64 64 = m2Pure := by
  unfold m2Clean m2Pure coins2Clean; rw [stA1_eq_pure, salt2_eq_pure]

private theorem agreesG6_s1_bundle :
    AgreesG6 oClean.ek ∧ AgreesG6 oClean.ct ∧
    AgreesG6 (DY.DiffieHellman.dhPk stA0Clean.dhs) ∧
    AgreesG6 (pqm1Clean 64) ∧
    AgreesG6 (msg1Clean 64).wire ∧ AgreesG6 (msg1Clean 64).mac ∧
    AgreesG6 (msg1Clean 64).ciphertext ∧ AgreesG6 (m1Clean 64) ∧
    AgreesG6 (msg2Clean 64 64).wire ∧ AgreesG6 (msg2Clean 64 64).mac ∧
    AgreesG6 (msg2Clean 64 64).ciphertext ∧ AgreesG6 (msg2Clean 64 64).ratchetKey ∧
    AgreesG6 (msg2Clean 64 64).pqRatchet ∧ AgreesG6 (m2Clean 64 64) := by
  have h0 : AgreesG6 ikASkClean := agreesG6_randTerm (by decide)
  have h5 : AgreesG6 ikBSkClean := agreesG6_randTerm (by decide)
  have h10 : AgreesG6 spkBSkClean := agreesG6_randTerm (by decide)
  have h16 : AgreesG6 pqskBClean := agreesG6_randTerm (by decide)
  have h22 : AgreesG6 (randTerm 22 32) := agreesG6_randTerm (by decide)
  have h23 : AgreesG6 (randTerm 23 32) := agreesG6_randTerm (by decide)
  have h24 : AgreesG6 (randTerm 24 32) := agreesG6_randTerm (by decide)
  have h31 : AgreesG6 (randTerm 31 32) := agreesG6_randTerm (by decide)
  have h32 : AgreesG6 (randTerm 32 64) := agreesG6_randTerm (by decide)
  have h38 : AgreesG6 (randTerm 38 32) := agreesG6_randTerm (by decide)
  have h39 : AgreesG6 (randTerm 39 64) := agreesG6_randTerm (by decide)
  have hserA : AgreesG6 stA0Pure.myIk := agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk h0)
  have hserB : AgreesG6 stA0Pure.peerIk := agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk h5)
  have ⟨hct, hss⟩ := agreesG6_kemEncap (agreesG6_kemPk h16) h23
  have hikm : AgreesG6 (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) ikASkClean)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk ikBSkClean) (randTerm 22 32))
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) (randTerm 22 32))
      none
      (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskBClean) (randTerm 23 32)).2) :=
    agreesG6_concat (agreesG6_lit _)
      (agreesG6_concat (agreesG6_agree_dhPk h10 h0)
        (agreesG6_concat (agreesG6_agree_dhPk h5 h22)
          (agreesG6_concat (agreesG6_agree_dhPk h10 h22) hss)))
  have hpqPrk : AgreesG6 (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) ikASkClean)
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk ikBSkClean) (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) (randTerm 22 32))
        none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskBClean) (randTerm 23 32)).2)) :=
    agreesG6_hmac (agreesG6_lit _) hikm
  have hrk : AgreesG6 o1Pure.keys.rk :=
    agreesG6_hkdfBlock1 hpqPrk (agreesG6_lit _)
  have hck : AgreesG6 o1Pure.keys.ck :=
    agreesG6_hkdfBlock2 hpqPrk (agreesG6_lit _)
  have hpqr : AgreesG6 o1Pure.keys.pqr :=
    agreesG6_hkdfBlock3 hpqPrk (agreesG6_lit _)
  have ⟨_, hcks0⟩ := agreesG6_createChain_dhPk hrk h10 h24
  have hseed1 : AgreesG6 (kdfCk stA0Pure.cks).2 := agreesG6_hmac hcks0 (agreesG6_lit _)
  have hcks1 : AgreesG6 stA1Pure.cks := agreesG6_hmac hcks0 (agreesG6_lit _)
  have hseed2 : AgreesG6 (kdfCk stA1Pure.cks).2 := agreesG6_hmac hcks1 (agreesG6_lit _)
  have ⟨hspqr1, hsalt1, hpqm1⟩ : AgreesG6 stA1Pure.spqr ∧ AgreesG6 salt1Pure ∧
      AgreesG6 (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 64)).2.2 :=
    agreesG6_spqrSend_init hpqr (agreesG6_lit _) h32
  have ⟨_, hsalt2, hpqm2⟩ := agreesG6_spqrSend_step
    (DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
      ({ st := DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B, coins := randTerm 32 64 } :
        DY.Spqr.SendState.SubF DY.Bytes))
    hspqr1 h39
  have ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := agreesG6_trMsgKeys hsalt1 hseed1
  have ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := agreesG6_trMsgKeys hsalt2 hseed2
  have hdhsPk := agreesG6_dhPk h24
  have hct1 := agreesG6_symEnc hmk1_ck hmk1_iv h31
  have hwire1 := agreesG6_trWireMsg (v := messageVersion) (c := 0) (pc := 0)
    (ev := DY.TrWire.canonicalVariation) hdhsPk hct1 hpqm1
  have hmac1 := agreesG6_computeMac hmk1_mk hserA hserB hwire1
  have hm1 := agreesG6_concat hwire1 hmac1
  have hct2 := agreesG6_symEnc hmk2_ck hmk2_iv h38
  have hwire2 := agreesG6_trWireMsg (v := messageVersion) (c := 1) (pc := 0)
    (ev := DY.TrWire.canonicalVariation) hdhsPk hct2 hpqm2
  have hmac2 := agreesG6_computeMac hmk2_mk hserA hserB hwire2
  have hm2 := agreesG6_concat hwire2 hmac2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o1_eq_pure]; exact agreesG6_dhPk h22
  · rw [o1_eq_pure]; exact hct
  · rw [stA0_eq_pure]; exact hdhsPk
  · unfold pqm1Clean coins1Clean; rw [stA0_eq_pure]; exact hpqm1
  · rw [msg1_eq_pure]; exact hwire1
  · rw [msg1_eq_pure]; exact hmac1
  · rw [msg1_eq_pure]; exact hct1
  · rw [m1_eq_pure]; exact hm1
  · rw [msg2_eq_pure]; exact hwire2
  · rw [msg2_eq_pure]; exact hmac2
  · rw [msg2_eq_pure]; exact hct2
  · rw [msg2_eq_pure]; exact hdhsPk
  · rw [msg2_eq_pure]; exact hpqm2
  · rw [m2_eq_pure]; exact hm2

private theorem o2WsClean_eq_pure : o2WsClean = o2WsPure := by
  unfold o2WsClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut Symbolic.Swarm.COMPOSED.CompTrace.mkRand o2WsPure
  rw [tr4Clean_len]; rfl

private theorem stA2WsClean_eq_pure : stA2WsClean = stA2WsPure := by
  unfold stA2WsClean localAliceStartState stA2WsPure; rw [tr4Clean_len, o2WsClean_eq_pure]

private theorem salt5WsClean_eq_pure : salt5WsClean = salt5WsPure := by
  unfold salt5WsClean salt5WsPure; rw [stA2WsClean_eq_pure]

private theorem stA2'WsClean_eq_pure : stA2'WsClean = stA2'WsPure := by
  unfold stA2'WsClean stA2'WsPure; rw [stA2WsClean_eq_pure]

private theorem m5WsClean_eq_pure : m5WsClean = m5WsPure := by
  unfold m5WsClean m5WsPure; rw [stA2WsClean_eq_pure, salt5WsClean_eq_pure]

private theorem rawOut_setup_eq : rawOut (setupTrace r0) = oClean := by
  rw [o1_eq_pure]
  unfold rawOut Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceOut o1Pure
    ikASkClean ikBPkClean spkBPkClean pqpkBClean
  rw [setupTrace_r0_len]

private theorem rawSt0_setup_eq : rawSt0 (setupTrace r0) = stA0Clean := by
  rw [stA0_eq_pure]
  unfold rawSt0 Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceStartState stA0Pure
  rw [rawOut_setup_eq, o1_eq_pure, setupTrace_r0_len]

private theorem rawOut_tr4_eq : rawOut (tr4Clean 64 64) = o2WsClean := by
  rw [o2WsClean_eq_pure]
  unfold rawOut Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceOut o2WsPure
    ikASkClean ikBPkClean spkBPkClean pqpkBClean
  rw [tr4Clean_len]

private theorem rawSt0_tr4_eq : rawSt0 (tr4Clean 64 64) = stA2WsClean := by
  rw [stA2WsClean_eq_pure]
  unfold rawSt0 Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceStartState stA2WsPure
  rw [rawOut_tr4_eq, o2WsClean_eq_pure, tr4Clean_len]

private theorem stA1Clean_eq_encSt : stA1Clean 64 = encSt tr1Clean stA0Clean 64 := by
  unfold stA1Clean localEncState coins1Clean encSt; rw [tr1Clean_len]

private theorem stA2Clean_eq_encSt : stA2Clean 64 64 = encSt (tr2Clean 64) (stA1Clean 64) 64 := by
  unfold stA2Clean localEncState coins2Clean encSt; rw [tr2Clean_len]

private theorem m1Clean_eq_raw : m1Clean 64 = rawEncOut tr1Clean stA0Clean 64 := by
  unfold m1Clean localEncMsg coins1Clean salt1Clean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]
  rw [tr1Clean_len]

private theorem m2Clean_eq_raw : m2Clean 64 64 = rawEncOut (tr2Clean 64) (stA1Clean 64) 64 := by
  have hsp : spqrA1Clean 64 = (stA1Clean 64).spqr := rfl
  unfold m2Clean localEncMsg coins2Clean salt2Clean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]
  rw [hsp, tr2Clean_len]

theorem tr5WsClean_len : tr5WsClean.length = 64 := by
  have h := tr4Clean_len 64 64
  simp only [tr5WsClean, localAliceStartTr, length_append_entry]; omega

theorem tr6WsClean_len : tr6WsClean.length = 71 := by
  have h := tr5WsClean_len
  simp only [tr6WsClean, localEncTr, length_append_entry]; omega

private theorem stA2'WsClean_eq_encSt : stA2'WsClean = encSt tr5WsClean stA2WsClean 64 := by
  unfold stA2'WsClean localEncState encSt; rw [tr5WsClean_len]

private theorem m5WsClean_eq_raw : m5WsClean = rawEncOut tr5WsClean stA2WsClean 64 := by
  unfold m5WsClean localEncMsg salt5WsClean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]
  rw [tr5WsClean_len]

private theorem lift04 {E : Type} [DY.ExecTraceTypes.Has E] {i : Nat} {e : E}
    (h : ((setupTrace r0).at? i : Option E) = some e) :
    ((tr4Clean 64 64).at? i : Option E) = some e := by
  have hstep_le : ∀ {F : Type} [DY.ExecTraceTypes.Has F] (a b : ExecTrace) (x : F),
      a ≤ b → a ≤ b.append x :=
    fun a b x hab => DY.Trace.le_trans a b (b.append x) hab (DY.Trace.append_le b x)
  have hle : setupTrace r0 ≤ tr4Clean 64 64 := by
    have h1 : setupTrace r0 ≤ tr1Clean := by
      unfold tr1Clean localAliceStartTr
      exact hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _
        (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (DY.Trace.le_refl _)))))))))
    have h2 : tr1Clean ≤ tr2Clean 64 := by
      unfold tr2Clean localEncTr
      exact hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _
        (hstep_le _ _ _ (hstep_le _ _ _ (DY.Trace.le_refl _)))))))
    have h3 : tr2Clean 64 ≤ tr3Clean 64 64 := by
      unfold tr3Clean localEncTr
      exact hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _
        (hstep_le _ _ _ (hstep_le _ _ _ (DY.Trace.le_refl _)))))))
    have h4 : tr3Clean 64 64 ≤ tr4Clean 64 64 := by
      unfold tr4Clean; dsimp only
      exact hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _
        (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (hstep_le _ _ _ (DY.Trace.le_refl _))))))))))
    exact DY.Trace.le_trans _ _ _ h1 (DY.Trace.le_trans _ _ _ h2 (DY.Trace.le_trans _ _ _ h3 h4))
  have hlt : i < (setupTrace r0).length := by
    by_contra hge
    rw [Symbolic.Swarm.CREF.at?_ge_length _ (Nat.le_of_not_lt hge)] at h; cases h
  have hlt4 : i < (tr4Clean 64 64).length := by
    have := setupTrace_r0_len; have := tr4Clean_len 64 64; omega
  simp only [DY.Trace.at?, hlt, hlt4, ↓reduceDIte] at h ⊢
  rwa [← DY.Trace.at_le (setupTrace r0) (tr4Clean 64 64) i hlt hle]

theorem s4WsClean_runs :
    s4WsClean.ok (tr4Clean 64 64) = true ∧ s4WsClean.next (tr4Clean 64 64) = tr5WsClean := by
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr, DY.Trace.length_eq_1]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; simp [hl1]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; simp [hl2]
  have hat4 : (tr4Clean 64 64).at? 4 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "alice" { kind := .identity, sk := ikASkClean }) := by
    refine lift04 ?_
    rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
      Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    unfold setupTr1 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; dsimp only
    rw [DY.Trace.length_eq_1]
    exact at?_append_eq_of_eq _ _ (by simp only [DY.Trace.length_eq_1, length_append_entry])
  have hat6 : (tr4Clean 64 64).at? 6 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP
        (.IdentityRegistered "bob" ikBPkClean (DY.Signature.vk ikBSkClean) true)) := by
    refine lift04 ?_
    rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
      Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)])
    unfold setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; dsimp only; rw [hl1]
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    exact at?_append_eq_of_eq _ _ (by simp only [hl1, length_append_entry])
  have hat14 : (tr4Clean 64 64).at? 14 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE spkBPkClean) := by
    refine lift04 ?_
    rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  have hat15 : (tr4Clean 64 64).at? 15 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE (setupPublic r0 5)) := by
    refine lift04 ?_
    rw [setupPublic_r0_5, setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  have hat20 : (tr4Clean 64 64).at? 20 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE pqpkBClean) := by
    refine lift04 ?_
    rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
  have hat21 : (tr4Clean 64 64).at? 21 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE (setupPublic r0 7)) := by
    refine lift04 ?_
    rw [setupPublic_r0_7, setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
  have hv_spk : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeEC spkBPkClean) (setupPublic r0 5) = true := by
    rw [setupPublic_r0_5]; exact DY.Signature.verify_sign _ _ _
  have hv_pq : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeKEM pqpkBClean) (setupPublic r0 7) = true := by
    rw [setupPublic_r0_7]; exact DY.Signature.verify_sign _ _ _
  have hlow : DY.X25519.x25519LowOrder spkBPkClean = false := by
    change DY.X25519.x25519LowOrder (DY.DiffieHellman.dhPk spkBSkClean) = false
    have hv_var : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    have hv_lit : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.Literal.Literal.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    unfold DY.X25519.x25519LowOrder DY.X25519.normalizeX25519Key
    dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
    rw [hv_var, hv_lit]
  have hrun := Symbolic.Proofs.Tests.Shared.Composed.Runs.Runs.aliceStart
    (h := (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    hat4 hat6 hat14 hat15 hat20 hat21 hv_spk hv_pq rfl hlow
  have hok_eq := Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_ok
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (tr4Clean 64 64)
  have hnext_eq := Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (tr4Clean 64 64)
  have h1 : ((DY.Libsignal.Composed.aliceStart "alice" "bob" 4 6 ⟨14, 15, 20, 21, none⟩).run
      (tr4Clean 64 64)).1.isSome = true := by
    rw [hrun.1]; rfl
  exact ⟨hok_eq.trans h1, hnext_eq.trans hrun.2⟩

theorem s5WsClean_runs :
    s5WsClean.ok tr5WsClean = true ∧ s5WsClean.next tr5WsClean = tr6WsClean := by
  have hst : (tr5WsClean.at? 63 : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE "alice" stA2WsClean) := by
    unfold tr5WsClean localAliceStartTr stA2WsClean
    exact at?_append_eq_of_eq _ _ (by simp [tr4Clean_len])
  have h := messageEncrypt_clean_runs (cl := 64) (pqIdx := 66) hst (by decide)
    (by rw [tr5WsClean_len])
  simpa [s5WsClean, tr6WsClean, salt5WsClean, tr5WsClean_len] using h

theorem runTrace_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) :
    runTrace r ss6WsClean = tr6WsClean := by
  unfold runTrace ss6WsClean
  rw [setupTrace_eq_of_fits hp]
  dsimp only [runSteps]
  rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2, (s3Clean_runs 64 64).2,
      s4WsClean_runs.2, s5WsClean_runs.2]

theorem honestSaltsOf_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) :
    honestSaltsOf r ss6WsClean = [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64, salt5WsClean] := by
  unfold honestSaltsOf ss6WsClean
  rw [setupTrace_eq_of_fits hp]
  rw [honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2,
      honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_1]
  rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2, (s3Clean_runs 64 64).2,
      s4WsClean_runs.2]
  have hp0 : s0Clean.publishedSpqrKey? (setupTrace r0) = none := rfl
  have hp3 : s3Clean.publishedSpqrKey? (tr3Clean 64 64) = none := rfl
  have hp4 : s4WsClean.publishedSpqrKey? (tr4Clean 64 64) = none := rfl
  have hp1 : (s1Clean 64).publishedSpqrKey? tr1Clean = some (salt1Clean 64) := by
    have hne : (33 : Nat) ≠ DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx tr1Clean := by
      unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx; rw [tr1Clean_len]; decide
    have hidx : DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr1Clean = 33 := by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [tr1Clean_len]
    unfold s1Clean Step.publishedSpqrKey?; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hidx]
    change ((s1Clean 64).next tr1Clean).getMessageSentAt 33 = some (salt1Clean 64)
    rw [(s1Clean_runs 64).2, DY.Trace.getMessageSentAt_eq_1]
    unfold tr2Clean localEncTr; dsimp only
    have hlen := tr1Clean_len
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        at?_append_eq_of_eq _ _ (by simp only [hlen, length_append_entry])]
    unfold salt1Clean coins1Clean; rw [hlen]; rfl
  have hp2 : (s2Clean 64).publishedSpqrKey? (tr2Clean 64) = some (salt2Clean 64 64) := by
    have hne : (40 : Nat) ≠ DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx (tr2Clean 64) := by
      unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx; rw [tr2Clean_len]; decide
    have hidx : DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx (tr2Clean 64) = 40 := by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [tr2Clean_len]
    unfold s2Clean Step.publishedSpqrKey?; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hidx]
    change ((s2Clean 64).next (tr2Clean 64)).getMessageSentAt 40 = some (salt2Clean 64 64)
    rw [(s2Clean_runs 64 64).2, DY.Trace.getMessageSentAt_eq_1]
    unfold tr3Clean localEncTr; dsimp only
    have hlen := tr2Clean_len 64
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        at?_append_eq_of_eq _ _ (by simp only [hlen, length_append_entry])]
    unfold salt2Clean coins2Clean; rw [hlen]; rfl
  have hp5 : s5WsClean.publishedSpqrKey? tr5WsClean = some salt5WsClean := by
    have hne : (66 : Nat) ≠ DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx tr5WsClean := by
      unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx; rw [tr5WsClean_len]; decide
    have hidx : DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr5WsClean = 66 := by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [tr5WsClean_len]
    unfold s5WsClean Step.publishedSpqrKey?; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hidx]
    change (s5WsClean.next tr5WsClean).getMessageSentAt 66 = some salt5WsClean
    rw [s5WsClean_runs.2, DY.Trace.getMessageSentAt_eq_1]
    unfold tr6WsClean localEncTr; dsimp only
    have hlen := tr5WsClean_len
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen, length_append_entry]; omega),
        at?_append_eq_of_eq _ _ (by simp only [hlen, length_append_entry])]
    unfold salt5WsClean; rw [hlen]; rfl
  simp [hp0, hp1, hp2, hp3, hp4, hp5]

theorem storedSecrets_tr6WsClean_eq :
    storedSecrets tr6WsClean = setupSecrets4 := by
  have hrnd : ∀ (tr : ExecTrace) (n : Nat),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE n)) = storedSecrets tr := by
    intro tr n; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  have hnet : ∀ (tr : ExecTrace) (m : DY.Bytes),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.NetE m)) = storedSecrets tr := by
    intro tr m; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  have hevp : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev)) = storedSecrets tr := by
    intro tr ev; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  have hevt : ∀ (tr : ExecTrace) (ev : DY.Libsignal.TripleRatchet.TREvent),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE ev)) = storedSecrets tr := by
    intro tr ev; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  have hevc : ∀ (tr : ExecTrace) (ev : DY.Libsignal.Composed.ComposedEvent),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.CEvE ev)) = storedSecrets tr := by
    intro tr ev; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  have hstt : ∀ (tr : ExecTrace) (me : DY.Participant) (s : TRState),
      storedSecrets (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE me s)) = storedSecrets tr := by
    intro tr me s; unfold storedSecrets; rw [filterMap_range_pqSt_append]; exact List.append_nil _
  unfold tr6WsClean tr5WsClean localEncTr localAliceStartTr; dsimp only
  simp only [hrnd, hnet, hevp, hevt, hevc, hstt, storedSecrets_tr4Clean_eq, storedSecrets_tr3Clean_eq]
  rfl

theorem storedStates_tr6WsClean_eq :
    storedStates r0 tr6WsClean =
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩,
       ⟨"bob", stB3Clean 64 64⟩, ⟨"alice", stA2WsClean⟩, ⟨"alice", stA2'WsClean⟩] := by
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
      (h : (setupTrace r0).length ≤ tr.length),
      storedStates r0 (tr.append e) = storedStates r0 tr ++
        match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
            Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
        | none => []
        | some entry => [entry.st] :=
    fun tr e h => filterMap_newIndices_trSt_append (setupTrace r0) tr e h
  have htrst : ∀ p st,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.TRStE p st) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [⟨p, st⟩] := fun _ _ => rfl
  have hrnd : ∀ n,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.RndE n) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [] := fun _ => rfl
  have hnet : ∀ m,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.NetE m) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [] := fun _ => rfl
  have hpq : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [] := fun _ => rfl
  have htr : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.TREvE ev) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [] := fun _ => rfl
  have hce : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Swarm.COMPOSED.CompTrace.CEvE ev) : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with
       | none => [] | some entry => [entry.st]) = [] := fun _ => rfl
  have hlen0 := setupTrace_r0_len
  have hlen4 := tr4Clean_len 64 64
  have hlen5 := tr5WsClean_len
  unfold tr6WsClean localEncTr; dsimp only
  repeat rw [hstep _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen5]; omega)]
  unfold tr5WsClean localAliceStartTr; dsimp only
  repeat rw [hstep _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen4]; omega)]
  rw [storedStates_tr4Clean_eq]
  simp only [htrst, hrnd, hnet, hpq, htr, hce, List.append_nil, List.nil_append, List.cons_append,
    length_append_entry, hlen4]
  rfl

private theorem pqSt_append_ne_ws {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (i : Nat)
    (hprev : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((tr.append e).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  by_cases hlt : i < tr.length
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hlt]; exact hprev
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_eq tr e heq]; exact hnone
    · exact Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by rw [length_append_entry]; omega)

theorem noPostPqSt_tr6WsClean (i : Nat) (hi : 22 ≤ i) :
    tr6WsClean.getLocalStateAt PQXDHState i = none := by
  have h4 : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr4Clean i hi
    unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl
    | some _ => rw [hq] at h; cases h
  have h5 : (tr5WsClean.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr5WsClean localAliceStartTr; dsimp only
    exact pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i
      (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i
        (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i h4
          rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
  have h6 : (tr6WsClean.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr6WsClean localEncTr; dsimp only
    exact pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i
      (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i (pqSt_append_ne_ws _ _ i
        (pqSt_append_ne_ws _ _ i h5 rfl) rfl) rfl) rfl) rfl) rfl) rfl
  unfold DY.ExecTrace.getLocalStateAt
  rw [h6]; rfl

theorem stepView_s4WsClean_eq :
    stepView s4WsClean (tr4Clean 64 64)
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4) =
      { kind := .recv,
        terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm 55 32) ::
      (kyberCoinEntries (randTerm 56 32) ++
        [{ rngEntry (randTerm 57 32) with anchor := some 60 }]) := by
  unfold stepView
  simp only [s4WsClean_runs.1, ↓reduceIte, s4WsClean_runs.2]
  dsimp only [s4WsClean, s0Clean]
  unfold tr5WsClean
  rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr, tr4Clean_len]
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr, DY.Trace.length_eq_1]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; simp [hl1]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; simp [hl2]
  have h14 : (tr4Clean 64 64).getMessageSentAt 14 = some spkBPkClean := by
    simp only [DY.Trace.getMessageSentAt_eq_1]
    have h0 : ((setupTrace r0).at? 14 : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.COMPOSED.CompTrace.NetE spkBPkClean) := by
      rw [setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
      unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
      exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
    rw [lift04 h0]
  have h15 : (tr4Clean 64 64).getMessageSentAt 15 = some (setupPublic r0 5) := by
    simp only [DY.Trace.getMessageSentAt_eq_1]
    have h0 : ((setupTrace r0).at? 15 : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.COMPOSED.CompTrace.NetE (setupPublic r0 5)) := by
      rw [setupPublic_r0_5, setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
      unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
      exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
    rw [lift04 h0]
  have h20 : (tr4Clean 64 64).getMessageSentAt 20 = some pqpkBClean := by
    simp only [DY.Trace.getMessageSentAt_eq_1]
    have h0 : ((setupTrace r0).at? 20 : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.COMPOSED.CompTrace.NetE pqpkBClean) := by
      rw [setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
      exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
    rw [lift04 h0]
  have h21 : (tr4Clean 64 64).getMessageSentAt 21 = some (setupPublic r0 7) := by
    simp only [DY.Trace.getMessageSentAt_eq_1]
    have h0 : ((setupTrace r0).at? 21 : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.COMPOSED.CompTrace.NetE (setupPublic r0 7)) := by
      rw [setupPublic_r0_7, setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
      exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
    rw [lift04 h0]
  have hrec : received (tr4Clean 64 64) [14, 15, 20, 21] =
      [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7] := by
    simp [received, h14, h15, h20, h21]
  have hhead : (⟨.recv, received (tr4Clean 64 64) [14, 15, 20, 21], .bundle, none⟩ : VisEntry) =
      ⟨.recv, [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7], .bundle, none⟩ := by
    rw [hrec]
  exact congrArg (· :: _) hhead

private theorem sessionInfo_stA0_ne_stA2Ws :
    stA0Clean.sessionInfo "alice" ≠ stA2WsClean.sessionInfo "alice" := by
  intro heq
  have hsid : stA0Clean.sid = stA2WsClean.sid := congrArg DY.Libsignal.TripleRatchet.SessionInfo.sid heq
  rw [stA0_eq_pure, stA2WsClean_eq_pure] at hsid
  have h1 := congrArg (fun b : DY.Bytes => b.view? DY.Concat.Concat.SubF) hsid
  dsimp only [stA0Pure, stA2WsPure] at h1
  rw [show (DY.Concat.concat (DY.DiffieHellman.dhPk (randTerm 24 32)) o1Pure.keys.rk).view? DY.Concat.Concat.SubF =
        some ⟨DY.DiffieHellman.dhPk (randTerm 24 32), o1Pure.keys.rk⟩ from DY.BytesView.view_pack _,
      show (DY.Concat.concat (DY.DiffieHellman.dhPk (randTerm 57 32)) o2WsPure.keys.rk).view? DY.Concat.Concat.SubF =
        some ⟨DY.DiffieHellman.dhPk (randTerm 57 32), o2WsPure.keys.rk⟩ from DY.BytesView.view_pack _] at h1
  have h2 : DY.DiffieHellman.dhPk (randTerm 24 32) = DY.DiffieHellman.dhPk (randTerm 57 32) :=
    congrArg DY.Concat.Concat.SubF.lhs (Option.some.inj h1)
  have h3 := congrArg (fun b : DY.Bytes => b.view? DY.DiffieHellman.DhPk.SubF) h2
  rw [show (DY.DiffieHellman.dhPk (randTerm 24 32)).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨randTerm 24 32⟩ from DY.BytesView.view_pack _,
      show (DY.DiffieHellman.dhPk (randTerm 57 32)).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨randTerm 57 32⟩ from DY.BytesView.view_pack _] at h3
  have h4 := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (congrArg DY.DiffieHellman.DhPk.SubF.sk (Option.some.inj h3))
  omega

private theorem sessionInfo_stB3_ne_stA2Ws :
    (stB3Clean 64 64).sessionInfo "bob" ≠ stA2WsClean.sessionInfo "alice" := by
  intro heq
  have hme := congrArg DY.Libsignal.TripleRatchet.SessionInfo.me heq
  exact absurd hme (by decide)

private theorem sessionInfo_stB3_beq_stA2Ws :
    ((stB3Clean 64 64).sessionInfo "bob" == stA2WsClean.sessionInfo "alice") = false :=
  beq_eq_false_iff_ne.mpr sessionInfo_stB3_ne_stA2Ws

private theorem pendingPreKey_tr5WsClean :
    pendingPreKey tr5WsClean 63 = some (o2WsClean.ek, o2WsClean.ct) := by
  have hlen4 := tr4Clean_len 64 64
  have hat63 : tr5WsClean.getLocalStateAt TRState 63 = some ⟨"alice", stA2WsClean⟩ := by
    unfold DY.ExecTrace.getLocalStateAt tr5WsClean localAliceStartTr stA2WsClean
    rw [at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])]; rfl
  have htr_no_recv_alice : ∀ j < 63,
      match tr5WsClean.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
      | some (.MessageKey s .receiver _ _ _ _ _) => (s == stA2WsClean.sessionInfo "alice") = false
      | _ => True := by
    intro j hj
    simp only [DY.Trace.getEventAt_eq_1]
    have hstep_tr : ∀ (tr : ExecTrace) (e : DY.Libsignal.TripleRatchet.TREvent)
        (h_this : match e with
          | .MessageKey s .receiver _ _ _ _ _ => (s == stA2WsClean.sessionInfo "alice") = false
          | _ => True)
        (h_prev : match (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
          | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
          | _ => True),
        match ((tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE e)).at? j :
            Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      intro tr e h_this h_prev
      by_cases hlt : j < tr.length
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt]; exact h_prev
      · by_cases heq : j = tr.length
        · rw [at?_append_eq_of_eq _ _ heq]
          change match (some ⟨e⟩ : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
            | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
            | _ => True
          cases e with
          | MessageKey _ dir _ _ _ _ _ => cases dir <;> exact h_this
          | _ => trivial
        · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by rw [length_append_entry]; omega)]; trivial
    have hstep_other : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
        (_ : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) = none)
        (h_prev : match (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
          | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
          | _ => True),
        match ((tr.append e).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      intro E _ tr e hnone h_prev
      rw [at?_append_other_eq tr e hnone]; exact h_prev
    have h0 : match ((setupTrace r0).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      rw [setupTrace_r0_eq]
      unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
        Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2 setupTr1
        Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr
      repeat rw [at?_append_other_eq _ _ rfl]
      rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])]; trivial
    have h1 : match (tr1Clean.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      unfold tr1Clean localAliceStartTr
      exact hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_tr _ _ trivial
        (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl
          (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl h0))))))))
    have h2 : match ((tr2Clean 64).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      unfold tr2Clean localEncTr
      exact hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_tr _ _ trivial
        (hstep_tr _ _ trivial (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl h1))))))
    have h3 : match ((tr3Clean 64 64).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      unfold tr3Clean localEncTr
      exact hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_tr _ _ trivial
        (hstep_tr _ _ trivial (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl h2))))))
    have h4 : match ((tr4Clean 64 64).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      unfold tr4Clean; dsimp only
      exact hstep_other _ _ rfl (hstep_tr _ _ sessionInfo_stB3_beq_stA2Ws
        (hstep_tr _ _ trivial (hstep_tr _ _ trivial (hstep_other _ _ rfl
          (hstep_tr _ _ trivial (hstep_tr _ _ trivial (hstep_other _ _ rfl
            (hstep_other _ _ rfl (hstep_other _ _ rfl h3)))))))))
    have h5 : match (tr5WsClean.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
        | some ⟨.MessageKey s .receiver _ _ _ _ _⟩ => (s == stA2WsClean.sessionInfo "alice") = false
        | _ => True := by
      unfold tr5WsClean localAliceStartTr
      exact hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_tr _ _ trivial
        (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl
          (hstep_other _ _ rfl (hstep_other _ _ rfl (hstep_other _ _ rfl h4))))))))
    cases hat : (tr5WsClean.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
    | none => simp
    | some e =>
      rw [hat] at h5
      cases e with
      | mk ev =>
        cases ev with
        | MessageKey s dir _ _ _ _ _ =>
          cases dir with
          | sender => trivial
          | receiver => exact h5
        | _ => trivial
  have hdecF : sessionHasDecrypted tr5WsClean (stA2WsClean.sessionInfo "alice") 63 = false := by
    unfold sessionHasDecrypted
    rw [List.any_eq_false]
    intro j hj
    have h := htr_no_recv_alice j (List.mem_range.mp hj)
    cases hge : tr5WsClean.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
    | none => simp
    | some ev =>
      rw [hge] at h
      cases ev with
      | MessageKey s dir _ _ _ _ _ =>
        cases dir with
        | sender => simp
        | receiver => simpa using h
      | _ => simp
  have hpq60 : tr5WsClean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 60 =
      some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
        o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (tr4Clean 64 64) "alice" "bob" o2WsClean).2.2.2.2.2.1
    rw [hlen4] at hp; exact hp
  have hce_at : ∀ i < 64,
      (match tr5WsClean.getEventAt DY.Libsignal.Composed.ComposedEvent i with
       | some (.HandshakeSession s d) =>
         if s = stA2WsClean.sessionInfo "alice" then
           tr5WsClean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d
         else none
       | none => none) =
      if i = 62 then
        some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
          o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys)
      else none := by
    intro i hi
    have hce_step_eq : ∀ (tr : ExecTrace) (e : DY.Libsignal.Composed.ComposedEvent)
        (h_prev : match (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
          | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
          | none => True)
        (h_cur : match e with
          | .HandshakeSession info _ => info ≠ stA2WsClean.sessionInfo "alice"),
        match ((tr.append (Symbolic.Swarm.COMPOSED.CompTrace.CEvE e)).at? i :
            Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
        | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
        | none => True := by
      intro tr e h_prev h_cur
      by_cases hlt : i < tr.length
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt]; exact h_prev
      · by_cases heq : i = tr.length
        · rw [at?_append_eq_of_eq _ _ heq]
          change match (some ⟨e⟩ : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
            | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
            | none => True
          exact h_cur
        · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by rw [length_append_entry]; omega)]; trivial
    have hce_tr4 : match ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
        | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
        | none => True := by
      have h0 : match ((setupTrace r0).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
          | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
          | none => True := by
        rw [setupTrace_r0_eq]
        unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
          Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2 setupTr1
          Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])]; trivial
      have h1 : match (tr1Clean.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
          | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
          | none => True := by
        unfold tr1Clean localAliceStartTr
        rw [at?_append_other_eq _ _ rfl]
        refine hce_step_eq _ _ ?_ sessionInfo_stA0_ne_stA2Ws
        repeat rw [at?_append_other_eq _ _ rfl]
        exact h0
      have h2 : match ((tr2Clean 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
          | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
          | none => True := by
        unfold tr2Clean localEncTr; dsimp only
        repeat rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.CEntry) _ _ rfl]
        exact h1
      have h3 : match ((tr3Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
          | some ⟨.HandshakeSession info _⟩ => info ≠ stA2WsClean.sessionInfo "alice"
          | none => True := by
        unfold tr3Clean localEncTr; dsimp only
        repeat rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.CEntry) _ _ rfl]
        exact h2
      unfold tr4Clean; dsimp only
      rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
          at?_append_other_eq _ _ rfl]
      refine hce_step_eq _ _ ?_ sessionInfo_stB3_ne_stA2Ws
      repeat rw [at?_append_other_eq _ _ rfl]
      exact h3
    by_cases h62 : i = 62
    · subst h62
      simp only [↓reduceIte]
      have hat62 : (tr5WsClean.at? 62 : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) =
          some (Symbolic.Swarm.COMPOSED.CompTrace.CEvE
            (.HandshakeSession (stA2WsClean.sessionInfo "alice") 60)) := by
        unfold tr5WsClean localAliceStartTr stA2WsClean
        rw [at?_append_other_eq _ _ rfl, at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry]),
            hlen4]; rfl
      rw [DY.Trace.getEventAt_eq_1, hat62]
      simp only [↓reduceIte]
      exact hpq60
    · simp only [h62, ↓reduceIte]
      have hat_eq : (tr5WsClean.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) =
          ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) := by
        unfold tr5WsClean localAliceStartTr
        rw [at?_append_other_eq _ _ rfl]
        by_cases h63 : i = 63
        · subst h63
          rw [Symbolic.Swarm.CREF.at?_ge_length _ (by simp only [hlen4, length_append_entry]; omega),
              Symbolic.Swarm.CREF.at?_ge_length _ (by omega)]
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
            (by simp only [hlen4, length_append_entry]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
      rw [DY.Trace.getEventAt_eq_1, hat_eq]
      cases hq : ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
      | none => rfl
      | some e =>
        rw [hq] at hce_tr4
        cases e with
        | mk ev =>
          cases ev with
          | HandshakeSession info pqIdx => simp [hce_tr4]
  unfold pendingPreKey
  rw [hat63]; dsimp only
  rw [hdecF]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : sessionHandshakeEvents tr5WsClean (stA2WsClean.sessionInfo "alice") =
      [.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
        o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys] := by
    unfold sessionHandshakeEvents
    rw [tr5WsClean_len]
    have hfm : ∀ {α β : Type} {f g : α → Option β} {l : List α},
        (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
      intro α β f g l h
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.filterMap_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy))]
    refine (hfm (g := fun i =>
        if i = 62 then
          some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
            o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys)
        else none) fun i hi => ?_).trans rfl
    have h := hce_at i (List.mem_range.mp hi)
    cases hce : tr5WsClean.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rw [hce] at h; exact h
    | some e =>
      rw [hce] at h
      cases e with
      | HandshakeSession s d =>
        by_cases hs : s = stA2WsClean.sessionInfo "alice" <;>
          simp only [hs, ↓reduceIte] at h ⊢ <;> exact h
  rw [hsh]; rfl

theorem stepView_s5WsClean_eq :
    stepView s5WsClean tr5WsClean
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5) =
      (⟨.pt, [randTerm 64 32], .single, none⟩ : VisEntry) ::
      ([rngEntry (randTerm 65 64)] ++
        [⟨.send, [o2WsClean.ek, o2WsClean.ct, m5WsClean], .preKeySend, none⟩]) := by
  unfold stepView
  simp only [s5WsClean_runs.1, ↓reduceIte, s5WsClean_runs.2]
  dsimp only [s5WsClean]
  unfold tr6WsClean
  have hrw : runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5 = true := by
    unfold runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5
    rw [sendAt80_eq_fast]; decide +kernel
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr5WsClean_len, hrw]
  unfold encDraws encSendEntry
  rw [lastSent_localEncTr, tr5WsClean_len, pendingPreKey_tr5WsClean]
  rfl

theorem sendTerms_vis6WsClean :
    (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64,
       oClean.ek, oClean.ct, m2Clean 64 64,
       o2WsClean.ek, o2WsClean.ct, m5WsClean] := by
  have hfk : ∀ t, (kyberCoinEntries t).filter (·.kind == .send) = [] := by
    intro t; unfold kyberCoinEntries; rw [List.filter_map]; simp [Function.comp_def]
  unfold vis6WsClean vis4Clean vis3Clean
  rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq,
      stepView_s4WsClean_eq, stepView_s5WsClean_eq]
  simp [hfk, rngEntry]

theorem plaintextTerms_vis6WsClean :
    plaintextTerms vis6WsClean = [randTerm 31 32, randTerm 38 32, randTerm 64 32] := by
  have hfk : ∀ t, (kyberCoinEntries t).filter (·.kind == .pt) = [] := by
    intro t; unfold kyberCoinEntries; rw [List.filter_map]; simp [Function.comp_def]
  unfold plaintextTerms vis6WsClean vis4Clean vis3Clean
  rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq,
      stepView_s4WsClean_eq, stepView_s5WsClean_eq]
  simp [hfk, rngEntry]

private theorem isCurrentSnapshot_tr5WsClean :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr5WsClean 63 = true := by
  rw [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  have hst : (tr5WsClean.at? 63 : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE "alice" stA2WsClean) := by
    unfold tr5WsClean localAliceStartTr stA2WsClean
    exact at?_append_eq_of_eq _ _ (by simp [tr4Clean_len])
  rw [hst, tr5WsClean_len]; rfl

theorem stepsWF_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) :
    StepsWF ss6WsClean (setupTrace r) := by
  rw [setupTrace_eq_of_fits hp]
  unfold ss6WsClean
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (setupTrace r0) trivial, trivial, ?_⟩
  rw [s0Clean_runs.2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 30, 64, 33) tr1Clean isCurrentSnapshot_tr1Clean,
    localOk_s1Clean (Or.inr (Or.inr rfl)), ?_⟩
  rw [(s1Clean_runs 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 36, 64, 40) (tr2Clean 64) (isCurrentSnapshot_tr2Clean 64),
    localOk_s2Clean 64 (Or.inr (Or.inr rfl)), ?_⟩
  rw [(s2Clean_runs 64 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.Composed.bobStart.reachability
    ("bob", "alice", (⟨9, 13, 19, none⟩ : DY.Libsignal.PQXDH.BobKeyHandles), 1,
      (⟨25, 26, 44⟩ : DY.Libsignal.PQXDH.PreKeyMsgHandles), 40, (1 : UInt32))
    (tr3Clean 64 64) trivial, trivial, ?_⟩
  rw [(s3Clean_runs 64 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (tr4Clean 64 64) trivial, trivial, ?_⟩
  rw [s4WsClean_runs.2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
    DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 63, 64, 66) tr5WsClean isCurrentSnapshot_tr5WsClean,
    ⟨Or.inr (Or.inr rfl), Or.inl (by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx
      rw [tr5WsClean_len])⟩, trivial⟩

theorem stepsStateFaithful_ss6WsClean (r : ProtocolSetup) :
    StepsStateFaithful r ss6WsClean := by
  intro i j si sj p k b hij hsi hsj hl1 _ hl2
  have hj_lt : j < 6 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp [ss6WsClean]; omega)] at hsj; cases hsj
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl
  · simp [ss6WsClean, s0Clean, Step.stateLoad?] at hsi hl1; subst hsi; cases hl1
  · have hj_cases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
      subst hsi hsj; simp [s1Clean, s2Clean, Step.stateLoad?] at hl1 hl2; omega
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsj
      subst hsj; simp [s3Clean, Step.stateLoad?] at hl2
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsj
      subst hsj; simp [s4WsClean, s0Clean, Step.stateLoad?] at hl2
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
      subst hsi hsj; simp [s1Clean, s5WsClean, Step.stateLoad?] at hl1 hl2; omega
  · have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsj
      subst hsj; simp [s3Clean, Step.stateLoad?] at hl2
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsj
      subst hsj; simp [s4WsClean, s0Clean, Step.stateLoad?] at hl2
    · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
      subst hsi hsj; simp [s2Clean, s5WsClean, Step.stateLoad?] at hl1 hl2; omega
  · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi
    subst hsi; simp [s3Clean, Step.stateLoad?] at hl1
  · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi
    subst hsi; simp [s4WsClean, s0Clean, Step.stateLoad?] at hl1

theorem ghostWF_gClean6_vis6WsClean (g : Ghost) :
    GhostWF (gClean6 g) vis6WsClean := by
  have hwf4 := ghostWF_gClean_vis4Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis6WsClean at hv
    rcases List.mem_append.mp hv with hv04 | hv5
    · rcases List.mem_append.mp hv04 with hv03 | hv4
      · have hlt55 : ts < 55 := by
          unfold vis4Clean vis3Clean at hv03
          rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hv03
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, kyberCoinEntries,
            List.mem_map, rngEntry] at hv03
          rcases hv03 with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, hfm, rfl⟩ | rfl)) |
              (rfl | ⟨_, hfm, rfl⟩ | rfl)) | (rfl | rfl | rfl)
          · cases hkind
          · obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · cases hkind
          · have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
            obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · cases hkind
          · cases hkind
          · have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
            obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · cases hkind
          · cases hkind
          · obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega
          · cases hkind
        rw [gClean6_σ_lt55 g hlt55]
        exact hwf4.1 v hv03 hkind ts n hne hmem
      · rw [stepView_s4WsClean_eq] at hv4
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
          kyberCoinEntries, List.mem_map] at hv4
        rcases hv4 with rfl | rfl | ⟨_, _, rfl⟩ | rfl
        · cases hkind
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_55]; decide +kernel
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_56]; decide +kernel
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_57]; decide +kernel
    · rw [stepView_s5WsClean_eq] at hv5
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv5
      rcases hv5 with rfl | rfl | rfl
      · cases hkind
      · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
        rw [gClean6_65]; decide +kernel
      · cases hkind
  · intro v hv hkind
    unfold vis6WsClean at hv
    rcases List.mem_append.mp hv with hv04 | hv5
    · rcases List.mem_append.mp hv04 with hv03 | hv4
      · exact hwf4.2.2 v hv03 hkind
      · rw [stepView_s4WsClean_eq] at hv4
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
          kyberCoinEntries, List.mem_map] at hv4
        rcases hv4 with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> cases hkind
    · rw [stepView_s5WsClean_eq] at hv5
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv5
      rcases hv5 with rfl | rfl | rfl
      · cases hkind
      · cases hkind
      · refine ⟨fun _ _ _ _ _ _ _ => cleanAddrBs_eq_serializeAddresses, fun h => by cases h⟩

/-! ## 4. Real-Primitive `S1Covers` + `S2Covers` Bundle for `gClean6 g` -/

private theorem ws_s1s2_raw_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    S1Covers interp S (gClean6 g) (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (setupTrace r0) tr1Clean (tr2Clean 64) 64 64 innerWire81Fast ∧
    S2Covers interp S (gClean6 g) (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (setupTrace r0) tr1Clean (tr2Clean 64) (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean
      64 64 64 (spqrB3Clean 64 64) := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hcompat6 : DY.Libsignal.Composed.Refinement.Compat interp r S (gClean6 g) :=
    ⟨hsetup6.1, hsetup6.2⟩
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hf.1.2.2 hSpqr hp hsetup
    (by simp) (by simp)
  have hlen0 := setupTrace_r0_len
  have hlen1 := tr1Clean_len
  have hlen2 := tr2Clean_len 64
  have hlen3 := tr3Clean_len 64 64
  have hlen4 := tr4Clean_len 64 64
  have hlen5 := tr5WsClean_len
  have hwire1 : gamma interp S (gClean6 g) (rawEncWire tr1Clean (rawSt0 (setupTrace r0)) 64) =
      innerWire81Fast := by
    have heq : rawEncWire tr1Clean (rawSt0 (setupTrace r0)) 64 = (msg1Clean 64).wire := by
      unfold rawEncWire msg1Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig
        salt1Clean coins1Clean
      rw [hlen1]; rfl
    rw [heq, gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.1, hb.wire1.1]
    decide +kernel
  have hwire2 : gamma interp S (gClean6 g)
      (rawEncWire (tr2Clean 64) (encSt tr1Clean (rawSt0 (setupTrace r0)) 64) 64) =
      innerWire40Fast := by
    have heq : rawEncWire (tr2Clean 64) (encSt tr1Clean (rawSt0 (setupTrace r0)) 64) 64 =
        (msg2Clean 64 64).wire := by
      unfold rawEncWire msg2Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig
        salt2Clean coins2Clean
      rw [rawSt0_setup_eq, hlen2, ← stA1Clean_eq_encSt]; rfl
    rw [heq, gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.2.2.2.2.1, hb.wire2.1]
    decide +kernel
  have hpq1_ne : gamma interp S (gClean6 g)
      (DY.Spqr.spqrSend (rawSt0 (setupTrace r0)).spqr (randTerm (tr1Clean.length + 1) 64)).2.2 ≠ [] := by
    rw [hlen1]
    change gamma interp S (gClean6 g) (pqm1Clean 64) ≠ []
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.1, hb.pqm1.1]
    decide +kernel
  have hs1 := build_s1Covers (pts := plaintextTerms vis6WsClean ++ [])
    (tr₁ := setupTrace r0) (tr₂ := tr1Clean) (tr₃ := tr2Clean 64)
    (tr_bob := tr3Clean 64 64) (tr₄ := tr4Clean 64 64) (tr₅ := tr5WsClean)
    (cl₁ := 64) (cl₂ := 64) (cl₅ := 64) (wire1Bs := innerWire81Fast)
    hf hSpqr hcompat6
    (by rw [hlen0, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 67 = rng1Fast
        decide +kernel)
    (by rw [hlen0, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 69 = compKyberE1
        decide +kernel)
    (by rw [hlen0, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 72 = rng34Fast
        decide +kernel)
    (by rw [hlen1, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1.input = pt35Fast
        decide +kernel)
    (by rw [hlen1, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by decide +kernel, by
      rw [hlen1, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
      change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1.coins.take 64 = rng36Fast.take 64
      decide +kernel⟩)
    hpq1_ne hwire1 innerWire81Fast_eq_cert
    (by rw [hlen2, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.input = pt38Fast
        decide +kernel)
    (by rw [hlen2, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by decide +kernel, by
      rw [hlen2, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
      change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.coins.take 64 =
        Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.cliCoins2Fast.take 64
      decide +kernel⟩)
    hwire2
  let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
    (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
  let pts := plaintextTerms vis6WsClean ++ []
  have hECli : ExternContractsHoldCli interp := hf.1.2.1
  have hReal : RealPrimsMatch interp := hf.1.2.2
  obtain ⟨_, _, _, _, hγ0, hγ5, hγ10, _, _⟩ := setup_secret_gamma_pins hf hcompat6
  have hikA : ValCovers interp S (gClean6 g) pts shapeFn vIkA (randTerm 0 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 1) (isPt := false)
      (by decide) hγ0 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikB : ValCovers interp S (gClean6 g) pts shapeFn vIkB (randTerm 5 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 2) (isPt := false)
      (by decide) hγ5 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspkB : ValCovers interp S (gClean6 g) pts shapeFn vSpkB (randTerm 10 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 3) (isPt := false)
      (by decide) hγ10 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hek2_g : gamma interp S (gClean6 g) (randTerm (tr4Clean 64 64).length 32) = rng44Fast := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55]
  have hent2_g : gamma interp S (gClean6 g) (randTerm ((tr4Clean 64 64).length + 1) 32) = compKyberE2 := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
  have hdhs2_g : gamma interp S (gClean6 g) (randTerm ((tr4Clean 64 64).length + 2) 32) = rng77Fast := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57]
  have hpt5_g : gamma interp S (gClean6 g) (randTerm tr5WsClean.length 32) = pt78Fast := by
    rw [hlen5, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_64]
  have hcoins5_g : gamma interp S (gClean6 g) (randTerm (tr5WsClean.length + 1) 64) = rng79Fast := by
    rw [hlen5, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_65,
        List.take_of_length_le (by rw [rng79Fast_len])]
  have hek2Sk : ValCovers interp S (gClean6 g) pts shapeFn vEk2Sk (randTerm (tr4Clean 64 64).length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 68) (isPt := false)
      (by decide) hek2_g (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hent2 : ValCovers interp S (gClean6 g) pts shapeFn vEnt2 (randTerm ((tr4Clean 64 64).length + 1) 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 70) (isPt := false)
      (by decide) hent2_g (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hkeys2 := covers_vHandshakeKeysKnown (baseTag := 72)
    (ikAPkTag := 5) (ikBPkTag := 6) (spkBPkTag := 7) (ekPkTag := 69) (dh1Tag := 8)
    hECli hReal hikA hikB hspkB hs1.pqpk hek2Sk hent2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [show vPqpk.1 = compKyberPk from forceListBV8_eq _ _]; exact compKyberPk_length)
    compKyberE2_length compKyberCt2_length
    ikAPkCert_eq ikBPkCert_eq spkBPkCert_eq ek2PkCert_eq
    dh1Cert_eq dh2_s2Cert_eq dh3_s2Cert_eq
    ((congrArg (fun pk => CryptoGames.MLKEM.kyber1024Encaps pk compKyberE2)
      (forceListBV8_eq _ _)).trans compKyberRow2_encaps_decaps.1)
    hk2Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hrk2, _, hpqr2⟩ := hkeys2
  have hdhs2 : ValCovers interp S (gClean6 g) pts shapeFn vDhs2 (rawSt0 (tr4Clean 64 64)).dhs :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 79) (isPt := false)
      (by decide) hdhs2_g (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhs2Pk : ValCovers interp S (gClean6 g) pts shapeFn vDhs2Pk
      (DY.DiffieHellman.dhPk (rawSt0 (tr4Clean 64 64)).dhs) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 80) hReal (fun _ => rfl) hdhs2
      (by decide +kernel) dhs2PkCert_eq)
  have hdhS2 : ValCovers interp S (gClean6 g) pts shapeFn vDhS2
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 (tr4Clean 64 64)).dhs) :=
    valCovers_dedup (covers_vAgreeDhPkKnown (tag := 81) (pkTag1 := 80) (pkTag2 := 7)
      hECli hReal (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hdhs2 hspkB (by decide +kernel) (by decide +kernel) dhs2PkCert_eq spkBPkCert_eq dhS2Cert_eq)
  have hchain2 := covers_vKdfRk (baseTag := 82) hReal hrk2 hdhS2
    (forceListBV8_eq _ _) (forceListBV8_eq _ _) chain2Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hstep5 := covers_vKdfCk (ckTag := 85) (seedTag := 86) hReal hchain2.2
    (forceListBV8_eq _ _) step5Cert_ok (fun _ => rfl) (fun _ => rfl)
  have hspqrA2B : ValCovers interp S (gClean6 g) pts shapeFn vSpqrA2B spqrA2B :=
    covers_vLitBytes (by decide +kernel)
  have hspqrIdx1 : ValCovers interp S (gClean6 g) pts shapeFn vSpqrIdx1
      (DY.Spqr.encodeSpqrIndexTerm 1) :=
    covers_vLitBytes (by decide +kernel)
  have hspqrSt0_s2 : ValCovers interp S (gClean6 g) pts shapeFn vSpqrSt0_s2
      (rawSt0 (tr4Clean 64 64)).spqr :=
    valCovers_dedup (covers_vSpqrInitKnown hSpqr hpqr2 hspqrA2B
      ((congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [0#8])
        pqr2Cert_eq_vPqr2).trans st0Cert_s2_eq))
  have hsalt5_s2 : ValCovers interp S (gClean6 g) pts shapeFn vSalt5_s2
      (DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    valCovers_dedup (covers_vSpqrChainKeyKnown hSpqr hpqr2 hspqrA2B hspqrIdx1
      ((congrArg (fun p =>
        Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast p [0#8] [1#8, 0#8, 0#8, 0#8])
        pqr2Cert_eq_vPqr2).trans ck1Cert_s2_eq))
  have hpt5_c : ValCovers interp S (gClean6 g) pts shapeFn vPt5 (randTerm tr5WsClean.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 87) (isPt := true)
      (by decide) hpt5_g (fun _ => rfl) (fun _ => by dsimp only [pts]; rw [hlen5, plaintextTerms_vis6WsClean]; simp)
  have hcoins5_c : ValCovers interp S (gClean6 g) pts shapeFn vCoins5
      (randTerm (tr5WsClean.length + 1) 64) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 88) (isPt := false)
      (by decide) hcoins5_g (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hpqMsg1_s2 : ValCovers interp S (gClean6 g) pts shapeFn vPqMsg1_s2
      (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.2 :=
    valCovers_dedup (covers_vSpqrSendMsgReal hSpqr hspqrSt0_s2 hcoins5_c
      ((congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg s rng79Fast)
        (forceListBV8_eq _ _)).trans send5_s2_real_msg))
  have hpq5_ne : gamma interp S (gClean6 g)
      (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.2 ≠ [] := by
    rw [hpqMsg1_s2.1, show vPqMsg1_s2.1 = pqMsg1Cert_s2 from forceListBV8_eq _ _]
    decide +kernel
  have hmk5 := covers_vTrMsgKeys (baseTag := 89) hReal hsalt5_s2 hstep5.2
    vSalt5_s2_fst (forceListBV8_eq _ _) mk5Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hsym5 : ValCovers interp S (gClean6 g) pts shapeFn vSym5
      (DY.SymEnc.symEnc
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B
          (DY.Spqr.encodeSpqrIndexTerm 1)) (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).cipherKey
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B
          (DY.Spqr.encodeSpqrIndexTerm 1)) (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).iv
        (randTerm tr5WsClean.length 32)) :=
    valCovers_dedup (covers_vSymEncKnown (tag := 93) hReal (fun _ => rfl)
      hmk5.1 hmk5.2.2 hpt5_c
      (by rw [show vMk5.1.1 = mk5Cert.ck from forceListBV8_eq _ _]; decide)
      (by rw [show vMk5.2.2.1 = mk5Cert.iv from forceListBV8_eq _ _]; decide)
      (by rw [show vMk5.1.1 = mk5Cert.ck from forceListBV8_eq _ _,
              show vMk5.2.2.1 = mk5Cert.iv from forceListBV8_eq _ _]; exact sym5Cert_eq))
  have hwire5 : gamma interp S (gClean6 g) (rawEncWire tr5WsClean (rawSt0 (tr4Clean 64 64)) 64) =
      innerWire80Fast := by
    unfold rawEncWire
    change gamma interp S (gClean6 g)
      (DY.TrWire.trWireMsg messageVersion
        (DY.DiffieHellman.dhPk (rawSt0 (tr4Clean 64 64)).dhs)
        (rawSt0 (tr4Clean 64 64)).ns (rawSt0 (tr4Clean 64 64)).pn
        (DY.SymEnc.symEnc
          (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B)
            (randTerm (tr5WsClean.length + 1) 64)).2.1 (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).cipherKey
          (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B)
            (randTerm (tr5WsClean.length + 1) 64)).2.1 (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).iv
          (randTerm tr5WsClean.length 32))
        (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.2
        DY.TrWire.canonicalVariation) = innerWire80Fast
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]
    have hdhs2Pk_b : (gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk (rawSt0 (tr4Clean 64 64)).dhs)).bytes =
        dhs2PkCert := hdhs2Pk.1.trans (forceListBV8_eq _ _)
    have hsym5_b : (gamma' interp S (gClean6 g)
        (DY.SymEnc.symEnc
          (trMsgKeys (DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B
            (DY.Spqr.encodeSpqrIndexTerm 1)) (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).cipherKey
          (trMsgKeys (DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B
            (DY.Spqr.encodeSpqrIndexTerm 1)) (kdfCk (rawSt0 (tr4Clean 64 64)).cks).2).iv
          (randTerm tr5WsClean.length 32))).bytes = sym5Cert := hsym5.1.trans (forceListBV8_eq _ _)
    have hpqMsg1_b : (gamma' interp S (gClean6 g)
        (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.2).bytes =
        pqMsg1Cert_s2 := hpqMsg1_s2.1.trans (forceListBV8_eq _ _)
    unfold gamma
    rw [gamma'_trWireMsg]
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    rw [hdhs2Pk_b, hsym5_b, hpqMsg1_b, rawSt0_tr4_eq,
        show (gClean6 g).addr _ = cleanAddrBs from rfl,
        show stA2WsClean.ns = 0 from rfl,
        show stA2WsClean.pn = 0 from rfl]
    decide +kernel
  have hbob_spqr : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit (rawOut (setupTrace r0)).keys.pqr spqrB2A)
      (DY.Spqr.spqrSend (encSt tr1Clean (rawSt0 (setupTrace r0)) 64).spqr
        (randTerm ((tr2Clean 64).length + 1) 64)).2.2 (1 : UInt32)).map Prod.fst =
      some (spqrB3Clean 64 64) := by
    rw [rawSt0_setup_eq, hlen2, ← stA1Clean_eq_encSt]
    change (DY.Spqr.spqrRecv spqrB0Clean (pqm2Clean 64 64) 1).map Prod.fst = some (spqrB3Clean 64 64)
    unfold DY.Spqr.spqrRecv spqrB0Clean DY.Spqr.spqrInit pqm2Clean
    rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, _root_.DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? spqrB2A = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams,
        DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral,
        DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes,
        _root_.DY.BytesView.view_pack, DY.Spqr.Direction.toByte]
    rw [hdir]; rfl
  have hs2 := build_s2Covers (pts := pts) hf hSpqr hcompat6 hs1
    (by rw [hlen3, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 127 = rng41Fast
        decide +kernel)
    hbob_spqr hek2_g hent2_g hdhs2_g hpt5_g
    (by dsimp only [pts]; rw [hlen5, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by rw [rng79Fast_len], by
      rw [hcoins5_g, List.take_of_length_le (by rw [rng79Fast_len])]⟩)
    hpq5_ne hwire5
  exact ⟨hs1, hs2⟩

/-! ## 5. `explains_clean6_ws_real` and `x81Clean ∈ preKeyRepresentationsOn` -/

@[expose] def wsEv4CoinsLit : HwBytes :=
  Symbolic.BugInjection.natBytes 192
    0xe40de9c22005555e9f5bc5f1de78c1a837ccef0b2752c025b10c76f4432be21b4a9358674577eb5ea6d6f32c42c16ddf58550dd3958234d2e9abc6e5e1f3cf2d3de55509bf90f7ae18f15022a2d94605099995307f9307ca704dc723aa9e6172568e928bed38f4e4c069c4bf75f9cee40a148425d5b5a06f03f3a0db474468bf966434c9dbb41302a21eb546e895c794875a9fcc0cb15203bd466e973f645c877f62e60296fdfd995c0ef0e79e17027f62ee6dbfe35320b65c29f2075b719612

private def wsEv4CoinsChars : List Char := [
  '1','2','9','6','7','1','5','b','0','7','f','2','2','9','5','c','b','6','2','0','5','3','e','3','b','f','6','d','e','e','6','2',
  '7','f','0','2','1','7','9','e','e','7','f','0','0','e','5','c','9','9','f','d','f','d','9','6','0','2','e','6','6','2','7','f',
  '8','7','5','c','6','4','3','f','9','7','6','e','4','6','b','d','0','3','5','2','b','1','0','c','c','c','9','f','5','a','8','7',
  '9','4','c','7','9','5','e','8','4','6','b','5','1','e','a','2','0','2','1','3','b','4','d','b','c','9','3','4','6','4','9','6',
  'b','f','6','8','4','4','4','7','d','b','a','0','f','3','0','3','6','f','a','0','b','5','d','5','2','5','8','4','1','4','0','a',
  'e','4','c','e','f','9','7','5','b','f','c','4','6','9','c','0','e','4','f','4','3','8','e','d','8','b','9','2','8','e','5','6',
  '7','2','6','1','9','e','a','a','2','3','c','7','4','d','7','0','c','a','0','7','9','3','7','f','3','0','9','5','9','9','0','9',
  '0','5','4','6','d','9','a','2','2','2','5','0','f','1','1','8','a','e','f','7','9','0','b','f','0','9','5','5','e','5','3','d',
  '2','d','c','f','f','3','e','1','e','5','c','6','a','b','e','9','d','2','3','4','8','2','9','5','d','3','0','d','5','5','5','8',
  'd','f','6','d','c','1','4','2','2','c','f','3','d','6','a','6','5','e','e','b','7','7','4','5','6','7','5','8','9','3','4','a',
  '1','b','e','2','2','b','4','3','f','4','7','6','0','c','b','1','2','5','c','0','5','2','2','7','0','b','e','f','c','c','3','7',
  'a','8','c','1','7','8','d','e','f','1','c','5','5','b','9','f','5','e','5','5','0','5','2','0','c','2','e','9','0','d','e','4']

section
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem wsEv4_coins_eq_lit :
    Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.coins = wsEv4CoinsLit := by
  have h1 : Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.coins =
      Symbolic.BugInjection.hexBytes (String.ofList wsEv4CoinsChars) := rfl
  rw [h1, Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts.hexBytes_ofList]
  decide +kernel

theorem wsEv4_input_eq_fast :
    Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.input = ev0InFast := by
  have h1 : Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.input =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0.input := rfl
  rw [h1]
  exact Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0_input_eq_fast
end

private theorem drawsMatch_s4WsClean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean6 g)
      (rngEntry (randTerm 55 32) ::
        (kyberCoinEntries (randTerm 56 32) ++
          [{ rngEntry (randTerm 57 32) with anchor := some 60 }]))
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.coins := by
  let kcPieces : List HwBytes :=
    (List.range 32).map fun j => (wsEv4CoinsLit.drop (32 + 4 * j)).take 4
  refine ⟨[rng44Fast] ++ kcPieces ++ [rng77Fast], ?_, ?_, ?_⟩
  · intro p hp
    have hne_all : ∀ q ∈ ([rng44Fast] ++ kcPieces ++ [rng77Fast] : List HwBytes), q ≠ [] := by
      decide +kernel
    exact hne_all p hp
  · rw [wsEv4_coins_eq_lit]
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    decide +kernel
  · simp only [List.singleton_append]
    refine List.Forall₂.cons ?_ ?_
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55]
    · have hkc : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean6 g) .rng p v)
          kcPieces (kyberCoinEntries (randTerm 56 32)) := by
        unfold kcPieces kyberCoinEntries
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun j hj => ?_
        refine ⟨rfl, ?_, randTerm 56 32, rfl, ?_, ?_⟩
        · have hlen_all :
              ∀ k ∈ List.range 32, ((wsEv4CoinsLit.drop (32 + 4 * k)).take 4).length = 4 := by
            decide +kernel
          exact hlen_all j hj
        · rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
          exact compKyberE2_length
        · rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
          have hhd_all : ∀ k ∈ List.range 32,
              ((wsEv4CoinsLit.drop (32 + 4 * k)).take 4).head? = compKyberE2[k]? := by
            decide +kernel
          exact hhd_all j hj
      have hdhs : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean6 g) .rng p v)
          [rng77Fast] [{ rngEntry (randTerm 57 32) with anchor := some 60 }] := by
        refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
        simp only [rngEntry, List.map_cons, List.map_nil]
        rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57]
      have hfa : ∀ {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
          List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ → List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
        intro α β R a₁ a₂ b₁ b₂ h1 h2
        induction h1 with
        | nil => exact h2
        | cons hr _ ih => exact .cons hr ih
      exact hfa hkc hdhs

private theorem drawsMatch_s5WsClean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean6 g) [rngEntry (randTerm 65 64)]
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5.coins := by
  refine ⟨[rng79Fast], ?_, ?_, List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil⟩
  · intro p hp; rcases List.mem_singleton.mp hp with rfl; decide +kernel
  · refine ⟨[], ?_⟩
    rw [List.append_nil]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    change Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40.rngAt 79 = rng79Fast
    decide +kernel
  · simp only [rngEntry, List.map_cons, List.map_nil]
    rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_65,
        List.take_of_length_le (by rw [rng79Fast_len])]

private theorem bytesMatchEntry_congr_g {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {k : DY.Libsignal.Composed.Refinement.VisEventKind}
    {bs : HwBytes} {v : VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    (hgam : ∀ t ∈ v.terms, gamma interp S g₁ t = gamma interp S g₂ t)
    (hgam_eks : ∀ eks, v.layout = .preKeyInner eks →
      ∀ ek ∈ eks, gamma interp S g₁ ek = gamma interp S g₂ ek)
    (h : BytesMatchEntry interp r S g₁ k bs v initIds) :
    BytesMatchEntry interp r S g₂ k bs v initIds := by
  unfold BytesMatchEntry at h ⊢
  rcases h with ⟨hk, hbody⟩
  refine ⟨hk, ?_⟩
  cases hlay : v.layout with
  | single =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    have hmap : v.terms.map (gamma interp S g₁) = v.terms.map (gamma interp S g₂) :=
      List.map_congr_left hgam
    rwa [← hmap]
  | whisper =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hbody with ⟨t, ht, hbs⟩
    exact ⟨t, ht, by rw [← hgam t (by simp [ht])]; exact hbs⟩
  | bundle =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody
      dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]),
          ← hgam t3 (by simp [hts]), ← hgam t4 (by simp [hts])]
      exact hbody
    · rw [hts] at hbody
      dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]),
          ← hgam t3 (by simp [hts]), ← hgam t4 (by simp [hts]), ← hgam t5 (by simp [hts])]
      exact hbody
    · rw [hts] at hbody; exact hbody
  | preKeySend =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody
      dsimp only [SendMatches] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts])]
      exact hbody
    · rw [hts] at hbody; exact hbody
  | preKeyRecv =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody; exact hbody
    · rw [hts] at hbody
      dsimp only [DY.Libsignal.Composed.Refinement.PreKeyRecvOpkMatches, PreKeyRecvMatches] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts])]
      exact hbody
    · rw [hts] at hbody
      dsimp only [DY.Libsignal.Composed.Refinement.PreKeyRecvOpkMatches, PreKeyRecvMatches] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts])]
      exact hbody
    · rw [hts] at hbody; exact hbody
  | preKeyInner eks =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    exact hbody.imp fun t ⟨p, ht, hp, hv4, hik, ⟨ek, hek, hbk⟩, hmsg⟩ =>
      ⟨p, ht, hp, hv4, hik,
       ⟨ek, hek, by rw [← hgam_eks eks hlay ek hek]; exact hbk⟩,
       by rw [← hgam t (by simp [ht])]; exact hmsg⟩
  | fresh n =>
    rw [hlay] at hbody; exact hbody
  | kyberCoin i =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hbody with ⟨hlen, t, ht, hlen_t, hhd⟩
    refine ⟨hlen, t, ht, ?_, ?_⟩
    · rw [← hgam t (by simp [ht])]; exact hlen_t
    · rw [← hgam t (by simp [ht])]; exact hhd
  | unconstrained => trivial
  | leakPq pq =>
    rw [hlay] at hbody
    cases pq with
    | true => exact hbody
    | false =>
      dsimp only at hbody ⊢
      have hmap : v.terms.map (gamma interp S g₁) = v.terms.map (gamma interp S g₂) :=
        List.map_congr_left hgam
      rwa [← hmap]
  | leakRecord =>
    rw [hlay] at hbody
    dsimp only at hbody ⊢
    rcases hbody with ⟨t, ht, hcl⟩
    exact ⟨t, ht, by rw [← hgam t (by simp [ht])]; exact hcl⟩

private theorem skr_ev0123_eq_ws :
    ([.run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3] : List CliEvent) =
    [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
     .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
     .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
     .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3] := by
  have h0 : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0 =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0 := by
    unfold Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0
    dsimp only [Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.trace]
    congr 1
  have h1 : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1 =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1 := rfl
  have h2 : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2 =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2 := rfl
  have h3 : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3 =
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3 := rfl
  rw [h0, h1, h2, h3]

private theorem matchesEventsAt_ev0123_gClean6 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hM4 : MatchesEventsAt interp r S (gClean g) none (setupTrace r) (ss4Clean 64 64)
      [.run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3]
      (vis4Clean 64 64))
    (hp : FitsPins r) :
    MatchesEventsAt interp r S (gClean6 g) none (setupTrace r) (ss4Clean 64 64)
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3]
      (vis4Clean 64 64) := by
  rw [← skr_ev0123_eq_ws]
  have hgam55 : ∀ {t : DY.Bytes}, AgreesG6 t →
      gamma interp S (gClean g) t = gamma interp S (gClean6 g) t :=
    fun h => (gamma_gClean6_eq_gClean interp S g h).symm
  have hall_vis4 : ∀ v ∈ vis4Clean 64 64,
      (∀ t ∈ v.terms, AgreesG6 t) ∧ (∀ eks, v.layout ≠ .preKeyInner eks) := by
    intro v hv
    unfold vis4Clean vis3Clean at hv
    rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hv
    have ho_lt : AgreesG6 oClean.ek ∧ AgreesG6 oClean.ct ∧
        AgreesG6 (m1Clean 64) ∧ AgreesG6 (m2Clean 64 64) :=
      ⟨agreesG6_s1_bundle.1, agreesG6_s1_bundle.2.1,
       agreesG6_s1_bundle.2.2.2.2.2.2.2.1, agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hsp5 : AgreesG6 (setupPublic r0 5) := by
      rw [setupPublic_r0_5]
      exact agreesG6_sign (agreesG6_randTerm (by decide)) (agreesG6_randTerm (by decide))
        (agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk (agreesG6_randTerm (by decide))))
    have hsp7 : AgreesG6 (setupPublic r0 7) := by
      rw [setupPublic_r0_7]
      exact agreesG6_sign (agreesG6_randTerm (by decide)) (agreesG6_randTerm (by decide))
        (agreesG6_concat (agreesG6_lit _) (agreesG6_kemPk (agreesG6_randTerm (by decide))))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, kyberCoinEntries,
      List.mem_map, rngEntry] at hv
    rcases hv with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, hfm, rfl⟩ | rfl)) |
        (rfl | ⟨_, hfm, rfl⟩ | rfl)) | (rfl | rfl | rfl)
    · refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact agreesG6_dhPk (agreesG6_randTerm (by decide))
      · exact hsp5
      · exact agreesG6_kemPk (agreesG6_randTerm (by decide))
      · exact hsp7
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
      exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> [exact ho_lt.1; exact ho_lt.2.1; exact ho_lt.2.2.1]
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
      exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> [exact ho_lt.1; exact ho_lt.2.1; exact ho_lt.2.2.2]
    · refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> [exact ho_lt.1; exact ho_lt.2.1; exact ho_lt.2.2.2]
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
    · exact ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide),
             fun _ h => by cases h⟩
  have hrm_congr : ∀ {tr : ExecTrace} {s : Step} {ev : RunEvent} {v : List VisEntry}
      {ids : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
      (hv_sub : ∀ e ∈ v, e ∈ vis4Clean 64 64)
      (hreads : ∀ inp, inp ∈ v →
        ReadsFaithfully interp r S (gClean g) tr inp ev.input →
        ReadsFaithfully interp r S (gClean6 g) tr inp ev.input)
      (hpath : PathFaithfulAt interp S (gClean g) tr s ev.input →
        PathFaithfulAt interp S (gClean6 g) tr s ev.input),
      RunMatches interp r S (gClean g) tr s ev v ids →
      RunMatches interp r S (gClean6 g) tr s ev v ids := by
    intro tr s ev v ids hv_sub hreads hpath hrm
    obtain ⟨h1, h2, h3, h4, h5, h6, hv_eq, inp, drs, outs, hsplit, hbm, hdm, hom, hrf, hpf⟩ := hrm
    have hv_lt : ∀ e ∈ v, ∀ t ∈ e.terms, gamma interp S (gClean g) t = gamma interp S (gClean6 g) t :=
      fun e he t ht => hgam55 ((hall_vis4 e (hv_sub e he)).1 t ht)
    have hv_noPre : ∀ e ∈ v, ∀ eks, e.layout = .preKeyInner eks →
        ∀ ek ∈ eks, gamma interp S (gClean g) ek = gamma interp S (gClean6 g) ek :=
      fun e he eks hlay => absurd hlay ((hall_vis4 e (hv_sub e he)).2 eks)
    have hinp_mem : inp ∈ v := by rw [hsplit]; simp
    have hdrs_sub : ∀ d ∈ drs, d ∈ v := fun d hd => by rw [hsplit]; simp [hd]
    have houts_sub : ∀ o ∈ outs, o ∈ v := fun o ho => by rw [hsplit]; simp [ho]
    refine ⟨h1, h2, h3, h4, h5, h6, hv_eq, inp, drs, outs, hsplit,
      bytesMatchEntry_congr_g (hv_lt inp hinp_mem) (hv_noPre inp hinp_mem) hbm,
      ?_, ?_, hreads inp hinp_mem hrf, hpath hpf⟩
    · obtain ⟨ps, hne, hpref, hfa⟩ := hdm
      refine ⟨ps, hne, hpref, ?_⟩
      have hconv : ∀ {ps : List HwBytes} {ds : List VisEntry},
          (∀ d ∈ ds, d ∈ v) →
          List.Forall₂ (fun p d => BytesMatchEntry interp r S (gClean g) .rng p d) ps ds →
          List.Forall₂ (fun p d => BytesMatchEntry interp r S (gClean6 g) .rng p d) ps ds := by
        intro ps ds hsub hfa'
        induction hfa' with
        | nil => exact .nil
        | cons hr _ ih =>
          exact .cons
            (bytesMatchEntry_congr_g (hv_lt _ (hsub _ (.head _))) (hv_noPre _ (hsub _ (.head _))) hr)
            (ih (fun d hd => hsub d (.tail _ hd)))
      exact hconv hdrs_sub hfa
    · unfold OutputsMatch at hom ⊢
      cases hexit : ev.exit with
      | none => rw [hexit] at hom; exact hom
      | some ro =>
        rw [hexit] at hom
        rcases ro with ⟨code, out⟩
        cases code with
        | zero =>
          cases hcmd : ev.cmd with
          | init _ _ => rw [hcmd] at hom; exact hom
          | keygen _ _ => rw [hcmd] at hom; exact hom
          | send _ =>
            rw [hcmd] at hom
            obtain ⟨vo, hvo_eq, hbm_o⟩ := hom
            have hvo_mem : vo ∈ v := houts_sub vo (by rw [hvo_eq]; simp)
            exact ⟨vo, hvo_eq, bytesMatchEntry_congr_g (hv_lt vo hvo_mem) (hv_noPre vo hvo_mem) hbm_o⟩
          | recv _ =>
            rw [hcmd] at hom
            obtain ⟨vo, hvo_eq, hbm_o⟩ := hom
            have hvo_mem : vo ∈ v := houts_sub vo (by rw [hvo_eq]; simp)
            exact ⟨vo, hvo_eq, bytesMatchEntry_congr_g (hv_lt vo hvo_mem) (hv_noPre vo hvo_mem) hbm_o⟩
        | succ _ => exact hom
  have hcons_run : ∀ {ids : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
      {tr : ExecTrace} {ss : List Step} {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry},
      MatchesEventsAt interp r S (gClean g) ids tr ss (.run ev :: evs) vis →
      (∀ x ∈ ss, x.cls = .party) →
      (∃ out, ev.exit = some (0, out)) →
      ∃ s ss' v vs, ss = s :: ss' ∧ vis = v ++ vs ∧
        RunMatches interp r S (gClean g) tr s ev v ids ∧
        MatchesEventsAt interp r S (gClean g)
          (DY.Libsignal.Composed.Refinement.nextBundleIds ids ev) (s.next tr) ss' evs vs := by
    intro ids tr ss ev evs vis h hparty hacc
    cases h with
    | run1 hinv hrm hrest =>
      rename_i pre s ss' v vs
      cases pre with
      | nil => exact ⟨s, ss', v, vs, rfl, rfl, hrm, hrest⟩
      | cons hd _ =>
        have h1 := hinv hd (.head _)
        have h2 := hparty hd (.head _)
        rw [h1] at h2; cases h2
    | run0 _ hrej _ =>
      obtain ⟨out, hout⟩ := hacc; exact absurd hout (hrej out)
  have hnil_inv : ∀ {ids : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
      {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S (gClean g) ids tr ss [] vis →
      (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
    intro ids tr ss vis h
    cases h with
    | nil hinv => exact ⟨hinv, rfl⟩
  rw [setupTrace_eq_of_fits hp] at hM4 ⊢
  obtain ⟨s0', ss1', v0', vs1', hss0, hvis0, hrm0, hM1⟩ := hcons_run hM4
    (by intro x hx; simp only [ss4Clean, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    ⟨_, rfl⟩
  injection hss0 with hs0_eq hss1_eq; subst hs0_eq; subst hss1_eq
  obtain ⟨s1', ss2', v1', vs2', hss1, hvis1, hrm1, hM2⟩ := hcons_run hM1
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl)
    ⟨_, rfl⟩
  injection hss1 with hs1_eq hss2_eq; subst hs1_eq; subst hss2_eq
  obtain ⟨s2', ss3', v2', vs3', hss2, hvis2, hrm2, hM3⟩ := hcons_run hM2
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl)
    ⟨_, rfl⟩
  injection hss2 with hs2_eq hss3_eq; subst hs2_eq; subst hss3_eq
  obtain ⟨s3', ss4', v3', vs4', hss3, hvis3, hrm3, hM4_end⟩ := hcons_run hM3
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl; rfl)
    ⟨_, rfl⟩
  injection hss3 with hs3_eq hss4_eq; subst hs3_eq; subst hss4_eq
  obtain ⟨hinv4, hvis4⟩ := hnil_inv hM4_end
  subst hvis4; subst hvis3; subst hvis2; subst hvis1
  have hsub0 : ∀ e ∈ v0', e ∈ vis4Clean 64 64 := fun e he => by rw [hvis0]; simp [he]
  have hsub1 : ∀ e ∈ v1', e ∈ vis4Clean 64 64 := fun e he => by rw [hvis0]; simp [he]
  have hsub2 : ∀ e ∈ v2', e ∈ vis4Clean 64 64 := fun e he => by rw [hvis0]; simp [he]
  have hsub3 : ∀ e ∈ v3', e ∈ vis4Clean 64 64 := fun e he => by rw [hvis0]; simp [he]
  have hrf_congr_step : ∀ {tr : ExecTrace} {inp : VisEntry} {b : HwBytes},
      inp ∈ vis4Clean 64 64 →
      (∀ t ∈ inp.terms, AgreesG6 t) →
      ReadsFaithfully interp r S (gClean g) tr inp b →
      ReadsFaithfully interp r S (gClean6 g) tr inp b := by
    intro tr inp b hinp_mem _ hrf
    unfold ReadsFaithfully at hrf ⊢
    cases hlay : inp.layout with
    | whisper =>
      cases hts : inp.terms with
      | nil => trivial
      | cons t ts =>
        cases ts with
        | cons _ _ => trivial
        | nil =>
          cases b with
          | nil => trivial
          | cons _ body =>
            rw [hlay, hts] at hrf
            exfalso
            unfold vis4Clean vis3Clean at hinp_mem
            rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hinp_mem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              kyberCoinEntries, List.mem_map, rngEntry] at hinp_mem
            rcases hinp_mem with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, _, rfl⟩ | rfl)) |
                (rfl | ⟨_, _, rfl⟩ | rfl)) | (rfl | rfl | rfl) <;> cases hlay
    | preKeyInner eks =>
      exfalso; exact (hall_vis4 inp hinp_mem).2 eks hlay
    | preKeyRecv =>
      cases hts : inp.terms with
      | nil => trivial
      | cons ek rest1 =>
        cases rest1 with
        | nil => trivial
        | cons ct rest2 =>
          cases rest2 with
          | nil => trivial
          | cons m rest3 =>
            rw [hlay, hts] at hrf
            have hinp_eq : inp = ⟨.recv, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeyRecv, none⟩ := by
              unfold vis4Clean vis3Clean at hinp_mem
              rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hinp_mem
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                kyberCoinEntries, List.mem_map, rngEntry] at hinp_mem
              rcases hinp_mem with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, _, rfl⟩ | rfl)) |
                  (rfl | ⟨_, _, rfl⟩ | rfl)) | (rfl | rfl | rfl)
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · cases hlay
              · rfl
              · cases hlay
              · cases hlay
            rw [hinp_eq] at hts
            injection hts with hek hts1
            injection hts1 with hct hts2
            injection hts2 with hm hts3
            subst hek; subst hct; subst hm; subst hts3
            obtain ⟨hak1, hak2, hak3, hpm, p0, hp0, msg, hpm_msg, hfi⟩ := hrf
            have ho_lt : AgreesG6 oClean.ek ∧ AgreesG6 oClean.ct ∧
                AgreesG6 (m2Clean 64 64) :=
              ⟨agreesG6_s1_bundle.1, agreesG6_s1_bundle.2.1,
               agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            obtain ⟨p1, hp1, hbk, hct_p, hmsg_p, hv4, hspk, hkpk, hik, hopk⟩ := hpm
            have hpm' : PreKeyRecvMatches interp r S (gClean6 g) b
                [oClean.ek, oClean.ct, m2Clean 64 64] :=
              ⟨p1, hp1,
               by rw [← hgam55 ho_lt.1]; exact hbk,
               by rw [← hgam55 ho_lt.2.1]; exact hct_p,
               by rw [← hgam55 ho_lt.2.2]; exact hmsg_p,
               hv4, hspk, hkpk, hik, hopk⟩
            refine ⟨hak1, hak2, hak3, hpm', p0, hp0, msg, hpm_msg, ?_⟩
            have hmsg_eq : msg = msg2Clean 64 64 := by
              rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.parse_m2Clean] at hpm_msg
              exact (Option.some.inj hpm_msg).symm
            subst hmsg_eq
            have hm2_lt : AgreesG6 (msg2Clean 64 64).wire ∧
                AgreesG6 (msg2Clean 64 64).mac ∧
                AgreesG6 (msg2Clean 64 64).ciphertext ∧
                AgreesG6 (msg2Clean 64 64).ratchetKey ∧
                AgreesG6 (msg2Clean 64 64).pqRatchet :=
              ⟨agreesG6_s1_bundle.2.2.2.2.2.2.2.2.1,
               agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.1,
               agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.2.1,
               agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.2.2.1,
               agreesG6_s1_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            obtain ⟨hw, hmac, hns, f1, f2, f3, f4, f5⟩ := hfi
            exact ⟨by rw [← hgam55 hm2_lt.1]; exact hw,
                   by rw [← hgam55 hm2_lt.2.1]; exact hmac, hns,
                   by rw [← hgam55 hm2_lt.2.2.1]; exact f1,
                   by rw [← hgam55 hm2_lt.2.2.2.1]; exact f2,
                   by rw [← hgam55 hm2_lt.2.2.2.2]; exact f3, f4, f5⟩
    | _ => trivial
  rw [hvis0]
  refine MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h)
    (hrm_congr hsub0
      (fun inp hi => hrf_congr_step (hsub0 inp hi) (hall_vis4 inp (hsub0 inp hi)).1)
      (fun _ _ _ => trivial) hrm0) ?_
  refine MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h)
    (hrm_congr hsub1
      (fun inp hi => hrf_congr_step (hsub1 inp hi) (hall_vis4 inp (hsub1 inp hi)).1)
      (fun _ _ _ => trivial) hrm1) ?_
  refine MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h)
    (hrm_congr hsub2
      (fun inp hi => hrf_congr_step (hsub2 inp hi) (hall_vis4 inp (hsub2 inp hi)).1)
      (fun _ _ _ => trivial) hrm2) ?_
  refine MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h)
    (hrm_congr hsub3
      (fun inp hi => hrf_congr_step (hsub3 inp hi) (hall_vis4 inp (hsub3 inp hi)).1)
      ?_ hrm3) (MatchesEventsAt.nil hinv4)
  · intro _ p _
    dsimp only [s3Clean]
    rintro ⟨ek, hek, _⟩
    dsimp only [runSteps] at hek
    rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2,
        bobDoneBaseKeys_tr3Clean_nil] at hek
    cases hek

private theorem runSteps_append_ws (ss₁ ss₂ : List Step) (tr : ExecTrace) :
    runSteps (ss₁ ++ ss₂) tr = runSteps ss₂ (runSteps ss₁ tr) := by
  induction ss₁ generalizing tr with
  | nil => rfl
  | cons s ss ih => exact ih (s.next tr)

private theorem matchesEventsAt_snoc_run2 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr0 : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    {ids0 : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    {s₁ s₂ : Step} {ev₁ ev₂ : RunEvent} {v₁ v₂ : List VisEntry}
    (hM : MatchesEventsAt interp r S g ids0 tr0 ss evs vis)
    (hRun1 : ∀ ids, RunMatches interp r S g (runSteps ss tr0) s₁ ev₁ v₁ ids)
    (hRun2 : ∀ ids, RunMatches interp r S g (s₁.next (runSteps ss tr0)) s₂ ev₂ v₂
      (DY.Libsignal.Composed.Refinement.nextBundleIds ids ev₁)) :
    MatchesEventsAt interp r S g ids0 tr0 (ss ++ [s₁, s₂])
      (evs ++ [.run ev₁, .run ev₂]) (vis ++ v₁ ++ v₂) := by
  induction hM with
  | @nil ids tr ss_i hinv =>
    simp only [List.nil_append]
    have h1 := MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h) (hRun2 ids)
      (MatchesEventsAt.nil (ss := []) (fun _ h => nomatch h))
    simp only [List.nil_append, List.append_nil] at h1
    exact MatchesEventsAt.run1 hinv (hRun1 ids) h1
  | @run1 ids tr pre s ss' ev evs' v vs hinv hrm _ ih =>
    simp only [List.append_assoc, List.cons_append]
    refine MatchesEventsAt.run1 hinv hrm ?_
    have htr_eq : runSteps (pre ++ s :: ss') tr = runSteps ss' (s.next (runSteps pre tr)) := by
      rw [runSteps_append_ws]; rfl
    rw [htr_eq] at hRun1 hRun2
    simpa only [List.append_assoc] using ih hRun1 hRun2
  | @run0 ids tr pre ss' ev evs' vs hinv hrej _ ih =>
    simp only [List.append_assoc, List.cons_append]
    refine MatchesEventsAt.run0 hinv hrej ?_
    have htr_eq : runSteps (pre ++ ss') tr = runSteps ss' (runSteps pre tr) :=
      runSteps_append_ws pre ss' tr
    rw [htr_eq] at hRun1 hRun2
    simpa only [List.append_assoc] using ih hRun1 hRun2
  | @env ids tr pre s ss' e evs' v vs hinv hem _ ih =>
    simp only [List.append_assoc, List.cons_append]
    refine MatchesEventsAt.env hinv hem ?_
    have htr_eq : runSteps (pre ++ s :: ss') tr = runSteps ss' (s.next (runSteps pre tr)) := by
      rw [runSteps_append_ws]; rfl
    rw [htr_eq] at hRun1 hRun2
    simpa only [List.append_assoc] using ih hRun1 hRun2

theorem explains_clean6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hex3 : Explains interp r S g ss vis
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2]) :
    Explains interp r S (gClean6 g) ss6WsClean vis6WsClean
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5] := by
  have hp := fitsPins_of_ws hf
  have hex4 := explains_clean_ev0123_real hf.1.2.1 hf.1.2.2 hSpqr hp hex3
  obtain ⟨hs1, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hex3.1
  have hM03 := matchesEventsAt_ev0123_gClean6 hex4.2.2.2 hp
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hex3.1
  have hspkSig_g6 : gamma interp S (gClean6 g) (setupPublic r0 5) = setup.spkSig := by
    have h5 := hsetup6.2.1 r.spkSigTerm (by simp)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm at h5
    rw [hp.hspkSig, setupPublic_eq_of_fits hp 5] at h5
    exact h5
  have hpqpk_g6 : gamma interp S (gClean6 g) pqpkBClean = compKyberPk :=
    hs1.pqpk.1.trans (forceListBV8_eq _ _)
  have hpqpkSig_g6 : gamma interp S (gClean6 g) (setupPublic r0 7) = setup.kyberPkSig := by
    have h7 := hsetup6.2.1 r.pqpkSigTerm (by simp)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm at h7
    rw [hp.hpqpkSig, setupPublic_eq_of_fits hp 7] at h7
    exact h7
  have hspk_g : gamma interp S (gClean6 g) spkBPkClean = spkBPkCert := by
    exact hs1.spkBPk.1.trans (forceListBV8_eq _ _)
  have hikA_sec : r.ikASecBytes = setup.aliceId := by
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
    exact hp.hsec0
  have hpub_alice : pubBytes interp setup.aliceId = ikAPkCert := by
    unfold pubBytes
    rw [show setup.aliceId = aliceIdFast by decide +kernel,
        interp_x25519Pub_real hf.1.2.2 (by decide +kernel), ikAPkCert_eq]
  refine ⟨hsetup6, ghostWF_gClean6_vis6WsClean g,
          ⟨hex3.2.2.1.1, hex3.2.2.1.2.1, stepsWF_ss6WsClean hp, stepsStateFaithful_ss6WsClean r⟩, ?_⟩
  unfold MatchesEvents
  have hss_eq : ss6WsClean = ss4Clean 64 64 ++ [s4WsClean, s5WsClean] := rfl
  have hvis_eq : vis6WsClean =
      vis4Clean 64 64 ++
        stepView s4WsClean (tr4Clean 64 64)
          (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4) ++
        stepView s5WsClean tr5WsClean
          (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5) := rfl
  have hevs_eq :
      ([.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
        .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
        .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
        .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3,
        .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4,
        .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5] : List CliEvent) =
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3] ++
      [.run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4,
       .run Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5] := rfl
  rw [hss_eq, hvis_eq, hevs_eq]
  refine matchesEventsAt_snoc_run2 hM03 (fun _ => ?_) (fun ids => ?_)
  · rw [show runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 from runTrace_ss4Clean hp 64 64]
    refine ⟨rfl, rfl, trivial, hp.hb.symm, s4WsClean_runs.1, ⟨[], rfl⟩, rfl, ?_⟩
    refine ⟨{ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
              layout := .bundle, anchor := none },
            rngEntry (randTerm 55 32) :: (kyberCoinEntries (randTerm 56 32) ++
              [{ rngEntry (randTerm 57 32) with anchor := some 60 }]),
            [], ?_, ?_, drawsMatch_s4WsClean_real interp r S g, rfl, trivial, fun _ _ => trivial⟩
    · rw [List.append_nil]; exact stepView_s4WsClean_eq
    · refine ⟨rfl, ?_⟩
      dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch]
      rw [wsEv4_input_eq_fast, hspk_g, hspkSig_g6, hpqpk_g6, hpqpkSig_g6]
      decide +kernel
  · rw [show runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 from runTrace_ss4Clean hp 64 64,
        s4WsClean_runs.2]
    have hcmd5 : Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5.cmd =
        .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
    have hexit5 : Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5.exit =
        some (0, wire80Fast) := by
      change some (0, Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80.sendAt 80) = some (0, wire80Fast)
      rw [sendAt80_eq_fast]
    refine ⟨rfl, rfl, trivial, trivial, s5WsClean_runs.1, ⟨wire80Fast, hexit5⟩, rfl, ?_⟩
    refine ⟨⟨.pt, [randTerm 64 32], .single, none⟩,
            [rngEntry (randTerm 65 64)],
            [⟨.send, [o2WsClean.ek, o2WsClean.ct, m5WsClean], .preKeySend, none⟩],
            stepView_s5WsClean_eq, ?_, drawsMatch_s5WsClean_real interp r S g, ?_,
            trivial, fun _ _ => trivial⟩
    · refine ⟨rfl, ?_⟩
      dsimp only [List.map]
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_64]
      change [pt78Fast] = [Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40.ptAt 78]
      decide +kernel
    · unfold OutputsMatch
      rw [hexit5, hcmd5]
      refine ⟨⟨.send, [o2WsClean.ek, o2WsClean.ct, m5WsClean], .preKeySend, none⟩, rfl, rfl, ?_⟩
      dsimp only [SendMatches]
      have hnb : DY.Libsignal.Composed.Refinement.nextBundleIds ids
          Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4 =
          some (bundlePreKeyIds ev0InFast) := by
        unfold DY.Libsignal.Composed.Refinement.nextBundleIds
        rw [show Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4.cmd =
              .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" from rfl,
            wsEv4_input_eq_fast]
      refine ⟨(bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1,
        (bundlePreKeyIds ev0InFast).2.2, hnb, ?_⟩
      have hek2_eq : gamma interp S (gClean6 g) o2WsClean.ek = ek2PkCert :=
        hs2.ek2Pk.1.trans (forceListBV8_eq _ _)
      have hct2_eq : gamma interp S (gClean6 g) o2WsClean.ct = compKyberCt2 :=
        hs2.ct2.1.trans (forceListBV8_eq _ _)
      have hm5_eq : gamma interp S (gClean6 g) m5WsClean =
          innerWire80Fast ++ mac5HmacCert.take 8 := by
        rw [m5WsClean_eq_raw, ← rawSt0_tr4_eq, hs2.encOut5.1]
        simp only [vEncOut5, vDedup, vConcat, vWire5, vMac5, vComputeMac, vTrWireKnown,
          vTrunc8, vKdfKnown, id_eq, forceListBV8_eq]
      rw [hp.hregA, hikA_sec, hpub_alice, hek2_eq, hct2_eq, hm5_eq]
      decide +kernel

theorem x81Clean_mem_preKeyReps_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    x81Clean ∈ preKeyRepresentationsOn interp r S (gClean6 g) tr6WsClean (wireAt 81) := by
  have hp := fitsPins_of_ws hf
  obtain ⟨hs1, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hsetup
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hf.1.2.2 hSpqr hp hsetup
    (by simp) (by simp)
  have hlen4 := tr4Clean_len 64 64
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr me stIdx cl st pqSalt i e h
    unfold localEncTr
    exact Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
      (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
        (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
          (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
            (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
              (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
                (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc h))))))
  have liftAlice : ∀ {tr : ExecTrace} {a b : DY.Participant}
      {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localAliceStartTr tr a b o).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr a b o i e h
    unfold localAliceStartTr
    exact Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
      (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
        (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
          (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
            (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
              (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
                (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
                  (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
                    (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc h))))))))
  have hak_ek : o2WsClean.ek.AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 58 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean; refine liftEnc ?_
    unfold tr5WsClean localAliceStartTr
    refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
      (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
        (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
          (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
            (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_))))
    exact at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])
  have hak_ct : o2WsClean.ct.AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 59 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean; refine liftEnc ?_
    unfold tr5WsClean localAliceStartTr
    refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
      (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
        (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc
          (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_)))
    exact at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])
  have hak_m1 : (m1Clean 64).AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 37 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean tr5WsClean
    exact liftEnc (liftAlice (hat37_tr4Clean 64 64))
  obtain ⟨p81, hp81⟩ := wireAt81_parses
  have hp81_fast : parsePreKeyWire wire81Fast = some p81 := by rwa [← wireAt81_eq_fast]
  have hikA_sec : r.ikASecBytes = setup.aliceId := hp.hsec0
  have hpub_alice : pubBytes interp setup.aliceId = ikAPkCert := by
    unfold pubBytes
    rw [show setup.aliceId = aliceIdFast by decide +kernel,
        interp_x25519Pub_real hf.1.2.2 (by decide +kernel), ikAPkCert_eq]
  have hek2_g : gamma interp S (gClean6 g) o2WsClean.ek = ek2PkCert :=
    hs2.ek2Pk.1.trans (forceListBV8_eq _ _)
  have hct2_g : gamma interp S (gClean6 g) o2WsClean.ct = compKyberCt2 :=
    hs2.ct2.1.trans (forceListBV8_eq _ _)
  have hm1_g : gamma interp S (gClean6 g) (m1Clean 64) =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 111 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.2.2.2.1]; exact hb.m1.1
  have hw1_g : gamma interp S (gClean6 g) (msg1Clean 64).wire =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 106 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.1]; exact hb.wire1.1
  have hmac1_g : gamma interp S (gClean6 g) (msg1Clean 64).mac =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 110 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.2.1]; exact hb.mac1.1
  have hct1_g : gamma interp S (gClean6 g) (msg1Clean 64).ciphertext =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 105 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.2.2.1]; exact hb.ct1.1
  have hrk1_g : gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk stA0Clean.dhs) =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 73 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.1]; exact hb.dhsAPk.1
  have hpq1_g : gamma interp S (gClean6 g) (pqm1Clean 64) =
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 22 := by
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.1]
    exact hb.pqm1.1
  have hp81_facts :
      p81.baseKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey ek2PkCert ∧
      p81.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey compKyberCt2) ∧
      p81.message = Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 111 ∧
      p81.version = 4 ∧
      p81.signedPreKeyId = setup.spkId ∧
      p81.kyberPreKeyId = some setup.kpkId ∧
      p81.identityKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey ikAPkCert ∧
      p81.preKeyId = none ∧
      p81.message.take (p81.message.length - 8) = Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 106 ∧
      p81.message.drop (p81.message.length - 8) = Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 110 ∧
      p81.inner.ciphertext = Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 105 ∧
      p81.inner.senderRatchetKey.bytes.toList =
        Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 73 ∧
      p81.inner.pqRatchet = Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 22 ∧
      (0 : UInt32).toNat = p81.inner.counter.toNat ∧
      messageVersion.toNat = p81.inner.messageVersion.toNat := by
    have hcheck :
        (match parsePreKeyWire wire81Fast with
         | some p =>
           (p.baseKey.take 33 == DY.Libsignal.Composed.Refinement.ecKey ek2PkCert) &&
           (p.kyberCiphertext == some (DY.Libsignal.Composed.Refinement.kyberKey compKyberCt2)) &&
           (p.message == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 111) &&
           (p.version == 4) &&
           (p.signedPreKeyId == setup.spkId) &&
           (p.kyberPreKeyId == some setup.kpkId) &&
           (p.identityKey.take 33 == DY.Libsignal.Composed.Refinement.ecKey ikAPkCert) &&
           p.preKeyId.isNone &&
           (p.message.take (p.message.length - 8) == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 106) &&
           (p.message.drop (p.message.length - 8) == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 110) &&
           (p.inner.ciphertext == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 105) &&
           (p.inner.senderRatchetKey.bytes.toList ==
             Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 73) &&
           (p.inner.pqRatchet == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 22) &&
           ((0 : UInt32).toNat == p.inner.counter.toNat) &&
           (messageVersion.toNat == p.inner.messageVersion.toNat)
         | none => false) = true := by decide +kernel
    rw [hp81_fast] at hcheck
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := hcheck
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨hak_ek, hak_ct, hak_m1, ?_, p81, hp81, msg1Clean 64, parse_m1Clean 64, ?_⟩
  · refine ⟨p81, hp81, ?_, ?_, ?_, hp81_facts.2.2.2.1, ?_, ?_, ?_, false, ?_⟩
    · dsimp only [x81Clean]; rw [hek2_g]; exact hp81_facts.1
    · dsimp only [x81Clean]; rw [hct2_g]; exact hp81_facts.2.1
    · dsimp only [x81Clean]; rw [hm1_g]; exact hp81_facts.2.2.1
    · rw [hp.hspkId]; exact hp81_facts.2.2.2.2.1
    · rw [hp.hkpkId]; exact hp81_facts.2.2.2.2.2.1
    · rw [hikA_sec, hpub_alice]; exact hp81_facts.2.2.2.2.2.2.1
    · unfold DY.Libsignal.Composed.Refinement.OpkNamed; exact ⟨p81, hp81, hp81_facts.2.2.2.2.2.2.2.1⟩
  · refine ⟨by rw [hw1_g]; exact hp81_facts.2.2.2.2.2.2.2.2.1.symm,
            by rw [hmac1_g]; exact hp81_facts.2.2.2.2.2.2.2.2.2.1.symm,
            Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.spqrHeaded_computeMac_false _ _ _ _,
            by rw [hct1_g]; exact hp81_facts.2.2.2.2.2.2.2.2.2.2.1.symm,
            by change gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _
               rw [hrk1_g]; exact hp81_facts.2.2.2.2.2.2.2.2.2.2.2.1.symm,
            by change gamma interp S (gClean6 g) (pqm1Clean 64) = _
               rw [hpq1_g]; exact hp81_facts.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
            hp81_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hp81_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 6. `¬ BobSessionStartCollidesOrImplicitRejectsOn` & `ExtraLeavesDisjoint` at Call 6 -/

/-- The 8 DH secret keys appearing across Call 6 (`tr6WsClean`, `vis6WsClean`, `newTerms81WsClean`). -/
@[expose] def dhKeysWs8 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32,
   Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dhsBClean,
   randTerm 55 32, randTerm 57 32]

private theorem forall₂_append_ws {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

private noncomputable def newTerms81WsClean : List DY.Bytes :=
  let o₁ := oClean
  let stA₁ := stA0Clean
  let o₂ := o2WsClean
  let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let salt₂ := salt2Clean 64 64
  let salt₅ := DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let wire₁ := rawEncWire tr1Clean stA₁ 64
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs
  let c81Ck := (kdfRk o₂.keys.rk dh_s1).2
  let c81'Ck := (kdfCk c81Ck).1
  let seed₈₁ := (kdfCk c81Ck).2
  let mkZ := trMsgKeys DY.Spqr.zeroKey seed₈₁
  let mkS1 := trMsgKeys salt₁ seed₈₁
  let mkS2 := trMsgKeys salt₂ seed₈₁
  let mkS5 := trMsgKeys salt₅ seed₈₁
  [o₂.ek, o₂.ct, rawEncOut tr1Clean stA₁ 64] ++
  ([o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr, c81Ck, c81'Ck, randTerm tr1Clean.length 32] ++
   [mkZ.cipherKey, mkZ.macKey, mkZ.iv, computeMac mkZ.macKey stA₁.myIk stA₁.peerIk wire₁] ++
   [mkS1.cipherKey, mkS1.macKey, mkS1.iv, computeMac mkS1.macKey stA₁.myIk stA₁.peerIk wire₁] ++
   [mkS2.cipherKey, mkS2.macKey, mkS2.iv, computeMac mkS2.macKey stA₁.myIk stA₁.peerIk wire₁] ++
   [mkS5.cipherKey, mkS5.macKey, mkS5.iv, computeMac mkS5.macKey stA₁.myIk stA₁.peerIk wire₁])

private theorem bobTerms_sub_newTerms81WsClean {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    [x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
      bobTerms r (honestSaltsOf r ss6WsClean) p x81Clean ⊆ newTerms81WsClean := by
  have hNe : r.alice ≠ r.bob := hp.hwf.1
  obtain ⟨hp_none, _, _, _⟩ := wireAt81_fields hp81
  have hbkeys : bobKeys r p x81Clean = some o2WsClean.keys := by
    have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr4Clean 64 64)
      (msgTerm := m1Clean 64) hNe hp_none
    rwa [iniAliceOut_eq_rawOut hNe] at hk
  have hs_eq := honestSaltsOf_ss6WsClean hp
  have hs1_eq : salt1Clean 64 =
      DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    unfold salt1Clean stA0Clean localAliceStartState coins1Clean
    exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
  have hs5_eq : salt5WsClean =
      DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    unfold salt5WsClean stA2WsClean localAliceStartState
    exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs
  let c81Ck := (kdfRk o2WsClean.keys.rk dh_s1).2
  let c81'Ck := (kdfCk c81Ck).1
  let seed₈₁ := (kdfCk c81Ck).2
  let wire₁ := rawEncWire tr1Clean stA0Clean 64
  have hcc : (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs)
      (setupSecret r 2)).2 = c81Ck := by
    rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupSecret_2 hNe,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o2WsClean.keys.rk stA0Clean.dhs
          (randTerm 10 32)]
    rfl
  have hbterms :
      bobTerms r (honestSaltsOf r ss6WsClean) p x81Clean =
        [o2WsClean.keys.rk, o2WsClean.keys.ck, o2WsClean.keys.pqr, c81Ck] ++
        ([c81'Ck] ++
         (honestSaltsOf r ss6WsClean).flatMap fun salt =>
           [(trMsgKeys salt seed₈₁).cipherKey, (trMsgKeys salt seed₈₁).macKey,
            (trMsgKeys salt seed₈₁).iv,
            computeMac (trMsgKeys salt seed₈₁).macKey stA0Clean.myIk stA0Clean.peerIk wire₁] ++
           (DY.SymEnc.symDec (trMsgKeys salt seed₈₁).cipherKey (trMsgKeys salt seed₈₁).iv
             (DY.SymEnc.symEnc
               (trMsgKeys (DY.Spqr.spqrSend stA0Clean.spqr (randTerm (tr1Clean.length + 1) 64)).2.1
                 (kdfCk stA0Clean.cks).2).cipherKey
               (trMsgKeys (DY.Spqr.spqrSend stA0Clean.spqr (randTerm (tr1Clean.length + 1) 64)).2.1
                 (kdfCk stA0Clean.cks).2).iv
               (randTerm tr1Clean.length 32))).toList) := by
    unfold bobTerms
    rw [hbkeys]
    dsimp only [x81Clean]
    rw [m1Clean_eq_raw]
    dsimp only [rawEncOut, rawEncWire, rawEncMac]
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.parse_honest]
    dsimp only [bobChain]
    change [o2WsClean.keys.rk, o2WsClean.keys.ck, o2WsClean.keys.pqr,
      (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (setupSecret r 2)).2] ++
      (match consumeMessageKey
          { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
            chainKey := (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs)
              (setupSecret r 2)).2,
            index := 0, rIdx := 2 } 0 with
       | none => []
       | some (seed, c') =>
         [c'.chainKey] ++
         skippedSeeds
           { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
             chainKey := (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs)
               (setupSecret r 2)).2,
             index := 0, rIdx := 2 } 0 ++
         (honestSaltsOf r ss6WsClean).flatMap fun salt =>
           [(trMsgKeys salt seed).cipherKey, (trMsgKeys salt seed).macKey,
            (trMsgKeys salt seed).iv,
            computeMac (trMsgKeys salt seed).macKey (DY.Libsignal.PQXDH.serializedIk (setupPublic r 0))
              (DY.Libsignal.PQXDH.serializedIk (setupPublic r 2)) wire₁] ++
           (DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
             (DY.SymEnc.symEnc
               (trMsgKeys (DY.Spqr.spqrSend stA0Clean.spqr (randTerm (tr1Clean.length + 1) 64)).2.1
                 (kdfCk stA0Clean.cks).2).cipherKey
               (trMsgKeys (DY.Spqr.spqrSend stA0Clean.spqr (randTerm (tr1Clean.length + 1) 64)).2.1
                 (kdfCk stA0Clean.cks).2).iv
               (randTerm tr1Clean.length 32))).toList) = _
    rw [hcc]
    have hc0_lt : ¬ ((0 : UInt32) < 0) := by decide
    have hc0_jmp : ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat > maxForwardJumps) := by decide
    have hc0_max : ¬ ((0 : UInt32) = u32Max) := by decide
    unfold consumeMessageKey
    simp only [hc0_lt, hc0_jmp, hc0_max, ↓reduceIte]
    have hckAt : chainKeyAt c81Ck ((0 : UInt32).toNat - (0 : UInt32).toNat) = c81Ck := rfl
    have hskip :
        skippedSeeds
          ({ ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
             chainKey := c81Ck, index := 0, rIdx := 2 } : RecvChain) 0 = [] := rfl
    rw [hckAt, hskip, List.append_nil,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe,
        Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_2 hNe]
    rfl
  rw [hbterms]
  intro u hu
  dsimp only [x81Clean] at hu
  rw [m1Clean_eq_raw] at hu
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hu
  rcases hu with (rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | ⟨salt, hs_mem, hs_u⟩))
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean]
  · simp [newTerms81WsClean, c81Ck, dh_s1]
  · simp [newTerms81WsClean, c81'Ck, c81Ck, dh_s1]
  · rw [hs_eq] at hs_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_u with h4 | hdec
    · rcases hs_mem with rfl | rfl | rfl | rfl
      · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81WsClean, wire₁, c81Ck, seed₈₁, dh_s1]
      · rw [hs1_eq] at h4
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81WsClean, wire₁, c81Ck, seed₈₁, dh_s1]
      · rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81WsClean, wire₁, c81Ck, seed₈₁, dh_s1]
      · rw [hs5_eq] at h4
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [newTerms81WsClean, wire₁, c81Ck, seed₈₁, dh_s1]
    · have hm := symDec_symEnc_toList_sub _ _ _ _ _ hdec
      rw [List.mem_singleton.mp hm]
      simp [newTerms81WsClean]

private theorem ws81_covers_bundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    let pts := plaintextTerms vis6WsClean ++ []
    let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
      (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
    let baseTerms :=
      [oClean.ek, oClean.ct, rawEncOut tr1Clean stA0Clean 64,
       rawEncOut (tr2Clean 64) (stA1Clean 64) 64,
       o2WsClean.ek, o2WsClean.ct, rawEncOut tr5WsClean stA2WsClean 64,
       randTerm tr1Clean.length 32, randTerm (tr2Clean 64).length 32, randTerm tr5WsClean.length 32] ++
      setupSecrets4
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩,
       ⟨"alice", stA2WsClean⟩, ⟨"alice", stA2'WsClean⟩, ⟨"bob", stB3Clean 64 64⟩]
    ListCovers pts shapeFn newCs81
      (newTerms81WsClean.flatMap fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    ListCovers pts shapeFn proxyCs81
      ((baseTerms ++ sts.flatMap trStateProxyRoots).flatMap
        fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    (∀ ls ∈ sts,
      (gamma interp S (gClean6 g) (stateAnchorPair ls).1 ++
       gamma interp S (gClean6 g) (stateAnchorPair ls).2) ∈ anchorSfxs81) := by
  have hReal := hf.1.2.2
  obtain ⟨hs1, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hsetup
  let pts := plaintextTerms vis6WsClean ++ []
  let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
    (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
  have hw1_fst : (vWire1 innerWire81Fast).1 = innerWire37Cert :=
    (forceListBV8_eq _ _).trans innerWire81Fast_eq_cert
  have htZ := covers_vTrialFour (baseTag := 101) hReal hs1.zeroKey hs2.seed81
    hs1.serIkA hs1.serIkB hs1.wire1
    rfl vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trZ81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS1 := covers_vTrialFour (baseTag := 107) hReal hs1.salt1 hs2.seed81
    hs1.serIkA hs1.serIkB hs1.wire1
    vSalt1_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS1_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS2 := covers_vTrialFour (baseTag := 113) hReal hs1.salt2 hs2.seed81
    hs1.serIkA hs1.serIkB hs1.wire1
    vSalt2_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS2_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS5 := covers_vTrialFour (baseTag := 119) hReal hs2.salt5_s2 hs2.seed81
    hs1.serIkA hs1.serIkB hs1.wire1
    vSalt5_s2_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS5_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hNew : ListCovers pts shapeFn newCs81
      (newTerms81WsClean.flatMap fun t => (gamma' interp S (gClean6 g) t).memo) := by
    have hhead3 : List.Forall₂ (ValCovers interp S (gClean6 g) pts shapeFn)
        [vEk2Pk, vCt2, vEncOut1 innerWire81Fast]
        [o2WsClean.ek, o2WsClean.ct, rawEncOut tr1Clean stA0Clean 64] :=
      .cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs1.encOut1 .nil))
    have hhead6 : List.Forall₂ (ValCovers interp S (gClean6 g) pts shapeFn)
        [vRk2, vCk2, vPqr2, vC81Ck, vC81'Ck, vPt1]
        [o2WsClean.keys.rk, o2WsClean.keys.ck, o2WsClean.keys.pqr,
         (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2,
         (kdfCk (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).1,
         randTerm tr1Clean.length 32] :=
      .cons hs2.rk2 (.cons hs2.ck2 (.cons hs2.pqr2
        (.cons hs2.c81Ck (.cons hs2.c81'Ck (.cons hs1.pt1 .nil)))))
    have hs2_salt2 :
        (DY.Spqr.spqrSend (encSt tr1Clean (rawSt0 (setupTrace r0)) 64).spqr
          (randTerm ((tr2Clean 64).length + 1) 64)).2.1 = salt2Clean 64 64 := by
      rw [rawSt0_setup_eq, ← stA1Clean_eq_encSt, tr2Clean_len]; rfl
    have htS2' : List.Forall₂ (ValCovers interp S (gClean6 g) pts shapeFn)
        (vTrialFour 113 vSalt2_s1 vSeed81 vSerIkA vSerIkB (vWire1 innerWire81Fast) trS2_81Cert)
        [(trMsgKeys (salt2Clean 64 64)
            (kdfCk (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2).cipherKey,
         (trMsgKeys (salt2Clean 64 64)
            (kdfCk (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2).macKey,
         (trMsgKeys (salt2Clean 64 64)
            (kdfCk (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2).iv,
         computeMac (trMsgKeys (salt2Clean 64 64)
            (kdfCk (kdfRk o2WsClean.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2).macKey
           stA0Clean.myIk stA0Clean.peerIk (rawEncWire tr1Clean stA0Clean 64)] := by
      rw [hs2_salt2, rawOut_tr4_eq, rawSt0_setup_eq] at htS2
      exact htS2
    have hall : List.Forall₂ (ValCovers interp S (gClean6 g) pts shapeFn) newVals81 newTerms81WsClean :=
      forall₂_append_ws hhead3
        (forall₂_append_ws
          (forall₂_append_ws
            (forall₂_append_ws
              (forall₂_append_ws hhead6 htZ)
              htS1)
            htS2')
          htS5)
    exact valCovers_list hall
  have hls1 := covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA0Clean⟩)
    (partIsAlice := true) (peerIsAlice := false)
    rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
    hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1Cks hs1.sid1
    hs1.spqrSt0 hs1.spkBPk hs1.ck1
  have hls2 := covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA1Clean 64⟩)
    (partIsAlice := true) (peerIsAlice := false)
    rfl rfl (by rw [stA1Clean_eq_encSt]; rfl)
    (by rw [stA1Clean_eq_encSt]; exact .inr (.inl rfl))
    (by rw [stA1Clean_eq_encSt]; exact .inl rfl)
    (.inl rfl)
    (by rw [stA1Clean_eq_encSt]; exact hs1.serIkA)
    (by rw [stA1Clean_eq_encSt]; exact hs1.serIkB)
    (by rw [stA1Clean_eq_encSt]; exact hs1.stA1Rk)
    (by rw [stA1Clean_eq_encSt]; exact hs1.dhs1)
    (by rw [stA1Clean_eq_encSt]; exact hs1.stA1'Cks)
    (by rw [stA1Clean_eq_encSt]; exact hs1.sid1)
    (by rw [stA1Clean_eq_encSt]; exact hs1.spqrSt1)
    hs1.spkBPk hs1.ck1
  have hls3 := covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA2Clean 64 64⟩)
    (partIsAlice := true) (peerIsAlice := false)
    rfl rfl (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; rfl)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact .inr (.inr rfl))
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact .inl rfl)
    (.inl rfl)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.serIkA)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.serIkB)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.stA1Rk)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.dhs1)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.stA1''Cks)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.sid1)
    (by rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.spqrSt2)
    hs1.spkBPk hs1.ck1
  have hls4 := covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA2WsClean⟩)
    (partIsAlice := true) (peerIsAlice := false)
    rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
    hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2Cks hs2.sid2
    hs2.spqrSt0_s2 hs1.spkBPk hs2.ck2
  have hls5 := covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", stA2'WsClean⟩)
    (partIsAlice := true) (peerIsAlice := false)
    rfl rfl (by rw [stA2'WsClean_eq_encSt]; rfl)
    (by rw [stA2'WsClean_eq_encSt]; exact .inr (.inl rfl))
    (by rw [stA2'WsClean_eq_encSt]; exact .inl rfl)
    (.inl rfl)
    (by rw [stA2'WsClean_eq_encSt]; exact hs1.serIkA)
    (by rw [stA2'WsClean_eq_encSt]; exact hs1.serIkB)
    (by rw [stA2'WsClean_eq_encSt]; exact hs2.stA2Rk)
    (by rw [stA2'WsClean_eq_encSt]; exact hs2.dhs2)
    (by rw [stA2'WsClean_eq_encSt]; exact hs2.stA2'Cks)
    (by rw [stA2'WsClean_eq_encSt]; exact hs2.sid2)
    (by rw [stA2'WsClean_eq_encSt]; exact hs2.spqrSt1_s2)
    hs1.spkBPk hs2.ck2
  have hls6 := covers_singleRecvTrStateProxyRoots (ls := ⟨"bob", stB3Clean 64 64⟩)
    (cLast := recvChainB3Clean 64 64)
    (partIsAlice := false) (peerIsAlice := true)
    rfl rfl rfl (.inl rfl) (.inl rfl) (.inr (.inr rfl))
    hs1.serIkB hs1.serIkA
    (by change ValCovers interp S (gClean6 g) pts shapeFn vBobRk2
          (createChain stA0Clean.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (randTerm 45 32)).1
        rw [← tr3Clean_len 64 64]; exact hs2.bobRk2)
    (by change ValCovers interp S (gClean6 g) pts shapeFn vDhsBob (randTerm 45 32)
        rw [← tr3Clean_len 64 64]; exact hs2.dhsBob)
    (by change ValCovers interp S (gClean6 g) pts shapeFn vBobCks
          (createChain stA0Clean.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (randTerm 45 32)).2
        rw [← tr3Clean_len 64 64]; exact hs2.bobCks)
    hs1.sid1 hs2.spqrBob1 hs1.dhs1Pk
    (by change ValCovers interp S (gClean6 g) pts shapeFn vStA1''Cks (stA2Clean 64 64).cks
        rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.stA1''Cks)
  have hbase_f : List.Forall₂ (ValCovers interp S (gClean6 g) pts shapeFn) baseVals81
      ([oClean.ek, oClean.ct, rawEncOut tr1Clean stA0Clean 64,
        rawEncOut (tr2Clean 64) (stA1Clean 64) 64,
        o2WsClean.ek, o2WsClean.ct, rawEncOut tr5WsClean stA2WsClean 64,
        randTerm tr1Clean.length 32, randTerm (tr2Clean 64).length 32, randTerm tr5WsClean.length 32] ++
       setupSecrets4) :=
    forall₂_append_ws
      (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut1
        (.cons (by rw [stA1Clean_eq_encSt]; exact hs1.encOut2)
          (.cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs2.encOut5
            (.cons hs1.pt1 (.cons hs1.pt2 (.cons hs2.pt5 .nil))))))))))
      hs1.secrets4
  have hbase_cov := valCovers_list hbase_f
  refine ⟨hNew, ?_, ?_⟩
  · intro x hx
    rw [List.flatMap_append, List.mem_append] at hx
    rcases hx with hx_b | hx_sts
    · obtain ⟨c, hc_m, hcov⟩ := hbase_cov x hx_b
      exact ⟨c, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (mem_dedupCands_sub hc_m)))))), hcov⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
        List.mem_append] at hx_sts
      rcases hx_sts with hx_1 | hx_2 | hx_3 | hx_4 | hx_5 | hx_6
      · obtain ⟨c, hc_m, hcov⟩ := hls1.2 x hx_1
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ hc_m))))), hcov⟩
      · obtain ⟨c, hc_m, hcov⟩ := hls2.2 x hx_2
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc_m)))), hcov⟩
      · obtain ⟨c, hc_m, hcov⟩ := hls3.2 x hx_3
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hc_m))), hcov⟩
      · obtain ⟨c, hc_m, hcov⟩ := hls4.2 x hx_4
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hc_m)), hcov⟩
      · obtain ⟨c, hc_m, hcov⟩ := hls5.2 x hx_5
        exact ⟨c, List.mem_append_left _ (List.mem_append_right _ hc_m), hcov⟩
      · obtain ⟨c, hc_m, hcov⟩ := hls6.2 x hx_6
        exact ⟨c, List.mem_append_right _ hc_m, hcov⟩
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ hls1.1)
    · exact List.mem_append_left _ (List.mem_append_left _ hls2.1)
    · exact List.mem_append_left _ (List.mem_append_left _ hls3.1)
    · exact List.mem_append_left _ (List.mem_append_right _ hls4.1)
    · exact List.mem_append_left _ (List.mem_append_right _ hls5.1)
    · exact List.mem_append_right _ hls6.1

theorem not_bobStartCollides_clean6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean6 g)
        tr6WsClean vis6WsClean (honestSaltsOf r ss6WsClean) p x81Clean := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hcompat6 : DY.Libsignal.Composed.Refinement.Compat interp r S (gClean6 g) :=
    ⟨hsetup6.1, hsetup6.2⟩
  have hent2_g : gamma interp S (gClean6 g) (randTerm ((tr4Clean 64 64).length + 1) 32) = compKyberE2 := by
    rw [tr4Clean_len, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
  have hkm : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S (gClean6 g) p x81Clean := by
    have hNe : r.alice ≠ r.bob := hp.hwf.1
    have hx_eq : x81Clean = Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x81Idx1
        r (setupTrace r0) tr1Clean (tr4Clean 64 64) 64 := by
      unfold x81Clean Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x81Idx1
      dsimp only
      rw [iniAliceOut_eq_rawOut hNe, iniAliceStartState_eq_rawSt0 hNe hp.hb,
          encOut_self_eq_raw, rawOut_tr4_eq, rawSt0_setup_eq, ← m1Clean_eq_raw]
    rw [hx_eq]
    exact not_kyberMismatchOn_x81_real hf hcompat6 hent2_g
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  rintro (h1 | hrest)
  · exact hkm h1
  · rw [show x81Clean.msg = m1Clean 64 from rfl, parse_m1Clean 64] at hrest
    rcases hrest with hmc | hmac
    · have hmc_bt := memoCollisionOn_bobTrials_to_bobTerms (parse_m1Clean 64) hmc
      have hsub := bobTerms_sub_newTerms81WsClean hp hp81
      have hmc_new := memoCollisionOn_mono_new hsub hmc_bt
      obtain ⟨hNew, hProxy, hAnchors⟩ := ws81_covers_bundle hf hSpqr hsetup
      refine not_memoCollisionOn_of_enum_candHsBool ?_ hNew hProxy hAnchors noCandCollision_81_cert hmc_new
      intro u hu
      have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
        unfold storedStates; rw [setupTrace_eq_of_fits hp]
      unfold prefixTerms principalTerms at hu
      rw [sendTerms_vis6WsClean, plaintextTerms_vis6WsClean, hst_eq,
          storedStates_tr6WsClean_eq, storedSecrets_tr6WsClean_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hu
      rcases hu with (((hsend | hst) | hsec) | hpt)
      · rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by rw [m1Clean_eq_raw]; simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by rw [m2Clean_eq_raw]; simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by rw [m5WsClean_eq_raw]; simp)
      · obtain ⟨ls, hls, rfl⟩ := hst
        rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨⟨"alice", stA0Clean⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA1Clean 64⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA2Clean 64 64⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"bob", stB3Clean 64 64⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA2WsClean⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA2'WsClean⟩, by simp, rfl⟩
      · exact Or.inl (List.mem_append_right _ hsec)
      · rcases hpt with rfl | rfl | rfl
        · exact Or.inl (by rw [tr1Clean_len]; simp)
        · exact Or.inl (by rw [tr2Clean_len]; simp)
        · exact Or.inl (by rw [tr5WsClean_len]; simp)
    · -- `¬ MacTagForgeryOrCollision`: `salt5WsClean` is already in `honestSaltsOf r ss6WsClean`!
      have hNe : r.alice ≠ r.bob := hp.hwf.1
      obtain ⟨hp_none, hp_idx, _, _⟩ := wireAt81_fields hp81
      have hkeys0 : bobKeys r p x81Clean = some o2WsClean.keys := by
        have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr4Clean 64 64)
          (msgTerm := m1Clean 64) hNe hp_none
        rwa [iniAliceOut_eq_rawOut hNe] at hk
      rcases bobTrials_eq_nil_or_raw r tr6WsClean p x81Clean (msg1Clean 64) with hnil | hraw
      · rcases hmac with ⟨ctx, hctx, _⟩ | ⟨ctx, hctx, _⟩ <;> (rw [hnil] at hctx; cases hctx)
      · rw [hraw] at hmac
        have hcons_eq : consumeMessageKey (bobChain r o2WsClean.keys (msg1Clean 64))
            (msg1Clean 64).counter =
            some ((kdfCk (kdfRk o2WsClean.keys.rk
              (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2,
              { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
                chainKey := (kdfCk (kdfRk o2WsClean.keys.rk
                  (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).1,
                index := 1, rIdx := 2 }) := by
          unfold bobChain
          change consumeMessageKey
            { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
              chainKey := (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (setupSecret r 2)).2,
              index := 0, rIdx := 2 } 0 = _
          rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupSecret_2 hNe,
              Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o2WsClean.keys.rk stA0Clean.dhs
                (randTerm 10 32)]
          rfl
        have hspqrIdx_eq : DY.Libsignal.Composed.Refinement.spqrIdx p = 1 :=
          hp_idx.trans spqrIdx81Fast_eq
        have hs5_mem : DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B
            (DY.Spqr.encodeSpqrIndexTerm 1) ∈ honestSaltsOf r ss6WsClean := by
          rw [honestSaltsOf_ss6WsClean hp]
          have hs5_eq : salt5WsClean =
              DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
            unfold salt5WsClean stA2WsClean localAliceStartState
            exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
          rw [← hs5_eq]; simp
        rcases hmac with ⟨ctx, hctx, seed, hseed, own, hown, _, _, hne_all⟩ |
            ⟨ctx, hctx, seed, hseed, _, _, _, ctx0, hctx0, seed0, hseed0, hne_seed, _⟩
        · unfold Symbolic.BugInjection.Proofs.Common443.CompExcuse.bobTrialsRaw at hctx
          rw [hkeys0] at hctx; dsimp only at hctx; rw [hcons_eq] at hctx
          simp only [List.mem_singleton] at hctx; subst hctx
          dsimp only at hseed hown
          injection hseed with hseed_eq; subst hseed_eq
          rw [hspqrIdx_eq] at hown
          rcases hrecv : DY.Spqr.spqrRecv (DY.Spqr.spqrInit o2WsClean.keys.pqr spqrB2A)
              (msg1Clean 64).pqRatchet 1 with _ | ⟨st', own'⟩
          · rw [hrecv] at hown; cases hown
          · rw [hrecv] at hown
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hown
            subst hown
            have hown_eq := spqrRecv_init_b2a_snd (by decide) hrecv
            subst hown_eq
            exact hne_all _ hs5_mem rfl
        · unfold Symbolic.BugInjection.Proofs.Common443.CompExcuse.bobTrialsRaw at hctx hctx0
          rw [hkeys0] at hctx hctx0; dsimp only at hctx hctx0; rw [hcons_eq] at hctx hctx0
          simp only [List.mem_singleton] at hctx hctx0; subst hctx; subst hctx0
          dsimp only at hseed hseed0
          injection hseed with hs1; injection hseed0 with hs2
          exact hne_seed (hs1 ▸ hs2 ▸ rfl)

theorem not_kyberMismatchOn_c2_gClean6_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S (gClean6 g) p
        ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hcompat6 : DY.Libsignal.Composed.Refinement.Compat interp r S (gClean6 g) :=
    ⟨hsetup6.1, hsetup6.2⟩
  have hent1_g : gamma interp S (gClean6 g) (randTerm ((setupTrace r0).length + 1) 32) = compKyberE1 := by
    rw [setupTrace_r0_len, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
    change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 69 = compKyberE1
    decide +kernel
  have hNe : r.alice ≠ r.bob := hp.hwf.1
  have hct_eq : oClean.ct =
      (Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x40Idx1
        r (setupTrace r0) tr1Clean (tr2Clean 64) 64 64).ct := by
    dsimp only [Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x40Idx1]
    rw [iniAliceOut_eq_rawOut hNe]; rfl
  rintro ⟨eTerm, c', s', hct, heTerm, hpct, henc', hndec'⟩
  exact not_kyberMismatchOn_x40_real (tr₁ := setupTrace r0) (tr₂ := tr1Clean) (tr₃ := tr2Clean 64)
    (cl₁ := 64) (cl₂ := 64) hf hcompat6 hent1_g
    ⟨eTerm, c', s', hct_eq.symm.trans hct, heTerm, hpct, henc', hndec'⟩

section
open DY.Libsignal.Composed.Refinement
  (concretizeAll concretizeConcat concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap
   concretizeKemPk concretizeKemRej concretizeKemSS concretizeLit concretizeRandom concretizeSign
   concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey concretizeSpqrRecvState
   concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym
   concretizeTrWire concretizeTrunc concretizeVariant concretizeVk node opaqueNode)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (composedBytes_ind)

private theorem memo_self_node {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {t : DY.Bytes} {bs : HwBytes} {sh : DY.Bytes} {kids : List DY.Bytes}
    (hrec : gamma' i S g t = node bs t sh (kids.map (gamma' i S g)))
    (hkids : ∀ k ∈ kids, ∀ y ∈ (gamma' i S g k).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes) :
    ∀ y ∈ (gamma' i S g t).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes := by
  intro y hy
  rw [hrec] at hy
  simp only [node, List.mem_cons, List.mem_flatMap, List.mem_map] at hy
  rcases hy with rfl | ⟨_, ⟨k, hk, rfl⟩, hyk⟩
  · rw [hrec]; exact ⟨rfl, rfl⟩
  · exact hkids k hk y hyk

private theorem memo_self_opaque {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {t : DY.Bytes} {bs : HwBytes} {kids : List DY.Bytes}
    (hrec : gamma' i S g t = opaqueNode bs (kids.map (gamma' i S g)))
    (hkids : ∀ k ∈ kids, ∀ y ∈ (gamma' i S g k).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes) :
    ∀ y ∈ (gamma' i S g t).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes := by
  intro y hy
  rw [hrec] at hy
  simp only [opaqueNode, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨_, ⟨k, hk, rfl⟩, hyk⟩ := hy
  exact hkids k hk y hyk

private theorem memo_entry_self (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) :
    ∀ y ∈ (gamma' i S g t).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes := by
  refine composedBytes_ind
    (P := fun u => ∀ y ∈ (gamma' i S g u).memo,
      y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; have h : gamma' i S g x.pack = concretizeRandom g x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g) x
    dsimp only [concretizeRandom] at h; split at h
    · intro y hy; rw [h] at hy; cases hy
    · exact memo_self_node (kids := []) h (fun _ hm => nomatch hm)
  · intro x; have h : gamma' i S g x.pack = concretizeLit x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq concretizeLit (concretizeAll i S g) x
    exact memo_self_node (kids := []) h (fun _ hm => nomatch hm)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeConcat x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g) x
    exact memo_self_node (kids := [x.lhs, x.rhs]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih; have h : gamma' i S g x.pack = concretizeDhPk i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.sk]) h (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact ih)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeDh i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.pk, x.sk]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeKdf i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.salt, x.ikm]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2 ih3; have h : gamma' i S g x.pack = concretizeSym i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.key, x.iv, x.msg]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> assumption)
  · intro x ih; have h : gamma' i S g x.pack = concretizeTrunc x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g) x
    exact memo_self_node (kids := [x.input]) h (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact ih)
  · intro x ih; have h : gamma' i S g x.pack = concretizeVariant i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.key]) h (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact ih)
  · intro x ih; have h : gamma' i S g x.pack = concretizeKemPk S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.sk]) h (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact ih)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeKemEncap i x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g) x
    dsimp only [concretizeKemEncap] at h; split at h
    · exact memo_self_node (kids := [x.pk, x.entropy]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
    · exact memo_self_opaque (kids := [x.pk, x.entropy]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeKemSS i S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g) x
    dsimp only [concretizeKemSS] at h; split at h
    · exact memo_self_node (kids := [x.pk, x.entropy]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
    · exact memo_self_opaque (kids := [x.pk, x.entropy]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeKemRej S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.sk, x.cipher]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih; have h : gamma' i S g x.pack = concretizeVk S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeVk S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.sk]) h (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact ih)
  · intro x ih1 ih2 ih3; have h : gamma' i S g x.pack = concretizeSign S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSign S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.sk, x.nonce, x.msg]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrInit S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.authKey, x.params]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrSendState S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.st, x.coins]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrSendKey S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.st, x.coins]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrSendMsg S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.st, x.coins]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrRecvState S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.st, x.msg]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2; have h : gamma' i S g x.pack = concretizeSpqrRecvKey S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrRecvKey S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.st, x.msg]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x ih1 ih2 ih3; have h : gamma' i S g x.pack = concretizeSpqrChainKey S x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll i S g) x
    exact memo_self_opaque (kids := [x.authKey, x.params, x.idx]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> assumption)
  · intro x ih1 ih2 ih3; have h : gamma' i S g x.pack = concretizeTrWire g x (fun z _ => gamma' i S g z) := by
      unfold gamma'; exact DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll i S g) x
    exact memo_self_node (kids := [x.senderRatchetKey, x.ciphertext, x.pqRatchet]) h (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> assumption)
end

theorem extraLeavesDisjoint_ev6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ExtraLeavesDisjoint interp r S (gClean6 g) tr6WsClean vis6WsClean
      ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) := by
  have hp := fitsPins_of_ws hf
  obtain ⟨hNew81, hProxy81, hAnchors81⟩ := ws81_covers_bundle hf hSpqr hsetup
  have hsub_new : [x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
      (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
        (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)) ⊆ newTerms81WsClean :=
    List.Subset.trans
      (List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans
          (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean (honestSaltsOf r ss6WsClean) p x81Clean
            (parse_m1Clean 64))
          (List.subset_append_right _ _)⟩)
      (bobTerms_sub_newTerms81WsClean hp hp81)
  have hNew : ListCovers (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (newCs81 ++ proxyCs81)
      (([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
          (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
            (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))).flatMap
        fun t => (gamma' interp S (gClean6 g) t).memo) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    exact listCovers_mono (List.subset_append_left newCs81 proxyCs81) hNew81 y
      (List.mem_flatMap.mpr ⟨t, hsub_new ht, hyt⟩)
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  have hProxy : ListCovers (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (newCs81 ++ proxyCs81)
      ((((vis6WsClean.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r tr6WsClean).flatMap trStateProxyRoots ++
        storedSecrets tr6WsClean ++
        plaintextTerms vis6WsClean).flatMap fun t => (gamma' interp S (gClean6 g) t).memo) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    rw [sendTerms_vis6WsClean, hst_eq, storedStates_tr6WsClean_eq, storedSecrets_tr6WsClean_eq,
        plaintextTerms_vis6WsClean] at ht
    refine listCovers_mono (List.subset_append_right newCs81 proxyCs81) hProxy81 y ?_
    refine List.mem_flatMap.mpr ⟨t, ?_, hyt⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht ⊢
    rcases ht with (((hsend | ⟨ls, hls, htp⟩) | hsec) | hpt)
    · rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m1Clean_eq_raw]; simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m2Clean_eq_raw]; simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m5WsClean_eq_raw]; simp)
    · refine Or.inr ⟨ls, ?_, htp⟩
      rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact Or.inl (Or.inr hsec)
    · rcases hpt with rfl | rfl | rfl
      · exact Or.inl (Or.inl (by rw [tr1Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr2Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr5WsClean_len]; simp))
  have hAnchors : ∀ ls ∈ storedStates r tr6WsClean,
      (gamma interp S (gClean6 g) (stateAnchorPair ls).1 ++
       gamma interp S (gClean6 g) (stateAnchorPair ls).2) ∈ anchorSfxs81 := by
    intro ls hls
    rw [hst_eq, storedStates_tr6WsClean_eq] at hls
    refine hAnchors81 ls ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢
    rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine extraLeavesDisjoint_of_bytesBool ?_ ?_ ?_ ?_ ?_ ws81Extra_cert
  · intro y hy
    obtain ⟨c, hc, hcov⟩ := hNew y hy
    refine ⟨List.mem_map.mpr ⟨c, hc, hcov.1⟩, fun hinj => ?_⟩
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hcov.1⟩
    have hai : c.ai = true := hcov.2.1 hinj
    rw [hai, Bool.true_and, Bool.not_eq_true']
    by_cases h41 : (c.shapeTag == 41 && c.bytes.length == 1) = true
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at h41
      obtain ⟨htag, hlen1⟩ := h41
      have hsh : y.2.1 = randTerm ((tr2Clean 64).length + 1) 64 := by
        have h := hcov.2.2.1 (by omega)
        rw [htag] at h
        exact h
      obtain ⟨t, _, hmy⟩ := List.mem_flatMap.mp hy
      obtain ⟨hysh, hybs⟩ := memo_entry_self interp S (gClean6 g) t y hmy
      rw [hysh] at hsh
      have hy1 : y.1 = randTerm ((tr2Clean 64).length + 1) 64 :=
        (Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S (gClean6 g) y.1 (by decide)).mp hsh
      have hlen2 : (tr2Clean 64).length = 38 := tr2Clean_len 64
      have hybs' : y.2.2 = gamma interp S (gClean6 g) y.1 := hybs
      have hbs64 : y.2.2.length = 64 := by
        rw [hybs', hy1, hlen2,
            gamma_randTerm_nz interp S (gClean6 g) (by decide),
            gClean6_σ_lt55 g (by omega)]
        change (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.coins.take 64).length = 64
        decide +kernel
      rw [← hcov.1, hlen1] at hbs64
      exact absurd hbs64 (by decide)
    · exact Bool.eq_false_iff.mpr h41
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro ls hls
    refine ⟨fun p hp y hy => ?_, hAnchors ls hls⟩
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨p, by
      simp only [List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact Or.inl (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩

theorem dhKeysDisjoint_ev6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    DhKeysDisjoint interp r S (gClean6 g) tr6WsClean vis6WsClean
      ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysWs8 := by
  have hReal := hf.1.2.2
  have hp := fitsPins_of_ws hf
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hReal hSpqr hp hsetup
    (by simp) (by simp)
  obtain ⟨hNew81, hProxy81, hAnchors81⟩ := ws81_covers_bundle hf hSpqr hsetup
  obtain ⟨hDhAll, hDhSelf, hDhEx⟩ := ws81DhCerts
  let pts := plaintextTerms vis6WsClean ++ []
  let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
    (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
  have hsub_new : [x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
      (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
        (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)) ⊆ newTerms81WsClean :=
    List.Subset.trans
      (List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans
          (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean (honestSaltsOf r ss6WsClean) p x81Clean
            (parse_m1Clean 64))
          (List.subset_append_right _ _)⟩)
      (bobTerms_sub_newTerms81WsClean hp hp81)
  have hNew : ListCovers pts shapeFn (newCs81 ++ proxyCs81)
      (([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
          (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
            (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))).flatMap
        fun t => (gamma' interp S (gClean6 g) t).memo) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    exact listCovers_mono (List.subset_append_left newCs81 proxyCs81) hNew81 y
      (List.mem_flatMap.mpr ⟨t, hsub_new ht, hyt⟩)
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  have hProxy : ListCovers pts shapeFn (newCs81 ++ proxyCs81)
      ((((vis6WsClean.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r tr6WsClean).flatMap trStateProxyRoots ++
        storedSecrets tr6WsClean ++
        plaintextTerms vis6WsClean).flatMap fun t => (gamma' interp S (gClean6 g) t).memo) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    rw [sendTerms_vis6WsClean, hst_eq, storedStates_tr6WsClean_eq, storedSecrets_tr6WsClean_eq,
        plaintextTerms_vis6WsClean] at ht
    refine listCovers_mono (List.subset_append_right newCs81 proxyCs81) hProxy81 y ?_
    refine List.mem_flatMap.mpr ⟨t, ?_, hyt⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht ⊢
    rcases ht with (((hsend | ⟨ls, hls, htp⟩) | hsec) | hpt)
    · rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m1Clean_eq_raw]; simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m2Clean_eq_raw]; simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by rw [m5WsClean_eq_raw]; simp)
    · refine Or.inr ⟨ls, ?_, htp⟩
      rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact Or.inl (Or.inr hsec)
    · rcases hpt with rfl | rfl | rfl
      · exact Or.inl (Or.inl (by rw [tr1Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr2Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr5WsClean_len]; simp))
  have hAnchors : ∀ ls ∈ storedStates r tr6WsClean,
      (gamma interp S (gClean6 g) (stateAnchorPair ls).1 ++
       gamma interp S (gClean6 g) (stateAnchorPair ls).2) ∈ anchorSfxs81 := by
    intro ls hls
    rw [hst_eq, storedStates_tr6WsClean_eq] at hls
    refine hAnchors81 ls ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢
    rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hDhCov : ∀ s ∈ dhKeysWs8,
      ∃ c ∈ dhCandsWs8, c.ai = true ∧ c.isPt = false ∧
        EntryCovered pts shapeFn c
          (DY.DiffieHellman.dhPk s,
           (gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk s)).shape,
           gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk s)) := by
    have hγ0 : gamma interp S (gClean6 g) ikASkClean = aliceIdFast := by
      rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.ikASk.1]; decide +kernel
    have hγ5 : gamma interp S (gClean6 g) ikBSkClean = bobIdFast := by
      rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.ikBSk.1]; decide +kernel
    have hγ10 : gamma interp S (gClean6 g) spkBSkClean = spkFast := by
      rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.spkBSk.1]; decide +kernel
    have hγ22 : gamma interp S (gClean6 g) (randTerm 22 32) = rng1Fast := by
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
      change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 67 = rng1Fast; decide +kernel
    have hγ24 : gamma interp S (gClean6 g) (randTerm 24 32) = rng34Fast := by
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
      change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 72 = rng34Fast; decide +kernel
    have hγ45 : gamma interp S (gClean6 g)
        Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dhsBClean = rng41Fast := by
      unfold Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dhsBClean
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
      change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 127 = rng41Fast; decide +kernel
    have hγ55 : gamma interp S (gClean6 g) (randTerm 55 32) = rng44Fast := by
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55]
    have hγ57 : gamma interp S (gClean6 g) (randTerm 57 32) = rng77Fast := by
      rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57]
    intro s hs
    simp only [dhKeysWs8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨{ shapeTag := 5, ai := true, isPt := false, bytes := ikAPkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => rfl, fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ0]; decide +kernel), hγ0, ikAPkCert_eq]
    · refine ⟨{ shapeTag := 6, ai := true, isPt := false, bytes := ikBPkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => rfl, fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ5]; decide +kernel), hγ5, ikBPkCert_eq]
    · refine ⟨{ shapeTag := 7, ai := true, isPt := false, bytes := spkBPkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => rfl, fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ10]; decide +kernel), hγ10, spkBPkCert_eq]
    · refine ⟨{ shapeTag := 11, ai := true, isPt := false, bytes := ek1PkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [setupTrace_r0_len]; rfl,
        fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ22]; decide +kernel), hγ22, ek1PkCert_eq]
    · refine ⟨{ shapeTag := 22, ai := true, isPt := false, bytes := dhs1PkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [setupTrace_r0_len]; rfl,
        fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ24]; decide +kernel), hγ24, dhs1PkCert_eq]
    · refine ⟨{ shapeTag := 63, ai := true, isPt := false, bytes := dhsBobPkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [tr3Clean_len]; rfl,
        fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ45]; decide +kernel), hγ45, dhsBobPkCert_eq]
    · refine ⟨{ shapeTag := 69, ai := true, isPt := false, bytes := ek2PkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [tr4Clean_len]; rfl,
        fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ55]; decide +kernel), hγ55, ek2PkCert_eq]
    · refine ⟨{ shapeTag := 80, ai := true, isPt := false, bytes := dhs2PkCert },
        by unfold dhCandsWs8; simp, rfl, rfl, ?_, fun _ => rfl,
        fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [tr4Clean_len]; rfl,
        fun h => Bool.noConfusion h⟩
      rw [gamma_dhPk_real S (gClean6 g) hReal (by rw [hγ57]; decide +kernel), hγ57, dhs2PkCert_eq]
  have hDisj : ∀ c ∈ dhCandsWs8, c.ai = true →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 c.bytes) ∧
      (∀ sfx ∈ anchorSfxs81, ¬ List.IsSuffix sfx c.bytes) ∧
      c.bytes.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc hai
    have hb' := hDhEx
    unfold shiftExtraLeavesDisjointBool at hb'
    simp only [Bool.and_eq_true] at hb'
    have h1 := List.all_eq_true.mp hb'.2 c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun sfx hsfx hsub => ?_,
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 sfx hsfx
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
  have hShapeEq : ∀ {c₁ c₂ : CandEntry} {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes},
      c₁.ai = true → c₁.isPt = false →
      EntryCovered pts shapeFn c₁ x₁ → EntryCovered pts shapeFn c₂ x₂ →
      x₁.2.2 = x₂.2.2 → candPairSafe c₁ c₂ = true → x₁.2.1 = x₂.2.1 := by
    intro c₁ c₂ x₁ x₂ hai₁ hnpt₁ hc₁ hc₂ hbytes hsafe
    unfold candPairSafe at hsafe
    simp only [hai₁, hnpt₁, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.beq_eq,
      decide_eq_true_eq] at hsafe
    rcases hsafe with hne | ⟨hnz, htag⟩
    · exact absurd (hc₁.1.trans (hbytes.trans hc₂.1.symm)) hne
    · exact (hc₁.2.2.1 hnz).trans (htag ▸ (hc₂.2.2.1 (htag ▸ hnz)).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s hs
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsend], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
      · rcases serialize_localTR_memo interp S (gClean6 g) ls hmy with ⟨q, hq, hmq⟩ | ⟨_, hsfx⟩
        · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨q, by
            simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hq⟩)), hmq⟩)
          exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
        · have hno := (hDisj c₁ hc₁ hai₁).2.1 _ (hAnchors ls hls)
          rw [hcov₁.1, hbytes] at hno
          exact absurd hsfx hno
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsec], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
    · obtain ⟨c₂, hc₂, hcov₂⟩ := hNew y hy_new
      exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s₁ hs₁
    obtain ⟨c₂, hc₂, _, _, hcov₂⟩ := hDhCov s₂ hs₂
    exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhSelf c₁ hc₁ c₂ hc₂)
  · intro s hs
    obtain ⟨c₁, hc₁, hai₁, _, hcov₁⟩ := hDhCov s hs
    obtain ⟨h1, h2, h3, h4⟩ := hDisj c₁ hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4
    exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-! ## 7. Structural `ShiftTermOk` & `DhFlipKeysOk (· ∈ dhKeysWs8)` for Call 6 -/

private def newTerms81Pure : List DY.Bytes :=
  let salt₁ := DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let salt₅ := DY.Spqr.spqrChainKey o2WsPure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let wire₁ := msg1Pure.wire
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs
  let c81Ck := (kdfRk o2WsPure.keys.rk dh_s1).2
  let c81'Ck := (kdfCk c81Ck).1
  let seed₈₁ := (kdfCk c81Ck).2
  let mkZ := trMsgKeys DY.Spqr.zeroKey seed₈₁
  let mkS1 := trMsgKeys salt₁ seed₈₁
  let mkS2 := trMsgKeys salt2Pure seed₈₁
  let mkS5 := trMsgKeys salt₅ seed₈₁
  [o2WsPure.ek, o2WsPure.ct, m1Pure] ++
  ([o2WsPure.keys.rk, o2WsPure.keys.ck, o2WsPure.keys.pqr, c81Ck, c81'Ck, randTerm 31 32] ++
   [mkZ.cipherKey, mkZ.macKey, mkZ.iv, computeMac mkZ.macKey stA0Pure.myIk stA0Pure.peerIk wire₁] ++
   [mkS1.cipherKey, mkS1.macKey, mkS1.iv, computeMac mkS1.macKey stA0Pure.myIk stA0Pure.peerIk wire₁] ++
   [mkS2.cipherKey, mkS2.macKey, mkS2.iv, computeMac mkS2.macKey stA0Pure.myIk stA0Pure.peerIk wire₁] ++
   [mkS5.cipherKey, mkS5.macKey, mkS5.iv, computeMac mkS5.macKey stA0Pure.myIk stA0Pure.peerIk wire₁])

private theorem newTerms81WsClean_eq_pure : newTerms81WsClean = newTerms81Pure := by
  have hw1 : rawEncWire tr1Clean stA0Clean 64 = msg1Pure.wire := by
    rw [← msg1_eq_pure]; unfold rawEncWire msg1Clean
      Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig salt1Clean coins1Clean
    rw [tr1Clean_len]
  unfold newTerms81WsClean newTerms81Pure
  dsimp only
  rw [← m1Clean_eq_raw, m1_eq_pure, hw1, o1_eq_pure, stA0_eq_pure, o2WsClean_eq_pure,
      salt2_eq_pure, tr1Clean_len]

private theorem dhFlipKeysOk_createChain_dhPk_ws {P : DY.Bytes → Prop} {rk a b : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b)
    (ha_in : P a) (hb_in : P b) :
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).2 := by
  have hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk ha hb ha_in hb_in)
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem shiftTermOk_ws6_bundle :
    ShiftTermOk o1Pure.ek ∧ ShiftTermOk o1Pure.ct ∧
    ShiftTermOk o1Pure.keys.pqr ∧
    ShiftTermOk stA0Pure.myIk ∧ ShiftTermOk stA0Pure.peerIk ∧
    ShiftTermOk msg1Pure.wire ∧ ShiftTermOk m1Pure ∧
    ShiftTermOk salt2Pure ∧ ShiftTermOk m2Pure ∧
    ShiftTermOk o2WsPure.ek ∧ ShiftTermOk o2WsPure.ct ∧
    ShiftTermOk o2WsPure.keys.rk ∧ ShiftTermOk o2WsPure.keys.ck ∧ ShiftTermOk o2WsPure.keys.pqr ∧
    ShiftTermOk stA2WsPure.myIk ∧ ShiftTermOk stA2WsPure.peerIk ∧
    ShiftTermOk stA2WsPure.rk ∧ ShiftTermOk stA2WsPure.dhs ∧ ShiftTermOk stA2WsPure.cks ∧
    ShiftTermOk stA2'WsPure.cks ∧ ShiftTermOk stA2WsPure.sid ∧
    ShiftTermOk stA2WsPure.spqr ∧ ShiftTermOk stA2'WsPure.spqr ∧
    ShiftTermOk o2WsPure.spk ∧ ShiftTermOk m5WsPure := by
  have h0 : ShiftTermOk ikASkClean := shiftTermOk_randTerm_of_ok (by decide)
  have h5 : ShiftTermOk ikBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have h10 : ShiftTermOk spkBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have h22 : ShiftTermOk (randTerm 22 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h23 : ShiftTermOk (randTerm 23 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h24 : ShiftTermOk (randTerm 24 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h31 : ShiftTermOk (randTerm 31 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h32 : ShiftTermOk (randTerm 32 64) := shiftTermOk_randTerm_of_ok (by decide)
  have h38 : ShiftTermOk (randTerm 38 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h39 : ShiftTermOk (randTerm 39 64) := shiftTermOk_randTerm_of_ok (by decide)
  have h55 : ShiftTermOk (randTerm 55 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h56 : ShiftTermOk (randTerm 56 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h57 : ShiftTermOk (randTerm 57 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h64 : ShiftTermOk (randTerm 64 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h65 : ShiftTermOk (randTerm 65 64) := shiftTermOk_randTerm_of_ok (by decide)
  have hpqpk : ShiftTermOk pqpkBClean := shiftTermOk_kemPk_16
  have hspkPk : ShiftTermOk spkBPkClean := shiftTermOk_dhPk h10
  have hikBPk : ShiftTermOk ikBPkClean := shiftTermOk_dhPk h5
  have hmyIk : ShiftTermOk stA0Pure.myIk := shiftTermOk_serializedIk (shiftTermOk_dhPk h0)
  have hpeerIk : ShiftTermOk stA0Pure.peerIk := shiftTermOk_serializedIk hikBPk
  -- Session 1
  have hdh1 := shiftTermOk_agree_of_transparent hspkPk h0
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 0 32).mpr (by decide))
  have hdh2_1 := shiftTermOk_agree_of_transparent hikBPk h22
    (transparent_dhPk.mpr ((transparent_randTerm 5 32).mpr (by decide)))
    ((transparent_randTerm 22 32).mpr (by decide))
  have hdh3_1 := shiftTermOk_agree_of_transparent hspkPk h22
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 22 32).mpr (by decide))
  have hct1 := shiftTermOk_kemEncap hpqpk h23
  have hss1 := shiftTermOk_kemSS hpqpk h23
  have ⟨hrk1, _, hpqr1⟩ := shiftTermOk_pqxdhKdf (shiftTermOk_pqxdhIkm (d4 := none) hdh1 hdh2_1 hdh3_1 (fun _ h => by cases h) hss1)
  have ⟨_, hcks0⟩ := shiftTermOk_createChain_of_transparent hrk1 hspkPk h24
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 24 32).mpr (by decide))
  have ⟨hcks1, hseed1⟩ := shiftTermOk_kdfCk hcks0
  have ⟨_, hseed2⟩ := shiftTermOk_kdfCk hcks1
  have hspqr0 : ShiftTermOk stA0Pure.spqr := shiftTermOk_spqrInit hpqr1 (shiftTermOk_lit _)
  have ⟨hspqr1, hsalt1, hpqm1⟩ := shiftTermOk_spqrSend hspqr0 h32
  have ⟨_, hsalt2, hpqm2⟩ := shiftTermOk_spqrSend hspqr1 h39
  have ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := shiftTermOk_trMsgKeys hsalt1 hseed1
  have ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := shiftTermOk_trMsgKeys hsalt2 hseed2
  have hwire1 : ShiftTermOk msg1Pure.wire :=
    shiftTermOk_trHonestWireMsg 0 0 (shiftTermOk_dhPk h24) (shiftTermOk_sym hmk1_ck hmk1_iv h31) hpqm1
  have hm1 : ShiftTermOk m1Pure :=
    shiftTermOk_concat hwire1 (shiftTermOk_computeMac hmk1_mk hmyIk hpeerIk hwire1)
  have hwire2 : ShiftTermOk msg2Pure.wire :=
    shiftTermOk_trHonestWireMsg 1 0 (shiftTermOk_dhPk h24) (shiftTermOk_sym hmk2_ck hmk2_iv h38) hpqm2
  have hm2 : ShiftTermOk m2Pure :=
    shiftTermOk_concat hwire2 (shiftTermOk_computeMac hmk2_mk hmyIk hpeerIk hwire2)
  -- Session 2
  have hdh2_2 := shiftTermOk_agree_of_transparent hikBPk h55
    (transparent_dhPk.mpr ((transparent_randTerm 5 32).mpr (by decide)))
    ((transparent_randTerm 55 32).mpr (by decide))
  have hdh3_2 := shiftTermOk_agree_of_transparent hspkPk h55
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 55 32).mpr (by decide))
  have hct2 := shiftTermOk_kemEncap hpqpk h56
  have hss2 := shiftTermOk_kemSS hpqpk h56
  have ⟨hrk2, hck2, hpqr2⟩ := shiftTermOk_pqxdhKdf (shiftTermOk_pqxdhIkm (d4 := none) hdh1 hdh2_2 hdh3_2 (fun _ h => by cases h) hss2)
  have ⟨hst2Rk, hst2Cks⟩ := shiftTermOk_createChain_of_transparent hrk2 hspkPk h57
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 57 32).mpr (by decide))
  have ⟨hst2'Cks, hseed5⟩ := shiftTermOk_kdfCk hst2Cks
  have hsid2 : ShiftTermOk stA2WsPure.sid := shiftTermOk_concat (shiftTermOk_dhPk h57) hrk2
  have hspqr0_2 : ShiftTermOk stA2WsPure.spqr := shiftTermOk_spqrInit hpqr2 (shiftTermOk_lit _)
  have ⟨hspqr1_2, hsalt5, hpqm5⟩ := shiftTermOk_spqrSend hspqr0_2 h65
  have ⟨hmk5_ck, hmk5_mk, hmk5_iv⟩ := shiftTermOk_trMsgKeys hsalt5 hseed5
  have hwire5 : ShiftTermOk (Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA2WsPure (randTerm 65 64) salt5WsPure (randTerm 64 32)).wire :=
    shiftTermOk_trHonestWireMsg 0 0 (shiftTermOk_dhPk h57) (shiftTermOk_sym hmk5_ck hmk5_iv h64) hpqm5
  have hm5 : ShiftTermOk m5WsPure :=
    shiftTermOk_concat hwire5 (shiftTermOk_computeMac hmk5_mk hmyIk hpeerIk hwire5)
  exact ⟨shiftTermOk_dhPk h22, hct1, hpqr1, hmyIk, hpeerIk, hwire1, hm1, hsalt2, hm2,
         shiftTermOk_dhPk h55, hct2, hrk2, hck2, hpqr2, hmyIk, hpeerIk, hst2Rk, h57, hst2Cks,
         hst2'Cks, hsid2, hspqr0_2, hspqr1_2, hspkPk, hm5⟩

private theorem dhFlipKeysOk_ws6_bundle :
    DhFlipKeysOk (· ∈ dhKeysWs8) o1Pure.ek ∧ DhFlipKeysOk (· ∈ dhKeysWs8) o1Pure.ct ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) o1Pure.keys.pqr ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA0Pure.myIk ∧ DhFlipKeysOk (· ∈ dhKeysWs8) stA0Pure.peerIk ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) msg1Pure.wire ∧ DhFlipKeysOk (· ∈ dhKeysWs8) m1Pure ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) salt2Pure ∧ DhFlipKeysOk (· ∈ dhKeysWs8) m2Pure ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.ek ∧ DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.ct ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.keys.rk ∧ DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.keys.ck ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.keys.pqr ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.myIk ∧ DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.peerIk ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.rk ∧ DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.dhs ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.cks ∧ DhFlipKeysOk (· ∈ dhKeysWs8) stA2'WsPure.cks ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.sid ∧ DhFlipKeysOk (· ∈ dhKeysWs8) stA2WsPure.spqr ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) stA2'WsPure.spqr ∧ DhFlipKeysOk (· ∈ dhKeysWs8) o2WsPure.spk ∧
    DhFlipKeysOk (· ∈ dhKeysWs8) m5WsPure := by
  let P := (· ∈ dhKeysWs8)
  have h0 : DhFlipKeysOk P ikASkClean := dhFlipKeysOk_randTerm P 0 32
  have h5 : DhFlipKeysOk P ikBSkClean := dhFlipKeysOk_randTerm P 5 32
  have h10 : DhFlipKeysOk P spkBSkClean := dhFlipKeysOk_randTerm P 10 32
  have h22 : DhFlipKeysOk P (randTerm 22 32) := dhFlipKeysOk_randTerm P 22 32
  have h23 : DhFlipKeysOk P (randTerm 23 32) := dhFlipKeysOk_randTerm P 23 32
  have h24 : DhFlipKeysOk P (randTerm 24 32) := dhFlipKeysOk_randTerm P 24 32
  have h31 : DhFlipKeysOk P (randTerm 31 32) := dhFlipKeysOk_randTerm P 31 32
  have h32 : DhFlipKeysOk P (randTerm 32 64) := dhFlipKeysOk_randTerm P 32 64
  have h38 : DhFlipKeysOk P (randTerm 38 32) := dhFlipKeysOk_randTerm P 38 32
  have h39 : DhFlipKeysOk P (randTerm 39 64) := dhFlipKeysOk_randTerm P 39 64
  have h55 : DhFlipKeysOk P (randTerm 55 32) := dhFlipKeysOk_randTerm P 55 32
  have h56 : DhFlipKeysOk P (randTerm 56 32) := dhFlipKeysOk_randTerm P 56 32
  have h57 : DhFlipKeysOk P (randTerm 57 32) := dhFlipKeysOk_randTerm P 57 32
  have h64 : DhFlipKeysOk P (randTerm 64 32) := dhFlipKeysOk_randTerm P 64 32
  have h65 : DhFlipKeysOk P (randTerm 65 64) := dhFlipKeysOk_randTerm P 65 64
  have hpqpk : DhFlipKeysOk P pqpkBClean := dhFlipKeysOk_kemPk.mpr (dhFlipKeysOk_randTerm P 16 64)
  have hin0 : P ikASkClean := by simp [P, dhKeysWs8]
  have hin5 : P ikBSkClean := by simp [P, dhKeysWs8]
  have hin10 : P spkBSkClean := by simp [P, dhKeysWs8]
  have hin22 : P (randTerm 22 32) := by simp [P, dhKeysWs8]
  have hin24 : P (randTerm 24 32) := by simp [P, dhKeysWs8]
  have hin55 : P (randTerm 55 32) := by simp [P, dhKeysWs8]
  have hin57 : P (randTerm 57 32) := by simp [P, dhKeysWs8]
  have hspkPk : DhFlipKeysOk P spkBPkClean := dhFlipKeysOk_dhPk.mpr h10
  have hmyIk : DhFlipKeysOk P stA0Pure.myIk := dhFlipKeysOk_serializedIk (dhFlipKeysOk_dhPk.mpr h0)
  have hpeerIk : DhFlipKeysOk P stA0Pure.peerIk := dhFlipKeysOk_serializedIk (dhFlipKeysOk_dhPk.mpr h5)
  -- Session 1
  have hdh1 := dhFlipKeysOk_agree_dhPk h10 h0 hin10 hin0
  have hdh2_1 := dhFlipKeysOk_agree_dhPk h5 h22 hin5 hin22
  have hdh3_1 := dhFlipKeysOk_agree_dhPk h10 h22 hin10 hin22
  have hct1 : DhFlipKeysOk P o1Pure.ct :=
    (dhFlipKeysOk_kemEncap (x := { pk := pqpkBClean, entropy := randTerm 23 32 })).mpr ⟨hpqpk, h23⟩
  have hss1 : DhFlipKeysOk P (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 :=
    (dhFlipKeysOk_kemSS (x := { pk := pqpkBClean, entropy := randTerm 23 32 })).mpr ⟨hpqpk, h23⟩
  have ⟨hrk1, _, hpqr1⟩ := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none) hdh1 hdh2_1 hdh3_1 (fun _ h => by cases h) hss1)
  have ⟨_, hcks0⟩ := dhFlipKeysOk_createChain_dhPk_ws hrk1 h10 h24 hin10 hin24
  have ⟨hcks1, hseed1⟩ := dhFlipKeysOk_kdfCk hcks0
  have ⟨_, hseed2⟩ := dhFlipKeysOk_kdfCk hcks1
  have hspqr0 : DhFlipKeysOk P stA0Pure.spqr :=
    (dhFlipKeysOk_spqrInit (x := { authKey := o1Pure.keys.pqr, params := spqrA2B })).mpr ⟨hpqr1, dhFlipKeysOk_lit P _⟩
  have ⟨hspqr1, hsalt1, hpqm1⟩ := dhFlipKeysOk_spqrSend hspqr0 h32
  have ⟨_, hsalt2, hpqm2⟩ := dhFlipKeysOk_spqrSend hspqr1 h39
  have ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := dhFlipKeysOk_trMsgKeys hsalt1 hseed1
  have ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := dhFlipKeysOk_trMsgKeys hsalt2 hseed2
  have hwire1 : DhFlipKeysOk P msg1Pure.wire :=
    dhFlipKeysOk_trHonestWireMsg 0 0 (dhFlipKeysOk_dhPk.mpr h24) (dhFlipKeysOk_sym.mpr ⟨hmk1_ck, hmk1_iv, h31⟩) hpqm1
  have hm1 : DhFlipKeysOk P m1Pure :=
    dhFlipKeysOk_concat.mpr ⟨hwire1, dhFlipKeysOk_computeMac hmk1_mk hmyIk hpeerIk hwire1⟩
  have hwire2 : DhFlipKeysOk P msg2Pure.wire :=
    dhFlipKeysOk_trHonestWireMsg 1 0 (dhFlipKeysOk_dhPk.mpr h24) (dhFlipKeysOk_sym.mpr ⟨hmk2_ck, hmk2_iv, h38⟩) hpqm2
  have hm2 : DhFlipKeysOk P m2Pure :=
    dhFlipKeysOk_concat.mpr ⟨hwire2, dhFlipKeysOk_computeMac hmk2_mk hmyIk hpeerIk hwire2⟩
  -- Session 2
  have hdh2_2 := dhFlipKeysOk_agree_dhPk h5 h55 hin5 hin55
  have hdh3_2 := dhFlipKeysOk_agree_dhPk h10 h55 hin10 hin55
  have hct2 : DhFlipKeysOk P o2WsPure.ct :=
    (dhFlipKeysOk_kemEncap (x := { pk := pqpkBClean, entropy := randTerm 56 32 })).mpr ⟨hpqpk, h56⟩
  have hss2 : DhFlipKeysOk P (DY.PQKem.kemEncap pqpkBClean (randTerm 56 32)).2 :=
    (dhFlipKeysOk_kemSS (x := { pk := pqpkBClean, entropy := randTerm 56 32 })).mpr ⟨hpqpk, h56⟩
  have ⟨hrk2, hck2, hpqr2⟩ := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none) hdh1 hdh2_2 hdh3_2 (fun _ h => by cases h) hss2)
  have ⟨hst2Rk, hst2Cks⟩ := dhFlipKeysOk_createChain_dhPk_ws hrk2 h10 h57 hin10 hin57
  have ⟨hst2'Cks, hseed5⟩ := dhFlipKeysOk_kdfCk hst2Cks
  have hsid2 : DhFlipKeysOk P stA2WsPure.sid := dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_dhPk.mpr h57, hrk2⟩
  have hspqr0_2 : DhFlipKeysOk P stA2WsPure.spqr :=
    (dhFlipKeysOk_spqrInit (x := { authKey := o2WsPure.keys.pqr, params := spqrA2B })).mpr ⟨hpqr2, dhFlipKeysOk_lit P _⟩
  have ⟨hspqr1_2, hsalt5, hpqm5⟩ := dhFlipKeysOk_spqrSend hspqr0_2 h65
  have ⟨hmk5_ck, hmk5_mk, hmk5_iv⟩ := dhFlipKeysOk_trMsgKeys hsalt5 hseed5
  have hwire5 : DhFlipKeysOk P (Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA2WsPure (randTerm 65 64) salt5WsPure (randTerm 64 32)).wire :=
    dhFlipKeysOk_trHonestWireMsg 0 0 (dhFlipKeysOk_dhPk.mpr h57) (dhFlipKeysOk_sym.mpr ⟨hmk5_ck, hmk5_iv, h64⟩) hpqm5
  have hm5 : DhFlipKeysOk P m5WsPure :=
    dhFlipKeysOk_concat.mpr ⟨hwire5, dhFlipKeysOk_computeMac hmk5_mk hmyIk hpeerIk hwire5⟩
  exact ⟨dhFlipKeysOk_dhPk.mpr h22, hct1, hpqr1, hmyIk, hpeerIk, hwire1, hm1, hsalt2, hm2,
         dhFlipKeysOk_dhPk.mpr h55, hct2, hrk2, hck2, hpqr2, hmyIk, hpeerIk, hst2Rk, h57, hst2Cks,
         hst2'Cks, hsid2, hspqr0_2, hspqr1_2, hspkPk, hm5⟩

theorem shiftTermOk_newTerms_ws6 {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ∀ u ∈ ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))),
      ShiftTermOk u := by
  have ⟨_, _, hpqr1, hmyIk, hpeerIk, hwire1, hm1, hsalt2, _, hek2, hct2, hrk2, hck2, hpqr2, _⟩ :=
    shiftTermOk_ws6_bundle
  have h10 : ShiftTermOk (randTerm 10 32) := shiftTermOk_randTerm_of_ok (by decide)
  have h24 : ShiftTermOk (randTerm 24 32) := shiftTermOk_randTerm_of_ok (by decide)
  have ⟨_, hc81Ck⟩ := shiftTermOk_createChain_of_transparent hrk2 (shiftTermOk_dhPk h10) h24
    (transparent_dhPk.mpr ((transparent_randTerm 10 32).mpr (by decide)))
    ((transparent_randTerm 24 32).mpr (by decide))
  have ⟨hc81'Ck, hseed81⟩ := shiftTermOk_kdfCk hc81Ck
  have hsalt1 : ShiftTermOk (DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    shiftTermOk_spqrChainKey hpqr1 (shiftTermOk_lit _) (shiftTermOk_lit _)
  have hsalt5 : ShiftTermOk (DY.Spqr.spqrChainKey o2WsPure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    shiftTermOk_spqrChainKey hpqr2 (shiftTermOk_lit _) (shiftTermOk_lit _)
  have mk4 : ∀ {s : DY.Bytes}, ShiftTermOk s →
      ShiftTermOk (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).cipherKey ∧
      ShiftTermOk (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).macKey ∧
      ShiftTermOk (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).iv ∧
      ShiftTermOk (computeMac (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).macKey
        stA0Pure.myIk stA0Pure.peerIk msg1Pure.wire) := fun hs =>
    let ⟨a, b, c⟩ := shiftTermOk_trMsgKeys hs hseed81
    ⟨a, b, c, shiftTermOk_computeMac b hmyIk hpeerIk hwire1⟩
  have hz := mk4 (s := DY.Spqr.zeroKey) (shiftTermOk_lit _)
  have hs1 := mk4 hsalt1
  have hs2 := mk4 hsalt2
  have hs5 := mk4 hsalt5
  intro u hu
  have hu' : u ∈ newTerms81WsClean :=
    bobTerms_sub_newTerms81WsClean hp hp81
      ((List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans
          (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean (honestSaltsOf r ss6WsClean) p x81Clean
            (parse_m1Clean 64))
          (List.subset_append_right _ _)⟩) hu)
  rw [newTerms81WsClean_eq_pure] at hu'
  unfold newTerms81Pure at hu'
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact hek2
  · exact hct2
  · exact hm1
  · exact hrk2
  · exact hck2
  · exact hpqr2
  · exact hc81Ck
  · exact hc81'Ck
  · exact shiftTermOk_randTerm_of_ok (by decide)
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2.1
  · exact hz.2.2.2
  · exact hs1.1
  · exact hs1.2.1
  · exact hs1.2.2.1
  · exact hs1.2.2.2
  · exact hs2.1
  · exact hs2.2.1
  · exact hs2.2.2.1
  · exact hs2.2.2.2
  · exact hs5.1
  · exact hs5.2.1
  · exact hs5.2.2.1
  · exact hs5.2.2.2

theorem dhFlipKeysOk_newTerms_ws6 {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ∀ u ∈ ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))),
      DhFlipKeysOk (· ∈ dhKeysWs8) u := by
  have ⟨_, _, hpqr1, hmyIk, hpeerIk, hwire1, hm1, hsalt2, _, hek2, hct2, hrk2, hck2, hpqr2, _⟩ :=
    dhFlipKeysOk_ws6_bundle
  have ⟨_, hc81Ck⟩ := dhFlipKeysOk_createChain_dhPk_ws hrk2
    (dhFlipKeysOk_randTerm _ 10 32) (dhFlipKeysOk_randTerm _ 24 32)
    (by simp [dhKeysWs8]) (by simp [dhKeysWs8])
  have ⟨hc81'Ck, hseed81⟩ := dhFlipKeysOk_kdfCk hc81Ck
  have hsalt1 : DhFlipKeysOk (· ∈ dhKeysWs8)
      (DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    dhFlipKeysOk_spqrChainKey.mpr ⟨hpqr1, dhFlipKeysOk_lit _ _, dhFlipKeysOk_lit _ _⟩
  have hsalt5 : DhFlipKeysOk (· ∈ dhKeysWs8)
      (DY.Spqr.spqrChainKey o2WsPure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    dhFlipKeysOk_spqrChainKey.mpr ⟨hpqr2, dhFlipKeysOk_lit _ _, dhFlipKeysOk_lit _ _⟩
  have mk4 : ∀ {s : DY.Bytes}, DhFlipKeysOk (· ∈ dhKeysWs8) s →
      DhFlipKeysOk (· ∈ dhKeysWs8) (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).cipherKey ∧
      DhFlipKeysOk (· ∈ dhKeysWs8) (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).macKey ∧
      DhFlipKeysOk (· ∈ dhKeysWs8) (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).iv ∧
      DhFlipKeysOk (· ∈ dhKeysWs8) (computeMac (trMsgKeys s (kdfCk (kdfRk o2WsPure.keys.rk
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs)).2).2).macKey
        stA0Pure.myIk stA0Pure.peerIk msg1Pure.wire) := fun hs =>
    let ⟨a, b, c⟩ := dhFlipKeysOk_trMsgKeys hs hseed81
    ⟨a, b, c, dhFlipKeysOk_computeMac b hmyIk hpeerIk hwire1⟩
  have hz := mk4 (s := DY.Spqr.zeroKey) (dhFlipKeysOk_lit _ _)
  have hs1 := mk4 hsalt1
  have hs2 := mk4 hsalt2
  have hs5 := mk4 hsalt5
  intro u hu
  have hu' : u ∈ newTerms81WsClean :=
    bobTerms_sub_newTerms81WsClean hp hp81
      ((List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans
          (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean (honestSaltsOf r ss6WsClean) p x81Clean
            (parse_m1Clean 64))
          (List.subset_append_right _ _)⟩) hu)
  rw [newTerms81WsClean_eq_pure] at hu'
  unfold newTerms81Pure at hu'
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact hek2
  · exact hct2
  · exact hm1
  · exact hrk2
  · exact hck2
  · exact hpqr2
  · exact hc81Ck
  · exact hc81'Ck
  · exact dhFlipKeysOk_randTerm _ 31 32
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2.1
  · exact hz.2.2.2
  · exact hs1.1
  · exact hs1.2.1
  · exact hs1.2.2.1
  · exact hs1.2.2.2
  · exact hs2.1
  · exact hs2.2.1
  · exact hs2.2.2.1
  · exact hs2.2.2.2
  · exact hs5.1
  · exact hs5.2.1
  · exact hs5.2.2.1
  · exact hs5.2.2.2

theorem shiftTermOk_x81Clean :
    ShiftTermOk x81Clean.ek ∧ ShiftTermOk x81Clean.ct ∧ ShiftTermOk x81Clean.msg := by
  have ⟨_, _, _, _, _, _, hm1, _, _, hek2, hct2, _⟩ := shiftTermOk_ws6_bundle
  dsimp only [x81Clean]; rw [o2WsClean_eq_pure, m1_eq_pure]
  exact ⟨hek2, hct2, hm1⟩

theorem shiftTermOk_sends_ws6 :
    ∀ u ∈ (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u := by
  have ⟨hek1, hct1, _, _, _, _, hm1, _, hm2, hek2, hct2, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩ :=
    shiftTermOk_ws6_bundle
  rw [sendTerms_vis6WsClean, o1_eq_pure, m1_eq_pure, m2_eq_pure, o2WsClean_eq_pure, m5WsClean_eq_pure]
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hek1
  · exact hct1
  · exact hm1
  · exact hek1
  · exact hct1
  · exact hm2
  · exact hek2
  · exact hct2
  · exact hm5

theorem dhFlipKeysOk_sends_ws6 :
    ∀ u ∈ (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeysWs8) u := by
  have ⟨hek1, hct1, _, _, _, _, hm1, _, hm2, hek2, hct2, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩ :=
    dhFlipKeysOk_ws6_bundle
  rw [sendTerms_vis6WsClean, o1_eq_pure, m1_eq_pure, m2_eq_pure, o2WsClean_eq_pure, m5WsClean_eq_pure]
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hek1
  · exact hct1
  · exact hm1
  · exact hek1
  · exact hct1
  · exact hm2
  · exact hek2
  · exact hct2
  · exact hm5

theorem shiftTermOk_pts_ws6 :
    ∀ u ∈ plaintextTerms vis6WsClean, ShiftTermOk u := by
  rw [plaintextTerms_vis6WsClean]
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> exact shiftTermOk_randTerm_of_ok (by decide)

theorem dhFlipKeysOk_pts_ws6 :
    ∀ u ∈ plaintextTerms vis6WsClean, DhFlipKeysOk (· ∈ dhKeysWs8) u := by
  rw [plaintextTerms_vis6WsClean]
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> exact dhFlipKeysOk_randTerm _ _ _

theorem shiftTermOk_storedStates_ws6 {r : ProtocolSetup} (hp : FitsPins r) :
    ∀ ls ∈ storedStates r tr6WsClean, ∀ t ∈ trStateProxyRoots ls, ShiftTermOk t := by
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  rw [hst_eq, storedStates_tr6WsClean_eq]
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hck2, _, hmyIk, hpeerIk, hrk, hdhs, hcks, hcks',
        hsid, hspqr, hspqr', hspk, _⟩ := shiftTermOk_ws6_bundle
  intro ls hls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shiftTermOk_proxyRoots_all (Or.inl rfl)
  · exact shiftTermOk_proxyRoots_all (Or.inr (Or.inl rfl))
  · exact shiftTermOk_proxyRoots_all (Or.inr (Or.inr (Or.inl rfl)))
  · exact shiftTermOk_proxyRoots_all (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rw [stA2WsClean_eq_pure]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhs hcks hsid hspqr fun c hc => ?_
    rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩
  · rw [stA2'WsClean_eq_pure]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhs hcks' hsid hspqr' fun c hc => ?_
    rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩

theorem dhFlipKeysOk_storedStates_ws6 {r : ProtocolSetup} (hp : FitsPins r) :
    ∀ ls ∈ storedStates r tr6WsClean, ∀ t ∈ trStateProxyRoots ls,
      DhFlipKeysOk (· ∈ dhKeysWs8) t := by
  have hsub68 : ∀ x, x ∈ dhKeysSkr6 → x ∈ dhKeysWs8 := by
    intro x hx
    simp only [dhKeysSkr6, Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper.dhKeysSkr5,
      dhKeysWs8, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  rw [hst_eq, storedStates_tr6WsClean_eq]
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hck2, _, hmyIk, hpeerIk, hrk, hdhs, hcks, hcks',
        hsid, hspqr, hspqr', hspk, _⟩ := dhFlipKeysOk_ws6_bundle
  intro ls hls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun t ht => dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inl rfl) t ht)
  · exact fun t ht => dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inl rfl)) t ht)
  · exact fun t ht => dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inr (Or.inl rfl))) t ht)
  · exact fun t ht => dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) t ht)
  · rw [stA2WsClean_eq_pure]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhs hcks hsid hspqr fun c hc => ?_
    rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩
  · rw [stA2'WsClean_eq_pure]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhs hcks' hsid hspqr' fun c hc => ?_
    rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩

end Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper
