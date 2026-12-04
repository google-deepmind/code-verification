/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.Rep
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Real-Primitive + Real-SPQR Receive Collision Absence (`RealRecvNoCollision.lean`)

Proves `not_nextEventCollides_recv_real` across all splits `rcprTrace = evs₁ ++ .run ev :: evs₂`
with `ev.cmd = .recv peer` under `CliSetupMatchesRealPinned rcprSetup (interp, W) r` and
`SpqrEval.RealSpqrSemantics S` (`RealSpqrMatch S`):
1. Scoped `¬ KyberMismatchOn` on `o1.ct` (`not_kyberMismatchOn_o1_real`) and `¬ ReadCollisionCli`
   on `ssClean cls₀ 2` and `ssClean cls₀ 4`.
2. Clean prefix explanation `explains_ssClean_le5_real` (`k ≤ 5`) and 1-step acceptance
   `accepts_ssClean_4_real` on `(gClean r cls₀, ssClean cls₀ k, visClean r cls₀ k)`.
3. Memoization and MAC-forgery refutations at Call 2 (`not_bobStartCollides_real`) and Call 4
   (`not_reselectCollisionOn_real`, `not_recvCollisionOn_real`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision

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
open CryptoVerification.SignalSession (CliHooks)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH (serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState TREvent RecvChain TRSignalMsg messageVersion hmac kdfCk createChain
   trMsgKeys computeMac parseTrSignalMsg findRecvChain consumeMessageKey u32Max spqrB2A)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds PreKeyFields PreKeyRep
   TrialCtx GhostAndSemMatchSetup GhostWF StepsWF StepsStateFaithful ModelRunWF
   BytesMatchEntry DrawsMatch OutputsMatch ReadsFaithfully PathFaithfulAt
   RunMatches MatchesEventsAt Explains
   KyberMismatchOn MacTagForgeryOrCollision RecvCollisionOn ReselectCollisionOn
   BobSessionStartCollidesOrImplicitRejectsOn OpkNamed
   preKeyWire parsePreKeyWire parsePreKey decodePreKey preKeySpqrIndex
   ecKey kyberKey pubBytes secretBytes slice kyberEncapsBytes kyberDecapsBytes
   setupTrace runTrace runSteps stepView rngEntry kyberCoinEntries randTerm spqrKeyBytes
   gamma' gamma runWrapped inputKind nextBundleIds
   storedStates availableStates storedRatchetKeys ownKeys
   principalTerms plaintextTerms prefixTerms trialTerms honestSaltsOf
   bobTrials whisperTrials preKeyRepresentationsOn recvRepresentationsOn
   getMessageSentAt_attackerKnows)
open DY.Libsignal.Composed.Refinement.Cli
  (RealPrimsMatch ReadCollisionCli ModelAcceptsTermAfterAttackerSends NextEventCollides)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSig parse_encMsg)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB spkNonce pqNonce dhsA t4 t4_length t4_reach t5 o1 keys1 stA0)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
  (noRecvEvent bobDoneBaseKeys_eq_nil_of_no_recv not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (extractMacSeed? extractMacSeed?_computeMac nextEventCollides_AutoFalse
   not_preKeyStartCollidesOrRejects_of_clean
   not_nextEventCollides_accepted_prekey not_nextEventCollides_accepted_whisper)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberSs1)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_hmac_real)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics spqrRecvFuelOk spqrRecvKeyFast gamma'_spqrRecvKey_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (kemEncap_fst_inj computeTrMacFast gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real gamma_computeMac_trMsgKeys_real not_macTagForgeryOrCollision_nil)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprLeakKey1 rcprSpqrState1 rcprStopEv rcprTrace rcprPubOfIdx
   CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (cliTrace rcprTrace_take5 rcprTrace_take_succ ev
   ev0KyberEnt ev0_cmd_and_exit ev0_bundle_slices ev0_coins_facts
   ev1_to_ev2 ev2_pt_eq_ev1 ev3_to_ev4 ev4_pt_eq_ev3
   ev1_party_cmd ev2_party_cmd ev3_party_cmd ev4_party_cmd
   send_coins_ge_64 ev1_runWrapped ev3_runWrapped
   ev2_input_len_lt_2pow63 ev2_coins_ge_32 ev4_coins_ge_32 ev2_has_preKey ev2_full_fields
   ev4_whisper nextBundleIds_non_init
   pt0Clean coins0Clean key0Clean pqm0Clean m0Clean stA1Clean trClean2
   dhsB1Clean cB'Clean stB2Clean pt1Clean coins1Clean key1Clean pqm1Clean m1Clean stB3Clean
   cA0Clean trClean3 trClean4
   s0Clean s1Clean s2Clean s3Clean s4Clean cleanCallSteps ssClean ssClean_succ
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok s4_next_ok runSteps_ssClean stepsWF_cleanCallSteps
   pqAddrBytes gClean gClean_sigma_22 gClean_sigma_23 gClean_sigma_24
   gClean_sigma_31 gClean_sigma_32 gClean_sigma_38 gClean_sigma_47 gClean_sigma_48 gClean_sigma_54
   gClean_addr_m0 gClean_addr_m1
   r_names_of_realFit setupTrace_eq_t4_real setupRandoms_len_eq_real
   ghostAndSemMatchSetup_gClean_real interp_kyberEncaps_rcpr interp_kyberDecaps_rcpr)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (sendPtTs sendPtBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (r0)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
  (sendPtBytes_len_lt8)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
  (visOfSteps visClean visClean_succ stepView_s0 stepView_s1 stepView_s2 stepView_s3 stepView_s4
   trClean2_sent_eqs trClean4_sent_53 summary_at_2 summary_at_4 bobCtx2 bobTrials_at_2)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.Rep
  (gamma_randTerm_ne_zero encMsg_mem_recvRepresentationsOn encMsg_faithfulInner)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
  (realDagBytes SafeMemoReal SafeMemo2Real TermAtReal safeMemoReal_plaintext
   safeMemoReal_toSafeMemo2Real not_memoCollisionOn_of_safeMemo2_real
   safeMemo2Real_trState_of_dr termAtReal_lit_b)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
  (ev1In_eq ev2In_eq ev3In_eq ev2InFast_ver_eq_4 ev2InFast_spqrIdx_eq_1)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (aliceOwnSalt0Bytes aliceOwnSalt1Bytes bobOwnSalt2Bytes bobOwnSalt3Bytes
   computeTrMacPureFast_eq aliceSaltCovered bobSaltNeMac)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2
  (spqr_recv4_fuel spqr_recv4_keys call4_mac_certs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
  (cls₀ validCoinLens_cls₀
   runTrace_eq_r0_real availableStates_eq_r0_real honestSaltsOf_eq_r0_real
   memoCollisionOn_eq_r0_real bobTrials_eq_r0_real recvCollisionOn_eq_r0_real
   HandshakeAtReal handshake_termAtReal pqSecrets_safeMemoReal
   spqr_send0_real
   SendStepOutReal send_step_at_real safeMemoReal_of_seedTrialOk walk_calls_0_to_3_real
   ikA_pub_eq_real ev1_exit_real ev3_exit_real)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev

/-! ## 1. Scoped `¬ KyberMismatchOn` & `¬ ReadCollisionCli` on `ssClean cls₀` -/

private theorem r_kyberSecB_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    r.kyberSecB = rcprSetup.kyberSec :=
  hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem not_kyberMismatchOn_o1_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields} {x : PreKeyRep}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hxct : x.ct = o1.ct) :
    ¬ KyberMismatchOn interp r S (gClean r cls₀) p x := by
  rintro ⟨eTerm, ct, ss, hct_eq, _, _, henc, hndec⟩
  have hnames := r_names_of_realFit hfit
  have hNe : r.alice ≠ r.bob := by rw [hnames.1, hnames.2]; decide
  have hpqpk_eq : r.pqpkPubTerm = kemPk pqskB :=
    Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe
  have ho1_ct : o1.ct = (kemEncap (kemPk pqskB) (rnd 23 32)).1 := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t4_length]; rfl
  rw [hxct, ho1_ct, hpqpk_eq] at hct_eq
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj hct_eq.symm
  have hr23 : gamma interp S (gClean r cls₀) (rnd 23 32) = ev0KyberEnt :=
    (gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0)).trans
      (gClean_sigma_23 r cls₀ 32)
  have hop6 : r.opaqueBytes r.pqpkPubTerm = rcprSetup.kyberPk :=
    hfit.1.1.2.2.2.2.2.2.2.2.2.2.1
  have henc_i : interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [rcprSetup.kyberPk, ev0KyberEnt] = some (compKyberCt1 ++ compKyberSs1) :=
    interp_kyberEncaps_rcpr (interp := interp) hfit.1.2.2
  have henc_rcpr : kyberEncapsBytes interp r
      (gamma interp S (gClean r cls₀) (rnd 23 32)) = some (compKyberCt1, compKyberSs1) := by
    unfold kyberEncapsBytes
    rw [hop6, hr23, henc_i]
    simp [List.take_left' compKyberCt1_length, List.drop_left' compKyberCt1_length]
  rw [henc_rcpr] at henc
  injection henc with hp_eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
  have hdec_rcpr : kyberDecapsBytes interp r compKyberCt1 = some compKyberSs1 := by
    unfold kyberDecapsBytes
    rw [r_kyberSecB_eq_real hfit]
    exact interp_kyberDecaps_rcpr hfit.1.2.2
  exact hndec hdec_rcpr

theorem not_readCollisionCli_ssClean_2_real {interp : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (evs : List CliEvent) :
    ¬ ReadCollisionCli interp r S (gClean r cls₀) (ssClean cls₀ 2) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss_eq, _, _, _, hscol⟩
  have hm_mem : m ∈ [s0Clean, s1Clean cls₀] := by
    change m ∈ ssClean cls₀ 2
    rw [hss_eq]
    exact List.mem_append_right _ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  rcases hm_mem with rfl | rfl <;> exact hscol

theorem not_readCollisionCli_ssClean_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} (S : OpaqueSymbolSemantics) (evs : List CliEvent)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) :
    ¬ ReadCollisionCli interp r S (gClean r cls₀) (ssClean cls₀ 4) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss_eq, _, _, _, hscol⟩
  change [s0Clean, s1Clean cls₀, s2Clean, s3Clean cls₀] = ss₁ ++ m :: ss₂ at hss_eq
  rcases ss₁ with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hss_eq
    rcases hss_eq with ⟨rfl, _⟩; exact hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss_eq
    rcases hss_eq with ⟨_, rfl, _⟩; exact hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss_eq
    rcases hss_eq with ⟨rfl, rfl, rfl, _⟩
    have htr2 : runTrace r [s0Clean, s1Clean cls₀] = trClean2 cls₀ := by
      unfold runTrace
      rw [setupTrace_eq_t4_real hfit]
      exact (runSteps_ssClean cls₀).2.2.1
    rw [htr2] at hscol
    rcases hscol with ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
    have h26 : (trClean2 cls₀).getMessageSentAt 26 = some o1.ct := (trClean2_sent_eqs cls₀).2.1
    have hct_eq : ct = o1.ct := Option.some.inj (hget_ct.symm.trans h26)
    exact not_kyberMismatchOn_o1_real hfit hct_eq hkm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss_eq
    rcases hss_eq with ⟨_, _, _, rfl, _⟩; exact hscol
  · have hlen := congrArg List.length hss_eq
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen; omega

/-! ## 2. Clean `Explains` & `ModelAcceptsTermAfterAttackerSends` on `cls₀` -/

private theorem filter_pt_kyber (t : Bytes) :
    ((kyberCoinEntries t).filter (·.kind == .pt)) = [] := by
  unfold kyberCoinEntries
  refine List.filter_eq_nil_iff.mpr fun v hv => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp

private theorem filter_send_kyber (t : Bytes) :
    ((kyberCoinEntries t).filter (·.kind == .send)) = [] := by
  unfold kyberCoinEntries
  refine List.filter_eq_nil_iff.mpr fun v hv => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp

public theorem visClean_2_terms_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    plaintextTerms (visClean r cls₀ 2) = [randTerm 31 32] ∧
    ((visClean r cls₀ 2).filter (·.kind == .send)).flatMap (·.terms) =
      [o1.ek, o1.ct, m0Clean cls₀] := by
  have hv2 : visClean r cls₀ 2 =
      stepView s0Clean t4 (runWrapped (ev 0)) ++ stepView (s1Clean cls₀) t5 true := by
    unfold visClean ssClean cleanCallSteps
    rw [setupTrace_eq_t4_real hfit]
    dsimp only [List.take, visOfSteps]
    rw [s0_next_ok.1, ev1_runWrapped, List.append_nil]
  rw [hv2, stepView_s0, stepView_s1]
  unfold plaintextTerms
  simp [cls₀, rngEntry, filter_pt_kyber, filter_send_kyber, List.filter_append]

public theorem visClean_4_terms_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    plaintextTerms (visClean r cls₀ 4) = [randTerm 31 32, randTerm 47 32] ∧
    ((visClean r cls₀ 4).filter (·.kind == .send)).flatMap (·.terms) =
      [o1.ek, o1.ct, m0Clean cls₀, m1Clean cls₀] := by
  obtain ⟨hpt2, hs2⟩ := visClean_2_terms_real hfit
  have hv3 : visClean r cls₀ 3 =
      visClean r cls₀ 2 ++ stepView s2Clean (trClean2 cls₀) (runWrapped (ev 2)) := by
    rw [visClean_succ (by decide) (s := s2Clean) rfl]
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.1]
  have hv4 : visClean r cls₀ 4 =
      visClean r cls₀ 3 ++ stepView (s3Clean cls₀) (trClean3 cls₀) false := by
    rw [visClean_succ (by decide) (s := s3Clean cls₀) rfl]
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.1, ev3_runWrapped]
  rw [hv4, hv3, stepView_s2, stepView_s3]
  unfold plaintextTerms at hpt2 ⊢
  simp [cls₀, rngEntry, List.filter_append, hpt2, hs2]

private def stateFaithfulBool (ss : List Step) : Bool :=
  (List.range ss.length).all fun i =>
    (List.range ss.length).all fun j =>
      !(decide (i < j)) ||
        match ss[i]?, ss[j]? with
        | some si, some sj =>
          match si.stateLoad?, sj.stateLoad? with
          | some (p1, k1, true), some (p2, k2, _) => !(p1 == p2 && k1 == k2)
          | _, _ => true
        | _, _ => true

private theorem stateFaithful_cleanCallSteps_cls₀ (r : ProtocolSetup) :
    StepsStateFaithful r (cleanCallSteps cls₀) := by
  have hbool : stateFaithfulBool (cleanCallSteps cls₀) = true := by decide +kernel
  intro i j si sj p k b hij hsi hsj hli _ hlj
  have hjlt : j < (cleanCallSteps cls₀).length := (List.getElem?_eq_some_iff.mp hsj).1
  have hilt : i < (cleanCallSteps cls₀).length := Nat.lt_trans hij hjlt
  have hi := List.all_eq_true.mp hbool i (List.mem_range.mpr hilt)
  have hj := List.all_eq_true.mp hi j (List.mem_range.mpr hjlt)
  rw [hsi, hsj] at hj; dsimp only at hj; rw [hli, hlj] at hj
  simp [hij] at hj

private theorem stepsWF_of_append : ∀ {a b : List Step} {tr : ExecTrace},
    StepsWF (a ++ b) tr → StepsWF a tr
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, h.2.1, stepsWF_of_append h.2.2⟩

private theorem stepsStateFaithful_of_append {r : ProtocolSetup} {a b : List Step}
    (h : StepsStateFaithful r (a ++ b)) : StepsStateFaithful r a := by
  intro i j si sj p k bb hij hi hj hload hok hload'
  have hilt : i < a.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjlt : j < a.length := (List.getElem?_eq_some_iff.mp hj).1
  refine h i j si sj p k bb hij (by rw [List.getElem?_append_left hilt]; exact hi)
    (by rw [List.getElem?_append_left hjlt]; exact hj) hload ?_ hload'
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
  exact hok

theorem modelRunWF_ssClean_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (k : Nat) :
    ModelRunWF r (ssClean cls₀ k) := by
  have hfull : ModelRunWF r (cleanCallSteps cls₀) :=
    ⟨setupRandoms_len_eq_real hfit,
     setupTrace_eq_t4_real hfit ▸ t4_reach,
     setupTrace_eq_t4_real hfit ▸ stepsWF_cleanCallSteps validCoinLens_cls₀,
     stateFaithful_cleanCallSteps_cls₀ r⟩
  have hsplit : cleanCallSteps cls₀ = ssClean cls₀ k ++ (cleanCallSteps cls₀).drop k :=
    (List.take_append_drop k (cleanCallSteps cls₀)).symm
  rw [hsplit] at hfull
  exact ⟨hfull.1, hfull.2.1, stepsWF_of_append hfull.2.2.1, stepsStateFaithful_of_append hfull.2.2.2⟩

private theorem ssClean_succ_of_get {k : Nat} {s : Step}
    (hk : k < 5) (hs : (cleanCallSteps cls₀)[k]? = some s) :
    ssClean cls₀ (k + 1) = ssClean cls₀ k ++ [s] := by
  obtain ⟨s', hs', heq⟩ := ssClean_succ cls₀ hk
  rw [hs] at hs'; injection hs' with hs'; subst hs'; exact heq

private def VisStepWF (g : Ghost) (vs : List VisEntry) : Prop :=
  (∀ v ∈ vs, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (g.σ ts n).length = n) ∧
  (∀ v ∈ vs, v.kind = .send →
    (v.layout = .preKeySend →
      ∀ ek ct msg pm, v.terms = [ek, ct, msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = pqAddrBytes) ∧
    (v.layout = .whisper →
      ∀ msg pm, v.terms = [msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = []))

private theorem visStepWF_append {g : Ghost} {xs ys : List VisEntry}
    (hx : VisStepWF g xs) (hy : VisStepWF g ys) : VisStepWF g (xs ++ ys) :=
  ⟨fun v hv => by rcases List.mem_append.mp hv with h | h; exacts [hx.1 v h, hy.1 v h],
   fun v hv => by rcases List.mem_append.mp hv with h | h; exacts [hx.2 v h, hy.2 v h]⟩

private theorem randTerm_inj {ts ts' n n' : Nat}
    (heq : randTerm ts n = randTerm ts' n') : ts = ts' ∧ n = n' := by
  have h := DY.BytesView.pack_inj.mp heq
  exact ⟨congrArg DY.Random.Random.timestamp h, congrArg DY.Random.Random.size h⟩

private theorem no_rng_or_send_single {g : Ghost} (v₀ : VisEntry)
    (h1 : v₀.kind ≠ .rng) (h2 : v₀.kind ≠ .send) : VisStepWF g [v₀] :=
  ⟨fun v hv hk => by simp only [List.mem_singleton] at hv; subst hv; exact absurd hk h1,
   fun v hv hk => by simp only [List.mem_singleton] at hv; subst hv; exact absurd hk h2⟩

private theorem visStepWF_cleanStep_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    ∀ k < 5, ∀ s, (cleanCallSteps cls₀)[k]? = some s →
      VisStepWF (gClean r cls₀)
        (stepView s (runTrace r (ssClean cls₀ k)) (runWrapped (ev k))) := by
  intro k hk s hs
  have hrs := runSteps_ssClean cls₀
  match k with
  | 0 =>
    injection hs with hs0; subst hs0
    have htr0 : runTrace r (ssClean cls₀ 0) = t4 := by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit, hrs.1]
    rw [htr0, stepView_s0]
    have hc0 := ev0_coins_facts.1
    refine ⟨?_, fun v hv hk => by
      simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false, rngEntry] at hv
      rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> cases hk⟩
    intro v hv hkind ts n _ hmem
    simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl
    · cases hkind
    · simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_22]; simp only [slice, List.drop_zero]; exact List.length_take_of_le (by omega)
    · simp only [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_23]; exact ev0_coins_facts.2.2.2.1
    · simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_24]; dsimp only [slice]
      exact List.length_take_of_le (by rw [List.length_drop, hc0])
  | 1 =>
    injection hs with hs1; subst hs1
    have htr1 : runTrace r (ssClean cls₀ 1) = t5 := by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit, hrs.2.1]
    rw [htr1, ev1_runWrapped, stepView_s1]
    have hcoins1 : 64 ≤ (ev 1).coins.length := send_coins_ge_64 (s := 0) (by decide)
    change VisStepWF (gClean r cls₀)
      ([⟨.pt, [randTerm 31 32], .single, none⟩] ++
       ([rngEntry (randTerm 32 64)] ++
        [⟨.send, [o1.ek, o1.ct, m0Clean cls₀], .preKeySend, none⟩]))
    refine visStepWF_append
      (no_rng_or_send_single ⟨.pt, [randTerm 31 32], .single, none⟩ (by decide) (by decide))
      (visStepWF_append ?_ ?_)
    · refine ⟨?_, fun v hv hk => by simp [rngEntry] at hv; subst hv; cases hk⟩
      intro v hv _ ts n _ hmem
      simp only [List.mem_singleton] at hv; subst hv
      simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_32]; exact List.length_take_of_le hcoins1
    · refine ⟨(fun v hv hk => by simp at hv; subst hv; cases hk), fun v hv _ => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      refine ⟨fun _ _ _ msg pm hterms hparse => ?_, fun hl => by cases hl⟩
      simp only [List.cons.injEq, and_true] at hterms; rcases hterms with ⟨_, _, rfl⟩
      rw [m0Clean, parse_encMsg] at hparse; injection hparse with hpm; subst hpm
      exact gClean_addr_m0 r cls₀
  | 2 =>
    injection hs with hs2; subst hs2
    have htr2 : runTrace r (ssClean cls₀ 2) = trClean2 cls₀ := by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit, hrs.2.2.1]
    rw [htr2, stepView_s2]; have hcoins2 := ev2_coins_ge_32
    refine ⟨?_, fun v hv hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, rngEntry] at hv
      rcases hv with rfl | rfl | rfl <;> cases hk⟩
    intro v hv hkind ts n _ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · cases hkind
    · simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_38]; exact List.length_take_of_le (by omega)
    · cases hkind
  | 3 =>
    injection hs with hs3; subst hs3
    have htr3 : runTrace r (ssClean cls₀ 3) = trClean3 cls₀ := by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit, hrs.2.2.2.1]
    rw [htr3, ev3_runWrapped, stepView_s3]
    have hcoins3 : 64 ≤ (ev 3).coins.length := send_coins_ge_64 (s := 1) (by decide)
    change VisStepWF (gClean r cls₀)
      ([⟨.pt, [randTerm 47 32], .single, none⟩] ++
       ([rngEntry (randTerm 48 64)] ++
        [⟨.send, [m1Clean cls₀], .whisper, none⟩]))
    refine visStepWF_append
      (no_rng_or_send_single ⟨.pt, [randTerm 47 32], .single, none⟩ (by decide) (by decide))
      (visStepWF_append ?_ ?_)
    · refine ⟨?_, fun v hv hk => by simp [rngEntry] at hv; subst hv; cases hk⟩
      intro v hv _ ts n _ hmem
      simp only [List.mem_singleton] at hv; subst hv
      simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_48]; exact List.length_take_of_le hcoins3
    · refine ⟨(fun v hv hk => by simp at hv; subst hv; cases hk), fun v hv _ => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      refine ⟨(fun hl => by cases hl), fun _ msg pm hterms hparse => ?_⟩
      simp only [List.cons.injEq, and_true] at hterms; subst hterms
      rw [m1Clean, parse_encMsg] at hparse; injection hparse with hpm; subst hpm
      exact gClean_addr_m1 r cls₀
  | 4 =>
    injection hs with hs4; subst hs4
    have htr4 : runTrace r (ssClean cls₀ 4) = trClean4 cls₀ := by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit, hrs.2.2.2.2.1]
    rw [htr4, ev4_whisper.1, stepView_s4]; have hcoins4 := ev4_coins_ge_32
    refine ⟨?_, fun v hv hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, rngEntry] at hv
      rcases hv with rfl | rfl | rfl <;> cases hk⟩
    intro v hv hkind ts n _ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · cases hkind
    · simp only [rngEntry, List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := randTerm_inj hmem
      rw [gClean_sigma_54]; exact List.length_take_of_le (by omega)
    · cases hkind
  | n + 5 => omega

theorem ghostWF_visClean_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (m : Nat) (hm : m ≤ 5) (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    GhostWF (gClean r cls₀) (visClean r cls₀ m) := by
  have haddr : ∀ t, (gClean r cls₀).addr t = [] ∨ (gClean r cls₀).addr t = pqAddrBytes := by
    intro t; unfold gClean; dsimp only; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsteps : ∀ j ≤ 5, VisStepWF (gClean r cls₀) (visClean r cls₀ j) := by
    intro j hj
    induction j with
    | zero => exact ⟨(fun _ hv => by cases hv), (fun _ hv => by cases hv)⟩
    | succ k ih =>
      have hk : k < 5 := by omega
      obtain ⟨s, hs, _⟩ := ssClean_succ cls₀ hk
      rw [visClean_succ hk hs]
      exact visStepWF_append (ih (by omega)) (visStepWF_cleanStep_real hfit k hk s hs)
  obtain ⟨hrng, hsend⟩ := hsteps m hm
  exact ⟨hrng, haddr, hsend⟩

private theorem parsePreKeyWire_cons_and_tryFrom {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    (∃ body, b = wirePrekeyTag :: body) ∧
    CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec p.message = .ok p.inner := by
  unfold parsePreKeyWire at hp
  cases b with
  | nil => cases hp
  | cons tag body =>
    dsimp only at hp
    split at hp
    · next htag =>
      subst htag
      refine ⟨⟨body, rfl⟩, ?_⟩
      unfold parsePreKey at hp
      cases body with
      | nil => cases hp
      | cons vb rest =>
        dsimp only at hp
        split at hp
        · cases hp
        · cases hdec : decodePreKey rest with
          | none => rw [hdec] at hp; cases hp
          | some m =>
            rw [hdec] at hp; dsimp only at hp
            rcases h1 : m.baseKey with _ | bk <;> rcases h2 : m.identityKey with _ | ik <;>
              rcases h3 : m.message with _ | msg <;> rcases h4 : m.signedPreKeyId with _ | sid <;>
              simp [h1, h2, h3, h4] at hp
            rcases hp with ⟨_, hp⟩
            cases htr : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec msg with
            | error _ => rw [htr] at hp; cases hp
            | ok inner => rw [htr] at hp; injection hp with hp'; subst hp'; exact htr
    · cases hp

public theorem cleanPreKeyRep_mem_2_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ⟨o1.ek, o1.ct, m0Clean cls₀⟩ ∈
      preKeyRepresentationsOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 2)) (ev 2).input ∧
    OpkNamed r (ev 2).input false := by
  have hev1_out := ev1_exit_real hfit hSpqr hghost
  have hh := handshake_termAtReal ([] : List Bytes) hfit hghost
  have hrun2 : runTrace r (ssClean cls₀ 2) = trClean2 cls₀ := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.1]
  rw [hrun2]
  obtain ⟨hs25, hs26, hs37⟩ := trClean2_sent_eqs cls₀
  obtain ⟨p₂, hp₂⟩ := ev2_has_preKey
  have hfull := ev2_full_fields hp₂
  have hev2_in : (ev 2).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r cls₀) o1.ek)
      (gamma interp S (gClean r cls₀) o1.ct)
      (gamma interp S (gClean r cls₀) (m0Clean cls₀)) := by
    have hcomb := ev1_to_ev2.symm.trans hev1_out
    injection hcomb with hpair; exact (Prod.mk.inj hpair).2
  obtain ⟨_, hp₂_ct, hp₂_bk, hp₂_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev2_in ev2_input_len_lt_2pow63 hp₂
  have hopk : OpkNamed r (ev 2).input false := ⟨p₂, hp₂, hfull.2.2.1⟩
  have hbk_take : p₂.baseKey.take 33 = ecKey (gamma interp S (gClean r cls₀) o1.ek) := by
    have hlen33 : p₂.baseKey.length = 33 := by rw [hfull.2.2.2.2.2.1]; decide
    rw [List.take_of_length_le (Nat.le_of_eq hlen33), hp₂_bk]
  have hik_take : p₂.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)) := by
    rw [hfull.2.2.2.2.2.2.1, ikA_pub_eq_real hfit]
    exact List.take_of_length_le (Nat.le_of_eq (by decide : (ecKey (rcprPubOfIdx ⟨0, by decide⟩)).length = 33))
  have hspkId : p₂.signedPreKeyId = r.spkId := by rw [hfull.2.1, hfit.1.1.2.2.2.2.1]; rfl
  have hkpkId : p₂.kyberPreKeyId = some r.kpkId := by rw [hfull.2.2.2.1, hfit.1.1.2.2.2.2.2.1]; rfl
  have hrk_len : (gamma interp S (gClean r cls₀) (dhPk stA0.dhs)).length = 32 := by
    change (gamma interp S (gClean r cls₀) (dhPk dhsA)).length = 32
    rw [hh.pk4.gamma_eq]; decide +kernel
  have hfaith := encMsg_faithfulInner hp₂_msg.symm hrk_len (parsePreKeyWire_cons_and_tryFrom hp₂).2
  have hver : p₂.version = 4 := by
    have hc := ev2InFast_ver_eq_4
    rw [← ev2In_eq, hp₂, Option.map_some] at hc
    exact Option.some.inj hc
  refine ⟨⟨getMessageSentAt_attackerKnows hs25, getMessageSentAt_attackerKnows hs26,
    getMessageSentAt_attackerKnows hs37,
    ⟨p₂, hp₂, hbk_take, hp₂_ct, hp₂_msg, hver, hspkId, hkpkId, hik_take, false, hopk⟩,
    p₂, hp₂, hfaith⟩, hopk⟩

public theorem m1Clean_mem_recvRepresentationsOn_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    m1Clean cls₀ ∈
      recvRepresentationsOn interp S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 4)) ((ev 4).input.drop 1) := by
  have hev3_out := ev3_exit_real hfit hSpqr hghost
  have w := walk_calls_0_to_3_real
    (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
    hfit hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrun4 : runTrace r (ssClean cls₀ 4) = trClean4 cls₀ := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.2.1]
  rw [hrun4]
  have hin4 : (ev 4).input = wireWhisperTag :: gamma interp S (gClean r cls₀) (m1Clean cls₀) := by
    have hcomb := ev3_to_ev4.symm.trans hev3_out
    injection hcomb with hpair; exact (Prod.mk.inj hpair).2
  have hdrop : (ev 4).input.drop 1 = gamma interp S (gClean r cls₀) (m1Clean cls₀) := by
    rw [hin4]; rfl
  have hrk_len : (gamma interp S (gClean r cls₀) (dhPk (stB2Clean cls₀).dhs)).length = 32 := by
    change (gamma interp S (gClean r cls₀) (dhPk dhsB1Clean)).length = 32
    rw [w.t_pk5.gamma_eq]; decide +kernel
  exact encMsg_mem_recvRepresentationsOn
    (getMessageSentAt_attackerKnows (trClean4_sent_53 cls₀))
    hdrop.symm hrk_len

private theorem forall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

private theorem kyber_pieces_flatten :
    ∀ n ≤ 32, ∀ (b : HwBytes), b.length = 192 →
      ((List.range n).map fun j => slice b (32 + 4 * j) 4).flatten = slice b 32 (4 * n)
  | 0, _, _, _ => by simp [slice]
  | n + 1, hn, b, hlen => by
    rw [List.range_succ, List.map_append, List.flatten_append,
      kyber_pieces_flatten n (by omega) b hlen]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, slice]
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.take_add, List.drop_drop]

private theorem kyber_pieces_forall2 (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) :
    ∀ n ≤ 32,
      List.Forall₂
        (fun p v => BytesMatchEntry interp r S (gClean r cls₀) .rng p v)
        ((List.range n).map fun j => slice (ev 0).coins (32 + 4 * j) 4)
        ((List.range n).map fun j => ⟨.rng, [randTerm 23 32], .kyberCoin j, none⟩)
  | 0, _ => .nil
  | n + 1, hn => by
    obtain ⟨hlen192, _, _, hent_len, _, hent_at⟩ := ev0_coins_facts
    rw [List.range_succ, List.map_append, List.map_append]
    refine forall2_append (kyber_pieces_forall2 interp r S n (by omega)) ?_
    refine List.Forall₂.cons ?_ .nil
    refine ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
    · simp only [slice, List.length_take, List.length_drop, hlen192]; omega
    · rw [gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide), gClean_sigma_23]
      exact hent_len
    · rw [gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide), gClean_sigma_23,
          hent_at n (by omega)]
      dsimp only [slice]
      cases (ev 0).coins.drop (32 + 4 * n) <;> rfl

private theorem drawsMatch_ev0_real (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) :
    DrawsMatch interp r S (gClean r cls₀)
      (rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++
          [{ rngEntry (randTerm 24 32) with anchor := some 27 }]))
      (ev 0).coins := by
  have hlen192 := ev0_coins_facts.1
  let kpcs := (List.range 32).map fun j => slice (ev 0).coins (32 + 4 * j) 4
  refine ⟨slice (ev 0).coins 0 32 :: (kpcs ++ [slice (ev 0).coins 160 32]), ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [kpcs] at hp
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, _, rfl⟩ | rfl <;>
      (intro heq; have := congrArg List.length heq;
       simp only [slice, List.length_take, List.length_drop, hlen192, List.length_nil] at this; omega)
  · simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
    rw [kyber_pieces_flatten 32 (Nat.le_refl 32) (ev 0).coins hlen192]
    simp only [slice, List.drop_zero]
    rw [← List.append_assoc]
    have h1 : (ev 0).coins.take 32 ++ ((ev 0).coins.drop 32).take 128 = (ev 0).coins.take 160 := by
      simpa using (List.take_add (i := 32) (j := 128) (l := (ev 0).coins)).symm
    have h2 : (ev 0).coins.take 160 ++ ((ev 0).coins.drop 160).take 32 = (ev 0).coins.take 192 := by
      simpa using (List.take_add (i := 160) (j := 32) (l := (ev 0).coins)).symm
    rw [h1, h2, List.take_of_length_le (Nat.le_of_eq hlen192)]
  · refine List.Forall₂.cons ?_ (forall2_append (kyber_pieces_forall2 interp r S 32 (Nat.le_refl 32))
      (List.Forall₂.cons ?_ .nil))
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil,
        gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0), gClean_sigma_22]
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil,
        gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0), gClean_sigma_24]

private theorem drawsMatch_single_pos_real (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) {ts n : Nat} {coins : HwBytes}
    (hn : n ≠ 0) (hlen : n ≤ coins.length)
    (hsig : (gClean r cls₀).σ ts n = coins.take n) :
    DrawsMatch interp r S (gClean r cls₀) [rngEntry (randTerm ts n)] coins := by
  refine ⟨[coins.take n], ?_, ?_, List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    intro heq; have := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at this; omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.take_prefix n coins
  · simp only [rngEntry, List.map_cons, List.map_nil,
      gamma_randTerm_ne_zero interp S (gClean r cls₀) hn, hsig]

private inductive CleanStepsMatchReal (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    Option BundlePreKeyIds → Option BundlePreKeyIds → ExecTrace →
      List Step → List CliEvent → List VisEntry → Prop
  | nil (ids : Option BundlePreKeyIds) (tr : ExecTrace) :
      CleanStepsMatchReal interp r S g ids ids tr [] [] []
  | cons {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
      {s : Step} {ss : List Step} {e : RunEvent} {evs : List CliEvent}
      {v vs : List VisEntry} :
      mid = nextBundleIds ids e →
      RunMatches interp r S g tr s e v ids →
      CleanStepsMatchReal interp r S g mid outIds (s.next tr) ss evs vs →
      CleanStepsMatchReal interp r S g ids outIds tr (s :: ss) (.run e :: evs) (v ++ vs)

private theorem CleanStepsMatchReal.snoc {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    {s : Step} {e : RunEvent} {v : List VisEntry}
    (hm : CleanStepsMatchReal interp r S g ids mid tr ss evs vis)
    (hnext : outIds = nextBundleIds mid e)
    (hrm : RunMatches interp r S g (runSteps ss tr) s e v mid) :
    CleanStepsMatchReal interp r S g ids outIds tr (ss ++ [s]) (evs ++ [.run e]) (vis ++ v) := by
  induction hm with
  | nil =>
    rw [List.nil_append, List.nil_append, List.nil_append, ← List.append_nil v]
    exact CleanStepsMatchReal.cons hnext hrm (.nil outIds _)
  | cons hmid hrm0 _ ih =>
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact CleanStepsMatchReal.cons hmid hrm0 (ih hnext hrm)

private theorem CleanStepsMatchReal.toMatchesEventsAt {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : CleanStepsMatchReal interp r S g ids outIds tr ss evs vis) :
    MatchesEventsAt interp r S g ids tr ss evs vis := by
  induction hm with
  | nil => exact .nil (by simp)
  | cons hmid hrm _ ih =>
    subst hmid
    exact .run1 (pre := []) (by simp) hrm ih

private def cleanInitIds (m : Nat) : Option BundlePreKeyIds :=
  if m = 0 then none else some (none, 7#32, 9#32)

private theorem runMatches_clean_0_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    RunMatches interp r S (gClean r cls₀) (setupTrace r) s0Clean (ev 0)
      (stepView s0Clean (setupTrace r) (runWrapped (ev 0))) none := by
  obtain ⟨hp0, hcmd0, hex0, _⟩ := ev0_cmd_and_exit
  obtain ⟨hlen_in, hbyte4, _, hsl46, hsl79, hsl147, hsl1716, _⟩ := ev0_bundle_slices
  have hnames := r_names_of_realFit hfit
  have hNe : r.alice ≠ r.bob := by rw [hnames.1, hnames.2]; decide
  have hh := handshake_termAtReal ([] : List Bytes) hfit hghost
  rw [setupTrace_eq_t4_real hfit]
  refine ⟨rfl, by rw [hp0]; rfl, by rw [hcmd0]; trivial, hnames.2.symm,
    s0_next_ok.2, ⟨[], hex0⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
      kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB))],
      .bundle, none⟩,
    rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
    [], by rw [stepView_s0, List.append_nil], ?_, drawsMatch_ev0_real interp r S,
    by unfold OutputsMatch; rw [hex0, hcmd0]; rfl, trivial, fun _ _ => trivial⟩
  refine ⟨by unfold inputKind; rw [hcmd0], ⟨hlen_in, ?_, ?_, ?_, ?_⟩, hbyte4⟩
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub
    rw [hsl46, hh.pk2.gamma_eq]; decide +kernel
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig
    have hg5 := hghost.2.1 r.spkSigTerm (by simp)
    dsimp only [ProtocolSetup.spkSigTerm] at hg5
    rw [hsl79, ← hfit.1.1.2.2.2.2.2.2.2.2.2.1, ← hg5,
        Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]; rfl
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub
    have hg6 := hghost.2.1 r.pqpkPubTerm (by simp)
    dsimp only [ProtocolSetup.pqpkPubTerm] at hg6
    rw [hsl147, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.1, ← hg6,
        Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe]; rfl
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig
    have hg7 := hghost.2.1 r.pqpkSigTerm (by simp)
    dsimp only [ProtocolSetup.pqpkSigTerm] at hg7
    rw [hsl1716, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.1, ← hg7,
        Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]; rfl

private theorem runMatches_clean_1_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    RunMatches interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 1)) (s1Clean cls₀) (ev 1)
      (stepView (s1Clean cls₀) (runTrace r (ssClean cls₀ 1)) (runWrapped (ev 1)))
      (some (none, 7#32, 9#32)) := by
  have hev1_out := ev1_exit_real hfit hSpqr hghost
  have hrun1 : runTrace r (ssClean cls₀ 1) = t5 := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.1]
  obtain ⟨hp1, hcmd1⟩ := ev1_party_cmd
  rw [hrun1]
  refine ⟨rfl, by rw [hp1]; rfl, by rw [hcmd1]; trivial, trivial,
    (s1_next_ok cls₀).2, ⟨_, hev1_out⟩, rfl, ?_⟩
  refine ⟨⟨.pt, [randTerm 31 32], .single, none⟩,
    [rngEntry (randTerm 32 64)],
    [⟨.send, [o1.ek, o1.ct, m0Clean cls₀], .preKeySend, none⟩],
    by rw [ev1_runWrapped]; exact stepView_s1 cls₀, ?_,
    drawsMatch_single_pos_real interp r S (by decide) (send_coins_ge_64 (s := 0) (by decide))
      (gClean_sigma_32 r cls₀ 64),
    ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd1], ?_⟩
    simp only [List.map_cons, List.map_nil,
      gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0), gClean_sigma_31]
  · unfold OutputsMatch
    rw [hev1_out, hcmd1]
    exact ⟨_, rfl, rfl, none, 7#32, 9#32, rfl, rfl⟩

private theorem runMatches_clean_2_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀))
    (hex2 : Explains interp r S (gClean r cls₀) (ssClean cls₀ 2)
      (visClean r cls₀ 2) (rcprTrace.take 2)) :
    RunMatches interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 2)) s2Clean (ev 2)
      (stepView s2Clean (runTrace r (ssClean cls₀ 2)) (runWrapped (ev 2)))
      (some (none, 7#32, 9#32)) := by
  have hrun2 : runTrace r (ssClean cls₀ 2) = trClean2 cls₀ := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.1]
  obtain ⟨hp2, hcmd2⟩ := ev2_party_cmd
  obtain ⟨hrep2, hopk2⟩ := cleanPreKeyRep_mem_2_real hfit hSpqr hghost
  have hno_recv : (rcprTrace.take 2).all noRecvEvent = true := by
    rw [rcprTrace_take_succ (by decide : 1 < 5), rcprTrace_take_succ (by decide : 0 < 5)]
    change ([.run (ev 0), .run (ev 1)] : List CliEvent).all _ = true
    simp [noRecvEvent, ev0_cmd_and_exit.2.1, ev1_party_cmd.2]
  have hbks_nil := bobDoneBaseKeys_eq_nil_of_no_recv hfit.1.1.1 hex2 hno_recv
  refine ⟨rfl, by rw [hp2]; rfl, by rw [hcmd2]; trivial, (r_names_of_realFit hfit).1.symm,
    by rw [hrun2]; exact (s2_next_ok cls₀).2, ⟨_, ev2_pt_eq_ev1⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [o1.ek, o1.ct, m0Clean cls₀], .preKeyRecv, none⟩,
    [rngEntry (randTerm 38 32)],
    [⟨.accept, [pt0Clean], .single, some 40⟩],
    by rw [hrun2]; exact stepView_s2 cls₀ (runWrapped (ev 2)),
    ⟨by unfold inputKind; rw [hcmd2], hrep2.2.2.2.1, hopk2⟩,
    drawsMatch_single_pos_real interp r S (by decide) ev2_coins_ge_32 (gClean_sigma_38 r cls₀ 32),
    ?_, hrep2, ?_⟩
  · unfold OutputsMatch
    rw [ev2_pt_eq_ev1, hcmd2]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil]
    unfold pt0Clean rnd
    rw [Symbolic.Swarm.CREF.TR.gamma_rand]
    simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, gClean_sigma_31]
  · unfold PathFaithfulAt
    intro p _; dsimp only [s2Clean]; rw [hbks_nil]
    rintro ⟨_, ⟨⟩, _⟩

private theorem runMatches_clean_3_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    RunMatches interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 3)) (s3Clean cls₀) (ev 3)
      (stepView (s3Clean cls₀) (runTrace r (ssClean cls₀ 3)) (runWrapped (ev 3)))
      (some (none, 7#32, 9#32)) := by
  have hev3_out := ev3_exit_real hfit hSpqr hghost
  have hrun3 : runTrace r (ssClean cls₀ 3) = trClean3 cls₀ := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.1]
  obtain ⟨hp3, hcmd3⟩ := ev3_party_cmd
  rw [hrun3]
  refine ⟨rfl, by rw [hp3]; rfl, by rw [hcmd3]; trivial, trivial,
    (s3_next_ok cls₀).2, ⟨_, hev3_out⟩, rfl, ?_⟩
  refine ⟨⟨.pt, [randTerm 47 32], .single, none⟩,
    [rngEntry (randTerm 48 64)],
    [⟨.send, [m1Clean cls₀], .whisper, none⟩],
    by rw [ev3_runWrapped]; exact stepView_s3 cls₀, ?_,
    drawsMatch_single_pos_real interp r S (by decide) (send_coins_ge_64 (s := 1) (by decide))
      (gClean_sigma_48 r cls₀ 64),
    ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd3], ?_⟩
    simp only [List.map_cons, List.map_nil,
      gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0), gClean_sigma_47]
  · unfold OutputsMatch
    rw [hev3_out, hcmd3]
    exact ⟨_, rfl, rfl, _, rfl, rfl⟩

private theorem runMatches_clean_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    RunMatches interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 4)) s4Clean (ev 4)
      (stepView s4Clean (runTrace r (ssClean cls₀ 4)) (runWrapped (ev 4)))
      (some (none, 7#32, 9#32)) := by
  have hev3_out := ev3_exit_real hfit hSpqr hghost
  have hrun4 : runTrace r (ssClean cls₀ 4) = trClean4 cls₀ := by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.2.1]
  obtain ⟨hp4, hcmd4⟩ := ev4_party_cmd
  have hmem4 := m1Clean_mem_recvRepresentationsOn_4_real hfit hSpqr hghost
  have hin4 : (ev 4).input = wireWhisperTag :: gamma interp S (gClean r cls₀) (m1Clean cls₀) := by
    have hcomb := ev3_to_ev4.symm.trans hev3_out
    injection hcomb with hpair; exact (Prod.mk.inj hpair).2
  refine ⟨rfl, by rw [hp4]; rfl, by rw [hcmd4]; trivial, trivial,
    by rw [hrun4]; exact (s4_next_ok cls₀).2, ⟨_, ev4_pt_eq_ev3⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [m1Clean cls₀], .whisper, none⟩,
    [rngEntry (randTerm 54 32)],
    [⟨.accept, [pt1Clean], .single, none⟩],
    by rw [hrun4, ev4_whisper.1]; exact stepView_s4 cls₀,
    ⟨by unfold inputKind; rw [hcmd4], _, rfl, hin4⟩,
    drawsMatch_single_pos_real interp r S (by decide) ev4_coins_ge_32 (gClean_sigma_54 r cls₀ 32),
    ?_, ?_, ?_⟩
  · unfold OutputsMatch
    rw [ev4_pt_eq_ev3, hcmd4]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil]
    unfold pt1Clean rnd
    rw [Symbolic.Swarm.CREF.TR.gamma_rand]
    simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, gClean_sigma_47]
  · unfold ReadsFaithfully; rw [hin4]; simpa [hin4] using hmem4
  · intro p hp_pk; rw [ev4_whisper.2.1] at hp_pk; cases hp_pk

private theorem cleanStepsMatch_upto_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ∀ k ≤ 5,
      CleanStepsMatchReal interp r S (gClean r cls₀) none (cleanInitIds k) (setupTrace r)
        (ssClean cls₀ k) (rcprTrace.take k) (visClean r cls₀ k)
  | 0, _ => .nil none (setupTrace r)
  | j + 1, hle => by
    have hj5 : j < 5 := by omega
    have hm_prev := cleanStepsMatch_upto_real hfit hSpqr hghost j (by omega)
    obtain ⟨s, hs, _⟩ := ssClean_succ cls₀ hj5
    rw [ssClean_succ_of_get hj5 hs, rcprTrace_take_succ hj5, visClean_succ hj5 hs]
    match j with
    | 0 =>
      injection hs with hs0; subst hs0
      exact hm_prev.snoc ev0_bundle_slices.2.2.1.symm (runMatches_clean_0_real hfit hghost)
    | 1 =>
      injection hs with hs1; subst hs1
      have hids : cleanInitIds 2 = nextBundleIds (cleanInitIds 1) (ev 1) := by
        rw [show cleanInitIds 1 = some (none, 7#32, 9#32) from rfl,
            nextBundleIds_non_init (by decide) (by decide)]; rfl
      exact hm_prev.snoc hids (runMatches_clean_1_real hfit hSpqr hghost)
    | 2 =>
      injection hs with hs2; subst hs2
      have hids : cleanInitIds 3 = nextBundleIds (cleanInitIds 2) (ev 2) := by
        rw [show cleanInitIds 2 = some (none, 7#32, 9#32) from rfl,
            nextBundleIds_non_init (by decide) (by decide)]; rfl
      have hex2 : Explains interp r S (gClean r cls₀) (ssClean cls₀ 2)
          (visClean r cls₀ 2) (rcprTrace.take 2) :=
        ⟨hghost, ghostWF_visClean_real 2 (by decide) hfit,
          modelRunWF_ssClean_real hfit 2, hm_prev.toMatchesEventsAt⟩
      exact hm_prev.snoc hids (runMatches_clean_2_real hfit hSpqr hghost hex2)
    | 3 =>
      injection hs with hs3; subst hs3
      have hids : cleanInitIds 4 = nextBundleIds (cleanInitIds 3) (ev 3) := by
        rw [show cleanInitIds 3 = some (none, 7#32, 9#32) from rfl,
            nextBundleIds_non_init (by decide) (by decide)]; rfl
      exact hm_prev.snoc hids (runMatches_clean_3_real hfit hSpqr hghost)
    | 4 =>
      injection hs with hs4; subst hs4
      have hids : cleanInitIds 5 = nextBundleIds (cleanInitIds 4) (ev 4) := by
        rw [show cleanInitIds 4 = some (none, 7#32, 9#32) from rfl,
            nextBundleIds_non_init (by decide) (by decide)]; rfl
      exact hm_prev.snoc hids (runMatches_clean_4_real hfit hSpqr hghost)
    | n + 5 => omega

public theorem explains_ssClean_le5_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat} (hk : k ≤ 5)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    Explains interp r S (gClean r cls₀) (ssClean cls₀ k) (visClean r cls₀ k)
      (rcprTrace.take k) :=
  ⟨hghost, ghostWF_visClean_real k hk hfit, modelRunWF_ssClean_real hfit k,
    (cleanStepsMatch_upto_real hfit hSpqr hghost k hk).toMatchesEventsAt⟩

public theorem accepts_ssClean_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ModelAcceptsTermAfterAttackerSends interp r S (gClean r cls₀)
      (ssClean cls₀ 4) (rcprTrace.take 4) (ev 4) (m1Clean cls₀) := by
  refine ⟨[], s4Clean, 53, gClean r cls₀, visClean r cls₀ 5,
    by simp, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · rw [List.map_nil, List.append_nil]; unfold runTrace
    rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.2.1]; exact trClean4_sent_53 cls₀
  · rw [List.map_nil, List.append_nil,
        ← ssClean_succ_of_get (by decide : 4 < 5) (s := s4Clean) rfl,
        ← rcprTrace_take_succ (by decide : 4 < 5)]
    exact explains_ssClean_le5_real (Nat.le_refl 5) hfit hSpqr hghost

/-! ## 3. Real Memoization & MAC-Forgery Dischargers at Calls 2 and 4 -/

public theorem safeMemo2Real_alice_state
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {st : TRState}
    (hh : HandshakeAtReal interp S g pts)
    (hpeer : st.peer = "bob")
    (hcore : st.myIk = serializedIk (dhPk ikA) ∧
             st.peerIk = serializedIk (dhPk ikB) ∧
             st.rk = stA0.rk ∧
             st.dhs = dhsA ∧
             st.sid = stA0.sid)
    (hrecv : st.recv = [cA0Clean])
    (hspqr : SafeMemoReal interp S g pts st.spqr)
    (hcks : SafeMemoReal interp S g pts st.cks) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"alice", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  refine safeMemo2Real_trState_of_dr (ls₀ := ⟨"alice", st⟩) (cLast := cA0Clean)
    rfl rfl (Or.inl rfl) (Or.inr hpeer) hspqr ?_ ?_ ?_ (by decide)
  · intro u hu; dsimp only at hu
    rw [hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hh.ik0s.safeMemo
    · exact hh.ik1s.safeMemo
    · exact hh.stA0_rk.safeMemo
    · exact hh.t_dhsA.safeMemo
    · exact hcks
    · exact hh.stA0_sid.safeMemo
  · intro c hc; dsimp only at hc; rw [hrecv, List.mem_singleton] at hc; subst hc
    exact ⟨hh.pk2.safeMemo, hh.ck_init.safeMemo⟩
  · dsimp only; rw [hrecv]; rfl

public theorem safeMemo2Real_bob_state
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {st : TRState}
    (hh : HandshakeAtReal interp S g pts)
    (h_dhsB1 : SafeMemoReal interp S g pts dhsB1Clean)
    (h_rkB : SafeMemoReal interp S g pts (stB2Clean cls₀).rk)
    (h_sidB : SafeMemoReal interp S g pts (stB2Clean cls₀).sid)
    (h_cB'_ck : SafeMemoReal interp S g pts cB'Clean.chainKey)
    (hpeer : st.peer = "alice")
    (hcore : st.myIk = serializedIk (dhPk ikB) ∧
             st.peerIk = serializedIk (dhPk ikA) ∧
             st.rk = (stB2Clean cls₀).rk ∧
             st.dhs = dhsB1Clean ∧
             st.sid = (stB2Clean cls₀).sid)
    (hrecv : st.recv = [cB'Clean])
    (hspqr : SafeMemoReal interp S g pts st.spqr)
    (hcks : SafeMemoReal interp S g pts st.cks) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"bob", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  refine safeMemo2Real_trState_of_dr (ls₀ := ⟨"bob", st⟩) (cLast := cB'Clean)
    rfl rfl (Or.inr rfl) (Or.inl hpeer) hspqr ?_ ?_ ?_ (by decide)
  · intro u hu; dsimp only at hu
    rw [hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hh.ik1s.safeMemo
    · exact hh.ik0s.safeMemo
    · exact h_rkB
    · exact h_dhsB1
    · exact hcks
    · exact h_sidB
  · intro c hc; dsimp only at hc; rw [hrecv, List.mem_singleton] at hc; subst hc
    exact ⟨hh.pk4.safeMemo, h_cB'_ck⟩
  · dsimp only; rw [hrecv]; rfl

private theorem ev2_spqrIdx_eq_1 {p : PreKeyFields}
    (hp : parsePreKeyWire (ev 2).input = some p) : preKeySpqrIndex p = 1 := by
  have hc := ev2InFast_spqrIdx_eq_1
  rw [← ev2In_eq, hp, Option.map_some] at hc
  exact Option.some.inj hc

private theorem bobCtx2_ownSalts_eq {p : PreKeyFields}
    (hidx : preKeySpqrIndex p = 1) :
    (bobCtx2 cls₀ p).ownSalts = [key0Clean cls₀] := by
  unfold bobCtx2; dsimp only; rw [hidx]
  unfold DY.Spqr.spqrRecv DY.Spqr.spqrEmptyMsg pqm0Clean
  rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.bytesToLiteral_spqrSendMsg]
  have hinit : (DY.Spqr.spqrInit keys1.pqr spqrB2A).view? DY.Spqr.InitState.SubF =
      some { authKey := keys1.pqr, params := spqrB2A } := DY.BytesView.view_pack _
  rw [hinit]; dsimp only
  rw [DY.Spqr.spqrParamsDir?_spqrParams .b2a]
  dsimp only [key0Clean, DY.Spqr.spqrSend, stA0,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, DY.Spqr.spqrInit,
    DY.Libsignal.TripleRatchet.spqrA2B, DY.Spqr.Direction.flip]
  rw [DY.BytesView.view_pack]
  simp

public theorem not_bobStartCollides_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀))
    (hp : parsePreKeyWire (ev 2).input = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2)
        (honestSaltsOf r (ssClean cls₀ 2)) p
        ⟨o1.ek, o1.ct, m0Clean cls₀⟩ := by
  set g := gClean r cls₀
  set vis := visClean r cls₀ 2
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hpId : p.preKeyId = none := (ev2_full_fields hp).2.2.1
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_2_terms_real hfit
  set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_self
  have hh := handshake_termAtReal pts hfit hghost
  obtain ⟨hspqr0, hspqr1, _, _, tkey0, tpqm0⟩ := spqr_send0_real hSpqr hh
  have hs0 : SendStepOutReal interp S g pts stA0 0 :=
    send_step_at_real hReal (by decide) hpt0_mem rfl hspqr1 tkey0 tpqm0
      hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
  obtain ⟨htr2, hst2, hsec2, hsalts2⟩ := summary_at_2 cls₀
  have hparse0 : parseTrSignalMsg (m0Clean cls₀) =
      some (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) :=
    parse_encMsg _ _ _ _
  unfold BobSessionStartCollidesOrImplicitRejectsOn
  dsimp only
  rw [hparse0]
  dsimp only
  rintro (hkm | hmemo | hmac_forg)
  · exact not_kyberMismatchOn_o1_real hfit rfl hkm
  · rw [bobTrials_eq_r0_real hfit, memoCollisionOn_eq_r0_real hfit,
        runTrace_eq_r0_real hfit, honestSaltsOf_eq_r0_real hfit, htr2, hsalts2] at hmemo
    have hbt2 := bobTrials_at_2 cls₀ (trClean2 cls₀) p hpId
    refine not_memoCollisionOn_of_safeMemo2_real ?_ ?_ hmemo
    · intro t ht
      rw [List.append_nil]
      change SafeMemo2Real interp S g pts t
      unfold prefixTerms principalTerms at ht
      simp only [List.mem_append] at ht
      rcases ht with ((hsend | hstate) | hsec) | hpt
      · rw [hsends_eq] at hsend
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
        rcases hsend with rfl | rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
        · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
        · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
      · rw [hst2] at hstate
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
        rcases hstate with rfl | rfl
        · exact safeMemo2Real_alice_state hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            hspqr0 hh.stA0_cks.safeMemo
        · exact safeMemo2Real_alice_state hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            hs0.spqr_sm hs0.cks_next.safeMemo
      · rw [hsec2] at hsec
        exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal hh t hsec)
      · have hpt' : t ∈ [randTerm 31 32] := hpts_eq ▸ hpt
        rw [List.mem_singleton] at hpt'; subst hpt'
        have hsig31 : g.σ 31 32 = sendPtBytes 0 := by
          rw [gClean_sigma_31, ev1In_eq]; decide +kernel
        exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
          (by change (g.σ 31 32).length < 8; rw [hsig31]; exact sendPtBytes_len_lt8 (by decide)))
    · intro t ht
      rw [List.append_nil]
      change SafeMemo2Real interp S g pts t
      have ht_full : t ∈ [o1.ek, o1.ct, m0Clean cls₀] ++
          ([bobCtx2 cls₀ p]).flatMap (trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)) := by
        rcases hbt2 with hbt | hbt <;> rw [hbt] at ht
        · simp only [List.flatMap_nil, List.append_nil] at ht
          exact List.mem_append_left _ ht
        · exact ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.flatMap_cons, List.flatMap_nil] at ht_full
      rcases ht_full with (rfl | rfl | rfl) | htrial
      · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
      · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
          (salts := [DY.Spqr.zeroKey, key0Clean cls₀]) (ctx := bobCtx2 cls₀ p)
          (nSalts := 2) (seed_id := 98) (pIk_id := 30) (mIk_id := 31) (wire_id := 109)
          (by decide) ?_ ?_ hs0.ct.safeMemo hh.ik0s hh.ik1s hs0.wire ?_ t htrial)
        · intro salt hsalt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl
          · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
          · exact ⟨100, by decide, hs0.pqKey⟩
        · intro u hu; dsimp only [bobCtx2] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact hh.rk_init.safeMemo
          · exact hh.ck_init.safeMemo
          · exact hh.pqr.safeMemo
          · exact hh.stA0_cks.safeMemo
          · exact hs0.cks_next.safeMemo
        · intro seed hseed; dsimp only [bobCtx2] at hseed; cases hseed; exact hs0.seed
  · rw [bobTrials_eq_r0_real hfit, runTrace_eq_r0_real hfit,
        honestSaltsOf_eq_r0_real hfit, htr2, hsalts2] at hmac_forg
    rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p hpId with hbt | hbt
    · rw [hbt] at hmac_forg
      exact not_macTagForgeryOrCollision_nil hmac_forg
    · rw [hbt] at hmac_forg
      have hown := bobCtx2_ownSalts_eq (ev2_spqrIdx_eq_1 hp)
      rcases hmac_forg with ⟨ctx, hctx, seed, _, k, hk, _, _, hnoHonest⟩ |
          ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, _⟩
      · simp only [List.mem_singleton] at hctx; subst hctx
        rw [hown, List.mem_singleton] at hk; subst hk
        exact hnoHonest (key0Clean cls₀) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · simp only [List.mem_singleton] at hctx hctx₀; subst hctx hctx₀
        rw [hseed] at hseed₀; injection hseed₀ with hs_eq; subst hs_eq
        exact hne_seed rfl

public theorem pk29_pk69_ne_pk116_real :
    realDagBytes 29 ≠ realDagBytes 116 ∧ realDagBytes 69 ≠ realDagBytes 116 := by
  decide +kernel

public theorem storedRatchetKeys_trClean4_real {iw : ExternInterpretation × CliHooks}
    {r : ProtocolSetup} {msg : TRSignalMsg}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    {rk : Bytes} (hrk : rk ∈ storedRatchetKeys r (trClean4 cls₀) msg) :
    rk = dhPk spkB ∨ rk = dhPk dhsA := by
  obtain ⟨_, hst4, _, hskip4, _⟩ := summary_at_4 cls₀
  unfold storedRatchetKeys at hrk
  rcases List.mem_append.mp hrk with hrk1 | hrk2
  · rw [availableStates_eq_r0_real hfit, availableStates, hst4] at hrk1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hrk1
    have h1 : stA0.toDRState.recv = [cA0Clean] := rfl
    have h2 : (stA1Clean cls₀).toDRState.recv = [cA0Clean] := rfl
    have h3 : (stB2Clean cls₀).toDRState.recv = [cB'Clean] := rfl
    have h4 : (stB3Clean cls₀).toDRState.recv = [cB'Clean] := rfl
    rw [h1, h2, h3, h4] at hrk1
    simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hrk1
    rcases hrk1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · obtain ⟨i, hi, hge⟩ := List.mem_filterMap.mp hrk2
    have hnone := List.filterMap_eq_nil_iff.mp hskip4 i hi
    cases hev : (trClean4 cls₀).getEventAt TREvent i with
    | none => rw [hev] at hge; cases hge
    | some e => rw [hev] at hnone hge; cases e <;> first | cases hge | cases hnone

public theorem not_reselectCollisionOn_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ¬ ReselectCollisionOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
        (honestSaltsOf r (ssClean cls₀ 4)) (m1Clean cls₀) := by
  rw [runTrace_eq_r0_real hfit, (summary_at_4 cls₀).1]
  have w := walk_calls_0_to_3_real
    (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
    hfit hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  rintro ⟨msg, hparse, rk, hrk, hgamEq, _⟩
  have hp0 := parse_encMsg (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
  change parseTrSignalMsg (m1Clean cls₀) = some _ at hp0
  rw [hp0] at hparse; injection hparse with hmsg; subst hmsg
  have hm_rk : (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean).ratchetKey =
      dhPk dhsB1Clean := rfl
  rw [hm_rk] at hgamEq
  rcases storedRatchetKeys_trClean4_real hfit hrk with rfl | rfl
  · rw [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq] at hgamEq
    exact pk29_pk69_ne_pk116_real.1 hgamEq
  · rw [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq] at hgamEq
    exact pk29_pk69_ne_pk116_real.2 hgamEq

@[expose] public def recvKeyPack (spqr msg : Bytes) : Bytes :=
  ({ st := spqr, msg := msg } : DY.Spqr.RecvKey.SubF Bytes).pack

private theorem consumeMessageKey_zero_zero {c : RecvChain} (h0 : c.index = 0) :
    consumeMessageKey c 0 =
      some ((kdfCk c.chainKey).2, { c with chainKey := (kdfCk c.chainKey).1, index := 1 }) := by
  unfold consumeMessageKey; rw [h0]
  have h1 : ¬ ((0 : UInt32) < 0) := by decide
  have h3 : ¬ ((0 : UInt32) = u32Max) := by decide
  simp only [h1, h3, ↓reduceIte, Nat.sub_self]; rfl

public theorem whisperTrials_trClean4_cases_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hne29 : gamma interp S g (dhPk spkB) ≠ gamma interp S g (dhPk dhsB1Clean))
    (hne69 : gamma interp S g (dhPk dhsA) ≠ gamma interp S g (dhPk dhsB1Clean))
    {ctx : TrialCtx}
    (hctx : ctx ∈ whisperTrials interp r0 S g (trClean4 cls₀)
      (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)) :
    (let ck := (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2
     ctx.peerIk = serializedIk (dhPk ikB) ∧
     ctx.myIk = serializedIk (dhPk ikA) ∧
     ctx.extra = [ck, (kdfCk ck).1] ∧
     ctx.ownSalts = [recvKeyPack stA0.spqr (pqm1Clean cls₀),
                     recvKeyPack (stA1Clean cls₀).spqr (pqm1Clean cls₀)] ∧
     ctx.seed? = some (kdfCk ck).2) ∨
    (let ck := (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2
     ctx.peerIk = serializedIk (dhPk ikA) ∧
     ctx.myIk = serializedIk (dhPk ikB) ∧
     ctx.extra = [ck, (kdfCk ck).1] ∧
     ctx.ownSalts = [recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀),
                     recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)] ∧
     ctx.seed? = some (kdfCk ck).2) := by
  set msg := encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
  obtain ⟨_, hst4, _, hskip4, _⟩ := summary_at_4 cls₀
  unfold whisperTrials at hctx
  have hver : msg.version = messageVersion := rfl
  have hmrk : msg.ratchetKey = dhPk dhsB1Clean := rfl
  have hmctr : msg.counter = 0 := rfl
  have hmpq : msg.pqRatchet = pqm1Clean cls₀ := rfl
  simp only [hver, ↓reduceIte] at hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
  rcases List.mem_append.mp hctx_st with hctx_ch | hctx_sk
  swap
  · obtain ⟨i, hi, hge⟩ := List.mem_filterMap.mp hctx_sk
    have hnone := List.filterMap_eq_nil_iff.mp hskip4 i hi
    cases hev : (trClean4 cls₀).getEventAt TREvent i with
    | none => rw [hev] at hge; cases hge
    | some e => rw [hev] at hnone hge; cases e <;> first | cases hge | cases hnone
  obtain ⟨c, hc_mem, hctx_eq⟩ := List.mem_map.mp hctx_ch
  have hown_init : ∀ st₀ : TRState, st₀.initiator = true →
      ownKeys r0 (trClean4 cls₀) st₀ msg =
        [recvKeyPack stA0.spqr (pqm1Clean cls₀),
         recvKeyPack (stA1Clean cls₀).spqr (pqm1Clean cls₀)] := by
    intro st₀ hinit
    unfold ownKeys availableStates
    rw [hst4, hinit, hmpq]; rfl
  have hown_resp : ∀ st₀ : TRState, st₀.initiator = false →
      ownKeys r0 (trClean4 cls₀) st₀ msg =
        [recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀),
         recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)] := by
    intro st₀ hinit
    unfold ownKeys availableStates
    rw [hst4, hinit, hmpq]; rfl
  rw [availableStates, hst4] at hst_mem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
  have hchain_extract : ∀ (st₀ : TRState) (c₀ : RecvChain),
      st₀.recv = [c₀] →
      gamma interp S g c₀.ratchetKey ≠ gamma interp S g (dhPk dhsB1Clean) →
      c ∈ (st₀.recv.filter fun x =>
            decide (gamma interp S g x.ratchetKey = gamma interp S g msg.ratchetKey)) ++
          (match findRecvChain st₀.recv msg.ratchetKey,
              DY.Libsignal.TripleRatchet.recvHalfStep st₀.toDRState msg.ratchetKey with
           | none, some (_, x) => [x]
           | _, _ => []) →
      c = { ratchetKey := dhPk dhsB1Clean,
            chainKey := (createChain st₀.rk (dhPk dhsB1Clean) st₀.dhs).2,
            index := 0, rIdx := st₀.rIdx + 2 } := by
    intro st₀ c₀ hrecv hne hmem
    have hfilt : (st₀.recv.filter fun x =>
        decide (gamma interp S g x.ratchetKey = gamma interp S g msg.ratchetKey)) = [] := by
      rw [hrecv, hmrk]; simp [hne]
    rw [hfilt, List.nil_append, hmrk] at hmem
    unfold DY.Libsignal.TripleRatchet.recvHalfStep at hmem
    cases hfind : findRecvChain st₀.recv (dhPk dhsB1Clean) with
    | some _ => rw [hfind] at hmem; cases hmem
    | none =>
      rw [hfind] at hmem; dsimp only at hmem
      cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder (dhPk dhsB1Clean) with
      | true => rw [hlo] at hmem; cases hmem
      | false =>
        rw [hlo] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
        exact hmem
  rcases hst_mem with rfl | rfl | rfl | rfl
  · have hc_eq := hchain_extract stA0 cA0Clean rfl hne29 hc_mem
    rw [hc_eq, hmctr, consumeMessageKey_zero_zero rfl] at hctx_eq
    rw [← hctx_eq]
    exact Or.inl ⟨rfl, rfl, rfl, hown_init stA0 rfl, rfl⟩
  · have hc_eq := hchain_extract (stA1Clean cls₀) cA0Clean rfl hne29 hc_mem
    rw [hc_eq, hmctr, consumeMessageKey_zero_zero rfl] at hctx_eq
    rw [← hctx_eq]
    exact Or.inl ⟨rfl, rfl, rfl, hown_init (stA1Clean cls₀) rfl, rfl⟩
  · have hc_eq := hchain_extract (stB2Clean cls₀) cB'Clean rfl hne69 hc_mem
    rw [hc_eq, hmctr, consumeMessageKey_zero_zero rfl] at hctx_eq
    rw [← hctx_eq]
    exact Or.inr ⟨rfl, rfl, rfl, hown_resp (stB2Clean cls₀) rfl, rfl⟩
  · have hc_eq := hchain_extract (stB3Clean cls₀) cB'Clean rfl hne69 hc_mem
    rw [hc_eq, hmctr, consumeMessageKey_zero_zero rfl] at hctx_eq
    rw [← hctx_eq]
    exact Or.inr ⟨rfl, rfl, rfl, hown_resp (stB3Clean cls₀) rfl, rfl⟩

private theorem trMsgKeys_gamma_congr_salt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (hReal : RealPrimsMatch interp)
    {s₁ s₂ seed : Bytes} (hs : gamma interp S g s₁ = gamma interp S g s₂) :
    let mk₁ := trMsgKeys s₁ seed
    let mk₂ := trMsgKeys s₂ seed
    (gamma interp S g mk₁.cipherKey, gamma interp S g mk₁.macKey, gamma interp S g mk₁.iv) =
      (gamma interp S g mk₂.cipherKey, gamma interp S g mk₂.macKey, gamma interp S g mk₂.iv) := by
  dsimp only [trMsgKeys]
  have hprk : gamma interp S g (hmac s₁ seed) = gamma interp S g (hmac s₂ seed) := by
    rw [gamma_hmac_real S g hReal, gamma_hmac_real S g hReal, hs]
  rw [gamma_hkdfBlock1_real S g hReal, gamma_hkdfBlock1_real S g hReal,
      gamma_hkdfBlock2_real S g hReal, gamma_hkdfBlock2_real S g hReal,
      gamma_hkdfBlock3_real S g hReal, gamma_hkdfBlock3_real S g hReal, hprk]

private theorem gamma_recvKeyPack_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hSpqr : RealSpqrSemantics S) {st msg : Bytes} {stBs msgBs outBs : HwBytes}
    (hst : gamma interp S g st = stBs) (hmsg : gamma interp S g msg = msgBs)
    (hok : spqrRecvFuelOk 4 stBs msgBs = true)
    (hout : spqrKeyBytes (spqrRecvKeyFast 4 stBs msgBs) = outBs) :
    gamma interp S g (recvKeyPack st msg) = outBs := by
  have hok' : spqrRecvFuelOk 4 (gamma interp S g st) (gamma interp S g msg) = true := by
    rw [hst, hmsg]; exact hok
  unfold gamma recvKeyPack
  rw [gamma'_spqrRecvKey_real interp g hSpqr hok']
  change spqrKeyBytes (spqrRecvKeyFast 4 (gamma interp S g st) (gamma interp S g msg)) = _
  rw [hst, hmsg, hout]

public theorem not_recvCollisionOn_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ¬ RecvCollisionOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
        (honestSaltsOf r (ssClean cls₀ 4)) (m1Clean cls₀) := by
  set g := gClean r cls₀
  set vis := visClean r cls₀ 4
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  rw [recvCollisionOn_eq_r0_real hfit, runTrace_eq_r0_real hfit, honestSaltsOf_eq_r0_real hfit]
  obtain ⟨htr4, hst4, hsec4, _, hsalts4⟩ := summary_at_4 cls₀
  rw [htr4, hsalts4]
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_4_terms_real hfit
  set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_self
  have hpt1_mem : randTerm (sendPtTs 1) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have w := walk_calls_0_to_3_real (pts := pts) hfit hSpqr hghost hpt0_mem hpt1_mem
  have hne29 : gamma interp S g (dhPk spkB) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
  have hne69 : gamma interp S g (dhPk dhsA) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
  set msg1 := encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
  have hparse1 : parseTrSignalMsg (m1Clean cls₀) = some msg1 := parse_encMsg _ _ _ _
  unfold RecvCollisionOn
  rw [hparse1]
  dsimp only
  rintro (hmemo | hmac_forg)
  · refine not_memoCollisionOn_of_safeMemo2_real ?_ ?_ hmemo
    · intro t ht
      rw [List.append_nil]
      change SafeMemo2Real interp S g pts t
      unfold prefixTerms principalTerms at ht
      simp only [List.mem_append] at ht
      rcases ht with ((hsend | hstate) | hsec) | hpt
      · rw [hsends_eq] at hsend
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
        rcases hsend with rfl | rfl | rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real w.hh.ek.safeMemo
        · exact safeMemoReal_toSafeMemo2Real w.hh.ct.safeMemo
        · exact safeMemoReal_toSafeMemo2Real w.out0.wmac.safeMemo
        · exact safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo
      · rw [hst4] at hstate
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
        rcases hstate with rfl | rfl | rfl | rfl
        · exact safeMemo2Real_alice_state w.hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            w.spqr_stA0 w.hh.stA0_cks.safeMemo
        · exact safeMemo2Real_alice_state w.hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            w.out0.spqr_sm w.out0.cks_next.safeMemo
        · exact safeMemo2Real_bob_state w.hh w.t_dhsB1.safeMemo w.t_stB2_rk.safeMemo
            w.t_stB2_sid.safeMemo w.t_cB'_ck.safeMemo rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            w.spqr_stB2 w.t_stB2_cks.safeMemo
        · exact safeMemo2Real_bob_state w.hh w.t_dhsB1.safeMemo w.t_stB2_rk.safeMemo
            w.t_stB2_sid.safeMemo w.t_cB'_ck.safeMemo rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            w.out1.spqr_sm w.out1.cks_next.safeMemo
      · rw [hsec4] at hsec
        exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal w.hh t hsec)
      · have hpt' : t ∈ [randTerm 31 32, randTerm 47 32] := hpts_eq ▸ hpt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt'
        rcases hpt' with rfl | rfl
        · have hsig31 : g.σ 31 32 = sendPtBytes 0 := by rw [gClean_sigma_31, ev1In_eq]; decide +kernel
          exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
            (by change (g.σ 31 32).length < 8; rw [hsig31]; exact sendPtBytes_len_lt8 (by decide)))
        · have hsig47 : g.σ 47 32 = sendPtBytes 1 := by rw [gClean_sigma_47, ev3In_eq]; decide +kernel
          exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt1_mem
            (by change (g.σ 47 32).length < 8; rw [hsig47]; exact sendPtBytes_len_lt8 (by decide)))
    · intro t ht
      rw [List.append_nil]
      change SafeMemo2Real interp S g pts t
      simp only [List.mem_cons] at ht
      rcases ht with rfl | hflat
      · exact safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo
      · obtain ⟨ctx, hctx, htrial⟩ := List.mem_flatMap.mp hflat
        have hsalts_ok : ∀ salt ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀],
            ∃ s_id ∈ [8, 100, 126],
              TermAtReal interp S g pts salt s_id := by
          intro salt hsalt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
          · exact ⟨100, by decide, w.out0.pqKey⟩
          · exact ⟨126, by decide, w.out1.pqKey⟩
        rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
          ⟨hpIk, hmIk, hextra, _, hseed⟩ | ⟨hpIk, hmIk, hextra, _, hseed⟩
        · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
            (salts := [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]) (ctx := ctx)
            (nSalts := 3) (seed_id := 124) (pIk_id := 31) (mIk_id := 30) (wire_id := 135)
            (by decide) hsalts_ok ?_ w.out1.ct.safeMemo
            (hpIk ▸ w.hh.ik1s) (hmIk ▸ w.hh.ik0s) w.out1.wire ?_ t htrial)
          · intro u hu; rw [hextra] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact w.t_aliceNew_ck.safeMemo
            · exact w.t_aliceNew_nck.safeMemo
          · intro seed hs; rw [hseed] at hs; cases hs; exact w.t_aliceNew_seed
        · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
            (salts := [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]) (ctx := ctx)
            (nSalts := 3) (seed_id := 146) (pIk_id := 30) (mIk_id := 31) (wire_id := 135)
            (by decide) hsalts_ok ?_ w.out1.ct.safeMemo
            (hpIk ▸ w.hh.ik0s) (hmIk ▸ w.hh.ik1s) w.out1.wire ?_ t htrial)
          · intro u hu; rw [hextra] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact w.t_selfB_ck.safeMemo
            · exact w.t_selfB_nck.safeMemo
          · intro seed hs; rw [hseed] at hs; cases hs; exact w.t_selfB_seed
  · have tzKey : TermAtReal interp S g pts DY.Spqr.zeroKey 8 :=
      termAtReal_lit_b (by decide +kernel)
    have hwire1 : gamma interp S g msg1.wire = realDagBytes 135 := w.out1.wire.gamma_eq
    have hmac1 : gamma interp S g msg1.mac = realDagBytes 139 := w.out1.mac.gamma_eq
    have hik0s_g : gamma interp S g (serializedIk (dhPk ikA)) = realDagBytes 30 := w.hh.ik0s.gamma_eq
    have hik1s_g : gamma interp S g (serializedIk (dhPk ikB)) = realDagBytes 31 := w.hh.ik1s.gamma_eq
    have hseedA_g : gamma interp S g (kdfCk (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2).2 =
        realDagBytes 124 := w.t_aliceNew_seed.gamma_eq
    have hseedB_g : gamma interp S g
        (kdfCk (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2).2 =
        realDagBytes 146 := w.t_selfB_seed.gamma_eq
    have hspqr_f := spqr_recv4_fuel
    have hspqr_k := spqr_recv4_keys
    have hmac_c := call4_mac_certs
    have hrk_a0 : gamma interp S g (recvKeyPack stA0.spqr (pqm1Clean cls₀)) = aliceOwnSalt0Bytes :=
      gamma_recvKeyPack_real hSpqr w.hstA0_g w.out1.pqMsg.gamma_eq hspqr_f.1 hspqr_k.1
    have hrk_a1 : gamma interp S g (recvKeyPack (stA1Clean cls₀).spqr (pqm1Clean cls₀)) =
        aliceOwnSalt1Bytes :=
      gamma_recvKeyPack_real hSpqr w.hstA1_g w.out1.pqMsg.gamma_eq hspqr_f.2.1 hspqr_k.2.1
    have hrk_b2 : gamma interp S g (recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀)) =
        bobOwnSalt2Bytes :=
      gamma_recvKeyPack_real hSpqr w.hstB2_g w.out1.pqMsg.gamma_eq hspqr_f.2.2.1 hspqr_k.2.2.1
    have hrk_b3 : gamma interp S g (recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)) =
        bobOwnSalt3Bytes :=
      gamma_recvKeyPack_real hSpqr w.hstB3_g w.out1.pqMsg.gamma_eq hspqr_f.2.2.2 hspqr_k.2.2.2
    have hbob_ne : ∀ s : Bytes,
        (gamma interp S g s = bobOwnSalt2Bytes ∨
         gamma interp S g s = bobOwnSalt3Bytes ∨
         gamma interp S g s = realDagBytes 8 ∨
         gamma interp S g s = realDagBytes 100 ∨
         gamma interp S g s = realDagBytes 126) →
        gamma interp S g
          (computeMac (trMsgKeys s (kdfCk (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2).2).macKey
            (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB)) msg1.wire) ≠
          gamma interp S g msg1.mac := by
      intro s hs htag
      rw [gamma_computeMac_trMsgKeys_real S g hReal,
          hseedB_g, hik0s_g, hik1s_g, hwire1, hmac1] at htag
      have hbad : bobSaltNeMac (gamma interp S g s) = true := by
        rcases hs with h | h | h | h | h <;> rw [h]
        · exact hmac_c.2.2.1
        · exact hmac_c.2.2.2.1
        · exact hmac_c.2.2.2.2.1
        · exact hmac_c.2.2.2.2.2.1
        · exact hmac_c.2.2.2.2.2.2.1
      unfold bobSaltNeMac at hbad
      rw [computeTrMacPureFast_eq, htag] at hbad; simp at hbad
    rcases hmac_forg with ⟨ctx, hctx, seed, hseed, k, hk, htag, _, hnoHonest⟩ |
        ⟨ctx, hctx, seed, hseed, k, hk, htag, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, hcol0⟩
    · rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
        ⟨hpIk, hmIk, _, hown, hsd⟩ | ⟨hpIk, hmIk, _, hown, hsd⟩
      · rw [hsd] at hseed; injection hseed with hsd_eq; subst hsd_eq
        rw [hown] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        have hcov : aliceSaltCovered (gamma interp S g k) = true := by
          rcases hk with rfl | rfl
          · rw [hrk_a0]; exact hmac_c.1
          · rw [hrk_a1]; exact hmac_c.2.1
        unfold aliceSaltCovered at hcov
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hcov
        rcases hcov with ((hs8 | hs100) | hs126) | hmac_ne
        · exact hnoHonest DY.Spqr.zeroKey List.mem_cons_self
            (trMsgKeys_gamma_congr_salt hReal (tzKey.gamma_eq.trans hs8.symm))
        · exact hnoHonest (key0Clean cls₀) (List.mem_cons_of_mem _ List.mem_cons_self)
            (trMsgKeys_gamma_congr_salt hReal (w.out0.pqKey.gamma_eq.trans hs100.symm))
        · exact hnoHonest (key1Clean cls₀)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (trMsgKeys_gamma_congr_salt hReal (w.out1.pqKey.gamma_eq.trans hs126.symm))
        · rw [computeTrMacPureFast_eq] at hmac_ne
          rw [hpIk, hmIk, gamma_computeMac_trMsgKeys_real S g hReal,
              hseedA_g, hik1s_g, hik0s_g, hwire1, hmac1] at htag
          exact hmac_ne htag
      · rw [hsd] at hseed; injection hseed with hsd_eq; subst hsd_eq
        rw [hpIk, hmIk] at htag
        rw [hown] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact hbob_ne _ (Or.inl hrk_b2) htag
        · exact hbob_ne _ (Or.inr (Or.inl hrk_b3)) htag
    · have hctx_alice : seed = (kdfCk (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2).2 := by
        rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
          ⟨_, _, _, _, hsd⟩ | ⟨hpIk, hmIk, _, hown, hsd⟩
        · rw [hsd] at hseed; exact Option.some.inj hseed.symm
        · exfalso
          rw [hsd] at hseed; injection hseed with hsd_eq; subst hsd_eq
          rw [hpIk, hmIk] at htag
          rw [hown] at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact hbob_ne _ (Or.inl hrk_b2) htag
          · exact hbob_ne _ (Or.inr (Or.inl hrk_b3)) htag
      subst hctx_alice
      rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx₀ with
        ⟨_, _, _, _, hsd₀⟩ | ⟨hpIk₀, hmIk₀, _, hown₀, hsd₀⟩
      · rw [hsd₀] at hseed₀; injection hseed₀ with hsd₀_eq; subst hsd₀_eq
        exact hne_seed rfl
      · rw [hsd₀] at hseed₀; injection hseed₀ with hsd₀_eq
        rcases hcol0 with ⟨salt₀, hsalt₀, htag₀⟩ | ⟨pIk₀, mIk₀, salt₀, w₀, hmac_eq, _⟩
        · subst hsd₀_eq
          rw [hpIk₀, hmIk₀] at htag₀
          rw [hown₀] at hsalt₀
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsalt₀
          rcases hsalt₀ with (rfl | rfl) | (rfl | rfl | rfl)
          · exact hbob_ne _ (Or.inl hrk_b2) htag₀
          · exact hbob_ne _ (Or.inr (Or.inl hrk_b3)) htag₀
          · exact hbob_ne _ (Or.inr (Or.inr (Or.inl tzKey.gamma_eq))) htag₀
          · exact hbob_ne _ (Or.inr (Or.inr (Or.inr (Or.inl w.out0.pqKey.gamma_eq)))) htag₀
          · exact hbob_ne _ (Or.inr (Or.inr (Or.inr (Or.inr w.out1.pqKey.gamma_eq)))) htag₀
        · have hex1 : extractMacSeed? msg1.mac = some (kdfCk (stB2Clean cls₀).cks).2 :=
            extractMacSeed?_computeMac _ _ _ _ _
          have hex2 : extractMacSeed? msg1.mac = some seed₀ := by
            rw [hmac_eq]; exact extractMacSeed?_computeMac _ _ _ _ _
          have hseed_eq : (kdfCk (stB2Clean cls₀).cks).2 = seed₀ :=
            Option.some.inj (hex1.symm.trans hex2)
          have hseed1_g : gamma interp S g (kdfCk (stB2Clean cls₀).cks).2 = realDagBytes 124 :=
            w.out1.seed.gamma_eq
          have hg_eq : realDagBytes 124 = realDagBytes 146 := by
            rw [← hseed1_g, hseed_eq, ← hsd₀_eq, hseedB_g]
          have hne_124_146 : realDagBytes 124 ≠ realDagBytes 146 :=
            bne_iff_ne.mp hmac_c.2.2.2.2.2.2.2
          exact hne_124_146 hg_eq

/-! ## 4. Top-Level `.recv` Non-Collision Across `rcprTrace` -/

private theorem not_nextEventCollides_ev2_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis (rcprTrace.take 2)) :
    ¬ NextEventCollides interp r S g ss vis (rcprTrace.take 2) (ev 2) := by
  obtain ⟨p2, hp2⟩ := ev2_has_preKey
  obtain ⟨⟨body2, hin2⟩, _⟩ := parsePreKeyWire_cons_and_tryFrom hp2
  have hp2_wire : parsePreKeyWire (wirePrekeyTag :: body2) = some p2 := hin2 ▸ hp2
  have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hfit hex.1
  have hex_clean := explains_ssClean_le5_real (k := 2) (by decide) hfit hSpqr hghost
  have hno_recv : (rcprTrace.take 2).all noRecvEvent = true := by
    rw [rcprTrace_take_succ (by decide : 1 < 5), rcprTrace_take_succ (by decide : 0 < 5)]
    change ([.run (ev 0), .run (ev 1)] : List CliEvent).all _ = true
    simp [noRecvEvent, ev0_cmd_and_exit.2.1, ev1_party_cmd.2]
  have hNotKnown := not_knownBaseKeyOn_of_no_recv (p := p2) hfit.1.1.1 hex hno_recv
  have hNoRead := not_readCollisionCli_ssClean_2_real (interp := interp) r S (rcprTrace.take 2)
  have hrep2 : ⟨o1.ek, o1.ct, m0Clean cls₀⟩ ∈
      preKeyRepresentationsOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 2)) (wirePrekeyTag :: body2) :=
    hin2 ▸ (cleanPreKeyRep_mem_2_real hfit hSpqr hghost).1
  have hNoBob := not_bobStartCollides_real hfit hSpqr hghost hp2
  exact not_nextEventCollides_accepted_prekey ev2_party_cmd.2 hin2 hp2_wire hNotKnown
    (not_preKeyStartCollidesOrRejects_of_clean hex_clean hNoRead hrep2 hNoBob)

private theorem not_nextEventCollides_ev4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis (rcprTrace.take 4)) :
    ¬ NextEventCollides interp r S g ss vis (rcprTrace.take 4) (ev 4) := by
  obtain ⟨_, _, body4, _, hin4, _, _, _⟩ := ev4_whisper
  have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hfit hex.1
  have hex_clean := explains_ssClean_le5_real (k := 4) (by decide) hfit hSpqr hghost
  have hNoRead := not_readCollisionCli_ssClean_4_real S (rcprTrace.take 4) hfit
  have ht4 : m1Clean cls₀ ∈
      recvRepresentationsOn interp S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 4)) body4 := by
    have hm4 := m1Clean_mem_recvRepresentationsOn_4_real hfit hSpqr hghost
    rwa [hin4, List.drop_succ_cons, List.drop_zero] at hm4
  have hAcc := accepts_ssClean_4_real hfit hSpqr hghost
  have hNoRecv := not_recvCollisionOn_real hfit hSpqr hghost
  have hNoResel := not_reselectCollisionOn_real hfit hSpqr hghost
  exact not_nextEventCollides_accepted_whisper ev4_party_cmd.2 hin4
    hex_clean hNoRead ht4 hAcc hNoRecv hNoResel

public theorem rcprTrace_eq_list :
    rcprTrace =
      [ .run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4),
        .env (.leak "alice" rcprLeakKey1),
        .env (.leak "alice" rcprSpqrState1),
        .run rcprStopEv ] := by
  change cliTrace.take 5 ++ _ = _
  rw [show cliTrace.take 5 = rcprTrace.take 5 from rfl, rcprTrace_take5]
  rfl

public section

theorem not_nextEventCollides_recv_real
    {interp : ExternInterpretation} {W : CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (evs₁ : List CliEvent) (ev₀ : RunEvent)
    (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hsplit : rcprTrace = evs₁ ++ .run ev₀ :: evs₂)
    (hex : Explains interp r S g ss vis evs₁)
    (hrecv : ∃ peer, ev₀.cmd = .recv peer) :
    ¬ NextEventCollides interp r S g ss vis evs₁ ev₀ := by
  have hlist := rcprTrace_eq_list.symm.trans hsplit
  rcases evs₁ with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨rfl, _⟩
    obtain ⟨_, hcmd⟩ := hrecv; rw [ev0_cmd_and_exit.2.1] at hcmd; cases hcmd
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨rfl, rfl, _⟩
    obtain ⟨_, hcmd⟩ := hrecv; rw [ev1_party_cmd.2] at hcmd; cases hcmd
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨rfl, rfl, rfl, _⟩
    have ht2 : [.run (ev 0), .run (ev 1)] = rcprTrace.take 2 := by
      have h2 := congrArg (List.take 2) rcprTrace_take5
      rw [List.take_take, Nat.min_eq_left (by decide)] at h2
      exact h2.symm
    rw [ht2] at hex ⊢
    exact not_nextEventCollides_ev2_real hfit hSpqr hex
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨rfl, rfl, rfl, rfl, _⟩
    obtain ⟨_, hcmd⟩ := hrecv; rw [ev3_party_cmd.2] at hcmd; cases hcmd
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
    have ht4 : [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)] = rcprTrace.take 4 := by
      have h4 := congrArg (List.take 4) rcprTrace_take5
      rw [List.take_take, Nat.min_eq_left (by decide)] at h4
      exact h4.symm
    rw [ht4] at hex ⊢
    exact not_nextEventCollides_ev4_real hfit hSpqr hex
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
    rcases hlist with ⟨_, _, _, _, _, hbad, _⟩; cases hbad
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
    rcases hlist with ⟨_, _, _, _, _, _, hbad, _⟩; cases hbad
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
    rcases hlist with ⟨_, _, _, _, _, _, _, rfl, _⟩
    exact nextEventCollides_AutoFalse rfl
  · have hlen := congrArg List.length hlist
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen; omega

end

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
