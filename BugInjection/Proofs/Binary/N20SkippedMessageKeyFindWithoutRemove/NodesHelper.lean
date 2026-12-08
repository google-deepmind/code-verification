/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanB
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2CleanState
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Comparse
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Part2DSetup
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Trials
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
`+Δ` shift helpers for `N20SkippedMessageKeyFindWithoutRemove.Nodes`:
- `no_pqxdh_post_tr3Clean`, `no_pqxdh_post_tr4Clean`, `tr3Clean_sent_25_26_44`;
- `macLenOk_m1Clean`, `macLenOk_m2Clean`;
- `bobTrials_c2_eq_local`, `whisperTrials_c1_cases_local`;
- `n20_shiftTermOk_all`, `n20_dhFlipKeysOk_all` (structural, zero `Ord`);
- `extraAndDhDisjoint_n20_call3` and `extraAndDhDisjoint_n20_call4` (via `rfl_kernel`
  `shiftExtraLeavesDisjointBool` + `pkCandsN20` uniqueness certificates on `cleanMasterCsLit`).
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (AliceHandshakeOut PQXDHState)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields kyberEncapsSymbol preKeySpqrIndex)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac consumeMessageKey createChain findRecvChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte messageVersion recvHalfStep spqrA2B
   spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup TrialCtx VisEntry
   assumedInjective availableStates bobTrials concretizeAll concretizeKemEncap concretizeKemSS
   concretizeSym gamma gamma' honestSaltsOf node ofByteArray opaqueNode ownKeys plaintextTerms
   prefixTerms principalTerms randTerm runTrace setupPublic setupRandoms setupSecret setupTrace
   spqrKeyNode storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli
  (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberE1 compKyberPk compKyberPk_length compKyberSs1)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_snd_real gamma'_kemPk gamma'_literalToBytes gamma'_randTerm_nz
   gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real gamma_concat
   gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz gamma_trunc8 hmacSha256Fast
   interp_x25519Dh_real interp_x25519Pub_real x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (
  CleanTmplBundle FitsPins SafeEntryReal SafeMemoReal
  availableStates_eq_of_parties availableStates_tr4Clean_mem bobTrials_eq_of_parties
  bs_coins1 bs_coins2 bs_pqskB bs_pt1 bs_pt2 bs_zero32
  cert_cksB3 cert_ct1 cert_ct2 cert_dh1 cert_dh2 cert_dh3 cert_dhBob cert_dhInit cert_dhSelfA
  cert_dhsAPk cert_dhsBPk cert_ekPk cert_ikAPk cert_ikBPk cert_keysCk cert_keysPqr cert_keysRk
  cert_pqPrk cert_rkB3 cert_seed1 cert_seed2 cert_selfACk1 cert_selfACkr cert_selfAPrk
  cert_selfARk cert_selfASeed cert_spkBPk cert_stA0Cks cert_stA0Prk cert_stA0Rk cert_stA1Cks
  cert_stA2Cks cert_stBPrk
  cert_tg36_ck cert_tg36_fmac cert_tg36_iv cert_tg36_mk cert_tg36_prk
  cert_tg45_ck cert_tg45_fmac cert_tg45_iv cert_tg45_mk cert_tg45_prk
  cert_tg60_ck cert_tg60_fmac cert_tg60_iv cert_tg60_mk cert_tg60_prk
  cert_tg66_ck cert_tg66_fmac cert_tg66_iv cert_tg66_mk cert_tg66_prk
  cert_tg72_ck cert_tg72_fmac cert_tg72_iv cert_tg72_mk cert_tg72_prk
  cert_tg78_ck cert_tg78_fmac cert_tg78_iv cert_tg78_mk cert_tg78_prk
  cert_tg84_ck cert_tg84_fmac cert_tg84_iv cert_tg84_mk cert_tg84_prk
  cert_tg90_ck cert_tg90_fmac cert_tg90_iv cert_tg90_mk cert_tg90_prk
  cert_tg96_ck cert_tg96_fmac cert_tg96_iv cert_tg96_mk cert_tg96_prk
  cksB3Clean cleanMasterCs cleanMasterCsLit cleanMasterCs_eq_lit cleanPts cleanShapeFn
  cleanTmplBundle_of_fits coins1Clean coins2Clean compKyberRow1_encaps_decaps csRands
  dagBytes dagBytes69_eq_compKyberE1 dagBytes71_eq_compKyberSs1 dhsBClean
  ev1 ev2 gClean honestSaltsOf_ss3Clean honestSaltsOf_ss4Clean
  ikAPkClean ikASkClean ikBPkClean ikBSkClean
  lit_cksB3 lit_ct1 lit_ct2 lit_dh1 lit_dh2 lit_dh3 lit_dhBob lit_dhInit lit_dhSelfA
  lit_dhsAPk lit_dhsBPk lit_ekPk lit_ikAPk lit_ikBPk lit_keysCk lit_keysPqr lit_keysRk
  lit_pqPrk lit_rkB3 lit_seed1 lit_seed2 lit_selfACk1 lit_selfACkr lit_selfAPrk lit_selfARk
  lit_selfASeed lit_spkBPk lit_stA0Cks lit_stA0Prk lit_stA0Rk lit_stA1Cks lit_stA2Cks lit_stBPrk
  lit_tg36_ck lit_tg36_fmac lit_tg36_iv lit_tg36_mk lit_tg36_prk
  lit_tg45_ck lit_tg45_fmac lit_tg45_iv lit_tg45_mk lit_tg45_prk
  lit_tg60_ck lit_tg60_fmac lit_tg60_iv lit_tg60_mk lit_tg60_prk
  lit_tg66_ck lit_tg66_fmac lit_tg66_iv lit_tg66_mk lit_tg66_prk
  lit_tg72_ck lit_tg72_fmac lit_tg72_iv lit_tg72_mk lit_tg72_prk
  lit_tg78_ck lit_tg78_fmac lit_tg78_iv lit_tg78_mk lit_tg78_prk
  lit_tg84_ck lit_tg84_fmac lit_tg84_iv lit_tg84_mk lit_tg84_prk
  lit_tg90_ck lit_tg90_fmac lit_tg90_iv lit_tg90_mk lit_tg90_prk
  lit_tg96_ck lit_tg96_fmac lit_tg96_iv lit_tg96_mk lit_tg96_prk
  localAliceStartState localAliceStartTr localEncMsg localEncState localEncTr
  m1Clean m2Clean mkAi mkNai mkPt msg1Clean msg2Clean oClean ownKeys_eq_of_parties
  p_c2 parse_m1Clean parse_m2Clean plaintextTerms_vis3Clean plaintextTerms_vis4Clean
  pqm1Clean pqm2Clean pqpkBClean pqskBClean pqxdhLblFast
  r0 recvChainB3Clean rkB3Clean runTrace_ss3Clean runTrace_ss4Clean
  safeMemoReal_allStates safeMemoReal_storedSecrets_tr3Clean salt1Clean salt2Clean
  sendTerms_vis3Clean sendTerms_vis4Clean setup setupPublic_eq_of_fits setupRandoms_r0_eq
  setupSent_r0_eq setupTrace_r0_len setup_kyberPk_eq_compKyberPk
  skippedKeyStored_tr4Clean_only slowNat_pos_split spkBPkClean spkBSkClean
  spqrA1Clean spqrA2Clean spqrB0Clean spqrB3Clean spqrEmptyMsg_sendMsg_false
  spqrKeyB3Clean spqrKeyC2TrialClean ss3Clean ss4Clean
  stA0Clean stA1Clean stA2Clean stB3Clean stB4Clean
  storedSecrets_tr3Clean_eq storedSecrets_tr4Clean_eq storedStates_eq_of_parties
  storedStates_tr3Clean_eq storedStates_tr4Clean_eq tgLit tr1Clean tr2Clean tr2Clean_len tr3Clean tr4Clean
  vis3Clean vis4Clean wmkLblFast wrLblFast x25519LowOrder_dhPk_false
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (at?_append_other_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (
  bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil
  serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
  slowString_serialize_eq uint32_serialize_singleton view_pack_none x25519Key_dhPk_eq
)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux (memo_entry_inv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (
  recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots
)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (bobAgreement_honest createChain_comm encSig)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (MacLenOk macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo (
  ExtraLeavesDisjoint ofByteArray_toUTF8_eq_shift shiftExtraLeavesDisjointBool
  shiftExtraLeavesKg shiftPqxdhSerNameBytes shiftUtf8HwBytes
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd (
  DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
  dhFlipKeysOk_concat dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2
  dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemPk
  dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_mono dhFlipKeysOk_pqxdhIkm
  dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk dhFlipKeysOk_spqrInit
  dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSend dhFlipKeysOk_sym dhFlipKeysOk_trHonestWireMsg
  dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots dhFlipKeysOk_trialTerms
  shiftTermOk_agree_of_transparent shiftTermOk_computeMac shiftTermOk_concat
  shiftTermOk_createChain_of_transparent shiftTermOk_dhPk shiftTermOk_kdfCk
  shiftTermOk_kemEncap shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit
  shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ge18
  shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk shiftTermOk_spqrInit
  shiftTermOk_spqrRecvSt shiftTermOk_spqrSend shiftTermOk_sym shiftTermOk_trHonestWireMsg
  shiftTermOk_trMsgKeys shiftTermOk_trStateProxyRoots shiftTermOk_trialTerms
)

/-! ## 1. Post-Setup `PQXDHState` Absence & `tr3Clean` Sent Handles -/

private theorem compKyberE1_length : compKyberE1.length = 32 := by decide +kernel

theorem no_pqxdh_post_tr3Clean (cl1 cl2 : Nat) :
    ∀ i, 22 ≤ i → (tr3Clean cl1 cl2).getLocalStateAt PQXDHState i = none := by
  intro i hi
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((tr3Clean cl1 cl2).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by
    rw [h]; rfl
  unfold tr3Clean tr2Clean tr1Clean localEncTr localAliceStartTr
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length (setupTrace r0) (by rw [setupTrace_r0_len]; omega)

theorem no_pqxdh_post_tr4Clean (cl1 cl2 : Nat) :
    ∀ i, 22 ≤ i → (tr4Clean cl1 cl2).getLocalStateAt PQXDHState i = none := by
  intro i hi
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((tr4Clean cl1 cl2).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by
    rw [h]; rfl
  unfold tr4Clean tr3Clean tr2Clean tr1Clean localEncTr localAliceStartTr
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length (setupTrace r0) (by rw [setupTrace_r0_len]; omega)

private theorem at?_append_eq_of_eq_local {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : tr.length = i) :
    (tr.append e).at? i = some e := by
  subst hi; exact DY.Trace.at?_append tr e

private theorem length_append_entry_local {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) : (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem tr3Clean_sent_25_26_44 :
    (tr3Clean 64 64).getMessageSentAt 25 = some oClean.ek ∧
    (tr3Clean 64 64).getMessageSentAt 26 = some oClean.ct ∧
    (tr3Clean 64 64).getMessageSentAt 44 = some (m2Clean 64 64) := by
  simp only [DY.Trace.getMessageSentAt_eq_1]
  have h1len : tr1Clean.length = 31 := by
    unfold tr1Clean localAliceStartTr
    simp only [length_append_entry_local, setupTrace_r0_len]
  have h2len : (tr2Clean 64).length = 38 := tr2Clean_len 64
  refine ⟨?_, ?_, ?_⟩
  · unfold tr3Clean tr2Clean localEncTr
    repeat rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
      (by simp only [length_append_entry_local, h1len]; omega)]
    unfold tr1Clean localAliceStartTr
    iterate 5 rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
      (by simp only [length_append_entry_local, setupTrace_r0_len]; omega)]
    rw [at?_append_eq_of_eq_local _ _ (by simp only [length_append_entry_local, setupTrace_r0_len])]
  · unfold tr3Clean tr2Clean localEncTr
    repeat rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
      (by simp only [length_append_entry_local, h1len]; omega)]
    unfold tr1Clean localAliceStartTr
    iterate 4 rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
      (by simp only [length_append_entry_local, setupTrace_r0_len]; omega)]
    rw [at?_append_eq_of_eq_local _ _ (by simp only [length_append_entry_local, setupTrace_r0_len])]
  · have h44 : (44 : Nat) = (tr2Clean 64).length + 6 := by rw [tr2Clean_len]
    rw [h44]; unfold tr3Clean m2Clean coins2Clean
    have h39 : (39 : Nat) = (tr2Clean 64).length + 1 := by rw [tr2Clean_len]
    have h38 : (38 : Nat) = (tr2Clean 64).length := (tr2Clean_len 64).symm
    rw [h39, h38]; unfold localEncTr; dsimp only
    rw [at?_append_eq_of_eq_local _ _ (by simp only [length_append_entry_local])]

/-! ## 2. `MacLenOk`, `bobTrials`, & `whisperTrials` Classification -/

theorem macLenOk_m1Clean : MacLenOk (msg1Clean 64).mac := macLenOk_computeMac _ _ _ _
theorem macLenOk_m2Clean : MacLenOk (msg2Clean 64 64).mac := macLenOk_computeMac _ _ _ _

theorem bobTrials_c2_eq_local {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∃ ownS,
      bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
        [{ peerIk := stA0Clean.myIk,
           myIk := stA0Clean.peerIk,
           extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                     stA0Clean.cks, (stA2Clean 64 64).cks,
                     (kdfCk stA0Clean.cks).2],
           ownSalts := [ownS],
           seed? := some (kdfCk (stA1Clean 64).cks).2 }] := by
  rw [bobTrials_eq_of_parties hp.ha hp.hb hp.hopk tr _ _ _ (by decide)]
  have hp_pre : p_c2.preKeyId = none := by decide
  have hikA : r0.ikAPubTerm = ikAPkClean := by
    unfold ProtocolSetup.ikAPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBPub : r0.ikBPubTerm = ikBPkClean := by
    unfold ProtocolSetup.ikBPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBSec : r0.ikBSecTerm = ikBSkClean := by
    unfold ProtocolSetup.ikBSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hspkSec : r0.spkSecTerm = spkBSkClean := by
    unfold ProtocolSetup.spkSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hpqskSec : r0.pqskSecTerm = pqskBClean := by
    unfold ProtocolSetup.pqskSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hkeys :
      (let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskBClean oClean.ct)).getD
        (DY.PQKem.kemRejKey pqskBClean oClean.ct)
       DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
         (DY.Libsignal.PQXDH.agree ikAPkClean spkBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek ikBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek spkBSkClean)
         none ss)) = oClean.keys := by
    have hba := bobAgreement_honest ikASkClean (randTerm 22 32) ikBSkClean spkBSkClean pqskBClean
      (randTerm 23 32)
    have hlen := setupTrace_r0_len
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut; dsimp only; rw [hlen]
    unfold DY.Libsignal.PQXDH.bobAgreement at hba
    exact Option.some.inj hba
  have hcc :
      (createChain oClean.keys.rk (msg2Clean 64 64).ratchetKey spkBSkClean).2 = stA0Clean.cks := by
    change (createChain oClean.keys.rk (dhPk stA0Clean.dhs) spkBSkClean).2 = stA0Clean.cks
    rw [createChain_comm]; rfl
  have hguard :
      (!(decide (DY.X25519.leValue (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) <
            DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) &&
          !DY.Libsignal.PQXDH.x25519LowOrder oClean.ek &&
          decide ((msg2Clean 64 64).version = messageVersion) &&
          !DY.X25519.isLowOrderKey (p_c2.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) &&
          !DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey &&
          (none : Option DY.Bytes).all fun s => !DY.Libsignal.PQXDH.opkUsedB tr r0.bob (dhPk s))) =
        false := by
    have hlow_ek : DY.Libsignal.PQXDH.x25519LowOrder oClean.ek = false := by
      unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
      dsimp only; rw [setupTrace_r0_len]; exact x25519LowOrder_dhPk_false (randTerm 22 32)
    have hlow_rk : DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey = false :=
      x25519LowOrder_dhPk_false stA0Clean.dhs
    have hver : (msg2Clean 64 64).version = messageVersion := rfl
    rw [hlow_ek, hlow_rk, hver]; dsimp only [Option.all]; decide +kernel
  have hp_idx : preKeySpqrIndex p_c2 = 2 := by decide +kernel
  obtain ⟨st_own, ownS, hown⟩ : ∃ st_own ownS,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (msg2Clean 64 64).pqRatchet 2 = some (st_own, ownS) := by
    change ∃ st_own ownS,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (pqm2Clean 64 64) 2 = some (st_own, ownS)
    unfold DY.Spqr.spqrRecv pqm2Clean spqrB2A DY.Spqr.spqrInit
    rw [spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? (DY.Spqr.encodeSpqrDirectionParams .b2a) = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
        DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes,
        DY.Literal.CanMkLiteral.literalToBytes, _root_.DY.BytesView.view_pack,
        DY.Spqr.Direction.toByte]
    rw [hdir]; exact ⟨_, _, rfl⟩
  have hcons :
      consumeMessageKey
        { ratchetKey := (msg2Clean 64 64).ratchetKey, chainKey := stA0Clean.cks, index := 0, rIdx := 2 }
        (msg2Clean 64 64).counter =
      some ((kdfCk (stA1Clean 64).cks).2, recvChainB3Clean 64 64) := rfl
  refine ⟨ownS, ?_⟩
  unfold bobTrials
  rw [hp_pre, hikA, hikBPub, hikBSec, hspkSec, hpqskSec]
  dsimp only [Option.map]; rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hkeys, hcc, hp_idx, hcons, hown]; rfl

theorem whisperTrials_c1_cases_local {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r)
    (hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey) :
    ∀ ctx ∈ whisperTrials interp r S (gClean g) (tr4Clean 64 64) (msg1Clean 64),
      (ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
       (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                     (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
        ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
       ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
      (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
      (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
       ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2) := by
  have hspk_ne_dhs : oClean.spk ≠ (msg1Clean 64).ratchetKey :=
    fun h => hspk_ne_dhs_γ (congrArg _ h)
  have hlow : DY.X25519.x25519LowOrder (msg1Clean 64).ratchetKey = false :=
    x25519LowOrder_dhPk_false stA0Clean.dhs
  have hfindA0 : findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey = none := by
    simp [stA0Clean, localAliceStartState, findRecvChain]; exact hspk_ne_dhs
  have hfiltA0 : (stA0Clean.toDRState.recv.filter fun c =>
      decide (gamma interp S (gClean g) c.ratchetKey =
        gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := by
    simp [stA0Clean, localAliceStartState, hspk_ne_dhs_γ]
  have hhalfA0 : recvHalfStep stA0Clean.toDRState (msg1Clean 64).ratchetKey =
      some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
            { ratchetKey := (msg1Clean 64).ratchetKey,
              chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
              index := 0, rIdx := stA0Clean.rIdx + 2 }) := by
    unfold recvHalfStep; rw [hlow]; rfl
  have havail := availableStates_tr4Clean_mem 64 64
  have hsk := skippedKeyStored_tr4Clean_only 64 64
  intro ctx hctx
  have hver : (msg1Clean 64).version = messageVersion := rfl
  have hcnt0 : (msg1Clean 64).counter = 0 := rfl
  unfold whisperTrials at hctx
  rw [availableStates_eq_of_parties hp.ha hp.hb hp.hopk] at hctx
  simp only [hver, ↓reduceIte, List.mem_flatMap] at hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := hctx
  rcases List.mem_append.mp hctx_st with hchain | hsk_mem
  · rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · rw [hfiltA0, hfindA0, hhalfA0] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfilt1 : ((stA1Clean 64).toDRState.recv.filter fun c =>
          decide (gamma interp S (gClean g) c.ratchetKey =
            gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
      have hfind1 : findRecvChain (stA1Clean 64).recv (msg1Clean 64).ratchetKey = none := hfindA0
      have hhalf1 : recvHalfStep (stA1Clean 64).toDRState (msg1Clean 64).ratchetKey =
          some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                { ratchetKey := (msg1Clean 64).ratchetKey,
                  chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                  index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
      rw [hfilt1, hfind1, hhalf1] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfilt2 : ((stA2Clean 64 64).toDRState.recv.filter fun c =>
          decide (gamma interp S (gClean g) c.ratchetKey =
            gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
      have hfind2 : findRecvChain (stA2Clean 64 64).recv (msg1Clean 64).ratchetKey = none := hfindA0
      have hhalf2 : recvHalfStep (stA2Clean 64 64).toDRState (msg1Clean 64).ratchetKey =
          some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                { ratchetKey := (msg1Clean 64).ratchetKey,
                  chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                  index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
      rw [hfilt2, hfind2, hhalf2] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfindB : findRecvChain (stB3Clean 64 64).recv (msg1Clean 64).ratchetKey =
          some (recvChainB3Clean 64 64) := by
        simp [stB3Clean, recvChainB3Clean, findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil,
        List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0, consumeMessageKey,
          show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · simp at hchain
    · have hfindB : findRecvChain (stB4Clean 64 64).recv (msg1Clean 64).ratchetKey =
          some (recvChainB3Clean 64 64) := by
        simp [stB4Clean, stB3Clean, recvChainB3Clean, findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil,
        List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0, consumeMessageKey,
          show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · simp at hchain
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hsk_mem
    have hi_lt : i < (tr4Clean 64 64).length := List.mem_range.mp hi_mem
    cases hev : (tr4Clean 64 64).getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        obtain ⟨rfl, rfl, rfl⟩ := hsk i hi_lt s pk n seed rIdx srcIdx hev
        dsimp only at hi_eq
        split at hi_eq
        · rename_i hcond
          injection hi_eq with hctx_eq; subst hctx_eq
          rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
          · have hc1 : (findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true :=
              hcond.1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 : (findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true :=
              hcond.1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 : (findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true :=
              hcond.1
            rw [hfindA0] at hc1; cases hc1
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
        · cases hi_eq
      | _ => cases hi_eq

/-! ## 3. Pure Computable Mirrors & `ShiftMemoTermOk 22 12` Certificate -/

private def oCleanPure : AliceHandshakeOut :=
  let ek := randTerm 22 32
  let e := randTerm 23 32
  { ikA := dhPk ikASkClean
    ikB := ikBPkClean
    spk := spkBPkClean
    pqpk := pqpkBClean
    opk := none
    ek := dhPk ek
    ct := (DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e).1
    keys := (DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e).2 }

private theorem oClean_eq_pure : oClean = oCleanPure := by
  unfold oClean oCleanPure Symbolic.Swarm.COMPOSED.CompTrace.aliceOut
  dsimp only; rw [setupTrace_r0_len]; rfl

private def stA0CleanPure : TRState :=
  let dhsA := randTerm 24 32
  let (rkA, cksA) := createChain oCleanPure.keys.rk oCleanPure.spk dhsA
  { peer := "bob"
    myIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikA
    peerIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikB
    rk := rkA
    dhs := dhsA
    cks := cksA
    ns := 0
    pn := 0
    sid := DY.Concat.concat (dhPk dhsA) oCleanPure.keys.rk
    initiator := true
    rIdx := 1
    recv := [{ ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 }]
    spqr := DY.Spqr.spqrInit oCleanPure.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }

private theorem stA0Clean_eq_pure : stA0Clean = stA0CleanPure := by
  unfold stA0Clean stA0CleanPure localAliceStartState
  rw [setupTrace_r0_len, oClean_eq_pure]

private def spqrA1CleanPure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (coins1Clean 64)).1
private def salt1CleanPure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (coins1Clean 64)).2.1
private def pqm1CleanPure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (coins1Clean 64)).2.2
private def stA1CleanPure : TRState := localEncState stA0CleanPure (coins1Clean 64)
private def m1CleanPure : DY.Bytes :=
  localEncMsg stA0CleanPure (coins1Clean 64) salt1CleanPure (randTerm 31 32)
private def salt2CleanPure : DY.Bytes := (DY.Spqr.spqrSend spqrA1CleanPure (coins2Clean 64)).2.1
private def pqm2CleanPure : DY.Bytes := (DY.Spqr.spqrSend spqrA1CleanPure (coins2Clean 64)).2.2
private def stA2CleanPure : TRState := localEncState stA1CleanPure (coins2Clean 64)
private def m2CleanPure : DY.Bytes :=
  localEncMsg stA1CleanPure (coins2Clean 64) salt2CleanPure (randTerm 38 32)
private def msg1CleanPure : TRSignalMsg :=
  encSig stA0CleanPure (coins1Clean 64) salt1CleanPure (randTerm 31 32)
private def msg2CleanPure : TRSignalMsg :=
  encSig stA1CleanPure (coins2Clean 64) salt2CleanPure (randTerm 38 32)
private def rkB3CleanPure : DY.Bytes :=
  (createChain stA0CleanPure.rk (dhPk stA0CleanPure.dhs) dhsBClean).1
private def cksB3CleanPure : DY.Bytes :=
  (createChain stA0CleanPure.rk (dhPk stA0CleanPure.dhs) dhsBClean).2
private def recvChainB3CleanPure : RecvChain :=
  { ratchetKey := dhPk stA0CleanPure.dhs, chainKey := stA2CleanPure.cks, index := 2, rIdx := 2 }
private def spqrB0CleanPure : DY.Bytes := DY.Spqr.spqrInit oCleanPure.keys.pqr spqrB2A
private def spqrB3CleanPure : DY.Bytes :=
  ({ st := spqrB0CleanPure, msg := pqm2CleanPure } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def stB3CleanPure : TRState :=
  { peer := "alice", myIk := stA0CleanPure.peerIk, peerIk := stA0CleanPure.myIk,
    rk := rkB3CleanPure, dhs := dhsBClean, cks := cksB3CleanPure, ns := 0, pn := 0,
    sid := stA0CleanPure.sid, initiator := false, rIdx := 2,
    recv := [recvChainB3CleanPure], spqr := spqrB3CleanPure }

private theorem salt1Clean_eq_pure : salt1Clean 64 = salt1CleanPure := by
  unfold salt1Clean salt1CleanPure; rw [stA0Clean_eq_pure]
private theorem spqrA1Clean_eq_pure : spqrA1Clean 64 = spqrA1CleanPure := by
  unfold spqrA1Clean spqrA1CleanPure; rw [stA0Clean_eq_pure]
private theorem salt2Clean_eq_pure : salt2Clean 64 64 = salt2CleanPure := by
  unfold salt2Clean salt2CleanPure; rw [spqrA1Clean_eq_pure]
private theorem pqm2Clean_eq_pure : pqm2Clean 64 64 = pqm2CleanPure := by
  unfold pqm2Clean pqm2CleanPure; rw [spqrA1Clean_eq_pure]
private theorem stA1Clean_eq_pure : stA1Clean 64 = stA1CleanPure := by
  unfold stA1Clean stA1CleanPure; rw [stA0Clean_eq_pure]
private theorem m1Clean_eq_pure : m1Clean 64 = m1CleanPure := by
  unfold m1Clean m1CleanPure; rw [stA0Clean_eq_pure, salt1Clean_eq_pure]
private theorem stA2Clean_eq_pure : stA2Clean 64 64 = stA2CleanPure := by
  unfold stA2Clean stA2CleanPure; rw [stA1Clean_eq_pure]
private theorem m2Clean_eq_pure : m2Clean 64 64 = m2CleanPure := by
  unfold m2Clean m2CleanPure; rw [stA1Clean_eq_pure, salt2Clean_eq_pure]
private theorem msg1Clean_eq_pure : msg1Clean 64 = msg1CleanPure := by
  unfold msg1Clean msg1CleanPure; rw [stA0Clean_eq_pure, salt1Clean_eq_pure]
private theorem msg2Clean_eq_pure : msg2Clean 64 64 = msg2CleanPure := by
  unfold msg2Clean msg2CleanPure; rw [stA1Clean_eq_pure, salt2Clean_eq_pure]
private theorem pqm1Clean_eq_pure : pqm1Clean 64 = pqm1CleanPure := by
  unfold pqm1Clean pqm1CleanPure; rw [stA0Clean_eq_pure]
private def spqrA2CleanPure : DY.Bytes := (DY.Spqr.spqrSend spqrA1CleanPure (coins2Clean 64)).1
private theorem spqrA2Clean_eq_pure : spqrA2Clean 64 64 = spqrA2CleanPure := by
  unfold spqrA2Clean spqrA2CleanPure; rw [spqrA1Clean_eq_pure]
private theorem rkB3Clean_eq_pure : rkB3Clean = rkB3CleanPure := by
  unfold rkB3Clean rkB3CleanPure; rw [stA0Clean_eq_pure]
private theorem cksB3Clean_eq_pure : cksB3Clean = cksB3CleanPure := by
  unfold cksB3Clean cksB3CleanPure; rw [stA0Clean_eq_pure]
private theorem recvChainB3Clean_eq_pure : recvChainB3Clean 64 64 = recvChainB3CleanPure := by
  unfold recvChainB3Clean recvChainB3CleanPure; rw [stA0Clean_eq_pure, stA2Clean_eq_pure]
private theorem spqrB3Clean_eq_pure : spqrB3Clean 64 64 = spqrB3CleanPure := by
  unfold spqrB3Clean spqrB3CleanPure spqrB0Clean spqrB0CleanPure
  rw [oClean_eq_pure, pqm2Clean_eq_pure]
private theorem stB3Clean_eq_pure : stB3Clean 64 64 = stB3CleanPure := by
  unfold stB3Clean stB3CleanPure rkB3Clean rkB3CleanPure cksB3Clean cksB3CleanPure
    recvChainB3Clean recvChainB3CleanPure spqrB3Clean spqrB3CleanPure spqrB0Clean spqrB0CleanPure
  rw [stA0Clean_eq_pure, stA2Clean_eq_pure, oClean_eq_pure, pqm2Clean_eq_pure]

@[expose] def n20DhKeys3 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32]

@[expose] def n20DhKeys4 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32, dhsBClean]

open BugInjection.Proofs.Binary.NodesMemoCommon
  (MemoAll ShiftBothOk eq_false_of_not_eq_true forceExtraLeaves forceExtraLeaves_eq
   memoAll_agree_dhPk memoAll_bool_serialize memoAll_concat memoAll_dhPk memoAll_dh_pack
   memoAll_hkdfBlock1 memoAll_hkdfBlock2 memoAll_hkdfBlock3 memoAll_kdf memoAll_kemEncap_fst
   memoAll_kemEncap_snd memoAll_kemPk memoAll_lit memoAll_rand memoAll_recvTailTerm
   memoAll_serialize_pqxdh memoAll_slowNat_serialize memoAll_slowString_serialize memoAll_spqrInit
   memoAll_spqrRecvState memoAll_spqrSendMsg memoAll_spqrSendState memoAll_spqrSend_key
   memoAll_symEnc memoAll_trWireMsg memoAll_trialTerms memoAll_trunc8 memoAll_uint32_serialize
   shiftBothOk_agree_rand shiftBothOk_concat shiftBothOk_createChain_rand shiftBothOk_dhPk
   shiftBothOk_kdfCk shiftBothOk_kemEncap shiftBothOk_kemPk_16 shiftBothOk_lit shiftBothOk_mono
   shiftBothOk_pqxdhIkm shiftBothOk_pqxdhKdf shiftBothOk_rand shiftBothOk_rand_ge18
   shiftBothOk_serializedIk shiftBothOk_spqrInit shiftBothOk_spqrRecvSt shiftBothOk_spqrSend
   shiftBothOk_sym shiftBothOk_trHonestWireMsg shiftBothOk_trMsgKeys shiftBothOk_trStateProxyRoots
   shiftBothOk_trialTerms shiftBothOk_computeMac)

private theorem shiftBothOk_localEncSig {P : DY.Bytes → Prop} {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : ShiftBothOk P st.myIk) (hpeer : ShiftBothOk P st.peerIk)
    (hdhs : ShiftBothOk P st.dhs) (hcks : ShiftBothOk P st.cks)
    (hspqr : ShiftBothOk P st.spqr) (hcoins : ShiftBothOk P coins)
    (hsalt : ShiftBothOk P salt) (hpt : ShiftBothOk P pt) :
    ShiftBothOk P (encSig st coins salt pt).wire ∧
    ShiftBothOk P (encSig st coins salt pt).ciphertext ∧
    ShiftBothOk P (encSig st coins salt pt).mac ∧
    ShiftBothOk P (localEncMsg st coins salt pt) := by
  have hmk := shiftBothOk_trMsgKeys hsalt (shiftBothOk_kdfCk hcks).2
  have hct : ShiftBothOk P (encSig st coins salt pt).ciphertext :=
    shiftBothOk_sym hmk.1 hmk.2.2 hpt
  have hw : ShiftBothOk P (encSig st coins salt pt).wire :=
    shiftBothOk_trHonestWireMsg st.ns st.pn (shiftBothOk_dhPk hdhs) hct
      (shiftBothOk_spqrSend hspqr hcoins).2.2
  have hmac : ShiftBothOk P (encSig st coins salt pt).mac :=
    shiftBothOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, shiftBothOk_concat hw hmac⟩

private theorem n20_bothOk_all :
    let P := (· ∈ n20DhKeys3)
    let P4 := (· ∈ n20DhKeys4)
    ShiftBothOk P oClean.ek ∧ ShiftBothOk P oClean.ct ∧
    ShiftBothOk P (m1Clean 64) ∧ ShiftBothOk P (m2Clean 64 64) ∧
    ShiftBothOk P (randTerm 31 32) ∧ ShiftBothOk P (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := [ownS],
          seed? := some (kdfCk (stA1Clean 64).cks).2 },
      ShiftBothOk P u) ∧
    (∀ ctx : TrialCtx,
      ((ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
        (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
         ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
        ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
       (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
       (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
        ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2)) →
      ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64) ctx,
        ShiftBothOk P u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) ∧
    (∀ r ∈ trStateProxyRoots ⟨"bob", stB3Clean 64 64⟩, ShiftBothOk P4 r) := by
  intro P P4
  have hP34 : ∀ {t : DY.Bytes}, ShiftBothOk P t → ShiftBothOk P4 t :=
    shiftBothOk_mono fun _ h => by simp [P, P4, n20DhKeys3, n20DhKeys4] at h ⊢; tauto
  have hikA : ShiftBothOk P ikASkClean := shiftBothOk_rand (by decide)
  have hikB : ShiftBothOk P ikBSkClean := shiftBothOk_rand (by decide)
  have hspkB : ShiftBothOk P spkBSkClean := shiftBothOk_rand (by decide)
  have hr22 : ShiftBothOk P (randTerm 22 32) := shiftBothOk_rand_ge18 (by decide)
  have hr23 : ShiftBothOk P (randTerm 23 32) := shiftBothOk_rand_ge18 (by decide)
  have hr24 : ShiftBothOk P (randTerm 24 32) := shiftBothOk_rand_ge18 (by decide)
  have hr31 : ShiftBothOk P (randTerm 31 32) := shiftBothOk_rand_ge18 (by decide)
  have hc1 : ShiftBothOk P (coins1Clean 64) := shiftBothOk_rand_ge18 (by decide)
  have hr38 : ShiftBothOk P (randTerm 38 32) := shiftBothOk_rand_ge18 (by decide)
  have hc2 : ShiftBothOk P (coins2Clean 64) := shiftBothOk_rand_ge18 (by decide)
  have hdhsB : ShiftBothOk P4 dhsBClean := shiftBothOk_rand_ge18 (by decide)
  have hpkSpk : ShiftBothOk P spkBPkClean := shiftBothOk_dhPk hspkB
  have hpk24 := shiftBothOk_dhPk hr24
  have hserA := shiftBothOk_serializedIk (shiftBothOk_dhPk hikA)
  have hserB : ShiftBothOk P (DY.Libsignal.PQXDH.serializedIk ikBPkClean) := shiftBothOk_serializedIk (shiftBothOk_dhPk hikB)
  have hkem := shiftBothOk_kemEncap (P := P) shiftBothOk_kemPk_16 hr23
  have hkeys := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none)
    (shiftBothOk_agree_rand hspkB hikA (by simp [P, n20DhKeys3]) (by simp [P, n20DhKeys3]))
    (shiftBothOk_agree_rand hikB hr22 (by simp [P, n20DhKeys3]) (by simp [P, n20DhKeys3]))
    (shiftBothOk_agree_rand hspkB hr22 (by simp [P, n20DhKeys3]) (by simp [P, n20DhKeys3]))
    (fun _ h => by cases h) hkem.2)
  have hrk0 : ShiftBothOk P oCleanPure.keys.rk := hkeys.1
  have hck0 : ShiftBothOk P oCleanPure.keys.ck := hkeys.2.1
  have hpqr0 : ShiftBothOk P oCleanPure.keys.pqr := hkeys.2.2
  have hchA0 := shiftBothOk_createChain_rand hrk0 hspkB hr24
    (by simp [P, n20DhKeys3]) (by simp [P, n20DhKeys3])
  have hstA0_rk : ShiftBothOk P stA0CleanPure.rk := hchA0.1
  have hstA0_cks : ShiftBothOk P stA0CleanPure.cks := hchA0.2
  have hstA0_sid : ShiftBothOk P stA0CleanPure.sid := shiftBothOk_concat hpk24 hrk0
  have hstA0_spqr : ShiftBothOk P stA0CleanPure.spqr := shiftBothOk_spqrInit hpqr0 (shiftBothOk_lit _)
  have hspqrS1 := shiftBothOk_spqrSend hstA0_spqr hc1
  have hspqrA1 : ShiftBothOk P spqrA1CleanPure := hspqrS1.1
  have hsalt1 : ShiftBothOk P salt1CleanPure := hspqrS1.2.1
  have hstA1_cks : ShiftBothOk P stA1CleanPure.cks := (shiftBothOk_kdfCk hstA0_cks).1
  have hspqrS2 := shiftBothOk_spqrSend hspqrA1 hc2
  have hsalt2 : ShiftBothOk P salt2CleanPure := hspqrS2.2.1
  have hpqm2 : ShiftBothOk P pqm2CleanPure := hspqrS2.2.2
  have hstA2_cks : ShiftBothOk P stA2CleanPure.cks := (shiftBothOk_kdfCk hstA1_cks).1
  have hstA2_spqr : ShiftBothOk P stA2CleanPure.spqr := hspqrS2.1
  have henc1 := shiftBothOk_localEncSig hserA hserB hr24 hstA0_cks hstA0_spqr hc1 hsalt1 hr31
  have henc2 := shiftBothOk_localEncSig hserA hserB hr24 hstA1_cks hspqrA1 hc2 hsalt2 hr38
  have hchB3 := shiftBothOk_createChain_rand (hP34 hstA0_rk) (hP34 hr24) hdhsB
    (by simp [P4, n20DhKeys4]) (by show dhsBClean ∈ n20DhKeys4; simp [n20DhKeys4])
  have hspqrB3 : ShiftBothOk P4 spqrB3CleanPure :=
    shiftBothOk_spqrRecvSt (shiftBothOk_spqrInit (hP34 hpqr0) (shiftBothOk_lit _)) (hP34 hpqm2)
  have hselfCh := shiftBothOk_createChain_rand hstA0_rk hr24 hr24
    (by simp [P, n20DhKeys3]) (by simp [P, n20DhKeys3])
  have hsalts_ok : ∀ s ∈ [DY.Spqr.zeroKey, salt1CleanPure, salt2CleanPure], ShiftBothOk P s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> first | exact shiftBothOk_lit _ | exact hsalt1 | exact hsalt2
  refine ⟨oClean_eq_pure ▸ shiftBothOk_dhPk hr22, oClean_eq_pure ▸ hkem.1,
    m1Clean_eq_pure ▸ henc1.2.2.2, m2Clean_eq_pure ▸ henc2.2.2.2, hr31, hr38, ?_, ?_, ?_, ?_⟩
  · intro ownS u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg2Clean_eq_pure,
        oClean_eq_pure, stA0Clean_eq_pure, stA1Clean_eq_pure, stA2Clean_eq_pure] at hu
    refine shiftBothOk_trialTerms hsalts_ok henc2.1 henc2.2.1 hserA hserB ?_ ?_ u hu
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hrk0 | exact hck0 | exact hpqr0 | exact hstA0_cks | exact hstA2_cks
              | exact (shiftBothOk_kdfCk hstA0_cks).2
    · intro sd hsd; injection hsd with hsd; subst hsd; exact (shiftBothOk_kdfCk hstA1_cks).2
  · intro ctx hctx u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg1Clean_eq_pure] at hu
    rw [stA0Clean_eq_pure, stA2Clean_eq_pure, msg1Clean_eq_pure] at hctx
    rcases hctx with ⟨hp, hm, hex1 | hex2, hs⟩ | ⟨hex, _, hs⟩ | ⟨hp, hm, hex, hs⟩
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          first | exact hselfCh.1 | exact hselfCh.2 | exact (shiftBothOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd; exact (shiftBothOk_kdfCk hselfCh.2).2
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl; exact hselfCh.2; exact (shiftBothOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd; exact (shiftBothOk_kdfCk hselfCh.2).2
    · unfold trialTerms at hu; rw [hex, hs] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hu
      subst hu; exact hstA2_cks
    · refine shiftBothOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserA) (hm ▸ hserB) ?_ ?_ u hu
      · intro e he; rw [hex] at he; cases he
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd; exact (shiftBothOk_kdfCk hstA0_cks).2
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · rw [stA0Clean_eq_pure]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid hstA0_spqr
        fun c hc => by dsimp only [stA0CleanPure] at hc; rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩
    · rw [stA1Clean_eq_pure]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid hspqrA1
        fun c hc => by dsimp only [stA1CleanPure, localEncState, stA0CleanPure] at hc
                       rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩
    · rw [stA2Clean_eq_pure]
      exact shiftBothOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA2_cks hstA0_sid hstA2_spqr
        fun c hc => by dsimp only [stA2CleanPure, stA1CleanPure, localEncState, stA0CleanPure] at hc
                       rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩
  · rw [stB3Clean_eq_pure]
    exact shiftBothOk_trStateProxyRoots _ (hP34 hserB) (hP34 hserA) hchB3.1 hdhsB hchB3.2
      (hP34 hstA0_sid) hspqrB3 fun c hc => by
        dsimp only [stB3CleanPure, recvChainB3CleanPure] at hc
        rw [List.mem_singleton] at hc; subst hc; exact ⟨hP34 hpk24, hP34 hstA2_cks⟩

theorem n20_shiftTermOk_all :
    ShiftTermOk oClean.ek ∧ ShiftTermOk oClean.ct ∧
    ShiftTermOk (m1Clean 64) ∧ ShiftTermOk (m2Clean 64 64) ∧
    ShiftTermOk (randTerm 31 32) ∧ ShiftTermOk (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := [ownS],
          seed? := some (kdfCk (stA1Clean 64).cks).2 },
      ShiftTermOk u) ∧
    (∀ ctx : TrialCtx,
      ((ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
        (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
         ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
        ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
       (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
       (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
        ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2)) →
      ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64) ctx,
        ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩,
              ⟨"alice", stA2Clean 64 64⟩, ⟨"bob", stB3Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) :=
  let h := n20_bothOk_all
  ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1.1,
   fun ownS u hu => (h.2.2.2.2.2.2.1 ownS u hu).1,
   fun ctx hctx u hu => (h.2.2.2.2.2.2.2.1 ctx hctx u hu).1,
   fun ls hls r hr => by
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
     rcases hls with rfl | rfl | rfl | rfl
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.1 _ (by simp) r hr).1
     · exact (h.2.2.2.2.2.2.2.2.2 r hr).1⟩

theorem n20_dhFlipKeysOk_all :
    DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ek ∧ DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ct ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (m1Clean 64) ∧ DhFlipKeysOk (· ∈ n20DhKeys3) (m2Clean 64 64) ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 31 32) ∧ DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 38 32) ∧
    (∀ ownS, ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)
        { peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
          extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                    stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
          ownSalts := [ownS],
          seed? := some (kdfCk (stA1Clean 64).cks).2 },
      DhFlipKeysOk (· ∈ n20DhKeys3) u) ∧
    (∀ ctx : TrialCtx,
      ((ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
        (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
         ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
        ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
       (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
       (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
        ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2)) →
      ∀ u ∈ trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64) ctx,
        DhFlipKeysOk (· ∈ n20DhKeys3) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ n20DhKeys3) r) ∧
    (∀ r ∈ trStateProxyRoots ⟨"bob", stB3Clean 64 64⟩, DhFlipKeysOk (· ∈ n20DhKeys4) r) :=
  let h := n20_bothOk_all
  ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.1.2,
   fun ownS u hu => (h.2.2.2.2.2.2.1 ownS u hu).2,
   fun ctx hctx u hu => (h.2.2.2.2.2.2.2.1 ctx hctx u hu).2,
   fun ls hls r hr => (h.2.2.2.2.2.2.2.2.1 ls hls r hr).2,
   fun r hr => (h.2.2.2.2.2.2.2.2.2 r hr).2⟩

/-! ## 4. Single Kernel Certificate for `ExtraLeavesDisjoint` (Call 3 & Call 4) -/

private def forceCandList : List CandEntry → (List CandEntry → Bool) → Bool
  | [], k => k []
  | c :: rest, k =>
    forceListBV8 c.bytes fun bs =>
    forceCandList rest fun rest' => k ({ c with bytes := bs } :: rest')

private theorem forceCandList_eq :
    ∀ (xs : List CandEntry) (k : List CandEntry → Bool),
      forceCandList xs k = k xs
  | [], _ => rfl
  | c :: rest, k => by
    unfold forceCandList
    rw [forceListBV8_eq, forceCandList_eq]

private theorem cert_extraN20_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceCandList cleanMasterCsLit fun ms =>
     forceExtraLeaves
       (shiftExtraLeavesKg
         ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false) fun ex =>
      shiftExtraLeavesDisjointBool ms [[0x01#8, 0x00#8]] ex &&
      ex.all (fun e => decide (8 ≤ e.2.2.length))) = true := by
  rfl_kernel

private theorem cert_extraN20 :
    shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
        (shiftExtraLeavesKg keygenSetup false) = true ∧
    (shiftExtraLeavesKg keygenSetup false).all (fun e => decide (8 ≤ e.2.2.length)) = true := by
  have h := cert_extraN20_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceCandList_eq, forceExtraLeaves_eq,
      Bool.and_eq_true] at h
  exact h

private theorem gamma_concatPrefixes_append {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      gamma interp S0 g (_root_.Comparse.concatPrefixes ps tail) =
        (ps.flatMap (gamma interp S0 g)) ++ gamma interp S0 g tail
  | [], tail => by rw [concatPrefixes_nil]; simp
  | p :: ps, tail => by
    rw [concatPrefixes_cons, gamma_concat, gamma_concatPrefixes_append ps tail,
        List.flatMap_cons, List.append_assoc]

private theorem suffix_0100_of_slowNat_pos {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} (n : Nat) (hn : 1 ≤ n) :
    [0x01#8, 0x00#8] <:+
      (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).flatMap
        (gamma interp S0 g)) := by
  obtain ⟨mid, hmid⟩ := slowNat_pos_split (n - 1)
  have hne : n = (n - 1) + 1 := by omega
  rw [hne, hmid, List.flatMap_append]
  have htail : ([litByte 1, litByte 0] : List DY.Bytes).flatMap (gamma interp S0 g) = [0x01#8, 0x00#8] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gamma_litByte_eq]; rfl
  rw [htail]
  exact List.suffix_append _ _

private theorem suffix_0100_of_stateAnchorPair {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx) :
    [0x01#8, 0x00#8] <:+
      (gamma interp S0 g (stateAnchorPair ls).1 ++ gamma interp S0 g (stateAnchorPair ls).2) := by
  have hanch : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hlast]
  rw [hanch]; unfold recvTailTerm
  rw [gamma_concatPrefixes_append, List.flatMap_append]
  have hempty : gamma interp S0 g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
    change gamma interp S0 g (DY.Literal.literalToBytes ByteArray.empty) = []
    rw [gamma_literalToBytes_eq]; rfl
  rw [hempty, List.append_nil]
  have h01 := suffix_0100_of_slowNat_pos (interp := interp) (S0 := S0) (g := g) cLast.rIdx hr
  exact List.IsSuffix.trans h01 (List.IsSuffix.trans (List.suffix_append _ _) (List.suffix_append _ _))

private def pkTagsN20 : List Nat := [13, 14, 15, 16, 17, 18]

/-- Bytes-only safe memo coverage into `cleanMasterCsLit`, preserving exact `shapeFn` on the
6 `dhPk` tags `[13..18]` for `DhKeysDisjoint`. -/
private def SafeEntryBytes (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧ (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ c ∈ cleanMasterCsLit, c.bytes = x.2.2 ∧ (assumedInjective x.1 = true → c.ai = true) ∧
    (c.shapeTag ∈ pkTagsN20 → x.2.1 = shapeFn c.shapeTag))

private abbrev SafeMemoBytes (interp : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (b : DY.Bytes) : Prop :=
  MemoAll (SafeEntryBytes pts shapeFn) interp S0 g b

private theorem safeMemoReal_to_bytes {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {b : DY.Bytes}
    (h : SafeMemoReal interp S0 (gClean g) pts (cleanShapeFn interp S0 g) cleanMasterCs b) :
    SafeMemoBytes interp S0 (gClean g) pts (cleanShapeFn interp S0 g) b := by
  intro x hx
  rcases h x hx with h1 | h2 | ⟨c, hc, hcov⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [cleanMasterCs_eq_lit] at hc
    refine Or.inr (Or.inr ⟨c, hc, hcov.1, hcov.2.1, fun htag => hcov.2.2.1 ?_⟩)
    simp only [pkTagsN20, List.mem_cons, List.not_mem_nil, or_false] at htag
    rcases htag with h | h | h | h | h | h <;> rw [h] <;> decide

private theorem safeEntry_nai {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {t sh : DY.Bytes} {bs : HwBytes} (hnai : assumedInjective t = false)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.shapeTag ∉ pkTagsN20) :
    SafeEntryBytes pts shapeFn (t, sh, bs) :=
  let ⟨c, hc, hcb, hnt⟩ := hmem
  Or.inr (Or.inr ⟨c, hc, hcb, (fun h => by rw [hnai] at h; cases h), fun ht => absurd ht hnt⟩)

private theorem safeEntry_ai {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {t sh : DY.Bytes} {bs : HwBytes}
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.ai = true ∧ c.shapeTag ∉ pkTagsN20) :
    SafeEntryBytes pts shapeFn (t, sh, bs) :=
  let ⟨c, hc, hcb, hai, hnt⟩ := hmem
  Or.inr (Or.inr ⟨c, hc, hcb, fun _ => hai, fun ht => absurd ht hnt⟩)

private theorem assumedInjective_lit_false (ba : ByteArray) :
    assumedInjective (DY.Literal.literalToBytes ba) = false := by
  change assumedInjective ({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack = false
  unfold assumedInjective
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

private theorem assumedInjective_concat_false (a b : DY.Bytes) :
    assumedInjective (DY.Concat.concat a b) = false := by
  change assumedInjective ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack = false
  unfold assumedInjective
  simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

private theorem safeMemoBytes_lit_short {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {ba : ByteArray} (h : ba.size < 8) :
    SafeMemoBytes interp S0 g pts shapeFn (DY.Literal.literalToBytes ba) :=
  memoAll_lit ba (Or.inr (Or.inl ⟨assumedInjective_lit_false ba, Or.inl (by unfold ofByteArray; simpa using h)⟩))

private theorem not_mem_pkTagsN20_of_ge {n : Nat} (hn : 19 ≤ n) : n ∉ pkTagsN20 := by
  simp only [pkTagsN20, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem mkNai_not_mem_pkTagsN20 (bs : HwBytes) : (mkNai bs).shapeTag ∉ pkTagsN20 := by
  change (0 : Nat) ∉ pkTagsN20; decide

private theorem mkAi_not_mem_pkTagsN20 {t : Nat} (ht : 19 ≤ t) (bs : HwBytes) :
    (mkAi t bs).shapeTag ∉ pkTagsN20 := not_mem_pkTagsN20_of_ge ht

private theorem mkNai_shapeTag_ne18 (bs : HwBytes) : (mkNai bs).shapeTag ≠ 18 := by
  change (0 : Nat) ≠ 18; decide

private theorem mkAi_shapeTag_ne18 {t : Nat} (ht : 19 ≤ t) (bs : HwBytes) :
    (mkAi t bs).shapeTag ≠ 18 := by change t ≠ 18; omega

private theorem safeMemoBytes_trialGroup {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hbase : 19 ≤ base) (hmacBase : 19 ≤ macBase)
    (hsalt_g : gamma interp S0 g salt = bsSalt) (hsalt_m : SafeMemoBytes interp S0 g pts shapeFn salt)
    (hseed_g : gamma interp S0 g seed = bsSeed) (hseed_m : SafeMemoBytes interp S0 g pts shapeFn seed)
    (ha_g : gamma interp S0 g a = bsA) (ha_m : SafeMemoBytes interp S0 g pts shapeFn a)
    (hb_g : gamma interp S0 g b = bsB) (hb_m : SafeMemoBytes interp S0 g pts shapeFn b)
    (hw_g : gamma interp S0 g w = bsW) (hw_m : SafeMemoBytes interp S0 g pts shapeFn w)
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac)
    (hsub : ∀ c ∈ tgLit base macBase prk ck mk iv fmac bsA bsB bsW, c ∈ cleanMasterCsLit) :
    SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).cipherKey ∧
    SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).macKey ∧
    SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).iv ∧
    SafeMemoBytes interp S0 g pts shapeFn (computeMac (trMsgKeys salt seed).macKey a b w) := by
  have hwmk_g : gamma interp S0 g (lit "WhisperMessageKeys") = wmkLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hwmk_m : SafeMemoBytes interp S0 g pts shapeFn (lit "WhisperMessageKeys") :=
    memoAll_lit _ (safeEntry_nai (assumedInjective_lit_false _)
      ⟨mkNai wmkLblFast, by simp [cleanMasterCsLit],
       by change wmkLblFast = ofByteArray "WhisperMessageKeys".toUTF8; rw [ofByteArray_toUTF8_eq_shift]; decide +kernel, by decide⟩)
  have mLb : ∀ x : UInt8, SafeMemoBytes interp S0 g pts shapeFn (litByte x) := fun _ =>
    safeMemoBytes_lit_short (by simp [ByteArray.size])
  have hm_prk : SafeMemoBytes interp S0 g pts shapeFn (hmac salt seed) :=
    memoAll_kdf hReal hsalt_m hseed_m (safeEntry_ai
      ⟨mkAi base prk, hsub _ (by simp [tgLit]), by rw [hsalt_g, hseed_g, hprk], rfl, mkAi_not_mem_pkTagsN20 hbase _⟩)
  have hg_prk : gamma interp S0 g (hmac salt seed) = prk := by rw [gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk]
  have hm_wmk1 := memoAll_concat hwmk_m (mLb 1) (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (wmkLblFast ++ [0x01#8]), by simp [cleanMasterCsLit], by rw [hwmk_g, gamma_litByte_eq]; rfl, by decide⟩)
  have hm_ck : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).cipherKey := by
    dsimp only [trMsgKeys, hkdfBlock1]; exact memoAll_kdf hReal hm_prk hm_wmk1 (safeEntry_ai
      ⟨mkAi (base + 1) ck, hsub _ (by simp [tgLit]),
       by rw [hg_prk, gamma_concat, hwmk_g, gamma_litByte_eq]; exact hck.symm, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩)
  have hg_ck : gamma interp S0 g (trMsgKeys salt seed).cipherKey = ck := by
    dsimp only [trMsgKeys, hkdfBlock1]; rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, hwmk_g, gamma_litByte_eq]; exact hck
  have hm_wmk2 := memoAll_concat hwmk_m (mLb 2) (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (wmkLblFast ++ [0x02#8]), by simp [cleanMasterCsLit], by rw [hwmk_g, gamma_litByte_eq]; rfl, by decide⟩)
  have hm_ck_wmk2 := memoAll_concat hm_ck hm_wmk2 (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (ck ++ (wmkLblFast ++ [0x02#8])), hsub _ (by simp [tgLit]),
     by rw [hg_ck, gamma_concat, hwmk_g, gamma_litByte_eq]; rfl, mkNai_not_mem_pkTagsN20 _⟩)
  have hm_mk : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).macKey := by
    dsimp only [trMsgKeys, hkdfBlock2]; exact memoAll_kdf hReal hm_prk hm_ck_wmk2 (safeEntry_ai
      ⟨mkAi (base + 2) mk, hsub _ (by simp [tgLit]),
       by rw [hg_prk, gamma_concat, show gamma interp S0 g (hkdfBlock1 (hmac salt seed) (lit "WhisperMessageKeys")) = ck from hg_ck,
              gamma_concat, hwmk_g, gamma_litByte_eq]; exact hmk.symm, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩)
  have hg_mk : gamma interp S0 g (trMsgKeys salt seed).macKey = mk := by
    dsimp only [trMsgKeys, hkdfBlock2]
    rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, gamma_concat,
        show gamma interp S0 g (hkdfBlock1 (hmac salt seed) (lit "WhisperMessageKeys")) = ck from hg_ck,
        hwmk_g, gamma_litByte_eq]; exact hmk
  have hm_wmk3 := memoAll_concat hwmk_m (mLb 3) (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (wmkLblFast ++ [0x03#8]), by simp [cleanMasterCsLit], by rw [hwmk_g, gamma_litByte_eq]; rfl, by decide⟩)
  have hm_mk_wmk3 := memoAll_concat hm_mk hm_wmk3 (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (mk ++ (wmkLblFast ++ [0x03#8])), hsub _ (by simp [tgLit]),
     by rw [hg_mk, gamma_concat, hwmk_g, gamma_litByte_eq]; rfl, mkNai_not_mem_pkTagsN20 _⟩)
  have hm_iv : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).iv := by
    dsimp only [trMsgKeys, hkdfBlock3]; exact memoAll_kdf hReal hm_prk hm_mk_wmk3 (safeEntry_ai
      ⟨mkAi (base + 3) iv, hsub _ (by simp [tgLit]),
       by rw [hg_prk, gamma_concat, show gamma interp S0 g (hkdfBlock2 (hmac salt seed) (lit "WhisperMessageKeys")) = mk from hg_mk,
              gamma_concat, hwmk_g, gamma_litByte_eq]; exact hiv.symm, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩)
  have hm_bw := memoAll_concat hb_m hw_m (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (bsB ++ bsW), hsub _ (by simp [tgLit]), by rw [hb_g, hw_g], mkNai_not_mem_pkTagsN20 _⟩)
  have hm_abw := memoAll_concat ha_m hm_bw (safeEntry_nai (assumedInjective_concat_false _ _)
    ⟨mkNai (bsA ++ (bsB ++ bsW)), hsub _ (by simp [tgLit]), by rw [ha_g, gamma_concat, hb_g, hw_g], mkNai_not_mem_pkTagsN20 _⟩)
  have hm_fmac := memoAll_kdf hReal hm_mk hm_abw (safeEntry_ai
    ⟨mkAi macBase fmac, hsub _ (by simp [tgLit]), by rw [hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac], rfl, mkAi_not_mem_pkTagsN20 hmacBase _⟩)
  have hm_mac := memoAll_trunc8 hm_fmac (safeEntry_ai
    ⟨mkAi (macBase + 1) (fmac.take 8), hsub _ (by simp [tgLit]),
     by change _ = (gamma interp S0 g (hmac _ _)).take 8
        rw [gamma_hmac_real S0 g hReal, hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac], rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩)
  exact ⟨hm_ck, hm_mk, hm_iv, hm_mac⟩

private theorem dag28_eq_serA : dagBytes 28 = [0x05#8] ++ lit_ikAPk := by decide +kernel
private theorem dag31_eq_serB : dagBytes 31 = [0x05#8] ++ lit_ikBPk := by decide +kernel

private structure GammaN20 (interp : ExternInterpretation) (S0 : OpaqueSymbolSemantics) (g : Ghost) : Prop where
  ikASk : gamma interp S0 (gClean g) ikASkClean = setup.aliceId
  ikBSk : gamma interp S0 (gClean g) ikBSkClean = setup.bobId
  spkBSk : gamma interp S0 (gClean g) spkBSkClean = setup.spk
  pqpkB : gamma interp S0 (gClean g) pqpkBClean = setup.kyberPk
  ikAPk : gamma interp S0 (gClean g) (dhPk ikASkClean) = lit_ikAPk
  ikBPk : gamma interp S0 (gClean g) (dhPk ikBSkClean) = lit_ikBPk
  spkBPk : gamma interp S0 (gClean g) (dhPk spkBSkClean) = lit_spkBPk
  ekPk : gamma interp S0 (gClean g) (dhPk (randTerm 22 32)) = lit_ekPk
  dhsAPk : gamma interp S0 (gClean g) (dhPk (randTerm 24 32)) = lit_dhsAPk
  dhsBPk : gamma interp S0 (gClean g) (dhPk dhsBClean) = lit_dhsBPk
  kemSs : gamma interp S0 (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 = dagBytes 71
  dh1 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean) = lit_dh1
  dh2 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32)) = lit_dh2
  dh3 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) = lit_dh3
  dhInit : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32)) = lit_dhInit
  dhBob : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean) = lit_dhBob
  dhSelfA : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32)) = lit_dhSelfA
  keysRk : gamma interp S0 (gClean g) oClean.keys.rk = lit_keysRk
  keysCk : gamma interp S0 (gClean g) oClean.keys.ck = lit_keysCk
  keysPqr : gamma interp S0 (gClean g) oClean.keys.pqr = lit_keysPqr
  stA0Rk : gamma interp S0 (gClean g) stA0Clean.rk = lit_stA0Rk
  stA0Cks : gamma interp S0 (gClean g) stA0Clean.cks = lit_stA0Cks
  seed1 : gamma interp S0 (gClean g) (kdfCk stA0Clean.cks).2 = lit_seed1
  stA1Cks : gamma interp S0 (gClean g) (stA1Clean 64).cks = lit_stA1Cks
  seed2 : gamma interp S0 (gClean g) (kdfCk (stA1Clean 64).cks).2 = lit_seed2
  stA2Cks : gamma interp S0 (gClean g) (stA2Clean 64 64).cks = lit_stA2Cks
  rkB3 : gamma interp S0 (gClean g) rkB3Clean = lit_rkB3
  cksB3 : gamma interp S0 (gClean g) cksB3Clean = lit_cksB3
  selfARk : gamma interp S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 = lit_selfARk
  selfACkr : gamma interp S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 = lit_selfACkr
  selfASeed : gamma interp S0 (gClean g) (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 = lit_selfASeed
  selfACk1 : gamma interp S0 (gClean g) (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 = lit_selfACk1

private theorem gamma_n20_all {interp : ExternInterpretation}
    {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S0 g) :
    GammaN20 interp S0 g := by
  have hpqpk_g : gamma interp S0 (gClean g) pqpkBClean = setup.kyberPk := by
    have h6 := hsetup.2.1 r.pqpkPubTerm (by simp)
    unfold ProtocolSetup.pqpkPubTerm at h6
    rw [hp.hpqpkPub, setupPublic_eq_of_fits hp 6] at h6
    have h6' : setupPublic r0 6 = pqpkBClean := by unfold setupPublic; rw [setupSent_r0_eq]; rfl
    rw [h6'] at h6
    have hsame : gamma interp S0 (gClean g) pqpkBClean = gamma interp S0 g pqpkBClean := by
      unfold pqpkBClean pqskBClean gamma
      rw [gamma'_kemPk, gamma'_kemPk]; simp only [DY.Libsignal.Composed.Refinement.opaqueNode]
      rw [gamma'_randTerm_nz interp S0 (gClean g) (by decide), gamma'_randTerm_nz interp S0 g (by decide)]
      rfl
    exact hsame.trans h6
  obtain ⟨hf0, hf5, hf10, _, _, _⟩ :=
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.secretBytes_at_of_fits hp
  have hSetupRand : ∀ ts bs,
      (ts, 32) ∈ DY.Libsignal.Composed.Refinement.setupRandomsAt r0 →
      r.fresh ts 32 = bs → (gClean g).σ ts 32 = g.σ ts 32 →
      gamma interp S0 (gClean g) (randTerm ts 32) = bs := by
    intro ts bs hmem hfv hgc
    have h := hsetup.1 (ts, 32) (by
      rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_eq_of_fits hp]; exact hmem)
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide), hgc, h, hfv]
  have hikA_g : gamma interp S0 (gClean g) ikASkClean = setup.aliceId :=
    hSetupRand 0 _ (by rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp) hf0 rfl
  have hikB_g : gamma interp S0 (gClean g) ikBSkClean = setup.bobId :=
    hSetupRand 5 _ (by rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp) hf5 rfl
  have hspk_g : gamma interp S0 (gClean g) spkBSkClean = setup.spk :=
    hSetupRand 10 _ (by rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp) hf10 rfl
  have hkemSs_g : gamma interp S0 (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 = dagBytes 71 := by
    have he23 : gamma interp S0 (gClean g) (randTerm 23 32) = dagBytes 69 := gamma_randTerm_nz interp S0 (gClean g) (by decide)
    exact congrArg (·.bytes) (gamma'_kemEncap_snd_real S0 (gClean g) hReal
      (by rw [hpqpk_g, setup_kyberPk_eq_compKyberPk]; exact compKyberPk_length)
      (by rw [he23, dagBytes69_eq_compKyberE1]; exact compKyberE1_length)
      (by rw [hpqpk_g, he23]; exact Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.cert_kyber_enc))
  have hlenA : (gamma interp S0 (gClean g) ikASkClean).length = 32 := by rw [hikA_g]; decide +kernel
  have hlenB : (gamma interp S0 (gClean g) ikBSkClean).length = 32 := by rw [hikB_g]; decide +kernel
  have hlenS : (gamma interp S0 (gClean g) spkBSkClean).length = 32 := by rw [hspk_g]; decide +kernel
  have hlen22 : (gamma interp S0 (gClean g) (randTerm 22 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]; change (dagBytes 67).length = 32; decide +kernel
  have hlen24 : (gamma interp S0 (gClean g) (randTerm 24 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]; change (dagBytes 72).length = 32; decide +kernel
  have hlen45 : (gamma interp S0 (gClean g) dhsBClean).length = 32 := by
    unfold dhsBClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]; change (dagBytes 127).length = 32; decide +kernel
  have hikAPk : gamma interp S0 (gClean g) (dhPk ikASkClean) = lit_ikAPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenA, hikA_g, cert_ikAPk]
  have hikBPk : gamma interp S0 (gClean g) (dhPk ikBSkClean) = lit_ikBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenB, hikB_g, cert_ikBPk]
  have hspkBPk : gamma interp S0 (gClean g) (dhPk spkBSkClean) = lit_spkBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenS, hspk_g, cert_spkBPk]
  have hekPk : gamma interp S0 (gClean g) (dhPk (randTerm 22 32)) = lit_ekPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen22, gamma_randTerm_nz interp S0 (gClean g) (by decide)]; exact cert_ekPk
  have hdhsAPk : gamma interp S0 (gClean g) (dhPk (randTerm 24 32)) = lit_dhsAPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen24, gamma_randTerm_nz interp S0 (gClean g) (by decide)]; exact cert_dhsAPk
  have hdhsBPk : gamma interp S0 (gClean g) (dhPk dhsBClean) = lit_dhsBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen45]; unfold dhsBClean
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]; exact cert_dhsBPk
  have hdh1 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean) = lit_dh1 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlenA hlenS, hikA_g, hspk_g, cert_spkBPk, cert_dh1]
  have hdh2 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32)) = lit_dh2 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen22 hlenB, hikB_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_ikBPk]; exact cert_dh2
  have hdh3 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) = lit_dh3 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen22 hlenS, hspk_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_spkBPk]; exact cert_dh3
  have hdhInit : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32)) = lit_dhInit := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen24 hlenS, hspk_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_spkBPk]; exact cert_dhInit
  have hdhBob : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean) = lit_dhBob := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen45 hlen24]; unfold dhsBClean
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide), gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 127) (x25519PubBytesFast (dagBytes 72)) = _; rw [cert_dhsAPk]; exact cert_dhBob
  have hdhSelfA : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32)) = lit_dhSelfA := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen24 hlen24, gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 72) (x25519PubBytesFast (dagBytes 72)) = _; rw [cert_dhsAPk]; exact cert_dhSelfA
  have hlb1 : gamma interp S0 (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp S0 (gClean g) 1
  have hlb2 : gamma interp S0 (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp S0 (gClean g) 2
  have hlb3 : gamma interp S0 (gClean g) (litByte 3) = [0x03#8] := gamma_litByte_eq interp S0 (gClean g) 3
  have hpqLbl_g : gamma interp S0 (gClean g) DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hwrLbl_g : gamma interp S0 (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hdisc_g : gamma interp S0 (gClean g) DY.Libsignal.PQXDH.discontinuity = List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq]; decide +kernel
  have hzero_g : gamma interp S0 (gClean g) DY.Libsignal.PQXDH.zeroSalt = List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.PQXDH.zeroSalt; rw [gamma_literalToBytes_eq]; decide +kernel
  have ho_rk : gamma interp S0 (gClean g) oClean.keys.rk = lit_keysRk := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm hkdfBlock1; dsimp only [Option.map]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hzero_g, hdisc_g,
      hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1, cert_pqPrk, cert_keysRk]
  have ho_ck : gamma interp S0 (gClean g) oClean.keys.ck = lit_keysCk := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm hkdfBlock2 hkdfBlock1; dsimp only [Option.map]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hzero_g, hdisc_g,
      hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1, hlb2, cert_pqPrk, cert_keysRk, cert_keysCk]
  have ho_pqr : gamma interp S0 (gClean g) oClean.keys.pqr = lit_keysPqr := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm hkdfBlock3 hkdfBlock2 hkdfBlock1; dsimp only [Option.map]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hzero_g, hdisc_g,
      hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1, hlb2, hlb3, cert_pqPrk, cert_keysRk, cert_keysCk, cert_keysPqr]
  have hKdfRk : ∀ {rk pk sk} {bsRk bsDh bsPrk bsOut1 bsOut2 : HwBytes},
      gamma interp S0 (gClean g) rk = bsRk → gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree pk sk) = bsDh →
      hmacSha256Fast bsRk bsDh = bsPrk →
      hmacSha256Fast bsPrk (wrLblFast ++ [0x01#8]) = bsOut1 →
      hmacSha256Fast bsPrk (bsOut1 ++ (wrLblFast ++ [0x02#8])) = bsOut2 →
      gamma interp S0 (gClean g) (createChain rk pk sk).1 = bsOut1 ∧
      gamma interp S0 (gClean g) (createChain rk pk sk).2 = bsOut2 := by
    intro rk pk sk bsRk bsDh bsPrk bsOut1 bsOut2 hrk hdh hprk h1 h2
    unfold createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock2 hkdfBlock1
    constructor <;> simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hrk, hdh, hwrLbl_g, hlb1, hlb2, hprk, h1, h2]
  have hKdfCk : ∀ {ck} {bsCk bsNext bsSeed : HwBytes},
      gamma interp S0 (gClean g) ck = bsCk →
      hmacSha256Fast bsCk [0x02#8] = bsNext → hmacSha256Fast bsCk [0x01#8] = bsSeed →
      gamma interp S0 (gClean g) (kdfCk ck).1 = bsNext ∧ gamma interp S0 (gClean g) (kdfCk ck).2 = bsSeed := by
    intro ck bsCk bsNext bsSeed hck h1 h2
    unfold kdfCk; constructor <;> simp only [gamma_hmac_real S0 (gClean g) hReal, hck, hlb1, hlb2, h1, h2]
  have hspko : oClean.spk = spkBPkClean := by rw [oClean_eq_pure]; rfl
  have ⟨hstA0_rk, hstA0_cks⟩ : gamma interp S0 (gClean g) stA0Clean.rk = lit_stA0Rk ∧
      gamma interp S0 (gClean g) stA0Clean.cks = lit_stA0Cks := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure; dsimp only; rw [← oClean_eq_pure, hspko]
    exact hKdfRk ho_rk hdhInit cert_stA0Prk cert_stA0Rk cert_stA0Cks
  have ⟨hcks1, hseed1⟩ := hKdfCk hstA0_cks cert_stA1Cks cert_seed1
  have ⟨hcks2, hseed2⟩ := hKdfCk hcks1 cert_stA2Cks cert_seed2
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
  have ⟨hrkB3, hcksB3⟩ : gamma interp S0 (gClean g) rkB3Clean = lit_rkB3 ∧
      gamma interp S0 (gClean g) cksB3Clean = lit_cksB3 := by
    unfold rkB3Clean cksB3Clean; rw [hdhsA_eq]
    exact hKdfRk hstA0_rk hdhBob cert_stBPrk cert_rkB3 cert_cksB3
  have hrk_m : (msg1Clean 64).ratchetKey = dhPk (randTerm 24 32) := by change dhPk stA0Clean.dhs = _; rw [hdhsA_eq]
  have ⟨hselfARk, hselfACkr⟩ :
      gamma interp S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 = lit_selfARk ∧
      gamma interp S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 = lit_selfACkr := by
    rw [hrk_m, hdhsA_eq]; exact hKdfRk hstA0_rk hdhSelfA cert_selfAPrk cert_selfARk cert_selfACkr
  have ⟨hselfACk1, hselfSeed⟩ := hKdfCk hselfACkr cert_selfACk1 cert_selfASeed
  exact ⟨hikA_g, hikB_g, hspk_g, hpqpk_g, hikAPk, hikBPk, hspkBPk, hekPk, hdhsAPk, hdhsBPk,
    hkemSs_g, hdh1, hdh2, hdh3, hdhInit, hdhBob, hdhSelfA, ho_rk, ho_ck, ho_pqr,
    hstA0_rk, hstA0_cks, hseed1, hcks1, hseed2, hcks2, hrkB3, hcksB3,
    hselfARk, hselfACkr, hselfSeed, hselfACk1⟩

private def pkCandsN20 : List CandEntry :=
  [mkAi 13 lit_ikAPk, mkAi 14 lit_ikBPk, mkAi 15 lit_spkBPk,
   mkAi 16 lit_ekPk, mkAi 17 lit_dhsAPk, mkAi 18 lit_dhsBPk]

private theorem cert_n20_pk_uniq_forced :
    (forceCandList cleanMasterCsLit fun ms =>
      pkCandsN20.all fun p =>
        (p.bytes.length == 32) &&
        (!(p.bytes.drop 30 == [0x01#8, 0x00#8])) &&
        (ms.all fun c => (c.bytes != p.bytes) || (c.shapeTag == p.shapeTag)) &&
        (ms.any fun c => (c.bytes == p.bytes) && c.ai) &&
        (pkCandsN20.all fun q => (q.shapeTag == p.shapeTag) || (q.bytes != p.bytes))) = true := by
  rfl_kernel

private theorem cert_n20_pk_uniq :
    ∀ p ∈ pkCandsN20,
      p.bytes.length = 32 ∧
      ¬ ([0x01#8, 0x00#8] <:+ p.bytes) ∧
      (∀ c ∈ cleanMasterCsLit, c.bytes = p.bytes → c.shapeTag = p.shapeTag) ∧
      (∃ c ∈ cleanMasterCsLit, c.bytes = p.bytes ∧ c.ai = true) ∧
      (∀ q ∈ pkCandsN20, q.bytes = p.bytes → q.shapeTag = p.shapeTag) := by
  have h := cert_n20_pk_uniq_forced
  rw [forceCandList_eq] at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true] at h
  intro p hp
  obtain ⟨⟨⟨⟨hlen, hdrop⟩, hall⟩, ⟨c, hc, hcb, hai⟩⟩, hpair⟩ := h p hp
  refine ⟨hlen, fun hsuf => ?_, fun c' hc' hcb' => ?_, ⟨c, hc, hcb, hai⟩, fun q hq hqb => ?_⟩
  · obtain ⟨_, hd⟩ := suffix_drop_eq hsuf
    rw [hlen] at hd
    have hf := eq_false_of_not_eq_true hdrop
    rw [beq_eq_false_iff_ne] at hf
    exact hf hd
  · rcases hall c' hc' with hne | heq
    · exact absurd hcb' hne
    · exact heq
  · rcases hpair q hq with heq | hne
    · exact heq
    · exact absurd hqb hne

private theorem dhPk_shape_of_mem_safe {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {s t : DY.Bytes} {p : CandEntry}
    (hp_mem : p ∈ pkCandsN20)
    (htag : p.shapeTag ∈ pkTagsN20)
    (ht : SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g) t)
    (hmem : (dhPk s, (gamma' interp' S0 (gClean g) (dhPk s)).shape,
        gamma interp' S0 (gClean g) (dhPk s)) ∈ (gamma' interp' S0 (gClean g) t).memo)
    (hγ : gamma interp' S0 (gClean g) (dhPk s) = p.bytes) :
    (gamma' interp' S0 (gClean g) (dhPk s)).shape = cleanShapeFn interp' S0 g p.shapeTag := by
  obtain ⟨hlen, hno0100, huniq, _, _⟩ := cert_n20_pk_uniq p hp_mem
  rcases ht _ hmem with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc, hcb, _, hsh⟩
  · rw [hγ, hlen] at hlt; omega
  · rw [hγ, hlen] at hlt; omega
  · rw [hγ] at hsfx; exact absurd hsfx hno0100
  · have hteq : c.shapeTag = p.shapeTag := huniq c hc (hcb.trans hγ)
    rw [hteq] at hsh
    exact hsh htag

private theorem dhPk_mem_self {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} (hReal : RealPrimsMatch interp') {s : DY.Bytes}
    (hlen : (gamma interp' S0 (gClean g) s).length = 32) :
    (dhPk s, (gamma' interp' S0 (gClean g) (dhPk s)).shape,
      gamma interp' S0 (gClean g) (dhPk s)) ∈ (gamma' interp' S0 (gClean g) (dhPk s)).memo := by
  have h1 := gamma'_dhPk_real S0 (gClean g) hReal hlen
  change (dhPk s, (gamma' interp' S0 (gClean g) (dhPk s)).shape,
      (gamma' interp' S0 (gClean g) (dhPk s)).bytes) ∈ (gamma' interp' S0 (gClean g) (dhPk s)).memo
  rw [h1]; simp [node]

private def pkBytesN20 : List HwBytes :=
  [lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk, lit_dhsBPk]

private theorem cert_n20_pk_pairwise :
    ((List.range 6).all fun i =>
      (List.range 6).all fun j =>
        decide (i = j) || (pkBytesN20[i]! != pkBytesN20[j]!)) = true := by
  rfl_kernel

private theorem n20_pk_idx_inj {i j : Nat} (hi : i < 6) (hj : j < 6)
    (heq : pkBytesN20[i]! = pkBytesN20[j]!) : i = j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert_n20_pk_pairwise i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with hij | hne
  · exact hij
  · exact absurd heq hne

private theorem extraAndDhDisjoint_n20_of_safeMemoBytes
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 dhKeys : List DY.Bytes}
    (_hPtsEq : plaintextTerms vis0 = cleanPts)
    (hPref : ∀ t ∈ prefixTerms r tr0 vis0,
      SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g) t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g) t)
    (hStsAnchor : ∀ ls ∈ storedStates r tr0,
      ∃ cLast, ls.state.recv.getLast? = some cLast ∧ 1 ≤ cLast.rIdx)
    (hDhMap : ∀ s ∈ dhKeys, ∃ p ∈ pkCandsN20,
      p.shapeTag ∈ pkTagsN20 ∧
      gamma interp' S0 (gClean g) (dhPk s) = p.bytes ∧
      ((gamma' interp' S0 (gClean g) (dhPk s)).shape = cleanShapeFn interp' S0 g p.shapeTag ∨
       ∀ y ∈ (prefixTerms r tr0 vis0 ++ newTerms0).flatMap
         (fun t => (gamma' interp' S0 (gClean g) t).memo), p.bytes ≠ y.2.2))
    (hDhInj : ∀ s₁ ∈ dhKeys, ∀ s₂ ∈ dhKeys,
      gamma interp' S0 (gClean g) (dhPk s₁) = gamma interp' S0 (gClean g) (dhPk s₂) → s₁ = s₂) :
    ExtraLeavesDisjoint interp' r S0 (gClean g) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean g) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) dhKeys := by
  obtain ⟨hDisj, hLen8⟩ := cert_extraN20
  unfold shiftExtraLeavesDisjointBool at hDisj
  simp only [Bool.and_eq_true, List.all_eq_true] at hDisj hLen8
  obtain ⟨⟨⟨⟨hExCs, hExAnc⟩, hExPair⟩, hExLit⟩, hCsInj⟩ := hDisj
  have hExGe8 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, 8 ≤ e.2.2.length :=
    fun e he => of_decide_eq_true (hLen8 e he)
  have hExNo0100 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ ([0x01#8, 0x00#8] <:+ e.2.2) := by
    intro e he hsub
    have h1 := eq_false_of_not_eq_true (hExAnc e he [0x01#8, 0x00#8] List.mem_cons_self)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  have hSafeDisj : ∀ {t : DY.Bytes},
      SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g) t →
      ∀ y ∈ (gamma' interp' S0 (gClean g) t).memo,
      ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2 := by
    intro t ht y hy e he heq
    rcases ht y hy with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc, hcb, _, _⟩
    · have := hExGe8 e he; rw [heq] at this; omega
    · have := hExGe8 e he; rw [heq] at this; omega
    · exact hExNo0100 e he (heq ▸ hsfx)
    · exact bne_iff_ne.mp (hExCs e he c hc) (heq.trans hcb.symm)
  have hCandDisj : ∀ {c : CandEntry}, c ∈ cleanMasterCsLit → c.ai = true →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ (e.2.2 <:+ c.bytes)) ∧
      (∀ ls ∈ storedStates r tr0,
        ¬ ((gamma interp' S0 (gClean g) (stateAnchorPair ls).1 ++
            gamma interp' S0 (gClean g) (stateAnchorPair ls).2) <:+ c.bytes)) ∧
      c.bytes.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc hai
    have h1 := hCsInj c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_,
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    · have h2 := eq_false_of_not_eq_true (h1.1.1.1 e he)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
      have h01 := List.IsSuffix.trans
        (suffix_0100_of_stateAnchorPair (interp := interp') (S0 := S0) (g := gClean g) hlast hr) hsub
      have h2 := eq_false_of_not_eq_true (h1.1.1.2 [0x01#8, 0x00#8] List.mem_cons_self)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq h01
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2
      exact h2 hdrop
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      exact hSafeDisj (hPref t ht) y hmy e he
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
      exact hSafeDisj (hNew t ht) y hmy e he
  · intro e he ls hls hsub
    obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
    exact hExNo0100 e he (List.IsSuffix.trans
      (suffix_0100_of_stateAnchorPair (interp := interp') (S0 := S0) (g := gClean g) hlast hr) hsub)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      have hf := eq_false_of_not_eq_true h
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf
      exact absurd hdrop hf
  · intro e he
    have h1 := hExLit e he
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    have hcand : ∃ c ∈ cleanMasterCsLit, c.bytes = y.2.2 ∧ c.ai = true := by
      rcases hNew t ht y hmy with ⟨hpt_mem, _⟩ | ⟨hnai, _⟩ | ⟨c, hc, hcb, hai, _⟩
      · obtain ⟨hgam_y, _⟩ := memo_entry_inv interp' S0 (gClean g) t y.1 y.2.1 y.2.2 hmy
        simp only [cleanPts, List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
        rcases hpt_mem with h31 | h38
        · refine ⟨mkPt 11 bs_pt1, by simp [cleanMasterCsLit, csRands], ?_, rfl⟩
          rw [hgam_y, h31, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; rfl
        · refine ⟨mkPt 12 bs_pt2, by simp [cleanMasterCsLit, csRands], ?_, rfl⟩
          rw [hgam_y, h38, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; rfl
      · rw [hinj] at hnai; cases hnai
      · exact ⟨c, hc, hcb, hai hinj⟩
    obtain ⟨c, hc, hcb, hai⟩ := hcand
    rw [← hcb]
    exact hCandDisj hc hai
  · intro s hs y hy hbytes
    obtain ⟨p, hp_mem, htag, hγ, hsh | hno⟩ := hDhMap s hs
    · obtain ⟨hlen, hno0100, huniq, _, _⟩ := cert_n20_pk_uniq p hp_mem
      have hy_safe : SafeEntryBytes cleanPts (cleanShapeFn interp' S0 g) y := by
        rw [List.flatMap_append] at hy
        rcases List.mem_append.mp hy with hy_pref | hy_new
        · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
          exact hPref t ht y hmy
        · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
          exact hNew t ht y hmy
      rcases hy_safe with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc, hcb, _, hsh_y⟩
      · rw [← hbytes, hγ, hlen] at hlt; omega
      · rw [← hbytes, hγ, hlen] at hlt; omega
      · rw [← hbytes, hγ] at hsfx; exact absurd hsfx hno0100
      · have hteq : c.shapeTag = p.shapeTag := huniq c hc (hcb.trans (hbytes.symm.trans hγ))
        rw [hteq] at hsh_y
        exact hsh.trans (hsh_y htag).symm
    · exact absurd (hγ.symm.trans hbytes) (hno y hy)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    rw [hDhInj s₁ hs₁ s₂ hs₂ hbytes]
  · intro s hs
    obtain ⟨p, hp_mem, _, hγ, _⟩ := hDhMap s hs
    obtain ⟨_, _, _, ⟨c, hc, hcb, hai⟩, _⟩ := cert_n20_pk_uniq p hp_mem
    rw [hγ, ← hcb]
    exact hCandDisj hc hai

private theorem n20_dhKeys3_shapes_and_inj
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g)
    (hb : CleanTmplBundle interp' S0 g cleanPts) :
    (gamma' interp' S0 (gClean g) (dhPk ikASkClean)).shape = cleanShapeFn interp' S0 g 13 ∧
    (gamma' interp' S0 (gClean g) (dhPk ikBSkClean)).shape = cleanShapeFn interp' S0 g 14 ∧
    (gamma' interp' S0 (gClean g) (dhPk spkBSkClean)).shape = cleanShapeFn interp' S0 g 15 ∧
    (gamma' interp' S0 (gClean g) (dhPk (randTerm 22 32))).shape = cleanShapeFn interp' S0 g 16 ∧
    (gamma' interp' S0 (gClean g) (dhPk (randTerm 24 32))).shape = cleanShapeFn interp' S0 g 17 ∧
    (∀ s₁ ∈ n20DhKeys4, ∀ s₂ ∈ n20DhKeys4,
      gamma interp' S0 (gClean g) (dhPk s₁) = gamma interp' S0 (gClean g) (dhPk s₂) → s₁ = s₂) := by
  have gn := gamma_n20_all hc hReal hp hsetup
  have hlenA : (gamma interp' S0 (gClean g) ikASkClean).length = 32 := by rw [gn.ikASk]; decide +kernel
  have hlenB : (gamma interp' S0 (gClean g) ikBSkClean).length = 32 := by rw [gn.ikBSk]; decide +kernel
  have hlenS : (gamma interp' S0 (gClean g) spkBSkClean).length = 32 := by rw [gn.spkBSk]; decide +kernel
  have hlen22 : (gamma interp' S0 (gClean g) (randTerm 22 32)).length = 32 := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change (dagBytes 67).length = 32; decide +kernel
  have hlen24 : (gamma interp' S0 (gClean g) (randTerm 24 32)).length = 32 := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change (dagBytes 72).length = 32; decide +kernel
  have hsh13 : (gamma' interp' S0 (gClean g) (dhPk ikASkClean)).shape = cleanShapeFn interp' S0 g 13 := by
    have hmy : stA0Clean.myIk = DY.Concat.concat (litByte 5) (dhPk ikASkClean) := by
      rw [stA0Clean_eq_pure]; rfl
    have hmem : (dhPk ikASkClean, (gamma' interp' S0 (gClean g) (dhPk ikASkClean)).shape,
        gamma interp' S0 (gClean g) (dhPk ikASkClean)) ∈ (gamma' interp' S0 (gClean g) stA0Clean.myIk).memo := by
      rw [hmy, gamma'_concat]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (dhPk_mem_self hReal hlenA))
    exact dhPk_shape_of_mem_safe (p := mkAi 13 lit_ikAPk) (by simp [pkCandsN20]) (by decide)
      (safeMemoReal_to_bytes hb.serIkA.2) hmem gn.ikAPk
  have hsh14 : (gamma' interp' S0 (gClean g) (dhPk ikBSkClean)).shape = cleanShapeFn interp' S0 g 14 := by
    have hpeer : stA0Clean.peerIk = DY.Concat.concat (litByte 5) (dhPk ikBSkClean) := by
      rw [stA0Clean_eq_pure]; rfl
    have hmem : (dhPk ikBSkClean, (gamma' interp' S0 (gClean g) (dhPk ikBSkClean)).shape,
        gamma interp' S0 (gClean g) (dhPk ikBSkClean)) ∈ (gamma' interp' S0 (gClean g) stA0Clean.peerIk).memo := by
      rw [hpeer, gamma'_concat]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (dhPk_mem_self hReal hlenB))
    exact dhPk_shape_of_mem_safe (p := mkAi 14 lit_ikBPk) (by simp [pkCandsN20]) (by decide)
      (safeMemoReal_to_bytes hb.serIkB.2) hmem gn.ikBPk
  have hsh15 : (gamma' interp' S0 (gClean g) (dhPk spkBSkClean)).shape = cleanShapeFn interp' S0 g 15 :=
    dhPk_shape_of_mem_safe (p := mkAi 15 lit_spkBPk) (by simp [pkCandsN20]) (by decide)
      (safeMemoReal_to_bytes hb.spkBPk.2) (dhPk_mem_self hReal hlenS) gn.spkBPk
  have hsh16 : (gamma' interp' S0 (gClean g) (dhPk (randTerm 22 32))).shape = cleanShapeFn interp' S0 g 16 := by
    have hek : oClean.ek = dhPk (randTerm 22 32) := by rw [oClean_eq_pure]; rfl
    exact dhPk_shape_of_mem_safe (p := mkAi 16 lit_ekPk) (by simp [pkCandsN20]) (by decide)
      (safeMemoReal_to_bytes (hek ▸ hb.ek.2)) (dhPk_mem_self hReal hlen22) gn.ekPk
  have hsh17 : (gamma' interp' S0 (gClean g) (dhPk (randTerm 24 32))).shape = cleanShapeFn interp' S0 g 17 := by
    have hdhs : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
    exact dhPk_shape_of_mem_safe (p := mkAi 17 lit_dhsAPk) (by simp [pkCandsN20]) (by decide)
      (safeMemoReal_to_bytes (hdhs ▸ hb.dhsAPk.2)) (dhPk_mem_self hReal hlen24) gn.dhsAPk
  refine ⟨hsh13, hsh14, hsh15, hsh16, hsh17, fun s₁ hs₁ s₂ hs₂ hgam => ?_⟩
  simp only [n20DhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
  rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (try rw [gn.ikAPk] at hgam
       try rw [gn.ikBPk] at hgam
       try rw [gn.spkBPk] at hgam
       try rw [gn.ekPk] at hgam
       try rw [gn.dhsAPk] at hgam
       try rw [gn.dhsBPk] at hgam
       exact absurd (congrArg (List.take 2) hgam) (by decide))

theorem extraAndDhDisjoint_n20_call3
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hSpqr : RealSpqrSemantics S0) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g) :
    ExtraLeavesDisjoint interp' r S0 (gClean g)
      (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean g)
      (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) n20DhKeys3 := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hsa0, hsa1, hsa2, _, _⟩ := safeMemoReal_allStates hb
  have hsec := safeMemoReal_storedSecrets_tr3Clean hb
  have gn := gamma_n20_all hc hReal hp hsetup
  obtain ⟨hsh13, hsh14, hsh15, hsh16, hsh17, hInj4⟩ := n20_dhKeys3_shapes_and_inj hc hReal hp hsetup hb
  have hserA_g : gamma interp' S0 (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans dag28_eq_serA
  have hserB_g : gamma interp' S0 (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans dag31_eq_serB
  refine extraAndDhDisjoint_n20_of_safeMemoBytes (plaintextTerms_vis3Clean 64 64) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [runTrace_ss3Clean hp] at ht
    unfold prefixTerms principalTerms at ht
    rcases List.mem_append.mp ht with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [sendTerms_vis3Clean] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact safeMemoReal_to_bytes hb.ek.2
          · exact safeMemoReal_to_bytes hb.ct.2
          · exact safeMemoReal_to_bytes hb.m1.2
          · exact safeMemoReal_to_bytes hb.ek.2
          · exact safeMemoReal_to_bytes hb.ct.2
          · exact safeMemoReal_to_bytes hb.m2.2
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr3Clean_eq] at hst_mem
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
          rcases hst_mem with rfl | rfl | rfl
          · exact safeMemoReal_to_bytes hsa0
          · exact safeMemoReal_to_bytes hsa1
          · exact safeMemoReal_to_bytes hsa2
      · exact safeMemoReal_to_bytes (hsec t hs_mem)
    · rw [plaintextTerms_vis3Clean] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact safeMemoReal_to_bytes hb.pt1.2
      · exact safeMemoReal_to_bytes hb.pt2.2
  · intro t ht
    obtain ⟨ownS, hbob⟩ := bobTrials_c2_eq_local (tr := tr3Clean 64 64) hp
    rw [runTrace_ss3Clean hp, honestSaltsOf_ss3Clean hp, hbob] at ht
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht_trial
    · exact safeMemoReal_to_bytes hb.ek.2
    · exact safeMemoReal_to_bytes hb.ct.2
    · exact safeMemoReal_to_bytes hb.m2.2
    · refine memoAll_trialTerms ?_ (safeMemoReal_to_bytes hb.ct2.2) ?_ t ht_trial
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact safeMemoReal_to_bytes hb.keysRk.2
        · exact safeMemoReal_to_bytes hb.keysCk.2
        · exact safeMemoReal_to_bytes hb.keysPqr.2
        · exact safeMemoReal_to_bytes hb.stA0Cks.2
        · exact safeMemoReal_to_bytes hb.stA2Cks.2
        · exact safeMemoReal_to_bytes hb.seed1.2
      · intro seed hseed salt hsalt
        injection hseed with hs; subst hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact safeMemoBytes_trialGroup hReal (base := 60) (macBase := 64) (by decide) (by decide)
            hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2)
            gn.seed2 (safeMemoReal_to_bytes hb.seed2.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire2.1 (safeMemoReal_to_bytes hb.wire2.2)
            cert_tg60_prk cert_tg60_ck cert_tg60_mk cert_tg60_iv cert_tg60_fmac
            (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 66) (macBase := 70) (by decide) (by decide)
            hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2)
            gn.seed2 (safeMemoReal_to_bytes hb.seed2.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire2.1 (safeMemoReal_to_bytes hb.wire2.2)
            cert_tg66_prk cert_tg66_ck cert_tg66_mk cert_tg66_iv cert_tg66_fmac
            (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 45) (macBase := 50) (by decide) (by decide)
            hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2)
            gn.seed2 (safeMemoReal_to_bytes hb.seed2.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire2.1 (safeMemoReal_to_bytes hb.wire2.2)
            cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv cert_tg45_fmac
            (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
  · intro ls hls
    rw [runTrace_ss3Clean hp, storedStates_eq_of_parties hp.ha hp.hb hp.hopk,
        storedStates_tr3Clean_eq] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl <;>
      exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 },
        rfl, by decide⟩
  · intro s hs
    simp only [n20DhKeys3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨mkAi 13 lit_ikAPk, by simp [pkCandsN20], by decide, gn.ikAPk, Or.inl hsh13⟩
    · exact ⟨mkAi 14 lit_ikBPk, by simp [pkCandsN20], by decide, gn.ikBPk, Or.inl hsh14⟩
    · exact ⟨mkAi 15 lit_spkBPk, by simp [pkCandsN20], by decide, gn.spkBPk, Or.inl hsh15⟩
    · exact ⟨mkAi 16 lit_ekPk, by simp [pkCandsN20], by decide, gn.ekPk, Or.inl hsh16⟩
    · exact ⟨mkAi 17 lit_dhsAPk, by simp [pkCandsN20], by decide, gn.dhsAPk, Or.inl hsh17⟩
  · intro s₁ hs₁ s₂ hs₂
    exact hInj4 s₁ (by simp [n20DhKeys3, n20DhKeys4] at hs₁ ⊢; tauto)
      s₂ (by simp [n20DhKeys3, n20DhKeys4] at hs₂ ⊢; tauto)

/-! ## 5. Call-4 `NoDhsBPk` (Non-Flipped `dhBob` Branch) & `extraAndDhDisjoint_n20_call4` -/

private abbrev NoDhsBPk (interp : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoAll (fun y => y.2.2 ≠ lit_dhsBPk) interp S0 g t

private def non18LitsN20 : List HwBytes :=
  [setup.aliceId, setup.bobId, setup.spk,
   dagBytes 67, dagBytes 69, dagBytes 71, dagBytes 72, dagBytes 127,
   lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk,
   lit_dh1, lit_dh2, lit_dh3, lit_dhInit, lit_dhBob, lit_dhSelfA,
   lit_pqPrk, lit_keysRk, lit_keysCk, lit_keysPqr,
   lit_stA0Prk, lit_stA0Rk, lit_stA0Cks,
   lit_seed1, lit_stA1Cks, lit_seed2, lit_stA2Cks,
   lit_stBPrk, lit_rkB3, lit_cksB3,
   lit_selfAPrk, lit_selfARk, lit_selfACkr, lit_selfASeed, lit_selfACk1,
   List.replicate 32 0x00#8, List.replicate 32 0xff#8]

private theorem cert_n20_non18_lits :
    ((non18LitsN20.all fun b => b != lit_dhsBPk) &&
     (lit_dhsBPk.length == 32) &&
     ((dagBytes 70).length != 32) &&
     ((dagBytes 105).length != 32) &&
     ((dagBytes 106).length != 32) &&
     ((dagBytes 120).length != 32) &&
     ((dagBytes 121).length != 32) &&
     (bs_pqskB.length != 32) &&
     (bs_coins1.length != 32) &&
     (bs_coins2.length != 32) &&
     (bs_pt1.length != 32) &&
     (bs_pt2.length != 32) &&
     (pqxdhLblFast.length != 32) &&
     (wrLblFast.length != 32) &&
     (wmkLblFast.length != 32) &&
     (lit_ikAPk.length == 32) &&
     (lit_ikBPk.length == 32) &&
     (lit_keysRk.length == 32) &&
     (lit_keysCk.length == 32) &&
     (lit_stA0Rk.length == 32) &&
     (lit_rkB3.length == 32) &&
     (lit_selfARk.length == 32) &&
     (lit_dhsAPk.length == 32) &&
     (lit_dh1.length == 32) &&
     (lit_dh2.length == 32) &&
     (lit_dh3.length == 32) &&
     ((dagBytes 71).length == 32) &&
     (lit_tg36_ck.length == 32) &&
     (lit_tg36_mk.length == 32) &&
     (lit_tg36_iv.length == 32) &&
     (lit_tg45_ck.length == 32) &&
     (lit_tg45_mk.length == 32) &&
     (lit_tg45_iv.length == 32) &&
     ((shiftUtf8HwBytes "alice").length == 5) &&
     ((shiftUtf8HwBytes "bob").length == 3)) = true := by
  rfl_kernel

private theorem ne_dhsBPk_of_len_ne32 {bs : HwBytes} (h : bs.length ≠ 32) : bs ≠ lit_dhsBPk := by
  intro heq
  have h32 : lit_dhsBPk.length = 32 := (cert_n20_pk_uniq (mkAi 18 lit_dhsBPk) (by simp [pkCandsN20])).1
  rw [heq] at h; exact h h32

private theorem ne_dhsBPk_of_mem_non18 {bs : HwBytes} (h : bs ∈ non18LitsN20) : bs ≠ lit_dhsBPk := by
  have hc := cert_n20_non18_lits
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hc
  exact hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 bs h

private theorem ne_dhsBPk_of_cand_ne18 {bs : HwBytes} {c : CandEntry}
    (hc : c ∈ cleanMasterCsLit) (hcb : c.bytes = bs) (hne : c.shapeTag ≠ 18) : bs ≠ lit_dhsBPk := by
  intro heq
  have h18 := (cert_n20_pk_uniq (mkAi 18 lit_dhsBPk) (by simp [pkCandsN20])).2.2.1 c hc (hcb.trans heq)
  exact hne h18

private theorem noDhsBPk_lt32 (_t _sh : DY.Bytes) (b : HwBytes) (h : b.length < 32) :
    b ≠ lit_dhsBPk := ne_dhsBPk_of_len_ne32 (by omega)

private theorem noDhsBPk_concat {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {a b : DY.Bytes} (ha : NoDhsBPk interp S0 g a) (hb : NoDhsBPk interp S0 g b)
    (hroot : gamma interp S0 g a ++ gamma interp S0 g b ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (DY.Concat.concat a b) := memoAll_concat ha hb hroot

private theorem noDhsBPk_symEnc {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp) {k iv pt : DY.Bytes}
    (hk32 : (gamma interp S0 g k).length = 32) (hiv16 : 16 ≤ (gamma interp S0 g iv).length)
    (hk : NoDhsBPk interp S0 g k) (hiv : NoDhsBPk interp S0 g iv) (hpt : NoDhsBPk interp S0 g pt)
    (hroot : (gamma interp S0 g (DY.SymEnc.symEnc k iv pt)).length ≠ 32) :
    NoDhsBPk interp S0 g (DY.SymEnc.symEnc k iv pt) :=
  memoAll_symEnc hReal hk32 hiv16 hk hiv hpt fun _ _ =>
    ne_dhsBPk_of_len_ne32 (by rw [← Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_symEnc_real S0 g hReal hk32 hiv16]; exact hroot)

private theorem noDhsBPk_trWireMsg {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation)
    (hrk : NoDhsBPk interp S0 g rk) (hct : NoDhsBPk interp S0 g ct) (hpq : NoDhsBPk interp S0 g pq)
    (hroot : (gamma interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev)).length ≠ 32) :
    NoDhsBPk interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) :=
  memoAll_trWireMsg ver rk cnt pcnt ct pq ev hrk hct hpq fun _ _ => ne_dhsBPk_of_len_ne32 hroot

private theorem noDhsBPk_trialTerms {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hExtra : ∀ u ∈ ctx.extra, NoDhsBPk interp S0 g u)
    (hCt : NoDhsBPk interp S0 g msg.ciphertext)
    (hSeed : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey ∧
      NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey ∧
      NoDhsBPk interp S0 g (trMsgKeys salt seed).iv ∧
      NoDhsBPk interp S0 g (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, NoDhsBPk interp S0 g t :=
  memoAll_trialTerms hExtra hCt hSeed

private theorem noDhsBPk_trMsgKeys {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    {salt seed : DY.Bytes}
    (hbase : 19 ≤ base)
    (hsalt_g : gamma interp S0 g salt = bsSalt) (hsalt_m : NoDhsBPk interp S0 g salt)
    (hseed_g : gamma interp S0 g seed = bsSeed) (hseed_m : NoDhsBPk interp S0 g seed)
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hsub : ∀ c ∈ tgLit base macBase prk ck mk iv fmac bsA bsB bsW, c ∈ cleanMasterCsLit) :
    NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey ∧
    NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey ∧
    NoDhsBPk interp S0 g (trMsgKeys salt seed).iv := by
  have hwmk_g : gamma interp S0 g (lit "WhisperMessageKeys") = wmkLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hwmk_m : NoDhsBPk interp S0 g (lit "WhisperMessageKeys") :=
    memoAll_lit _ (by rw [ofByteArray_toUTF8_eq_shift]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have mLb : ∀ b : UInt8, NoDhsBPk interp S0 g (litByte b) := fun _ =>
    memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hm_prk : NoDhsBPk interp S0 g (hmac salt seed) :=
    memoAll_kdf hReal hsalt_m hseed_m (by
      rw [hsalt_g, hseed_g, hprk]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi base prk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 hbase _))
  have hg_prk : gamma interp S0 g (hmac salt seed) = prk := by rw [gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk]
  have hm_ck : NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey :=
    memoAll_hkdfBlock1 hReal hm_prk hwmk_m (mLb 1)
      (fun _ _ => by rw [hwmk_g]; exact ne_dhsBPk_of_len_ne32 (by dsimp only; decide +kernel))
      (fun _ _ => by rw [hg_prk, hwmk_g, hck]
                     exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 1) ck) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_ck : gamma interp S0 g (hkdfBlock1 (hmac salt seed) (lit "WhisperMessageKeys")) = ck := by
    unfold hkdfBlock1; rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, hwmk_g, gamma_litByte_eq]; exact hck
  have hm_mk : NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey :=
    memoAll_hkdfBlock2 hReal hm_prk hm_ck hwmk_m (mLb 2)
      (fun _ _ => by rw [hwmk_g]; exact ne_dhsBPk_of_len_ne32 (by dsimp only; decide +kernel))
      (fun _ _ => by rw [hg_ck, hwmk_g]
                     exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (ck ++ (wmkLblFast ++ [0x02#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
      (fun _ _ => by rw [hg_prk, hg_ck, hwmk_g, hmk]
                     exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 2) mk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_mk : gamma interp S0 g (hkdfBlock2 (hmac salt seed) (lit "WhisperMessageKeys")) = mk := by
    unfold hkdfBlock2; rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, gamma_concat, hg_ck, hwmk_g, gamma_litByte_eq]; exact hmk
  have hm_iv : NoDhsBPk interp S0 g (trMsgKeys salt seed).iv :=
    memoAll_hkdfBlock3 hReal hm_prk hm_mk hwmk_m (mLb 3)
      (fun _ _ => by rw [hwmk_g]; exact ne_dhsBPk_of_len_ne32 (by dsimp only; decide +kernel))
      (fun _ _ => by rw [hg_mk, hwmk_g]
                     exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (mk ++ (wmkLblFast ++ [0x03#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
      (fun _ _ => by rw [hg_prk, hg_mk, hwmk_g, hiv]
                     exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 3) iv) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  exact ⟨hm_ck, hm_mk, hm_iv⟩

private theorem noDhsBPk_trialGroup {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hbase : 19 ≤ base) (hmacBase : 19 ≤ macBase)
    (hsalt_g : gamma interp S0 g salt = bsSalt) (hsalt_m : NoDhsBPk interp S0 g salt)
    (hseed_g : gamma interp S0 g seed = bsSeed) (hseed_m : NoDhsBPk interp S0 g seed)
    (ha_g : gamma interp S0 g a = bsA) (ha_m : NoDhsBPk interp S0 g a)
    (hb_g : gamma interp S0 g b = bsB) (hb_m : NoDhsBPk interp S0 g b)
    (hw_g : gamma interp S0 g w = bsW) (hw_m : NoDhsBPk interp S0 g w)
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac)
    (hsub : ∀ c ∈ tgLit base macBase prk ck mk iv fmac bsA bsB bsW, c ∈ cleanMasterCsLit) :
    NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey ∧
    NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey ∧
    NoDhsBPk interp S0 g (trMsgKeys salt seed).iv ∧
    NoDhsBPk interp S0 g (computeMac (trMsgKeys salt seed).macKey a b w) := by
  obtain ⟨hm_ck, hm_mk, hm_iv⟩ := noDhsBPk_trMsgKeys hReal hbase hsalt_g hsalt_m hseed_g hseed_m hprk hck hmk hiv hsub
  have hwmk_g : gamma interp S0 g (lit "WhisperMessageKeys") = wmkLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hg_mk : gamma interp S0 g (trMsgKeys salt seed).macKey = mk := by
    dsimp only [trMsgKeys, hkdfBlock2, hkdfBlock1]
    rw [gamma_hmac_real S0 g hReal, gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk,
        gamma_concat, gamma_concat, gamma_hmac_real S0 g hReal, gamma_hmac_real S0 g hReal,
        hsalt_g, hseed_g, hprk, gamma_concat, hwmk_g, gamma_litByte_eq,
        show UInt8.toBitVec 1 = 0x01#8 from rfl, hck, gamma_litByte_eq]; exact hmk
  have hm_bw := memoAll_concat hb_m hw_m (by
    rw [hb_g, hw_g]; exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (bsB ++ bsW)) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_abw := memoAll_concat ha_m hm_bw (by
    rw [ha_g, gamma_concat, hb_g, hw_g]
    exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (bsA ++ (bsB ++ bsW))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_fmac := memoAll_kdf hReal hm_mk hm_abw (by
    rw [hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac]
    exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi macBase fmac) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 hmacBase _))
  exact ⟨hm_ck, hm_mk, hm_iv, memoAll_trunc8 hm_fmac (ne_dhsBPk_of_len_ne32 (by simp [List.length_take]; omega))⟩

private theorem noDhsBPk_pqxdh {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hp : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsk : NoDhsBPk interp S0 g ls.state.sk)
    (hsk_len : 32 ≤ (gamma interp S0 g ls.state.sk).length) :
    NoDhsBPk interp S0 g (DY.Comparse.serialize ls) := by
  have hc := cert_n20_non18_lits; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have halice_len : (shiftUtf8HwBytes "alice").length = 5 := hc.1.2
  have hbob_len : (shiftUtf8HwBytes "bob").length = 3 := hc.2
  have hps_len : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      NoDhsBPk interp S0 g p ∧ 1 ≤ (gamma interp S0 g p).length := by
    intro p hp'; simp only [List.mem_append] at hp'
    rcases hp' with h1 | h2 | h3
    · rw [slowString_serialize_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with hnat | rfl
      · have h := memoAll_slowNat_serialize (P := fun y => y.2.2 ≠ lit_dhsBPk) (interp := interp) (S := S0) (g := g) noDhsBPk_lt32 _ hnat; exact ⟨h.1, by omega⟩
      · have hlen : (ofByteArray ls.participant.toUTF8).length = 5 ∨ (ofByteArray ls.participant.toUTF8).length = 3 := by
          rw [ofByteArray_toUTF8_eq_shift]; rcases hp with h | h <;> rw [h]
          · exact Or.inl halice_len
          · exact Or.inr hbob_len
        exact ⟨memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by dsimp only; rcases hlen with h | h <;> omega)),
          by rw [gamma_literalToBytes_eq]; rcases hlen with h | h <;> omega⟩
    · have h := memoAll_bool_serialize (P := fun y => y.2.2 ≠ lit_dhsBPk) (interp := interp) (S := S0) (g := g) noDhsBPk_lt32 _ h2; exact ⟨h.1, by omega⟩
    · have h := memoAll_bool_serialize (P := fun y => y.2.2 ≠ lit_dhsBPk) (interp := interp) (S := S0) (g := g) noDhsBPk_lt32 _ h3; exact ⟨h.1, by omega⟩
  have hcp : ∀ (ps : List DY.Bytes),
      (∀ p ∈ ps, NoDhsBPk interp S0 g p ∧ 1 ≤ (gamma interp S0 g p).length) →
      NoDhsBPk interp S0 g (_root_.Comparse.concatPrefixes ps ls.state.sk) ∧
      32 + ps.length ≤ (gamma interp S0 g (_root_.Comparse.concatPrefixes ps ls.state.sk)).length := by
    intro ps; induction ps with
    | nil => intro _; rw [concatPrefixes_nil]; exact ⟨hsk, by simpa using hsk_len⟩
    | cons p rest ih =>
      intro hmem; rw [concatPrefixes_cons]
      have ⟨hmr, hlr⟩ := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      have ⟨hmp, hlp⟩ := hmem p List.mem_cons_self
      refine ⟨memoAll_concat hmp hmr (ne_dhsBPk_of_len_ne32 (by rw [List.length_append]; omega)), ?_⟩
      rw [gamma_concat, List.length_append]; simp only [List.length_cons]; omega
  rw [serialize_local_pqxdh_eq_bridge]; exact (hcp _ hps_len).1

private theorem noDhsBPk_localTR {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ls : DY.PersistentLocalState.LocalState TRState)
    {cLast : RecvChain} (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx)
    (hp1 : ls.participant = "alice" ∨ ls.participant = "bob")
    (hp2 : ls.state.peer = "alice" ∨ ls.state.peer = "bob")
    (hrc : ∀ c ∈ ls.state.recv, c.rIdx < 20)
    (hcore : ∀ t ∈ [ls.state.myIk, ls.state.peerIk, ls.state.rk, ls.state.dhs, ls.state.cks,
        ls.state.sid, ls.state.spqr] ++
        ls.state.recv.flatMap (fun c => [c.ratchetKey, c.chainKey]),
      NoDhsBPk interp S0 g t) :
    NoDhsBPk interp S0 g (DY.Comparse.serialize ls) := by
  have hc := cert_n20_non18_lits; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hStr : ∀ s, s = "alice" ∨ s = "bob" → ofByteArray s.toUTF8 ≠ lit_dhsBPk := fun s hs => by
    apply ne_dhsBPk_of_len_ne32; rw [ofByteArray_toUTF8_eq_shift]
    rcases hs with rfl | rfl
    · omega
    · omega
  have hno0100 := (cert_n20_pk_uniq (mkAi 18 lit_dhsBPk) (by simp [pkCandsN20])).2.1
  intro y hy
  rcases serialize_localTR_memo interp S0 g ls hy with ⟨p, hp, hmp⟩ | ⟨_, hsuf⟩
  · have hancM : NoDhsBPk interp S0 g (stateAnchorPair ls).1 ∧ NoDhsBPk interp S0 g (stateAnchorPair ls).2 := by
      unfold stateAnchorPair; rw [hlast]; have hcm := List.mem_of_getLast? hlast
      exact ⟨hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hcm, by simp⟩)),
        memoAll_recvTailTerm noDhsBPk_lt32 cLast (hrc cLast hcm)⟩
    have hm_p : NoDhsBPk interp S0 g p := by
      unfold trStateProxyRoots at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
      rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact (memoAll_bool_serialize noDhsBPk_lt32 true h).1
      · exact (memoAll_bool_serialize noDhsBPk_lt32 false h).1
      · exact memoAll_slowString_serialize noDhsBPk_lt32 _ (hStr _ hp1) h
      · exact memoAll_slowString_serialize noDhsBPk_lt32 _ (hStr _ hp2) h
      · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact (memoAll_uint32_serialize noDhsBPk_lt32 _ h).1
      · exact (memoAll_uint32_serialize noDhsBPk_lt32 _ h).1
      · subst h; exact hcore _ (by simp)
      · exact (memoAll_slowNat_serialize noDhsBPk_lt32 _ h).1
      · rcases h with rfl | rfl | rfl | rfl
        · exact hcore _ (by simp)
        · exact memoAll_lit .empty (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
        · exact hancM.1
        · exact hancM.2
      · obtain ⟨c, hc_mem, hcm⟩ := h
        rcases hcm with ((rfl | rfl) | h1) | h2
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩))
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩))
        · exact (memoAll_uint32_serialize noDhsBPk_lt32 _ h1).1
        · exact (memoAll_slowNat_serialize noDhsBPk_lt32 _ h2).1
    exact hm_p y hmp
  · intro heq
    exact hno0100 (List.IsSuffix.trans (suffix_0100_of_stateAnchorPair (interp := interp) (S0 := S0) (g := g) hlast hr) (heq ▸ hsuf))

private theorem ofByteArray_zero32_eq :
    ofByteArray (ByteArray.mk (Array.replicate 32 0)) = List.replicate 32 0x00#8 := by decide +kernel
private theorem ofByteArray_ff32_eq :
    ofByteArray (ByteArray.mk (Array.replicate 32 0xff)) = List.replicate 32 0xff#8 := by decide +kernel
private theorem shiftUtf8_pqxdh_eq :
    shiftUtf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024" = pqxdhLblFast := by decide +kernel
private theorem shiftUtf8_wr_eq :
    shiftUtf8HwBytes "WhisperRatchet" = wrLblFast := by decide +kernel
private theorem shiftUtf8_wmk_eq :
    shiftUtf8HwBytes "WhisperMessageKeys" = wmkLblFast := by decide +kernel

private theorem cert_n20_aux_facts :
    ((setup.aliceId.length == 32) &&
     (setup.bobId.length == 32) &&
     (setup.spk.length == 32) &&
     ((dagBytes 67).length == 32) &&
     ((dagBytes 69).length == 32) &&
     ((dagBytes 72).length == 32) &&
     ((dagBytes 127).length == 32) &&
     ((pqxdhLblFast ++ [0x01#8]).length != 32) &&
     ((pqxdhLblFast ++ [0x02#8]).length != 32) &&
     ((pqxdhLblFast ++ [0x03#8]).length != 32) &&
     ((wrLblFast ++ [0x01#8]).length != 32) &&
     ((wrLblFast ++ [0x02#8]).length != 32) &&
     ((dagBytes 111).length != 32) &&
     ((dagBytes 126).length != 32) &&
     decide (32 ≤ bs_pqskB.length) &&
     (lit_spkBPk != lit_dhsAPk)) = true := by
  rfl_kernel

private theorem noDhsBPk_spqrA2B_local {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    NoDhsBPk interp S0 g spqrA2B :=
  memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel))

private theorem noDhsBPk_spqrB2A_local {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    NoDhsBPk interp S0 g spqrB2A :=
  memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel))

private structure NoDhsBPkSetup (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) : Prop where
  mZero : NoDhsBPk interp' S0 (gClean g) DY.Spqr.zeroKey
  mIkA : NoDhsBPk interp' S0 (gClean g) ikASkClean
  mIkB : NoDhsBPk interp' S0 (gClean g) ikBSkClean
  mSpkB : NoDhsBPk interp' S0 (gClean g) spkBSkClean
  mPqskB : NoDhsBPk interp' S0 (gClean g) pqskBClean
  m24 : NoDhsBPk interp' S0 (gClean g) (randTerm 24 32)
  m31 : NoDhsBPk interp' S0 (gClean g) (randTerm 31 32)
  m38 : NoDhsBPk interp' S0 (gClean g) (randTerm 38 32)
  m45 : NoDhsBPk interp' S0 (gClean g) dhsBClean
  mPkS : NoDhsBPk interp' S0 (gClean g) spkBPkClean
  mEk : NoDhsBPk interp' S0 (gClean g) oClean.ek
  mPk24 : NoDhsBPk interp' S0 (gClean g) (dhPk (randTerm 24 32))
  mCt : NoDhsBPk interp' S0 (gClean g) oClean.ct
  mKeysCk : NoDhsBPk interp' S0 (gClean g) oClean.keys.ck
  mSerA : NoDhsBPk interp' S0 (gClean g) stA0Clean.myIk
  mSerB : NoDhsBPk interp' S0 (gClean g) stA0Clean.peerIk
  mStA0Rk : NoDhsBPk interp' S0 (gClean g) stA0Clean.rk
  mStA0Cks : NoDhsBPk interp' S0 (gClean g) stA0Clean.cks
  mStA0Sid : NoDhsBPk interp' S0 (gClean g) stA0Clean.sid
  mSpqrA0 : NoDhsBPk interp' S0 (gClean g) stA0Clean.spqr
  mSpqrA1 : NoDhsBPk interp' S0 (gClean g) (spqrA1Clean 64)
  mSalt1 : NoDhsBPk interp' S0 (gClean g) (salt1Clean 64)
  mPqm1 : NoDhsBPk interp' S0 (gClean g) (pqm1Clean 64)
  mSpqrA2 : NoDhsBPk interp' S0 (gClean g) (spqrA2Clean 64 64)
  mSalt2 : NoDhsBPk interp' S0 (gClean g) (salt2Clean 64 64)
  mPqm2 : NoDhsBPk interp' S0 (gClean g) (pqm2Clean 64 64)
  mSeed1 : NoDhsBPk interp' S0 (gClean g) (kdfCk stA0Clean.cks).2
  mStA1Cks : NoDhsBPk interp' S0 (gClean g) (stA1Clean 64).cks
  mSeed2 : NoDhsBPk interp' S0 (gClean g) (kdfCk (stA1Clean 64).cks).2
  mStA2Cks : NoDhsBPk interp' S0 (gClean g) (stA2Clean 64 64).cks
  mRkB3 : NoDhsBPk interp' S0 (gClean g) rkB3Clean
  mCksB3 : NoDhsBPk interp' S0 (gClean g) cksB3Clean
  mSpqrB3 : NoDhsBPk interp' S0 (gClean g) (spqrB3Clean 64 64)
  mSelfARk : NoDhsBPk interp' S0 (gClean g)
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1
  mSelfACkr : NoDhsBPk interp' S0 (gClean g)
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2
  mSelfASeed : NoDhsBPk interp' S0 (gClean g)
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2
  mSelfACk1 : NoDhsBPk interp' S0 (gClean g)
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1

private theorem noDhsBPk_n20_setup
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g)
    (hb : CleanTmplBundle interp' S0 g cleanPts)
    (hNoFlip : DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean =
      ({ pk := dhPk (randTerm 24 32), sk := dhsBClean } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :
    NoDhsBPkSetup interp' S0 g := by
  have gn := gamma_n20_all hc hReal hp hsetup
  have hcl := cert_n20_non18_lits
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcl
  rcases hcl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hl70⟩, _⟩, _⟩, _⟩, _⟩,
    hl_pqsk⟩, hl_c1⟩, hl_c2⟩, hl_pt1⟩, hl_pt2⟩, hl_pqLbl⟩, hl_wrLbl⟩, _⟩,
    hl_ikAPk⟩, hl_ikBPk⟩, hl_keysRk⟩, hl_keysCk⟩, hl_stA0Rk⟩, hl_rkB3⟩, hl_selfARk⟩, hl_dhsAPk⟩,
    hl_dh1⟩, hl_dh2⟩, hl_dh3⟩, hl_kemSs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have haux := cert_n20_aux_facts
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl_aId, hl_bId⟩, hl_spk⟩, hl_67⟩, hl_69⟩, hl_72⟩, hl_127⟩,
    hl_pq1⟩, hl_pq2⟩, hl_pq3⟩, hl_wr1⟩, hl_wr2⟩, _⟩, _⟩, _⟩, _⟩
  have hlenA : (gamma interp' S0 (gClean g) ikASkClean).length = 32 := gn.ikASk.symm ▸ hl_aId
  have hlenB : (gamma interp' S0 (gClean g) ikBSkClean).length = 32 := gn.ikBSk.symm ▸ hl_bId
  have hlenS : (gamma interp' S0 (gClean g) spkBSkClean).length = 32 := gn.spkBSk.symm ▸ hl_spk
  have hlen22 : (gamma interp' S0 (gClean g) (randTerm 22 32)).length = 32 := by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_67
  have hlen23 : (gamma interp' S0 (gClean g) (randTerm 23 32)).length = 32 := by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_69
  have hlen24 : (gamma interp' S0 (gClean g) (randTerm 24 32)).length = 32 := by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_72
  have hlen45 : (gamma interp' S0 (gClean g) dhsBClean).length = 32 := by unfold dhsBClean; rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_127
  have hlb1 : gamma interp' S0 (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp' S0 (gClean g) 1
  have hlb2 : gamma interp' S0 (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp' S0 (gClean g) 2
  have hlb5 : gamma interp' S0 (gClean g) (litByte 5) = [0x05#8] := gamma_litByte_eq interp' S0 (gClean g) 5
  have mLb : ∀ b : UInt8, NoDhsBPk interp' S0 (gClean g) (litByte b) := fun _ => memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have mIdx1 : NoDhsBPk interp' S0 (gClean g) (DY.Spqr.encodeSpqrIndexTerm 1) := memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have mZero : NoDhsBPk interp' S0 (gClean g) DY.Spqr.zeroKey := memoAll_lit _ (by rw [ofByteArray_zero32_eq]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDisc : NoDhsBPk interp' S0 (gClean g) DY.Libsignal.PQXDH.discontinuity := memoAll_lit _ (by rw [ofByteArray_ff32_eq]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hpqLbl_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift, shiftUtf8_pqxdh_eq]
  have hwrLbl_g : gamma interp' S0 (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift, shiftUtf8_wr_eq]
  have mPqLbl : NoDhsBPk interp' S0 (gClean g) DY.Libsignal.PQXDH.pqxdhLabel :=
    memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by rw [ofByteArray_toUTF8_eq_shift, shiftUtf8_pqxdh_eq]; exact hl_pqLbl))
  have mWrLbl : NoDhsBPk interp' S0 (gClean g) (lit "WhisperRatchet") :=
    memoAll_lit _ (ne_dhsBPk_of_len_ne32 (by rw [ofByteArray_toUTF8_eq_shift, shiftUtf8_wr_eq]; exact hl_wrLbl))
  have mIkA : NoDhsBPk interp' S0 (gClean g) ikASkClean :=
    memoAll_rand (by decide) (by rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change gamma _ _ _ ikASkClean ≠ _; rw [gn.ikASk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; exact List.mem_cons_self))
  have mIkB : NoDhsBPk interp' S0 (gClean g) ikBSkClean :=
    memoAll_rand (by decide) (by rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change gamma _ _ _ ikBSkClean ≠ _; rw [gn.ikBSk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mSpkB : NoDhsBPk interp' S0 (gClean g) spkBSkClean :=
    memoAll_rand (by decide) (by rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change gamma _ _ _ spkBSkClean ≠ _; rw [gn.spkBSk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mPqskB : NoDhsBPk interp' S0 (gClean g) pqskBClean :=
    memoAll_rand (by decide) (by rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change gamma _ _ _ pqskBClean ≠ _; rw [hb.pqskB.1]; exact ne_dhsBPk_of_len_ne32 hl_pqsk)
  have m22 : NoDhsBPk interp' S0 (gClean g) (randTerm 22 32) := memoAll_rand (by decide) (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have m23 : NoDhsBPk interp' S0 (gClean g) (randTerm 23 32) := memoAll_rand (by decide) (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have m24 : NoDhsBPk interp' S0 (gClean g) (randTerm 24 32) := memoAll_rand (by decide) (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have m31 : NoDhsBPk interp' S0 (gClean g) (randTerm 31 32) := memoAll_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_pt1)
  have m32 : NoDhsBPk interp' S0 (gClean g) (coins1Clean 64) := memoAll_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_c1)
  have m38 : NoDhsBPk interp' S0 (gClean g) (randTerm 38 32) := memoAll_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_pt2)
  have m39 : NoDhsBPk interp' S0 (gClean g) (coins2Clean 64) := memoAll_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_c2)
  have m45 : NoDhsBPk interp' S0 (gClean g) dhsBClean := memoAll_rand (by decide) (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mPkA : NoDhsBPk interp' S0 (gClean g) (dhPk ikASkClean) := memoAll_dhPk hReal hlenA mIkA (by rw [gn.ikASk, cert_ikAPk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mPkB : NoDhsBPk interp' S0 (gClean g) (dhPk ikBSkClean) := memoAll_dhPk hReal hlenB mIkB (by rw [gn.ikBSk, cert_ikBPk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mPkS : NoDhsBPk interp' S0 (gClean g) spkBPkClean := memoAll_dhPk hReal hlenS mSpkB (by rw [gn.spkBSk, cert_spkBPk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mPk22 : NoDhsBPk interp' S0 (gClean g) (dhPk (randTerm 22 32)) :=
    memoAll_dhPk hReal hlen22 m22 (by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519PubBytesFast (dagBytes 67) ≠ _; rw [cert_ekPk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mEk : NoDhsBPk interp' S0 (gClean g) oClean.ek := by rw [oClean_eq_pure]; exact mPk22
  have mPk24 : NoDhsBPk interp' S0 (gClean g) (dhPk (randTerm 24 32)) :=
    memoAll_dhPk hReal hlen24 m24 (by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519PubBytesFast (dagBytes 72) ≠ _; rw [cert_dhsAPk]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mKemPk : NoDhsBPk interp' S0 (gClean g) pqpkBClean := memoAll_kemPk mPqskB
  have mCt : NoDhsBPk interp' S0 (gClean g) oClean.ct := by
    have hctP : gamma interp' S0 (gClean g) oCleanPure.ct = dagBytes 70 := oClean_eq_pure ▸ hb.ct.1
    rw [oClean_eq_pure]
    exact memoAll_kemEncap_fst hlen23 mKemPk m23 hctP (fun _ _ => ne_dhsBPk_of_len_ne32 hl70)
  have mKemSs := memoAll_kemEncap_snd hlen23 mKemPk m23 gn.kemSs (fun _ _ => ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDh1 := memoAll_agree_dhPk hc hReal hlenA hlenS mIkA mSpkB mPkA mPkS
    (fun _ _ => by rw [gn.ikASk, gn.spkBSk, cert_spkBPk, cert_dh1]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDh2 := memoAll_agree_dhPk hc hReal hlen22 hlenB m22 mIkB mPk22 mPkB
    (fun _ _ => by rw [gn.ikBSk, cert_ikBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519DhBytesFast (dagBytes 67) lit_ikBPk ≠ _; rw [cert_dh2]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDh3 := memoAll_agree_dhPk hc hReal hlen22 hlenS m22 mSpkB mPk22 mPkS
    (fun _ _ => by rw [gn.spkBSk, cert_spkBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519DhBytesFast (dagBytes 67) lit_spkBPk ≠ _; rw [cert_dh3]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDhInit := memoAll_agree_dhPk hc hReal hlen24 hlenS m24 mSpkB mPk24 mPkS
    (fun _ _ => by rw [gn.spkBSk, cert_spkBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519DhBytesFast (dagBytes 72) lit_spkBPk ≠ _; rw [cert_dhInit]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDhSelfA := memoAll_agree_dhPk hc hReal hlen24 hlen24 m24 m24 mPk24 mPk24
    (fun _ _ => by rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change x25519DhBytesFast (dagBytes 72) (x25519PubBytesFast (dagBytes 72)) ≠ _; rw [cert_dhsAPk, cert_dhSelfA]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mDhBob : NoDhsBPk interp' S0 (gClean g) (DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean) := by
    rw [hNoFlip]; refine memoAll_dh_pack hReal (gn.dhsAPk.symm ▸ hl_dhsAPk) hlen45 mPk24 m45 ?_
    rw [gn.dhsAPk]; unfold dhsBClean; rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 127) lit_dhsAPk ≠ _; rw [cert_dhBob]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hdisc_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.discontinuity = List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq, ofByteArray_ff32_eq]
  have hzero_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.zeroSalt = List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.PQXDH.zeroSalt; rw [gamma_literalToBytes_eq, ofByteArray_zero32_eq]
  have mIkm3 := memoAll_concat mDh3 mKemSs (ne_dhsBPk_of_len_ne32 (by rw [gn.dh3, gn.kemSs, List.length_append]; omega))
  have mIkm2 := memoAll_concat mDh2 mIkm3 (ne_dhsBPk_of_len_ne32 (by rw [gn.dh2, gamma_concat, gn.dh3, gn.kemSs]; simp [List.length_append]; omega))
  have mIkm1 := memoAll_concat mDh1 mIkm2 (ne_dhsBPk_of_len_ne32 (by rw [gn.dh1, gamma_concat, gamma_concat, gn.dh2, gn.dh3, gn.kemSs]; simp [List.length_append]; omega))
  have mIkm := memoAll_concat mDisc mIkm1 (ne_dhsBPk_of_len_ne32 (by
    rw [hdisc_g, gamma_concat, gamma_concat, gamma_concat, gn.dh1, gn.dh2, gn.dh3, gn.kemSs,
        List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_replicate, hl_dh1, hl_dh2, hl_dh3, hl_kemSs]; decide))
  have hpqPrk_g : gamma interp' S0 (gClean g)
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) = lit_pqPrk := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    rw [gamma_hmac_real S0 (gClean g) hReal, hzero_g, gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hdisc_g, gn.dh1, gn.dh2, gn.dh3, gn.kemSs, cert_pqPrk]
  have mPqPrk : NoDhsBPk interp' S0 (gClean g)
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) := by
    unfold hmac DY.Libsignal.PQXDH.pqxdhIkm; refine memoAll_kdf hReal mZero mIkm ?_
    rw [hzero_g, gamma_concat, gamma_concat, gamma_concat, gamma_concat, hdisc_g, gn.dh1, gn.dh2, gn.dh3, gn.kemSs, cert_pqPrk]
    exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have mKeysRk : NoDhsBPk interp' S0 (gClean g) oClean.keys.rk := by
    rw [oClean_eq_pure]
    exact memoAll_hkdfBlock1 hReal mPqPrk mPqLbl (mLb 1)
      (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g]; exact hl_pq1))
      (fun _ _ => ne_of_eq_of_ne
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g (congrArg (· ++ [1#8]) hpqLbl_g)) cert_keysRk)
        (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))
  have mKeysRkP : NoDhsBPk interp' S0 (gClean g) oCleanPure.keys.rk := oClean_eq_pure ▸ mKeysRk
  have hKeysRkP : gamma interp' S0 (gClean g) oCleanPure.keys.rk = lit_keysRk := oClean_eq_pure ▸ gn.keysRk
  have mKeysCk : NoDhsBPk interp' S0 (gClean g) oClean.keys.ck := by
    rw [oClean_eq_pure]
    exact memoAll_hkdfBlock2 hReal mPqPrk mKeysRkP mPqLbl (mLb 2)
      (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g]; exact hl_pq2))
      (fun _ _ => ne_dhsBPk_of_len_ne32 (Eq.mpr (congrArg (fun b => b.length ≠ 32)
        (congrArg₂ HAppend.hAppend hKeysRkP (congrArg (· ++ [2#8]) hpqLbl_g)))
        (by simp [List.length_append]; omega)))
      (fun _ _ => ne_of_eq_of_ne
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g
          (congrArg₂ HAppend.hAppend hKeysRkP (congrArg (· ++ [2#8]) hpqLbl_g)))
          cert_keysCk)
        (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))
  have mKeysCkP : NoDhsBPk interp' S0 (gClean g) oCleanPure.keys.ck := oClean_eq_pure ▸ mKeysCk
  have hKeysCkP : gamma interp' S0 (gClean g) oCleanPure.keys.ck = lit_keysCk := oClean_eq_pure ▸ gn.keysCk
  have mKeysPqr : NoDhsBPk interp' S0 (gClean g) oClean.keys.pqr := by
    rw [oClean_eq_pure]
    exact memoAll_hkdfBlock3 hReal mPqPrk mKeysCkP mPqLbl (mLb 3)
      (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g]; exact hl_pq3))
      (fun _ _ => ne_dhsBPk_of_len_ne32 (Eq.mpr (congrArg (fun b => b.length ≠ 32)
        (congrArg₂ HAppend.hAppend hKeysCkP (congrArg (· ++ [3#8]) hpqLbl_g)))
        (by simp [List.length_append]; omega)))
      (fun _ _ => ne_of_eq_of_ne
        (Eq.trans (congrArg₂ hmacSha256Fast hpqPrk_g
          (congrArg₂ HAppend.hAppend hKeysCkP (congrArg (· ++ [3#8]) hpqLbl_g)))
          cert_keysPqr)
        (ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))
  have mSerA : NoDhsBPk interp' S0 (gClean g) stA0Clean.myIk := by
    rw [stA0Clean_eq_pure]; exact memoAll_concat (mLb 5) mPkA (ne_dhsBPk_of_len_ne32 (by
      dsimp only; rw [show DY.Libsignal.PQXDH.ecKeyType = 5 from rfl, show oCleanPure.ikA = dhPk ikASkClean from rfl,
        hlb5, gn.ikAPk, List.length_append, List.length_singleton]; omega))
  have mSerB : NoDhsBPk interp' S0 (gClean g) stA0Clean.peerIk := by
    rw [stA0Clean_eq_pure]; exact memoAll_concat (mLb 5) mPkB (ne_dhsBPk_of_len_ne32 (by
      dsimp only; rw [show DY.Libsignal.PQXDH.ecKeyType = 5 from rfl, show oCleanPure.ikB = dhPk ikBSkClean from rfl,
        hlb5, gn.ikBPk, List.length_append, List.length_singleton]; omega))
  have mkRkCk : ∀ {rk dh} {bsRk bsDh bsPrk bsOut1 bsOut2 : HwBytes},
      gamma interp' S0 (gClean g) rk = bsRk → NoDhsBPk interp' S0 (gClean g) rk →
      gamma interp' S0 (gClean g) dh = bsDh → NoDhsBPk interp' S0 (gClean g) dh →
      hmacSha256Fast bsRk bsDh = bsPrk → bsPrk ∈ non18LitsN20 →
      hmacSha256Fast bsPrk (wrLblFast ++ [0x01#8]) = bsOut1 → bsOut1.length = 32 → bsOut1 ∈ non18LitsN20 →
      hmacSha256Fast bsPrk (bsOut1 ++ (wrLblFast ++ [0x02#8])) = bsOut2 → bsOut2 ∈ non18LitsN20 →
      NoDhsBPk interp' S0 (gClean g) (DY.Libsignal.TripleRatchet.kdfRk rk dh).1 ∧
      NoDhsBPk interp' S0 (gClean g) (DY.Libsignal.TripleRatchet.kdfRk rk dh).2 := by
    intro rk dh bsRk bsDh bsPrk bsOut1 bsOut2 hrk mrk hdh mdh hprk hneP h1 hlen1 hne1 h2 hne2
    have hprk_g : gamma interp' S0 (gClean g) (hmac rk dh) = bsPrk := by
      rw [gamma_hmac_real S0 (gClean g) hReal, hrk, hdh, hprk]
    have mPrk : NoDhsBPk interp' S0 (gClean g) (hmac rk dh) :=
      memoAll_kdf hReal mrk mdh (by rw [hrk, hdh, hprk]; exact ne_dhsBPk_of_mem_non18 hneP)
    have m1 : NoDhsBPk interp' S0 (gClean g) (hkdfBlock1 (hmac rk dh) (lit "WhisperRatchet")) :=
      memoAll_hkdfBlock1 hReal mPrk mWrLbl (mLb 1)
        (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g]; exact hl_wr1))
        (fun _ _ => by rw [hprk_g, hwrLbl_g, h1]; exact ne_dhsBPk_of_mem_non18 hne1)
    have h1_g : gamma interp' S0 (gClean g) (hkdfBlock1 (hmac rk dh) (lit "WhisperRatchet")) = bsOut1 := by
      unfold hkdfBlock1; rw [gamma_hmac_real S0 (gClean g) hReal, hprk_g, gamma_concat, hwrLbl_g, hlb1, h1]
    have m2 : NoDhsBPk interp' S0 (gClean g) (hkdfBlock2 (hmac rk dh) (lit "WhisperRatchet")) :=
      memoAll_hkdfBlock2 hReal mPrk m1 mWrLbl (mLb 2)
        (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g]; exact hl_wr2))
        (fun _ _ => ne_dhsBPk_of_len_ne32 (by rw [h1_g, hwrLbl_g]; simp [List.length_append]; omega))
        (fun _ _ => by rw [hprk_g, h1_g, hwrLbl_g, h2]; exact ne_dhsBPk_of_mem_non18 hne2)
    exact ⟨m1, m2⟩
  have ⟨mStA0Rk, mStA0Cks⟩ : NoDhsBPk interp' S0 (gClean g) stA0Clean.rk ∧
      NoDhsBPk interp' S0 (gClean g) stA0Clean.cks := by
    rw [stA0Clean_eq_pure]
    exact mkRkCk (by rw [← oClean_eq_pure]; exact gn.keysRk) (oClean_eq_pure ▸ mKeysRk) gn.dhInit mDhInit
      cert_stA0Prk (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_stA0Rk hl_stA0Rk (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_stA0Cks (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have mStA0Sid : NoDhsBPk interp' S0 (gClean g) stA0Clean.sid := by
    rw [stA0Clean_eq_pure]
    exact memoAll_concat mPk24 (oClean_eq_pure ▸ mKeysRk) (ne_dhsBPk_of_len_ne32 (by rw [gn.dhsAPk, ← oClean_eq_pure, gn.keysRk, List.length_append]; omega))
  have mSpqrA0 : NoDhsBPk interp' S0 (gClean g) stA0Clean.spqr := by
    rw [stA0Clean_eq_pure]; exact memoAll_spqrInit (oClean_eq_pure ▸ mKeysPqr) noDhsBPk_spqrA2B_local
  have mSpqrA1 : NoDhsBPk interp' S0 (gClean g) (spqrA1Clean 64) := memoAll_spqrSendState mSpqrA0 m32
  have mSalt1 : NoDhsBPk interp' S0 (gClean g) (salt1Clean 64) := memoAll_spqrSend_key mSpqrA0 m32 mIdx1
  have mPqm1 : NoDhsBPk interp' S0 (gClean g) (pqm1Clean 64) := memoAll_spqrSendMsg mSpqrA0 m32
  have mSpqrA2 : NoDhsBPk interp' S0 (gClean g) (spqrA2Clean 64 64) := memoAll_spqrSendState mSpqrA1 m39
  have mSalt2 : NoDhsBPk interp' S0 (gClean g) (salt2Clean 64 64) := memoAll_spqrSend_key mSpqrA1 m39 mIdx1
  have mPqm2 : NoDhsBPk interp' S0 (gClean g) (pqm2Clean 64 64) := memoAll_spqrSendMsg mSpqrA1 m39
  have mSeed1 : NoDhsBPk interp' S0 (gClean g) (kdfCk stA0Clean.cks).2 :=
    memoAll_kdf hReal mStA0Cks (mLb 1) (by rw [gn.stA0Cks, hlb1, cert_seed1]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mStA1Cks : NoDhsBPk interp' S0 (gClean g) (stA1Clean 64).cks := by
    rw [stA1Clean_eq_pure]
    exact memoAll_kdf hReal (stA0Clean_eq_pure ▸ mStA0Cks) (mLb 2) (by rw [← stA0Clean_eq_pure, gn.stA0Cks, hlb2, cert_stA1Cks]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mSeed2 : NoDhsBPk interp' S0 (gClean g) (kdfCk (stA1Clean 64).cks).2 :=
    memoAll_kdf hReal mStA1Cks (mLb 1) (by rw [gn.stA1Cks, hlb1, cert_seed2]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mStA2Cks : NoDhsBPk interp' S0 (gClean g) (stA2Clean 64 64).cks := by
    rw [stA2Clean_eq_pure]
    exact memoAll_kdf hReal (stA1Clean_eq_pure ▸ mStA1Cks) (mLb 2) (by rw [← stA1Clean_eq_pure, gn.stA1Cks, hlb2, cert_stA2Cks]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have ⟨mRkB3, mCksB3⟩ : NoDhsBPk interp' S0 (gClean g) rkB3Clean ∧ NoDhsBPk interp' S0 (gClean g) cksB3Clean := by
    rw [rkB3Clean_eq_pure, cksB3Clean_eq_pure]
    exact mkRkCk (by rw [← stA0Clean_eq_pure]; exact gn.stA0Rk) (stA0Clean_eq_pure ▸ mStA0Rk) gn.dhBob mDhBob
      cert_stBPrk (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_rkB3 hl_rkB3 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_cksB3 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have mSpqrB3 : NoDhsBPk interp' S0 (gClean g) (spqrB3Clean 64 64) := by
    rw [spqrB3Clean_eq_pure]; exact memoAll_spqrRecvState (memoAll_spqrInit (oClean_eq_pure ▸ mKeysPqr) noDhsBPk_spqrB2A_local) (pqm2Clean_eq_pure ▸ mPqm2)
  have hrk1_eq : (msg1Clean 64).ratchetKey = dhPk (randTerm 24 32) := by rw [msg1Clean_eq_pure]; rfl
  have ⟨mSelfARk, mSelfACkr⟩ :
      NoDhsBPk interp' S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 ∧
      NoDhsBPk interp' S0 (gClean g) (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 := by
    rw [stA0Clean_eq_pure, hrk1_eq]
    exact mkRkCk (by rw [← stA0Clean_eq_pure]; exact gn.stA0Rk) (stA0Clean_eq_pure ▸ mStA0Rk) gn.dhSelfA mDhSelfA
      cert_selfAPrk (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_selfARk hl_selfARk (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) cert_selfACkr (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have mSelfASeed : NoDhsBPk interp' S0 (gClean g) (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 :=
    memoAll_kdf hReal mSelfACkr (mLb 1) (by rw [gn.selfACkr, hlb1, cert_selfASeed]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have mSelfACk1 : NoDhsBPk interp' S0 (gClean g) (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 :=
    memoAll_kdf hReal mSelfACkr (mLb 2) (by rw [gn.selfACkr, hlb2, cert_selfACk1]; exact ne_dhsBPk_of_mem_non18 (by unfold non18LitsN20; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  exact ⟨mZero, mIkA, mIkB, mSpkB, mPqskB, m24, m31, m38, m45, mPkS, mEk, mPk24, mCt, mKeysCk,
    mSerA, mSerB, mStA0Rk, mStA0Cks, mStA0Sid, mSpqrA0, mSpqrA1, mSalt1, mPqm1, mSpqrA2, mSalt2,
    mPqm2, mSeed1, mStA1Cks, mSeed2, mStA2Cks, mRkB3, mCksB3, mSpqrB3, mSelfARk, mSelfACkr,
    mSelfASeed, mSelfACk1⟩

private structure NoDhsBPkMsgsStates (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) : Prop where
  mCt1 : NoDhsBPk interp' S0 (gClean g) (msg1Clean 64).ciphertext
  mWire1 : NoDhsBPk interp' S0 (gClean g) (msg1Clean 64).wire
  mM1 : NoDhsBPk interp' S0 (gClean g) (m1Clean 64)
  mM2 : NoDhsBPk interp' S0 (gClean g) (m2Clean 64 64)
  mStA0 : NoDhsBPk interp' S0 (gClean g)
    (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState))
  mStA1 : NoDhsBPk interp' S0 (gClean g)
    (DY.Comparse.serialize (⟨"alice", stA1Clean 64⟩ : DY.PersistentLocalState.LocalState TRState))
  mStA2 : NoDhsBPk interp' S0 (gClean g)
    (DY.Comparse.serialize (⟨"alice", stA2Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState))
  mStB3 : NoDhsBPk interp' S0 (gClean g)
    (DY.Comparse.serialize (⟨"bob", stB3Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState))

private theorem noDhsBPk_n20_msgs_states
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g)
    (hb : CleanTmplBundle interp' S0 g cleanPts)
    (ms : NoDhsBPkSetup interp' S0 g) :
    NoDhsBPkMsgsStates interp' S0 g := by
  have gn := gamma_n20_all hc hReal hp hsetup
  have hcl := cert_n20_non18_lits
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcl
  rcases hcl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hl105⟩, hl106⟩, hl120⟩, hl121⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, hl_tg36_ck⟩, _⟩, hl_tg36_iv⟩,
    hl_tg45_ck⟩, _⟩, hl_tg45_iv⟩, _⟩, _⟩
  have haux := cert_n20_aux_facts
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, hl110⟩, hl125⟩, _⟩, _⟩
  have hlb1 : gamma interp' S0 (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp' S0 (gClean g) 1
  have hlb2 : gamma interp' S0 (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp' S0 (gClean g) 2
  have hlb3 : gamma interp' S0 (gClean g) (litByte 3) = [0x03#8] := gamma_litByte_eq interp' S0 (gClean g) 3
  have hwmk : gamma interp' S0 (gClean g) (lit "WhisperMessageKeys") = wmkLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift, shiftUtf8_wmk_eq]
  have hserA_g : gamma interp' S0 (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk := hb.serIkA.1.trans dag28_eq_serA
  have hserB_g : gamma interp' S0 (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk := hb.serIkB.1.trans dag31_eq_serB
  have mkMsg : ∀ {base macBase : Nat} {bsSalt bsSeed prk ck mk iv fmac bsCt bsW bsM : HwBytes}
      {salt seed pt pqm ct wire mac m : DY.Bytes} {ctr : UInt32},
      19 ≤ base → 19 ≤ macBase →
      gamma interp' S0 (gClean g) salt = bsSalt → NoDhsBPk interp' S0 (gClean g) salt →
      gamma interp' S0 (gClean g) seed = bsSeed → NoDhsBPk interp' S0 (gClean g) seed →
      NoDhsBPk interp' S0 (gClean g) pt → NoDhsBPk interp' S0 (gClean g) pqm →
      hmacSha256Fast bsSalt bsSeed = prk →
      hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck → ck.length = 32 →
      hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk →
      hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv → iv.length = 32 →
      hmacSha256Fast mk (([0x05#8] ++ lit_ikAPk) ++ (([0x05#8] ++ lit_ikBPk) ++ bsW)) = fmac →
      (∀ c ∈ tgLit base macBase prk ck mk iv fmac ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) bsW, c ∈ cleanMasterCsLit) →
      ct = DY.SymEnc.symEnc (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv pt →
      gamma interp' S0 (gClean g) ct = bsCt → bsCt.length ≠ 32 →
      wire = DY.TrWire.trWireMsg messageVersion (dhPk (randTerm 24 32)) ctr 0 ct pqm DY.TrWire.canonicalVariation →
      gamma interp' S0 (gClean g) wire = bsW → bsW.length ≠ 32 →
      mac = computeMac (trMsgKeys salt seed).macKey stA0Clean.myIk stA0Clean.peerIk wire →
      m = DY.Concat.concat wire mac →
      gamma interp' S0 (gClean g) m = bsM → bsM.length ≠ 32 →
      NoDhsBPk interp' S0 (gClean g) ct ∧ NoDhsBPk interp' S0 (gClean g) wire ∧ NoDhsBPk interp' S0 (gClean g) m := by
    intro base macBase bsSalt bsSeed prk ck mk iv fmac bsCt bsW bsM salt seed pt pqm ct wire mac m ctr
      hb1 hb2 hsg hsm hseg hsem hpt hpqm hprk hck hlck hmk hiv hliv hfmac hsub
      hct_eq hct_g hct_ne hw_eq hw_g hw_ne hmac_eq hm_eq hm_g hm_len
    have hck_g : gamma interp' S0 (gClean g) (trMsgKeys salt seed).cipherKey = ck := by
      unfold trMsgKeys hkdfBlock1; dsimp only
      simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hsg, hseg, hwmk, hlb1, hprk, hck]
    have hiv_g : gamma interp' S0 (gClean g) (trMsgKeys salt seed).iv = iv := by
      unfold trMsgKeys hkdfBlock3 hkdfBlock2 hkdfBlock1; dsimp only
      simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hsg, hseg, hwmk, hlb1, hlb2, hlb3, hprk, hck, hmk, hiv]
    have hmk_k := noDhsBPk_trMsgKeys hReal hb1 hsg hsm hseg hsem hprk hck hmk hiv hsub
    have mCt : NoDhsBPk interp' S0 (gClean g) ct := by
      rw [hct_eq]
      exact noDhsBPk_symEnc hReal (by rw [hck_g]; exact hlck) (by rw [hiv_g, hliv]; omega)
        hmk_k.1 hmk_k.2.2 hpt (by rw [← hct_eq, hct_g]; exact hct_ne)
    have mWire : NoDhsBPk interp' S0 (gClean g) wire := by
      rw [hw_eq]; exact noDhsBPk_trWireMsg _ _ _ _ _ _ _ ms.mPk24 mCt hpqm (by rw [← hw_eq, hw_g]; exact hw_ne)
    have mMac : NoDhsBPk interp' S0 (gClean g) mac := by
      rw [hmac_eq]
      exact (noDhsBPk_trialGroup hReal hb1 hb2 hsg hsm hseg hsem hserA_g ms.mSerA hserB_g ms.mSerB
        hw_g mWire hprk hck hmk hiv hfmac hsub).2.2.2
    have mM : NoDhsBPk interp' S0 (gClean g) m := by
      rw [hm_eq]; exact noDhsBPk_concat mWire mMac (ne_dhsBPk_of_len_ne32 (by rw [← gamma_concat, ← hm_eq, hm_g]; exact hm_len))
    exact ⟨mCt, mWire, mM⟩
  have ⟨mCt1, mWire1, mM1⟩ := mkMsg (base := 36) (macBase := 41) (ctr := 0) (by decide) (by decide)
    hb.salt1.1 ms.mSalt1 gn.seed1 ms.mSeed1 ms.m31 ms.mPqm1
    cert_tg36_prk cert_tg36_ck hl_tg36_ck cert_tg36_mk cert_tg36_iv hl_tg36_iv cert_tg36_fmac
    (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))))))))
    (by rw [msg1Clean_eq_pure, salt1Clean_eq_pure, stA0Clean_eq_pure]; rfl) hb.ct1.1 hl105
    (by rw [msg1Clean_eq_pure, pqm1Clean_eq_pure]; rfl) hb.wire1.1 hl106
    (by rw [msg1Clean_eq_pure, salt1Clean_eq_pure, stA0Clean_eq_pure])
    (by rw [m1Clean_eq_pure, msg1Clean_eq_pure]; rfl) hb.m1.1 hl110
  have ⟨_, _, mM2⟩ := mkMsg (base := 45) (macBase := 50) (ctr := 1) (by decide) (by decide)
    hb.salt2.1 ms.mSalt2 gn.seed2 ms.mSeed2 ms.m38 ms.mPqm2
    cert_tg45_prk cert_tg45_ck hl_tg45_ck cert_tg45_mk cert_tg45_iv hl_tg45_iv cert_tg45_fmac
    (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))))))
    (by rw [msg2Clean_eq_pure, salt2Clean_eq_pure, stA1Clean_eq_pure]; rfl) hb.ct2.1 hl120
    (by rw [msg2Clean_eq_pure, pqm2Clean_eq_pure]; rfl) hb.wire2.1 hl121
    (by rw [msg2Clean_eq_pure, salt2Clean_eq_pure, stA1Clean_eq_pure, stA0Clean_eq_pure])
    (by rw [m2Clean_eq_pure, msg2Clean_eq_pure]; rfl) hb.m2.1 hl125
  have mkSt : ∀ (ls : DY.PersistentLocalState.LocalState TRState) (cLast : RecvChain),
      ls.state.recv = [cLast] → 1 ≤ cLast.rIdx → cLast.rIdx < 20 →
      (ls.participant = "alice" ∨ ls.participant = "bob") →
      (ls.state.peer = "alice" ∨ ls.state.peer = "bob") →
      NoDhsBPk interp' S0 (gClean g) ls.state.myIk →
      NoDhsBPk interp' S0 (gClean g) ls.state.peerIk →
      NoDhsBPk interp' S0 (gClean g) ls.state.rk →
      NoDhsBPk interp' S0 (gClean g) ls.state.dhs →
      NoDhsBPk interp' S0 (gClean g) ls.state.cks →
      NoDhsBPk interp' S0 (gClean g) ls.state.sid →
      NoDhsBPk interp' S0 (gClean g) ls.state.spqr →
      NoDhsBPk interp' S0 (gClean g) cLast.ratchetKey →
      NoDhsBPk interp' S0 (gClean g) cLast.chainKey →
      NoDhsBPk interp' S0 (gClean g) (DY.Comparse.serialize ls) :=
    fun ls cLast hrc h1 h20 hp hpe hmy hpeer hrk hdhs hcks hsid hspqr hcrk hcck =>
      noDhsBPk_localTR ls (by rw [hrc]; rfl) h1 hp hpe
        (fun c hc => by rw [hrc, List.mem_singleton] at hc; subst hc; exact h20)
        fun t ht => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
          rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
          · exact hmy
          · exact hpeer
          · exact hrk
          · exact hdhs
          · exact hcks
          · exact hsid
          · exact hspqr
          · rw [hrc, List.mem_singleton] at hc; subst hc
            rcases hcm with rfl | rfl; exact hcrk; exact hcck
  have mStA0 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA0Clean_eq_pure]
    exact mkSt _ _ rfl (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mSerA)
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mSerB)
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mStA0Rk)
      ms.m24
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mStA0Cks)
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mStA0Sid)
      (by dsimp only; rw [← stA0Clean_eq_pure]; exact ms.mSpqrA0)
      ms.mPkS (by dsimp only; rw [← oClean_eq_pure]; exact ms.mKeysCk)
  have mStA1 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA1Clean 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA1Clean_eq_pure]
    exact mkSt _ _ rfl (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
      (by dsimp only [stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerA)
      (by dsimp only [stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerB)
      (by dsimp only [stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mStA0Rk)
      ms.m24
      (by dsimp only; rw [← stA1Clean_eq_pure]; exact ms.mStA1Cks)
      (by dsimp only [stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mStA0Sid)
      (by change NoDhsBPk _ _ _ spqrA1CleanPure; rw [← spqrA1Clean_eq_pure]; exact ms.mSpqrA1)
      ms.mPkS (by dsimp only; rw [← oClean_eq_pure]; exact ms.mKeysCk)
  have mStA2 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA2Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA2Clean_eq_pure]
    exact mkSt _ _ rfl (by decide) (by decide) (Or.inl rfl) (Or.inr rfl)
      (by dsimp only [stA2CleanPure, localEncState, stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerA)
      (by dsimp only [stA2CleanPure, localEncState, stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerB)
      (by dsimp only [stA2CleanPure, localEncState, stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mStA0Rk)
      ms.m24
      (by dsimp only; rw [← stA2Clean_eq_pure]; exact ms.mStA2Cks)
      (by dsimp only [stA2CleanPure, localEncState, stA1CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mStA0Sid)
      (by change NoDhsBPk _ _ _ spqrA2CleanPure; rw [← spqrA2Clean_eq_pure]; exact ms.mSpqrA2)
      ms.mPkS (by dsimp only; rw [← oClean_eq_pure]; exact ms.mKeysCk)
  have mStB3 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"bob", stB3Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stB3Clean_eq_pure]
    exact mkSt _ recvChainB3CleanPure rfl (by decide) (by decide) (Or.inr rfl) (Or.inl rfl)
      (by dsimp only [stB3CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerB)
      (by dsimp only [stB3CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mSerA)
      (by dsimp only [stB3CleanPure]; rw [← rkB3Clean_eq_pure]; exact ms.mRkB3)
      ms.m45
      (by dsimp only [stB3CleanPure]; rw [← cksB3Clean_eq_pure]; exact ms.mCksB3)
      (by dsimp only [stB3CleanPure]; rw [← stA0Clean_eq_pure]; exact ms.mStA0Sid)
      (by dsimp only [stB3CleanPure]; rw [← spqrB3Clean_eq_pure]; exact ms.mSpqrB3)
      ms.mPk24 (by dsimp only [recvChainB3CleanPure]; rw [← stA2Clean_eq_pure]; exact ms.mStA2Cks)
  exact ⟨mCt1, mWire1, mM1, mM2, mStA0, mStA1, mStA2, mStB3⟩

private theorem noDhsBPk_call4_of_noFlip
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g)
    (hb : CleanTmplBundle interp' S0 g cleanPts)
    (hNoFlip : DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean =
      ({ pk := dhPk (randTerm 24 32), sk := dhsBClean } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :
    ∀ y ∈ (prefixTerms r (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64) ++
      (m1Clean 64 ::
        (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))).flatMap
        (fun t => (gamma' interp' S0 (gClean g) t).memo),
      lit_dhsBPk ≠ y.2.2 := by
  have gn := gamma_n20_all hc hReal hp hsetup
  have ms := noDhsBPk_n20_setup hc hReal hp hsetup hb hNoFlip
  have mm := noDhsBPk_n20_msgs_states hc hReal hp hsetup hb ms
  have haux := cert_n20_aux_facts
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl_aId, hl_bId⟩, hl_spk⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hl_pqsk_ge⟩, hspk_ne_dhs_lit⟩
  have hserA_g : gamma interp' S0 (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans dag28_eq_serA
  have hserB_g : gamma interp' S0 (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans dag31_eq_serB
  have hspk_ne_dhs_γ :
      gamma interp' S0 (gClean g) oClean.spk ≠ gamma interp' S0 (gClean g) (msg1Clean 64).ratchetKey := by
    have hspko : oClean.spk = spkBPkClean := by rw [oClean_eq_pure]; rfl
    have hrk1 : (msg1Clean 64).ratchetKey = dhPk stA0Clean.dhs := by
      rw [msg1Clean_eq_pure, stA0Clean_eq_pure]; rfl
    rw [hspko, hrk1, hb.spkBPk.1, hb.dhsAPk.1]
    exact hspk_ne_dhs_lit
  intro y hy
  obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
  refine Ne.symm ?_
  rcases List.mem_append.mp ht with ht_pref | ht_new
  · rw [runTrace_ss4Clean hp] at ht_pref
    unfold prefixTerms principalTerms at ht_pref
    rcases List.mem_append.mp ht_pref with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [sendTerms_vis4Clean] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ms.mEk y hmy
          · exact ms.mCt y hmy
          · exact mm.mM1 y hmy
          · exact ms.mEk y hmy
          · exact ms.mCt y hmy
          · exact mm.mM2 y hmy
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr4Clean_eq] at hst_mem
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
          rcases hst_mem with rfl | rfl | rfl | rfl
          · exact mm.mStA0 y hmy
          · exact mm.mStA1 y hmy
          · exact mm.mStA2 y hmy
          · exact mm.mStB3 y hmy
      · rw [storedSecrets_tr4Clean_eq, storedSecrets_tr3Clean_eq] at hs_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
        rcases hs_mem with rfl | rfl | rfl | rfl
        · exact noDhsBPk_pqxdh _ (Or.inl rfl) ms.mIkA (by rw [gn.ikASk, hl_aId]) y hmy
        · exact noDhsBPk_pqxdh _ (Or.inr rfl) ms.mIkB (by rw [gn.ikBSk, hl_bId]) y hmy
        · exact noDhsBPk_pqxdh _ (Or.inr rfl) ms.mSpkB (by rw [gn.spkBSk, hl_spk]) y hmy
        · exact noDhsBPk_pqxdh _ (Or.inr rfl) ms.mPqskB (by rw [hb.pqskB.1]; exact hl_pqsk_ge) y hmy
    · rw [plaintextTerms_vis4Clean] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact ms.m31 y hmy
      · exact ms.m38 y hmy
  · rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp] at ht_new
    rcases List.mem_cons.mp ht_new with rfl | htr_mem
    · exact mm.mM1 y hmy
    · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
      have hmt : NoDhsBPk interp' S0 (gClean g) t := by
        have hSelfSalts : ∀ salt ∈ [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64],
            NoDhsBPk interp' S0 (gClean g) (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).cipherKey ∧
            NoDhsBPk interp' S0 (gClean g) (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey ∧
            NoDhsBPk interp' S0 (gClean g) (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).iv ∧
            NoDhsBPk interp' S0 (gClean g) (computeMac (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire) := by
          intro salt hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact noDhsBPk_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
              hb.zero32.1 ms.mZero gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
              hb.wire1.1 mm.mWire1 cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv
              cert_tg72_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))))
          · exact noDhsBPk_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
              hb.salt1.1 ms.mSalt1 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
              hb.wire1.1 mm.mWire1 cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv
              cert_tg78_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_right _ hc)))))
          · exact noDhsBPk_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
              hb.salt2.1 ms.mSalt2 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
              hb.wire1.1 mm.mWire1 cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv
              cert_tg84_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ hc))))
        rcases whisperTrials_c1_cases_local hp hspk_ne_dhs_γ ctx hctx with
          ⟨hpIk, hmIk, hex1 | hex2, hseed_eq⟩ | ⟨hex_eq, _, hseed_eq⟩ | ⟨hpIk, hmIk, hex_eq, hseed_eq⟩
        · refine noDhsBPk_trialTerms ?_ mm.mCt1
            (fun seed hs salt hsalt => by rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]; exact hSelfSalts salt hsalt) t ht_ctx
          intro u hu; rw [hex1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> first | exact ms.mSelfARk | exact ms.mSelfACkr | exact ms.mSelfACk1
        · refine noDhsBPk_trialTerms ?_ mm.mCt1
            (fun seed hs salt hsalt => by rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]; exact hSelfSalts salt hsalt) t ht_ctx
          intro u hu; rw [hex2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact ms.mSelfACkr; exact ms.mSelfACk1
        · refine noDhsBPk_trialTerms ?_ mm.mCt1 (fun _ hs => by rw [hseed_eq] at hs; cases hs) t ht_ctx
          intro u hu; rw [hex_eq, List.mem_singleton] at hu; subst hu; exact ms.mStA2Cks
        · refine noDhsBPk_trialTerms (fun _ hu => by rw [hex_eq] at hu; cases hu) mm.mCt1 ?_ t ht_ctx
          intro seed hs salt hsalt; rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact noDhsBPk_trialGroup hReal (base := 90) (macBase := 94) (by decide) (by decide)
              hb.zero32.1 ms.mZero gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
              hb.wire1.1 mm.mWire1 cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv
              cert_tg90_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc)))
          · exact noDhsBPk_trialGroup hReal (base := 36) (macBase := 41) (by decide) (by decide)
              hb.salt1.1 ms.mSalt1 gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
              hb.wire1.1 mm.mWire1 cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv
              cert_tg36_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))))))))
          · exact noDhsBPk_trialGroup hReal (base := 96) (macBase := 100) (by decide) (by decide)
              hb.salt2.1 ms.mSalt2 gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
              hb.wire1.1 mm.mWire1 cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv
              cert_tg96_fmac (fun _ hc => List.mem_append_right _ (List.mem_append_right _ hc))
      exact hmt y hmy

theorem extraAndDhDisjoint_n20_call4
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp') (hReal : RealPrimsMatch interp')
    (hSpqr : RealSpqrSemantics S0) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp' r S0 g) :
    ExtraLeavesDisjoint interp' r S0 (gClean g)
      (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
      (m1Clean 64 ::
        (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean g)
      (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
      (m1Clean 64 ::
        (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) n20DhKeys4 := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hsa0, hsa1, hsa2, hsb3, _⟩ := safeMemoReal_allStates hb
  have hsec := safeMemoReal_storedSecrets_tr3Clean hb
  have gn := gamma_n20_all hc hReal hp hsetup
  obtain ⟨hsh13, hsh14, hsh15, hsh16, hsh17, hInj4⟩ := n20_dhKeys3_shapes_and_inj hc hReal hp hsetup hb
  have hserA_g : gamma interp' S0 (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans dag28_eq_serA
  have hserB_g : gamma interp' S0 (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans dag31_eq_serB
  have hspk_ne_dhs_γ :
      gamma interp' S0 (gClean g) oClean.spk ≠ gamma interp' S0 (gClean g) (msg1Clean 64).ratchetKey := by
    have hspk_eq : oClean.spk = spkBPkClean := by rw [oClean_eq_pure]; rfl
    rw [hspk_eq]
    change gamma interp' S0 (gClean g) spkBPkClean ≠ gamma interp' S0 (gClean g) (dhPk stA0Clean.dhs)
    rw [hb.spkBPk.1, hb.dhsAPk.1]; decide +kernel
  have hdhsB_case :
      (gamma' interp' S0 (gClean g) (dhPk dhsBClean)).shape = cleanShapeFn interp' S0 g 18 ∨
      ∀ y ∈ (prefixTerms r (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64) ++
        (m1Clean 64 ::
          (whisperTrials interp' r S0 (gClean g) (runTrace r (ss4Clean 64 64)) (msg1Clean 64)).flatMap
            (trialTerms (honestSaltsOf r (ss4Clean 64 64)) (msg1Clean 64)))).flatMap
          (fun t => (gamma' interp' S0 (gClean g) t).memo),
        lit_dhsBPk ≠ y.2.2 := by
    have hsplit : DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean =
          ({ pk := dhPk (randTerm 24 32), sk := dhsBClean } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ∨
        DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean =
          ({ pk := dhPk dhsBClean, sk := randTerm 24 32 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      unfold DY.X25519.agree
      rw [x25519Key_dhPk_eq]
      dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
      have hv : (dhPk (randTerm 24 32)).view? DY.DiffieHellman.DhPk.SubF = some ⟨randTerm 24 32⟩ :=
        DY.BytesView.view_pack _
      rw [hv]; dsimp only
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hsplit with hNoFlip | hFlip
    · exact Or.inr (noDhsBPk_call4_of_noFlip hc hReal hp hsetup hb hNoFlip)
    · left
      have hlen24 : (gamma interp' S0 (gClean g) (randTerm 24 32)).length = 32 := by
        rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; change (dagBytes 72).length = 32; decide +kernel
      have hlen45 : (gamma interp' S0 (gClean g) dhsBClean).length = 32 := by
        unfold dhsBClean; rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
        change (dagBytes 127).length = 32; decide +kernel
      have hpkB_len : (gamma interp' S0 (gClean g) (dhPk dhsBClean)).length = 32 := by
        rw [gn.dhsBPk]; exact (cert_n20_pk_uniq (mkAi 18 lit_dhsBPk) (by simp [pkCandsN20])).1
      have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
      have hmem : (dhPk dhsBClean, (gamma' interp' S0 (gClean g) (dhPk dhsBClean)).shape,
          gamma interp' S0 (gClean g) (dhPk dhsBClean)) ∈ (gamma' interp' S0 (gClean g) rkB3Clean).memo := by
        unfold rkB3Clean createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock1 hmac; dsimp only
        rw [hdhsA_eq, hFlip, gamma'_kdfExtract_real S0 (gClean g) hReal,
            gamma'_kdfExtract_real S0 (gClean g) hReal,
            gamma'_dh_pack_real S0 (gClean g) hReal hpkB_len hlen24]
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (dhPk_mem_self hReal hlen45))))))
      exact dhPk_shape_of_mem_safe (p := mkAi 18 lit_dhsBPk) (by simp [pkCandsN20]) (by decide)
        (safeMemoReal_to_bytes hb.rkB3.2) hmem gn.dhsBPk
  refine extraAndDhDisjoint_n20_of_safeMemoBytes (plaintextTerms_vis4Clean 64 64) ?_ ?_ ?_ ?_ hInj4
  · intro t ht
    rw [runTrace_ss4Clean hp] at ht
    unfold prefixTerms principalTerms at ht
    rcases List.mem_append.mp ht with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [sendTerms_vis4Clean] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact safeMemoReal_to_bytes hb.ek.2
          · exact safeMemoReal_to_bytes hb.ct.2
          · exact safeMemoReal_to_bytes hb.m1.2
          · exact safeMemoReal_to_bytes hb.ek.2
          · exact safeMemoReal_to_bytes hb.ct.2
          · exact safeMemoReal_to_bytes hb.m2.2
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr4Clean_eq] at hst_mem
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
          rcases hst_mem with rfl | rfl | rfl | rfl
          · exact safeMemoReal_to_bytes hsa0
          · exact safeMemoReal_to_bytes hsa1
          · exact safeMemoReal_to_bytes hsa2
          · exact safeMemoReal_to_bytes hsb3
      · rw [storedSecrets_tr4Clean_eq] at hs_mem
        exact safeMemoReal_to_bytes (hsec t hs_mem)
    · rw [plaintextTerms_vis4Clean] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact safeMemoReal_to_bytes hb.pt1.2
      · exact safeMemoReal_to_bytes hb.pt2.2
  · intro t ht
    rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp] at ht
    rcases List.mem_cons.mp ht with rfl | htr_mem
    · exact safeMemoReal_to_bytes hb.m1.2
    · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
      have hSelfSalts : ∀ salt ∈ [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64],
          SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g)
            (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).cipherKey ∧
          SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g)
            (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey ∧
          SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g)
            (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).iv ∧
          SafeMemoBytes interp' S0 (gClean g) cleanPts (cleanShapeFn interp' S0 g)
            (computeMac (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey
              stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire) := by
        intro salt hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact safeMemoBytes_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
            hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2) gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2) hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
            hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2) gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2) hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
            hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2) gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
            hserB_g (safeMemoReal_to_bytes hb.serIkB.2) hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
      rcases whisperTrials_c1_cases_local hp hspk_ne_dhs_γ ctx hctx with
        ⟨hpIk, hmIk, hex1 | hex2, hseed_eq⟩ | ⟨hex_eq, _, hseed_eq⟩ | ⟨hpIk, hmIk, hex_eq, hseed_eq⟩
      · refine memoAll_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2)
          (fun seed hs salt hsalt => by rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]; exact hSelfSalts salt hsalt) t ht_ctx
        intro u hu; rw [hex1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> first
          | exact safeMemoReal_to_bytes hb.selfARk.2
          | exact safeMemoReal_to_bytes hb.selfACkr.2
          | exact safeMemoReal_to_bytes hb.selfACk1.2
      · refine memoAll_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2)
          (fun seed hs salt hsalt => by rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]; exact hSelfSalts salt hsalt) t ht_ctx
        intro u hu; rw [hex2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact safeMemoReal_to_bytes hb.selfACkr.2
        · exact safeMemoReal_to_bytes hb.selfACk1.2
      · refine memoAll_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2) (fun _ hs => by rw [hseed_eq] at hs; cases hs) t ht_ctx
        intro u hu; rw [hex_eq, List.mem_singleton] at hu; subst hu; exact safeMemoReal_to_bytes hb.stA2Cks.2
      · refine memoAll_trialTerms (fun _ hu => by rw [hex_eq] at hu; cases hu) (safeMemoReal_to_bytes hb.ct1.2) ?_ t ht_ctx
        intro seed hs salt hsalt; rw [hseed_eq] at hs; cases hs; rw [hpIk, hmIk]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact safeMemoBytes_trialGroup hReal (base := 90) (macBase := 94) (by decide) (by decide)
            hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2) gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2) hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv cert_tg90_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 36) (macBase := 41) (by decide) (by decide)
            hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2) gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2) hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
        · exact safeMemoBytes_trialGroup hReal (base := 96) (macBase := 100) (by decide) (by decide)
            hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2) gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
            hserA_g (safeMemoReal_to_bytes hb.serIkA.2) hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
            hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
            cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv cert_tg96_fmac
            (fun _ hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
  · intro ls hls
    rw [runTrace_ss4Clean hp, storedStates_eq_of_parties hp.ha hp.hb hp.hopk,
        storedStates_tr4Clean_eq] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl
    · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 },
        rfl, by decide⟩
    · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 },
        rfl, by decide⟩
    · exact ⟨{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 },
        rfl, by decide⟩
    · exact ⟨recvChainB3Clean 64 64, rfl, by decide⟩
  · intro s hs
    simp only [n20DhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mkAi 13 lit_ikAPk, by simp [pkCandsN20], by decide, gn.ikAPk, Or.inl hsh13⟩
    · exact ⟨mkAi 14 lit_ikBPk, by simp [pkCandsN20], by decide, gn.ikBPk, Or.inl hsh14⟩
    · exact ⟨mkAi 15 lit_spkBPk, by simp [pkCandsN20], by decide, gn.spkBPk, Or.inl hsh15⟩
    · exact ⟨mkAi 16 lit_ekPk, by simp [pkCandsN20], by decide, gn.ekPk, Or.inl hsh16⟩
    · exact ⟨mkAi 17 lit_dhsAPk, by simp [pkCandsN20], by decide, gn.dhsAPk, Or.inl hsh17⟩
    · exact ⟨mkAi 18 lit_dhsBPk, by simp [pkCandsN20], by decide, gn.dhsBPk, hdhsB_case⟩

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper
