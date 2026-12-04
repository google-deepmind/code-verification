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

private theorem dhFlipKeysOk_createChain_dhPk {P : DY.Bytes → Prop} {rk k sk : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (hk : DhFlipKeysOk P k) (hsk : DhFlipKeysOk P sk)
    (hk_in : P k) (hsk_in : P sk) :
    DhFlipKeysOk P (createChain rk (dhPk k) sk).1 ∧
    DhFlipKeysOk P (createChain rk (dhPk k) sk).2 :=
  let hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk hk hsk hk_in hsk_in)
  ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
   dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem shiftTermOk_localEncSig {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : ShiftTermOk st.myIk) (hpeer : ShiftTermOk st.peerIk)
    (hdhs : ShiftTermOk st.dhs) (hcks : ShiftTermOk st.cks)
    (hspqr : ShiftTermOk st.spqr) (hcoins : ShiftTermOk coins)
    (hsalt : ShiftTermOk salt) (hpt : ShiftTermOk pt) :
    ShiftTermOk (encSig st coins salt pt).wire ∧
    ShiftTermOk (encSig st coins salt pt).ciphertext ∧
    ShiftTermOk (encSig st coins salt pt).mac ∧
    ShiftTermOk (localEncMsg st coins salt pt) := by
  have hmk := shiftTermOk_trMsgKeys hsalt (shiftTermOk_kdfCk hcks).2
  have hct : ShiftTermOk (encSig st coins salt pt).ciphertext :=
    shiftTermOk_sym hmk.1 hmk.2.2 hpt
  have hpqm : ShiftTermOk (DY.Spqr.spqrSend st.spqr coins).2.2 :=
    (shiftTermOk_spqrSend hspqr hcoins).2.2
  have hw : ShiftTermOk (encSig st coins salt pt).wire :=
    shiftTermOk_trHonestWireMsg st.ns st.pn (shiftTermOk_dhPk hdhs) hct hpqm
  have hmac : ShiftTermOk (encSig st coins salt pt).mac :=
    shiftTermOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, shiftTermOk_concat hw hmac⟩

private theorem dhFlipKeysOk_localEncSig {P : DY.Bytes → Prop} {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : DhFlipKeysOk P st.myIk) (hpeer : DhFlipKeysOk P st.peerIk)
    (hdhs : DhFlipKeysOk P st.dhs) (hcks : DhFlipKeysOk P st.cks)
    (hspqr : DhFlipKeysOk P st.spqr) (hcoins : DhFlipKeysOk P coins)
    (hsalt : DhFlipKeysOk P salt) (hpt : DhFlipKeysOk P pt) :
    DhFlipKeysOk P (encSig st coins salt pt).wire ∧
    DhFlipKeysOk P (encSig st coins salt pt).ciphertext ∧
    DhFlipKeysOk P (encSig st coins salt pt).mac ∧
    DhFlipKeysOk P (localEncMsg st coins salt pt) := by
  have hmk := dhFlipKeysOk_trMsgKeys hsalt (dhFlipKeysOk_kdfCk hcks).2
  have hct : DhFlipKeysOk P (encSig st coins salt pt).ciphertext :=
    dhFlipKeysOk_sym.mpr ⟨hmk.1, hmk.2.2, hpt⟩
  have hpqm : DhFlipKeysOk P (DY.Spqr.spqrSend st.spqr coins).2.2 :=
    (dhFlipKeysOk_spqrSend hspqr hcoins).2.2
  have hw : DhFlipKeysOk P (encSig st coins salt pt).wire :=
    dhFlipKeysOk_trHonestWireMsg st.ns st.pn (dhFlipKeysOk_dhPk.mpr hdhs) hct hpqm
  have hmac : DhFlipKeysOk P (encSig st coins salt pt).mac :=
    dhFlipKeysOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, dhFlipKeysOk_concat.mpr ⟨hw, hmac⟩⟩

theorem n20_shiftTermOk_all :
    ShiftTermOk oClean.ek ∧
    ShiftTermOk oClean.ct ∧
    ShiftTermOk (m1Clean 64) ∧
    ShiftTermOk (m2Clean 64 64) ∧
    ShiftTermOk (randTerm 31 32) ∧
    ShiftTermOk (randTerm 38 32) ∧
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
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) := by
  have hikA : ShiftTermOk ikASkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hikB : ShiftTermOk ikBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hspkB : ShiftTermOk spkBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hr22 : ShiftTermOk (randTerm 22 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr23 : ShiftTermOk (randTerm 23 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr24 : ShiftTermOk (randTerm 24 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr31 : ShiftTermOk (randTerm 31 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hc1 : ShiftTermOk (coins1Clean 64) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr38 : ShiftTermOk (randTerm 38 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hc2 : ShiftTermOk (coins2Clean 64) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hdhsB : ShiftTermOk dhsBClean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpkA := shiftTermOk_dhPk hikA
  have hpkB : ShiftTermOk ikBPkClean := shiftTermOk_dhPk hikB
  have hpkSpk : ShiftTermOk spkBPkClean := shiftTermOk_dhPk hspkB
  have hpk24 := shiftTermOk_dhPk hr24
  have hserA := shiftTermOk_serializedIk hpkA
  have hserB := shiftTermOk_serializedIk hpkB
  have hek : ShiftTermOk oCleanPure.ek := shiftTermOk_dhPk hr22
  have hct : ShiftTermOk oCleanPure.ct := shiftTermOk_kemEncap shiftTermOk_kemPk_16 hr23
  have hss : ShiftTermOk (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 :=
    shiftTermOk_kemSS shiftTermOk_kemPk_16 hr23
  have hdh1 := shiftTermOk_agree_of_transparent hpkSpk hikA
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh2 := shiftTermOk_agree_of_transparent hpkB hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh3 := shiftTermOk_agree_of_transparent hpkSpk hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hkeys := shiftTermOk_pqxdhKdf (shiftTermOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss)
  have hrk0 : ShiftTermOk oCleanPure.keys.rk := hkeys.1
  have hck0 : ShiftTermOk oCleanPure.keys.ck := hkeys.2.1
  have hpqr0 : ShiftTermOk oCleanPure.keys.pqr := hkeys.2.2
  have hchA0 := shiftTermOk_createChain_of_transparent hrk0 hpkSpk hr24
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hstA0_rk : ShiftTermOk stA0CleanPure.rk := hchA0.1
  have hstA0_cks : ShiftTermOk stA0CleanPure.cks := hchA0.2
  have hstA0_sid : ShiftTermOk stA0CleanPure.sid := shiftTermOk_concat hpk24 hrk0
  have hstA0_spqr : ShiftTermOk stA0CleanPure.spqr := shiftTermOk_spqrInit hpqr0 (shiftTermOk_lit _)
  have hspqrS1 := shiftTermOk_spqrSend hstA0_spqr hc1
  have hspqrA1 : ShiftTermOk spqrA1CleanPure := hspqrS1.1
  have hsalt1 : ShiftTermOk salt1CleanPure := hspqrS1.2.1
  have hstA1_cks : ShiftTermOk stA1CleanPure.cks := (shiftTermOk_kdfCk hstA0_cks).1
  have hspqrS2 := shiftTermOk_spqrSend hspqrA1 hc2
  have hsalt2 : ShiftTermOk salt2CleanPure := hspqrS2.2.1
  have hpqm2 : ShiftTermOk pqm2CleanPure := hspqrS2.2.2
  have hstA2_cks : ShiftTermOk stA2CleanPure.cks := (shiftTermOk_kdfCk hstA1_cks).1
  have hstA2_spqr : ShiftTermOk stA2CleanPure.spqr := hspqrS2.1
  have henc1 := shiftTermOk_localEncSig hserA hserB hr24 hstA0_cks hstA0_spqr hc1 hsalt1 hr31
  have henc2 := shiftTermOk_localEncSig hserA hserB hr24 hstA1_cks hspqrA1 hc2 hsalt2 hr38
  have hchB3 := shiftTermOk_createChain_of_transparent hstA0_rk hpk24 hdhsB
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hspqrB3 : ShiftTermOk spqrB3CleanPure :=
    shiftTermOk_spqrRecvSt (shiftTermOk_spqrInit hpqr0 (shiftTermOk_lit _)) hpqm2
  have hselfCh := shiftTermOk_createChain_of_transparent hstA0_rk hpk24 hr24
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hsalts_ok : ∀ s ∈ [DY.Spqr.zeroKey, salt1CleanPure, salt2CleanPure], ShiftTermOk s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact shiftTermOk_lit _
    · exact hsalt1
    · exact hsalt2
  refine ⟨oClean_eq_pure ▸ hek, oClean_eq_pure ▸ hct,
    m1Clean_eq_pure ▸ henc1.2.2.2, m2Clean_eq_pure ▸ henc2.2.2.2, hr31, hr38, ?_, ?_, ?_⟩
  · intro ownS u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg2Clean_eq_pure,
        oClean_eq_pure, stA0Clean_eq_pure, stA1Clean_eq_pure, stA2Clean_eq_pure] at hu
    refine shiftTermOk_trialTerms hsalts_ok henc2.1 henc2.2.1 hserA hserB ?_ ?_ u hu
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrk0
      · exact hck0
      · exact hpqr0
      · exact hstA0_cks
      · exact hstA2_cks
      · exact (shiftTermOk_kdfCk hstA0_cks).2
    · intro sd hsd; injection hsd with hsd; subst hsd; exact (shiftTermOk_kdfCk hstA1_cks).2
  · intro ctx hctx u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg1Clean_eq_pure] at hu
    rw [stA0Clean_eq_pure, stA2Clean_eq_pure, msg1Clean_eq_pure] at hctx
    rcases hctx with ⟨hp, hm, hex1 | hex2, hs⟩ | ⟨hex, _, hs⟩ | ⟨hp, hm, hex, hs⟩
    · refine shiftTermOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hselfCh.1
        · exact hselfCh.2
        · exact (shiftTermOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftTermOk_kdfCk hselfCh.2).2
    · refine shiftTermOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hselfCh.2
        · exact (shiftTermOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftTermOk_kdfCk hselfCh.2).2
    · unfold trialTerms at hu; rw [hex, hs] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hu
      subst hu; exact hstA2_cks
    · refine shiftTermOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserA) (hm ▸ hserB) ?_ ?_ u hu
      · intro e he; rw [hex] at he; cases he
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (shiftTermOk_kdfCk hstA0_cks).2
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl
    · rw [stA0Clean_eq_pure]
      exact shiftTermOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid
        hstA0_spqr (fun c hc => by
          dsimp only [stA0CleanPure] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck0⟩)
    · rw [stA1Clean_eq_pure]
      exact shiftTermOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid
        hspqrA1 (fun c hc => by
          dsimp only [stA1CleanPure, localEncState, stA0CleanPure] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩)
    · rw [stA2Clean_eq_pure]
      exact shiftTermOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA2_cks hstA0_sid
        hstA2_spqr (fun c hc => by
          dsimp only [stA2CleanPure, stA1CleanPure, localEncState, stA0CleanPure] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩)
    · rw [stB3Clean_eq_pure]
      exact shiftTermOk_trStateProxyRoots _ hserB hserA hchB3.1 hdhsB hchB3.2 hstA0_sid
        hspqrB3 (fun c hc => by
          dsimp only [stB3CleanPure, recvChainB3CleanPure] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpk24, hstA2_cks⟩)

theorem n20_dhFlipKeysOk_all :
    DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ek ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) oClean.ct ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (m1Clean 64) ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (m2Clean 64 64) ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 31 32) ∧
    DhFlipKeysOk (· ∈ n20DhKeys3) (randTerm 38 32) ∧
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
    (∀ r ∈ trStateProxyRoots ⟨"bob", stB3Clean 64 64⟩, DhFlipKeysOk (· ∈ n20DhKeys4) r) := by
  let P : DY.Bytes → Prop := (· ∈ n20DhKeys3)
  let P4 : DY.Bytes → Prop := (· ∈ n20DhKeys4)
  have hP34 : ∀ {t : DY.Bytes}, DhFlipKeysOk P t → DhFlipKeysOk P4 t :=
    dhFlipKeysOk_mono fun _ h => by simp [P, P4, n20DhKeys3, n20DhKeys4] at h ⊢; tauto
  have hP0 : P ikASkClean := by simp [P, n20DhKeys3]
  have hP5 : P ikBSkClean := by simp [P, n20DhKeys3]
  have hP10 : P spkBSkClean := by simp [P, n20DhKeys3]
  have hP22 : P (randTerm 22 32) := by simp [P, n20DhKeys3]
  have hP24 : P (randTerm 24 32) := by simp [P, n20DhKeys3]
  have hP24' : P4 (randTerm 24 32) := by simp [P4, n20DhKeys4]
  have hP45' : P4 dhsBClean := by simp [P4, n20DhKeys4]
  have hikA : DhFlipKeysOk P ikASkClean := dhFlipKeysOk_randTerm P 0 32
  have hikB : DhFlipKeysOk P ikBSkClean := dhFlipKeysOk_randTerm P 5 32
  have hspkB : DhFlipKeysOk P spkBSkClean := dhFlipKeysOk_randTerm P 10 32
  have hpqskB : DhFlipKeysOk P pqskBClean := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hr24 := dhFlipKeysOk_randTerm P 24 32
  have hr31 := dhFlipKeysOk_randTerm P 31 32
  have hc1 : DhFlipKeysOk P (coins1Clean 64) := dhFlipKeysOk_randTerm P 32 64
  have hr38 := dhFlipKeysOk_randTerm P 38 32
  have hc2 : DhFlipKeysOk P (coins2Clean 64) := dhFlipKeysOk_randTerm P 39 64
  have hdhsB : DhFlipKeysOk P4 dhsBClean := dhFlipKeysOk_randTerm P4 45 32
  have hpkA := dhFlipKeysOk_dhPk.mpr hikA
  have hpkB : DhFlipKeysOk P ikBPkClean := dhFlipKeysOk_dhPk.mpr hikB
  have hpkSpk : DhFlipKeysOk P spkBPkClean := dhFlipKeysOk_dhPk.mpr hspkB
  have hpk24 := dhFlipKeysOk_dhPk.mpr hr24
  have hserA := dhFlipKeysOk_serializedIk hpkA
  have hserB := dhFlipKeysOk_serializedIk hpkB
  have hek : DhFlipKeysOk P oCleanPure.ek := dhFlipKeysOk_dhPk.mpr hr22
  have hct : DhFlipKeysOk P oCleanPure.ct :=
    dhFlipKeysOk_kemEncap.mpr ⟨dhFlipKeysOk_kemPk.mpr hpqskB, hr23⟩
  have hss : DhFlipKeysOk P (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 :=
    dhFlipKeysOk_kemSS.mpr ⟨dhFlipKeysOk_kemPk.mpr hpqskB, hr23⟩
  have hdh1 := dhFlipKeysOk_agree_dhPk hspkB hikA hP10 hP0
  have hdh2 := dhFlipKeysOk_agree_dhPk hikB hr22 hP5 hP22
  have hdh3 := dhFlipKeysOk_agree_dhPk hspkB hr22 hP10 hP22
  have hkeys := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss)
  have hrk0 : DhFlipKeysOk P oCleanPure.keys.rk := hkeys.1
  have hck0 : DhFlipKeysOk P oCleanPure.keys.ck := hkeys.2.1
  have hpqr0 : DhFlipKeysOk P oCleanPure.keys.pqr := hkeys.2.2
  have hchA0 := dhFlipKeysOk_createChain_dhPk hrk0 hspkB hr24 hP10 hP24
  have hstA0_rk : DhFlipKeysOk P stA0CleanPure.rk := hchA0.1
  have hstA0_cks : DhFlipKeysOk P stA0CleanPure.cks := hchA0.2
  have hstA0_sid : DhFlipKeysOk P stA0CleanPure.sid := dhFlipKeysOk_concat.mpr ⟨hpk24, hrk0⟩
  have hstA0_spqr : DhFlipKeysOk P stA0CleanPure.spqr :=
    dhFlipKeysOk_spqrInit.mpr ⟨hpqr0, dhFlipKeysOk_lit P _⟩
  have hspqrS1 := dhFlipKeysOk_spqrSend hstA0_spqr hc1
  have hspqrA1 : DhFlipKeysOk P spqrA1CleanPure := hspqrS1.1
  have hsalt1 : DhFlipKeysOk P salt1CleanPure := hspqrS1.2.1
  have hstA1_cks : DhFlipKeysOk P stA1CleanPure.cks := (dhFlipKeysOk_kdfCk hstA0_cks).1
  have hspqrS2 := dhFlipKeysOk_spqrSend hspqrA1 hc2
  have hsalt2 : DhFlipKeysOk P salt2CleanPure := hspqrS2.2.1
  have hpqm2 : DhFlipKeysOk P pqm2CleanPure := hspqrS2.2.2
  have hstA2_cks : DhFlipKeysOk P stA2CleanPure.cks := (dhFlipKeysOk_kdfCk hstA1_cks).1
  have hstA2_spqr : DhFlipKeysOk P stA2CleanPure.spqr := hspqrS2.1
  have henc1 := dhFlipKeysOk_localEncSig hserA hserB hr24 hstA0_cks hstA0_spqr hc1 hsalt1 hr31
  have henc2 := dhFlipKeysOk_localEncSig hserA hserB hr24 hstA1_cks hspqrA1 hc2 hsalt2 hr38
  have hchB3 := dhFlipKeysOk_createChain_dhPk (hP34 hstA0_rk) (hP34 hr24) hdhsB hP24' hP45'
  have hspqrB3 : DhFlipKeysOk P4 spqrB3CleanPure :=
    dhFlipKeysOk_spqrRecvSt.mpr ⟨dhFlipKeysOk_spqrInit.mpr ⟨hP34 hpqr0, dhFlipKeysOk_lit P4 _⟩, hP34 hpqm2⟩
  have hselfCh := dhFlipKeysOk_createChain_dhPk hstA0_rk hr24 hr24 hP24 hP24
  have hsalts_ok : ∀ s ∈ [DY.Spqr.zeroKey, salt1CleanPure, salt2CleanPure], DhFlipKeysOk P s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dhFlipKeysOk_lit P _
    · exact hsalt1
    · exact hsalt2
  refine ⟨oClean_eq_pure ▸ hek, oClean_eq_pure ▸ hct,
    m1Clean_eq_pure ▸ henc1.2.2.2, m2Clean_eq_pure ▸ henc2.2.2.2, hr31, hr38, ?_, ?_, ?_, ?_⟩
  · intro ownS u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg2Clean_eq_pure,
        oClean_eq_pure, stA0Clean_eq_pure, stA1Clean_eq_pure, stA2Clean_eq_pure] at hu
    refine dhFlipKeysOk_trialTerms hsalts_ok henc2.1 henc2.2.1 hserA hserB ?_ ?_ u hu
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrk0
      · exact hck0
      · exact hpqr0
      · exact hstA0_cks
      · exact hstA2_cks
      · exact (dhFlipKeysOk_kdfCk hstA0_cks).2
    · intro sd hsd; injection hsd with hsd; subst hsd; exact (dhFlipKeysOk_kdfCk hstA1_cks).2
  · intro ctx hctx u hu
    rw [salt1Clean_eq_pure, salt2Clean_eq_pure, msg1Clean_eq_pure] at hu
    rw [stA0Clean_eq_pure, stA2Clean_eq_pure, msg1Clean_eq_pure] at hctx
    rcases hctx with ⟨hp, hm, hex1 | hex2, hs⟩ | ⟨hex, _, hs⟩ | ⟨hp, hm, hex, hs⟩
    · refine dhFlipKeysOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hselfCh.1
        · exact hselfCh.2
        · exact (dhFlipKeysOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (dhFlipKeysOk_kdfCk hselfCh.2).2
    · refine dhFlipKeysOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u hu
      · intro e he; rw [hex2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hselfCh.2
        · exact (dhFlipKeysOk_kdfCk hselfCh.2).1
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (dhFlipKeysOk_kdfCk hselfCh.2).2
    · unfold trialTerms at hu; rw [hex, hs] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hu
      subst hu; exact hstA2_cks
    · refine dhFlipKeysOk_trialTerms hsalts_ok henc1.1 henc1.2.1 (hp ▸ hserA) (hm ▸ hserB) ?_ ?_ u hu
      · intro e he; rw [hex] at he; cases he
      · intro sd hsd; rw [hs] at hsd; injection hsd with hsd; subst hsd
        exact (dhFlipKeysOk_kdfCk hstA0_cks).2
  · intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · rw [stA0Clean_eq_pure]
      exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA0_cks hstA0_sid
        hstA0_spqr (fun c hc => by
          dsimp only [stA0CleanPure] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck0⟩)
    · rw [stA1Clean_eq_pure]
      exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA1_cks hstA0_sid
        hspqrA1 (fun c hc => by
          dsimp only [stA1CleanPure, localEncState, stA0CleanPure] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩)
    · rw [stA2Clean_eq_pure]
      exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hr24 hstA2_cks hstA0_sid
        hstA2_spqr (fun c hc => by
          dsimp only [stA2CleanPure, stA1CleanPure, localEncState, stA0CleanPure] at hc
          rw [List.mem_singleton] at hc; subst hc; exact ⟨hpkSpk, hck0⟩)
  · rw [stB3Clean_eq_pure]
    exact dhFlipKeysOk_trStateProxyRoots _ (hP34 hserB) (hP34 hserA) hchB3.1 hdhsB hchB3.2
      (hP34 hstA0_sid) hspqrB3 (fun c hc => by
        dsimp only [stB3CleanPure, recvChainB3CleanPure] at hc
        rw [List.mem_singleton] at hc; subst hc; exact ⟨hP34 hpk24, hP34 hstA2_cks⟩)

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

private def forceExtraLeaves :
    List (Nat × Nat × HwBytes) → (List (Nat × Nat × HwBytes) → Bool) → Bool
  | [], k => k []
  | (a, b, bs) :: rest, k =>
    forceListBV8 bs fun bs' =>
    forceExtraLeaves rest fun rest' => k ((a, b, bs') :: rest')

private theorem forceExtraLeaves_eq :
    ∀ (xs : List (Nat × Nat × HwBytes)) (k : List (Nat × Nat × HwBytes) → Bool),
      forceExtraLeaves xs k = k xs
  | [], _ => rfl
  | (_, _, _) :: rest, k => by
    unfold forceExtraLeaves
    rw [forceListBV8_eq, forceExtraLeaves_eq]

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

private def SafeMemoBytes (interp : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S0 g b).memo, SafeEntryBytes pts shapeFn x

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

private theorem safeMemoBytes_lit {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {ba : ByteArray}
    (h : ba.size < 8 ∨ ∃ c ∈ cleanMasterCsLit, c.bytes = ofByteArray ba ∧ c.shapeTag ∉ pkTagsN20) :
    SafeMemoBytes interp S0 g pts shapeFn (DY.Literal.literalToBytes ba) := by
  intro x hx
  have hm : (gamma' interp S0 g (DY.Literal.literalToBytes ba)).memo =
      [(DY.Literal.literalToBytes ba, DY.Literal.literalToBytes ba, ofByteArray ba)] := by
    unfold gamma'
    change ((({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
      (concretizeAll interp S0 g)).memo = _
    rw [DY.Bytes.rec_eq DY.Libsignal.Composed.Refinement.concretizeLit (concretizeAll interp S0 g)]
    rfl
  rw [hm, List.mem_singleton] at hx; subst hx
  have hnai : assumedInjective (DY.Literal.literalToBytes ba) = false := by
    change assumedInjective ({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack = false
    unfold assumedInjective
    simp (disch := decide) only [view_pack_none, Option.map_none,
      Option.getD_none, Option.isSome_none, Bool.or_self]
  rcases h with hlt | ⟨c, hc, hcb, hnt⟩
  · refine Or.inr (Or.inl ⟨hnai, Or.inl ?_⟩)
    unfold ofByteArray; simpa using hlt
  · refine Or.inr (Or.inr ⟨c, hc, hcb, (fun h => by rw [hnai] at h; cases h), fun ht => absurd ht hnt⟩)

private theorem safeMemoBytes_concat {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {a b : DY.Bytes} {bs : HwBytes}
    (ha : SafeMemoBytes interp S0 g pts shapeFn a) (hb : SafeMemoBytes interp S0 g pts shapeFn b)
    (heq : gamma interp S0 g a ++ gamma interp S0 g b = bs)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.shapeTag ∉ pkTagsN20) :
    SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat a b) := by
  intro x hx
  rw [gamma'_concat] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | h1 | h2
  · have hnai : assumedInjective (DY.Concat.concat a b) = false := by
      change assumedInjective ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack = false
      unfold assumedInjective
      simp (disch := decide) only [view_pack_none, Option.map_none,
        Option.getD_none, Option.isSome_none, Bool.or_self]
    obtain ⟨c, hc, hcb, hnt⟩ := hmem
    exact Or.inr (Or.inr ⟨c, hc, hcb.trans heq.symm, (fun h => by rw [hnai] at h; cases h),
      fun ht => absurd ht hnt⟩)
  · exact ha x h1
  · exact hb x h2

private theorem safeMemoBytes_kdf {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {a b : DY.Bytes} {bs : HwBytes}
    (ha : SafeMemoBytes interp S0 g pts shapeFn a) (hb : SafeMemoBytes interp S0 g pts shapeFn b)
    (heq : hmacSha256Fast (gamma interp S0 g a) (gamma interp S0 g b) = bs)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.ai = true ∧ c.shapeTag ∉ pkTagsN20) :
    SafeMemoBytes interp S0 g pts shapeFn (DY.KdfExtract.kdfExtract a b) := by
  intro x hx
  rw [gamma'_kdfExtract_real S0 g hReal] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | h1 | h2
  · obtain ⟨c, hc, hcb, hai, hnt⟩ := hmem
    exact Or.inr (Or.inr ⟨c, hc, hcb.trans heq.symm, fun _ => hai, fun ht => absurd ht hnt⟩)
  · exact ha x h1
  · exact hb x h2

private theorem safeMemoBytes_trunc8 {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {a : DY.Bytes} {bs : HwBytes}
    (ha : SafeMemoBytes interp S0 g pts shapeFn a)
    (heq : (gamma interp S0 g a).take 8 = bs)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.ai = true ∧ c.shapeTag ∉ pkTagsN20) :
    SafeMemoBytes interp S0 g pts shapeFn (DY.Trunc.trunc8 a) := by
  intro x hx
  rw [gamma'_trunc8] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx
  rcases hx with rfl | hch
  · obtain ⟨c, hc, hcb, hai, hnt⟩ := hmem
    exact Or.inr (Or.inr ⟨c, hc, hcb.trans heq.symm, fun _ => hai, fun ht => absurd ht hnt⟩)
  · exact ha x hch

private theorem safeMemoBytes_symDec {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {k iv ct pt : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some pt)
    (hct : SafeMemoBytes interp S0 g pts shapeFn ct) :
    SafeMemoBytes interp S0 g pts shapeFn pt := by
  rw [DY.SymEnc.symDec_eq_some k iv ct pt hdec] at hct
  intro x hx
  apply hct x
  unfold gamma' at hx ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S0 g)]
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hx))

private theorem safeMemoBytes_trialTerms {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hExtra : ∀ u ∈ ctx.extra, SafeMemoBytes interp S0 g pts shapeFn u)
    (hCt : SafeMemoBytes interp S0 g pts shapeFn msg.ciphertext)
    (hSeed : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).cipherKey ∧
      SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).macKey ∧
      SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).iv ∧
      SafeMemoBytes interp S0 g pts shapeFn (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoBytes interp S0 g pts shapeFn t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with hex | hsd
  · exact hExtra t hex
  · cases hs : ctx.seed? with
    | none => rw [hs] at hsd; cases hsd
    | some seed =>
      rw [hs] at hsd
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hsd
      obtain ⟨hck, hmk, hiv, hmac⟩ := hSeed seed hs salt hsalt
      rcases List.mem_append.mp ht_s with ht_main | ht_dec
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_main
        rcases ht_main with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht_dec; cases ht_dec
        | some pt =>
          rw [hdec] at ht_dec; simp only [Option.toList, List.mem_singleton] at ht_dec; subst ht_dec
          exact safeMemoBytes_symDec hdec hCt

private theorem not_mem_pkTagsN20_of_ge {n : Nat} (hn : 19 ≤ n) : n ∉ pkTagsN20 := by
  simp only [pkTagsN20, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem mkNai_not_mem_pkTagsN20 (bs : HwBytes) : (mkNai bs).shapeTag ∉ pkTagsN20 := by
  change (0 : Nat) ∉ pkTagsN20; decide

private theorem mkAi_not_mem_pkTagsN20 {t : Nat} (ht : 19 ≤ t) (bs : HwBytes) :
    (mkAi t bs).shapeTag ∉ pkTagsN20 :=
  not_mem_pkTagsN20_of_ge ht

private theorem mkNai_shapeTag_ne18 (bs : HwBytes) : (mkNai bs).shapeTag ≠ 18 := by
  change (0 : Nat) ≠ 18; decide

private theorem mkAi_shapeTag_ne18 {t : Nat} (ht : 19 ≤ t) (bs : HwBytes) :
    (mkAi t bs).shapeTag ≠ 18 := by
  change t ≠ 18; omega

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
    safeMemoBytes_lit (Or.inr ⟨mkNai wmkLblFast, by simp [cleanMasterCsLit], by
      change wmkLblFast = ofByteArray "WhisperMessageKeys".toUTF8
      rw [ofByteArray_toUTF8_eq_shift]; decide +kernel, by decide⟩)
  have hb1_g : gamma interp S0 g (litByte 1) = [0x01#8] := gamma_litByte_eq interp S0 g 1
  have hb2_g : gamma interp S0 g (litByte 2) = [0x02#8] := gamma_litByte_eq interp S0 g 2
  have hb3_g : gamma interp S0 g (litByte 3) = [0x03#8] := gamma_litByte_eq interp S0 g 3
  have hb1_m : SafeMemoBytes interp S0 g pts shapeFn (litByte 1) := safeMemoBytes_lit (Or.inl (by decide))
  have hb2_m : SafeMemoBytes interp S0 g pts shapeFn (litByte 2) := safeMemoBytes_lit (Or.inl (by decide))
  have hb3_m : SafeMemoBytes interp S0 g pts shapeFn (litByte 3) := safeMemoBytes_lit (Or.inl (by decide))
  have hw1_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
      wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1_g]
  have hw2_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
      wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2_g]
  have hw3_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
      wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3_g]
  have hw1_m : SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) :=
    safeMemoBytes_concat hwmk_m hb1_m (by rw [hwmk_g, hb1_g])
      ⟨mkNai (wmkLblFast ++ [0x01#8]), by simp [cleanMasterCsLit], rfl, by decide⟩
  have hw2_m : SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) :=
    safeMemoBytes_concat hwmk_m hb2_m (by rw [hwmk_g, hb2_g])
      ⟨mkNai (wmkLblFast ++ [0x02#8]), by simp [cleanMasterCsLit], rfl, by decide⟩
  have hw3_m : SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) :=
    safeMemoBytes_concat hwmk_m hb3_m (by rw [hwmk_g, hb3_g])
      ⟨mkNai (wmkLblFast ++ [0x03#8]), by simp [cleanMasterCsLit], rfl, by decide⟩
  have hm_prk : SafeMemoBytes interp S0 g pts shapeFn (hmac salt seed) :=
    safeMemoBytes_kdf hReal hsalt_m hseed_m (by rw [hsalt_g, hseed_g, hprk])
      ⟨mkAi base prk, hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 hbase _⟩
  have hg_prk : gamma interp S0 g (hmac salt seed) = prk := by
    rw [gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk]
  have hm_ck : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).cipherKey :=
    safeMemoBytes_kdf hReal hm_prk hw1_m (by rw [hg_prk, hw1_g, hck])
      ⟨mkAi (base + 1) ck, hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩
  have hg_ck : gamma interp S0 g (trMsgKeys salt seed).cipherKey = ck := by
    change gamma interp S0 g (hmac (hmac salt seed) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))) = ck
    rw [gamma_hmac_real S0 g hReal, hg_prk, hw1_g, hck]
  have hm_c2 : SafeMemoBytes interp S0 g pts shapeFn
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))) :=
    safeMemoBytes_concat hm_ck hw2_m (by rw [hg_ck, hw2_g])
      ⟨mkNai (ck ++ (wmkLblFast ++ [0x02#8])), hsub _ (by simp [tgLit]), rfl, mkNai_not_mem_pkTagsN20 _⟩
  have hm_mk : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).macKey := by
    change SafeMemoBytes interp S0 g pts shapeFn
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
    exact safeMemoBytes_kdf hReal hm_prk hm_c2 (by rw [hg_prk, gamma_concat, hg_ck, hw2_g, hmk])
      ⟨mkAi (base + 2) mk, hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩
  have hg_mk : gamma interp S0 g (trMsgKeys salt seed).macKey = mk := by
    change gamma interp S0 g (hmac (hmac salt seed)
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))) = mk
    rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, hg_ck, hw2_g, hmk]
  have hm_c3 : SafeMemoBytes interp S0 g pts shapeFn
      (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))) :=
    safeMemoBytes_concat hm_mk hw3_m (by rw [hg_mk, hw3_g])
      ⟨mkNai (mk ++ (wmkLblFast ++ [0x03#8])), hsub _ (by simp [tgLit]), rfl, mkNai_not_mem_pkTagsN20 _⟩
  have hm_iv : SafeMemoBytes interp S0 g pts shapeFn (trMsgKeys salt seed).iv := by
    change SafeMemoBytes interp S0 g pts shapeFn
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))))
    exact safeMemoBytes_kdf hReal hm_prk hm_c3 (by rw [hg_prk, gamma_concat, hg_mk, hw3_g, hiv])
      ⟨mkAi (base + 3) iv, hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩
  have hm_bw : SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat b w) :=
    safeMemoBytes_concat hb_m hw_m (by rw [hb_g, hw_g])
      ⟨mkNai (bsB ++ bsW), hsub _ (by simp [tgLit]), rfl, mkNai_not_mem_pkTagsN20 _⟩
  have hm_abw : SafeMemoBytes interp S0 g pts shapeFn (DY.Concat.concat a (DY.Concat.concat b w)) :=
    safeMemoBytes_concat ha_m hm_bw (by rw [ha_g, gamma_concat, hb_g, hw_g])
      ⟨mkNai (bsA ++ (bsB ++ bsW)), hsub _ (by simp [tgLit]), rfl, mkNai_not_mem_pkTagsN20 _⟩
  have hm_fmac : SafeMemoBytes interp S0 g pts shapeFn
      (hmac (trMsgKeys salt seed).macKey (DY.Concat.concat a (DY.Concat.concat b w))) :=
    safeMemoBytes_kdf hReal hm_mk hm_abw (by rw [hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac])
      ⟨mkAi macBase fmac, hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 hmacBase _⟩
  have hg_fmac : gamma interp S0 g
      (hmac (trMsgKeys salt seed).macKey (DY.Concat.concat a (DY.Concat.concat b w))) = fmac := by
    rw [gamma_hmac_real S0 g hReal, hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac]
  have hm_mac : SafeMemoBytes interp S0 g pts shapeFn (computeMac (trMsgKeys salt seed).macKey a b w) :=
    safeMemoBytes_trunc8 hm_fmac (by rw [hg_fmac])
      ⟨mkAi (macBase + 1) (fmac.take 8), hsub _ (by simp [tgLit]), rfl, rfl, mkAi_not_mem_pkTagsN20 (by omega) _⟩
  exact ⟨hm_ck, hm_mk, hm_iv, hm_mac⟩

private theorem dag28_eq_serA : dagBytes 28 = [0x05#8] ++ lit_ikAPk := by decide +kernel
private theorem dag31_eq_serB : dagBytes 31 = [0x05#8] ++ lit_ikBPk := by decide +kernel

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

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
    have h6' : setupPublic r0 6 = pqpkBClean := by
      unfold setupPublic; rw [setupSent_r0_eq]; rfl
    rw [h6'] at h6
    have hsame : gamma interp S0 (gClean g) pqpkBClean = gamma interp S0 g pqpkBClean := by
      unfold pqpkBClean pqskBClean gamma
      rw [gamma'_kemPk, gamma'_kemPk]
      simp only [DY.Libsignal.Composed.Refinement.opaqueNode]
      rw [gamma'_randTerm_nz interp S0 (gClean g) (by decide),
          gamma'_randTerm_nz interp S0 g (by decide)]
      rfl
    exact hsame.trans h6
  obtain ⟨hf0, hf5, hf10, _, _, _⟩ :=
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.secretBytes_at_of_fits hp
  have hikA_g : gamma interp S0 (gClean g) ikASkClean = setup.aliceId := by
    have h0 := hsetup.1 (0, 32) (by
      rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_eq_of_fits hp,
          Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp)
    rw [hf0] at h0
    unfold ikASkClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact h0
  have hikB_g : gamma interp S0 (gClean g) ikBSkClean = setup.bobId := by
    have h5 := hsetup.1 (5, 32) (by
      rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_eq_of_fits hp,
          Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp)
    rw [hf5] at h5
    unfold ikBSkClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact h5
  have hspk_g : gamma interp S0 (gClean g) spkBSkClean = setup.spk := by
    have h10 := hsetup.1 (10, 32) (by
      rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_eq_of_fits hp,
          Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setupRandomsAt_r0_eq]; simp)
    rw [hf10] at h10
    unfold spkBSkClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact h10
  have hkemSs_g : gamma interp S0 (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 =
      dagBytes 71 := by
    have he23 : gamma interp S0 (gClean g) (randTerm 23 32) = dagBytes 69 :=
      gamma_randTerm_nz interp S0 (gClean g) (by decide)
    have hpk1568 : (gamma interp S0 (gClean g) pqpkBClean).length = 1568 := by
      rw [hpqpk_g, setup_kyberPk_eq_compKyberPk]; exact compKyberPk_length
    have he32 : (gamma interp S0 (gClean g) (randTerm 23 32)).length = 32 := by
      rw [he23, dagBytes69_eq_compKyberE1]; exact compKyberE1_length
    have hss := gamma'_kemEncap_snd_real S0 (gClean g) hReal hpk1568 he32
      (by rw [hpqpk_g, he23]; exact Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.cert_kyber_enc)
    exact congrArg (·.bytes) hss
  have hlenA : (gamma interp S0 (gClean g) ikASkClean).length = 32 := by rw [hikA_g]; decide +kernel
  have hlenB : (gamma interp S0 (gClean g) ikBSkClean).length = 32 := by rw [hikB_g]; decide +kernel
  have hlenS : (gamma interp S0 (gClean g) spkBSkClean).length = 32 := by rw [hspk_g]; decide +kernel
  have hlen22 : (gamma interp S0 (gClean g) (randTerm 22 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change (dagBytes 67).length = 32; decide +kernel
  have hlen24 : (gamma interp S0 (gClean g) (randTerm 24 32)).length = 32 := by
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change (dagBytes 72).length = 32; decide +kernel
  have hlen45 : (gamma interp S0 (gClean g) dhsBClean).length = 32 := by
    unfold dhsBClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change (dagBytes 127).length = 32; decide +kernel
  have hikAPk : gamma interp S0 (gClean g) (dhPk ikASkClean) = lit_ikAPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenA, hikA_g, cert_ikAPk]
  have hikBPk : gamma interp S0 (gClean g) (dhPk ikBSkClean) = lit_ikBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenB, hikB_g, cert_ikBPk]
  have hspkBPk : gamma interp S0 (gClean g) (dhPk spkBSkClean) = lit_spkBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlenS, hspk_g, cert_spkBPk]
  have hekPk : gamma interp S0 (gClean g) (dhPk (randTerm 22 32)) = lit_ekPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen22,
        gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact cert_ekPk
  have hdhsAPk : gamma interp S0 (gClean g) (dhPk (randTerm 24 32)) = lit_dhsAPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen24,
        gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact cert_dhsAPk
  have hdhsBPk : gamma interp S0 (gClean g) (dhPk dhsBClean) = lit_dhsBPk := by
    rw [gamma_dhPk_real S0 (gClean g) hReal hlen45]
    unfold dhsBClean; rw [gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    exact cert_dhsBPk
  have hdh1 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean) = lit_dh1 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlenA hlenS, hikA_g, hspk_g,
        cert_spkBPk, cert_dh1]
  have hdh2 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32)) = lit_dh2 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen22 hlenB, hikB_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_ikBPk]
    exact cert_dh2
  have hdh3 : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) = lit_dh3 := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen22 hlenS, hspk_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_spkBPk]
    exact cert_dh3
  have hdhInit : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32)) = lit_dhInit := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen24 hlenS, hspk_g,
        gamma_randTerm_nz interp S0 (gClean g) (by decide), cert_spkBPk]
    exact cert_dhInit
  have hdhBob : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean) = lit_dhBob := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen45 hlen24]
    unfold dhsBClean
    rw [gamma_randTerm_nz interp S0 (gClean g) (by decide),
        gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 127) (x25519PubBytesFast (dagBytes 72)) = _
    rw [cert_dhsAPk]; exact cert_dhBob
  have hdhSelfA : gamma interp S0 (gClean g)
      (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32)) = lit_dhSelfA := by
    rw [gamma_agree_dhPk_real S0 (gClean g) hc hReal hlen24 hlen24,
        gamma_randTerm_nz interp S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 72) (x25519PubBytesFast (dagBytes 72)) = _
    rw [cert_dhsAPk]; exact cert_dhSelfA
  have hlb1 : gamma interp S0 (gClean g) (litByte 1) = [0x01#8] :=
    gamma_litByte_eq interp S0 (gClean g) 1
  have hlb2 : gamma interp S0 (gClean g) (litByte 2) = [0x02#8] :=
    gamma_litByte_eq interp S0 (gClean g) 2
  have hlb3 : gamma interp S0 (gClean g) (litByte 3) = [0x03#8] :=
    gamma_litByte_eq interp S0 (gClean g) 3
  have hpqLbl_g : gamma interp S0 (gClean g) (DY.Libsignal.PQXDH.pqxdhLabel) = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit
    rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hwrLbl_g : gamma interp S0 (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hdisc_g : gamma interp S0 (gClean g) DY.Libsignal.PQXDH.discontinuity =
      List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq]; decide +kernel
  have hzero_g : gamma interp S0 (gClean g) DY.Libsignal.PQXDH.zeroSalt =
      List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.PQXDH.zeroSalt; rw [gamma_literalToBytes_eq]; decide +kernel
  have ho_rk : gamma interp S0 (gClean g) oClean.keys.rk = lit_keysRk := by
    rw [oClean_eq_pure]
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm
    dsimp only [Option.map]
    change gamma interp S0 (gClean g) (hmac (hmac _ _) _) = _
    rw [gamma_hmac_real S0 (gClean g) hReal, gamma_hmac_real S0 (gClean g) hReal,
        gamma_concat, gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hzero_g, hdisc_g, hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1,
        cert_pqPrk, cert_keysRk]
  have ho_ck : gamma interp S0 (gClean g) oClean.keys.ck = lit_keysCk := by
    rw [oClean_eq_pure]
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm hkdfBlock2 hkdfBlock1
    dsimp only [Option.map]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hzero_g, hdisc_g,
      hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1, hlb2, cert_pqPrk, cert_keysRk, cert_keysCk]
  have ho_pqr : gamma interp S0 (gClean g) oClean.keys.pqr = lit_keysPqr := by
    rw [oClean_eq_pure]
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
      DY.Libsignal.PQXDH.pqxdhIkm hkdfBlock3 hkdfBlock2 hkdfBlock1
    dsimp only [Option.map]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hzero_g, hdisc_g,
      hdh1, hdh2, hdh3, hkemSs_g, hpqLbl_g, hlb1, hlb2, hlb3, cert_pqPrk, cert_keysRk,
      cert_keysCk, cert_keysPqr]
  have hspko : oClean.spk = spkBPkClean := by rw [oClean_eq_pure]; rfl
  have hstA0_rk : gamma interp S0 (gClean g) stA0Clean.rk = lit_stA0Rk := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock1
    dsimp only; rw [← oClean_eq_pure, hspko]
    rw [gamma_hmac_real S0 (gClean g) hReal, gamma_hmac_real S0 (gClean g) hReal,
        gamma_concat, ho_rk, hdhInit, hwrLbl_g, hlb1, cert_stA0Prk, cert_stA0Rk]
  have hstA0_cks : gamma interp S0 (gClean g) stA0Clean.cks = lit_stA0Cks := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure createChain DY.Libsignal.TripleRatchet.kdfRk
      hkdfBlock2 hkdfBlock1
    dsimp only; rw [← oClean_eq_pure, hspko]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, ho_rk, hdhInit, hwrLbl_g,
      hlb1, hlb2, cert_stA0Prk, cert_stA0Rk, cert_stA0Cks]
  have hseed1 : gamma interp S0 (gClean g) (kdfCk stA0Clean.cks).2 = lit_seed1 := by
    unfold kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hstA0_cks, hlb1, cert_seed1]
  have hcks1 : gamma interp S0 (gClean g) (stA1Clean 64).cks = lit_stA1Cks := by
    unfold stA1Clean localEncState kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hstA0_cks, hlb2, cert_stA1Cks]
  have hseed2 : gamma interp S0 (gClean g) (kdfCk (stA1Clean 64).cks).2 = lit_seed2 := by
    unfold kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hcks1, hlb1, cert_seed2]
  have hcks2 : gamma interp S0 (gClean g) (stA2Clean 64 64).cks = lit_stA2Cks := by
    unfold stA2Clean localEncState kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hcks1, hlb2, cert_stA2Cks]
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
  have hrkB3 : gamma interp S0 (gClean g) rkB3Clean = lit_rkB3 := by
    unfold rkB3Clean createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock1; dsimp only
    rw [hdhsA_eq]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hstA0_rk, hdhBob, hwrLbl_g,
      hlb1, cert_stBPrk, cert_rkB3]
  have hcksB3 : gamma interp S0 (gClean g) cksB3Clean = lit_cksB3 := by
    unfold cksB3Clean createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock2 hkdfBlock1; dsimp only
    rw [hdhsA_eq]
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hstA0_rk, hdhBob, hwrLbl_g,
      hlb1, hlb2, cert_stBPrk, cert_rkB3, cert_cksB3]
  have hrk_m : (msg1Clean 64).ratchetKey = dhPk (randTerm 24 32) := by
    change dhPk stA0Clean.dhs = _; rw [hdhsA_eq]
  have hselfARk : gamma interp S0 (gClean g)
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 = lit_selfARk := by
    rw [hrk_m, hdhsA_eq]
    unfold createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock1; dsimp only
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hstA0_rk, hdhSelfA, hwrLbl_g,
      hlb1, cert_selfAPrk, cert_selfARk]
  have hselfACkr : gamma interp S0 (gClean g)
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 = lit_selfACkr := by
    rw [hrk_m, hdhsA_eq]
    unfold createChain DY.Libsignal.TripleRatchet.kdfRk hkdfBlock2 hkdfBlock1; dsimp only
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hstA0_rk, hdhSelfA, hwrLbl_g,
      hlb1, hlb2, cert_selfAPrk, cert_selfARk, cert_selfACkr]
  have hselfSeed : gamma interp S0 (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 = lit_selfASeed := by
    unfold kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hselfACkr, hlb1, cert_selfASeed]
  have hselfACk1 : gamma interp S0 (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 = lit_selfACk1 := by
    unfold kdfCk; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, hselfACkr, hlb2, cert_selfACk1]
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
    · refine safeMemoBytes_trialTerms ?_ (safeMemoReal_to_bytes hb.ct2.2) ?_ t ht_trial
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

private def NoDhsBPk (interp : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  ∀ y ∈ (gamma' interp S0 g t).memo, y.2.2 ≠ lit_dhsBPk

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

private theorem noDhsBPk_rand {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {ts sz : Nat} (hsz : sz ≠ 0) (hne : g.σ ts sz ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (randTerm ts sz) := by
  intro y hy
  rw [gamma'_randTerm_nz interp S0 g hsz] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact hne

private theorem noDhsBPk_lit {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ba : ByteArray) (hne : ofByteArray ba ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (DY.Literal.literalToBytes ba) := by
  intro y hy
  rw [gamma'_literalToBytes] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact hne

private theorem noDhsBPk_concat {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {a b : DY.Bytes}
    (ha : NoDhsBPk interp S0 g a) (hb : NoDhsBPk interp S0 g b)
    (hroot : gamma interp S0 g a ++ gamma interp S0 g b ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (DY.Concat.concat a b) := by
  intro y hy
  rw [gamma'_concat] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hroot
  · exact ha y h1
  · exact hb y h2

private theorem noDhsBPk_dhPk {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp) {sk : DY.Bytes}
    (hlen : (gamma interp S0 g sk).length = 32)
    (hsk : NoDhsBPk interp S0 g sk)
    (hroot : x25519PubBytesFast (gamma interp S0 g sk) ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (dhPk sk) := by
  intro y hy
  rw [gamma'_dhPk_real S0 g hReal hlen] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact hroot
  · exact hsk y h1

private theorem noDhsBPk_agree_dhPk {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes}
    (hl1 : (gamma interp S0 g sk1).length = 32) (hl2 : (gamma interp S0 g sk2).length = 32)
    (hsk1 : NoDhsBPk interp S0 g sk1) (hsk2 : NoDhsBPk interp S0 g sk2)
    (hpk1 : x25519PubBytesFast (gamma interp S0 g sk1) ≠ lit_dhsBPk)
    (hpk2 : x25519PubBytesFast (gamma interp S0 g sk2) ≠ lit_dhsBPk)
    (hroot : x25519DhBytesFast (gamma interp S0 g sk1) (x25519PubBytesFast (gamma interp S0 g sk2)) ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (DY.X25519.agree (dhPk sk2) sk1) := by
  have hdh_comm : x25519DhBytesFast (gamma interp S0 g sk2) (x25519PubBytesFast (gamma interp S0 g sk1)) =
      x25519DhBytesFast (gamma interp S0 g sk1) (x25519PubBytesFast (gamma interp S0 g sk2)) := by
    have hcomm := hc.1.x25519_agreement_commutes
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp S0 g sk2))
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp S0 g sk1))
    rw [← interp_x25519Dh_real hReal hl2 (x25519PubBytesFast_length _),
        ← interp_x25519Pub_real hReal hl1, hcomm,
        interp_x25519Pub_real hReal hl2,
        interp_x25519Dh_real hReal hl1 (x25519PubBytesFast_length _)]
  have hpk1_len : (gamma interp S0 g (dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S0 g hReal hl1]; exact x25519PubBytesFast_length _
  have hpk2_len : (gamma interp S0 g (dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S0 g hReal hl2]; exact x25519PubBytesFast_length _
  have hm_pk1 := noDhsBPk_dhPk hReal hl1 hsk1 hpk1
  have hm_pk2 := noDhsBPk_dhPk hReal hl2 hsk2 hpk2
  intro y hy
  unfold DY.X25519.agree at hy
  rw [x25519Key_dhPk_eq sk2] at hy
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes] at hy
  have hv : (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ := DY.BytesView.view_pack _
  rw [hv] at hy; dsimp only at hy
  split at hy
  · change y ∈ (gamma' interp S0 g ({ pk := dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_dh_pack_real S0 g hReal hpk2_len hl1] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · change x25519DhBytesFast (gamma interp S0 g sk1) (gamma interp S0 g (dhPk sk2)) ≠ lit_dhsBPk
      rw [gamma_dhPk_real S0 g hReal hl2]; exact hroot
    · exact hm_pk2 y h1
    · exact hsk1 y h2
  · change y ∈ (gamma' interp S0 g ({ pk := dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_dh_pack_real S0 g hReal hpk1_len hl2] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · change x25519DhBytesFast (gamma interp S0 g sk2) (gamma interp S0 g (dhPk sk1)) ≠ lit_dhsBPk
      rw [gamma_dhPk_real S0 g hReal hl1, hdh_comm]; exact hroot
    · exact hm_pk1 y h1
    · exact hsk2 y h2

private theorem noDhsBPk_kdf {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp) {a b : DY.Bytes}
    (ha : NoDhsBPk interp S0 g a) (hb : NoDhsBPk interp S0 g b)
    (hroot : hmacSha256Fast (gamma interp S0 g a) (gamma interp S0 g b) ≠ lit_dhsBPk) :
    NoDhsBPk interp S0 g (DY.KdfExtract.kdfExtract a b) := by
  intro y hy
  rw [gamma'_kdfExtract_real S0 g hReal] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hroot
  · exact ha y h1
  · exact hb y h2

private theorem noDhsBPk_trunc8 {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {a : DY.Bytes} (ha : NoDhsBPk interp S0 g a) :
    NoDhsBPk interp S0 g (DY.Trunc.trunc8 a) := by
  intro y hy
  rw [gamma'_trunc8] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact ne_dhsBPk_of_len_ne32 (by simp [List.length_take]; omega)
  · exact ha y h1

private theorem noDhsBPk_symEnc {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp) {k iv pt : DY.Bytes}
    (hk32 : (gamma interp S0 g k).length = 32) (hiv16 : 16 ≤ (gamma interp S0 g iv).length)
    (hk : NoDhsBPk interp S0 g k) (hiv : NoDhsBPk interp S0 g iv) (hpt : NoDhsBPk interp S0 g pt)
    (hroot : (gamma interp S0 g (DY.SymEnc.symEnc k iv pt)).length ≠ 32) :
    NoDhsBPk interp S0 g (DY.SymEnc.symEnc k iv pt) := by
  intro y hy
  have h1 := gamma'_symEnc_real S0 g hReal hk32 hiv16 (m := pt)
  have hby : (gamma' interp S0 g (DY.SymEnc.symEnc k iv pt)).bytes =
      gamma interp S0 g (DY.SymEnc.symEnc k iv pt) := rfl
  rw [h1] at hy hby
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hby
  rcases hy with rfl | h1' | h2' | h3'
  · exact ne_dhsBPk_of_len_ne32 (hby ▸ hroot)
  · exact hk y h1'
  · exact hiv y h2'
  · exact hpt y h3'

private theorem noDhsBPk_trWireMsg {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation)
    (hrk : NoDhsBPk interp S0 g rk) (hct : NoDhsBPk interp S0 g ct) (hpq : NoDhsBPk interp S0 g pq)
    (hroot : (gamma interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev)).length ≠ 32) :
    NoDhsBPk interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := by
  intro y hy
  have h1 := gamma'_trWireMsg interp S0 g ver rk cnt pcnt ct pq ev
  have hby : (gamma' interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev)).bytes =
      gamma interp S0 g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := rfl
  rw [h1] at hy hby
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hby
  rcases hy with rfl | h1' | h2' | h3'
  · exact ne_dhsBPk_of_len_ne32 (hby ▸ hroot)
  · exact hrk y h1'
  · exact hct y h2'
  · exact hpq y h3'

private theorem noDhsBPk_kemPk {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {sk : DY.Bytes} (hsk : NoDhsBPk interp S0 g sk) :
    NoDhsBPk interp S0 g (DY.PQKem.kemPk sk) := by
  intro y hy
  rw [gamma'_kemPk] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hsk y hy

private theorem noDhsBPk_spqrInit {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {a p : DY.Bytes} (ha : NoDhsBPk interp S0 g a) (hp : NoDhsBPk interp S0 g p) :
    NoDhsBPk interp S0 g (DY.Spqr.spqrInit a p) := by
  intro y hy
  unfold DY.Spqr.spqrInit gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact ha y h1
  · exact hp y h2

private theorem noDhsBPk_spqrSendState {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {st c : DY.Bytes} (hs : NoDhsBPk interp S0 g st) (hc : NoDhsBPk interp S0 g c) :
    NoDhsBPk interp S0 g (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hc y h2

private theorem noDhsBPk_spqrChainKey {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {a p i : DY.Bytes}
    (ha : NoDhsBPk interp S0 g a) (hp : NoDhsBPk interp S0 g p) (hi : NoDhsBPk interp S0 g i) :
    NoDhsBPk interp S0 g (DY.Spqr.spqrChainKey a p i) := by
  intro y hy
  unfold DY.Spqr.spqrChainKey gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2 | h3
  · exact ha y h1
  · exact hp y h2
  · exact hi y h3

private theorem noDhsBPk_spqrSendKey {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {st c : DY.Bytes} (hs : NoDhsBPk interp S0 g st) (hc : NoDhsBPk interp S0 g c) :
    NoDhsBPk interp S0 g (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hc y h2

private theorem noDhsBPk_spqrSend_key {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {st c : DY.Bytes} (hs : NoDhsBPk interp S0 g st) (hc : NoDhsBPk interp S0 g c) :
    NoDhsBPk interp S0 g (DY.Spqr.spqrSend st c).2.1 := by
  simp only [DY.Spqr.spqrSend]
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact noDhsBPk_spqrSendKey hs hc
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at hs
    have hsub : ∀ {y}, (y ∈ (gamma' interp S0 g x.authKey).memo ∨ y ∈ (gamma' interp S0 g x.params).memo) →
        y ∈ (gamma' interp S0 g x.pack).memo := by
      intro y hy
      unfold gamma'
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S0)
            (concretizeAll interp S0 g)]
      simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit, opaqueNode,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact hy
    exact noDhsBPk_spqrChainKey (fun y hy => hs y (hsub (Or.inl hy)))
      (fun y hy => hs y (hsub (Or.inr hy)))
      (noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel)))

private theorem noDhsBPk_spqrSendMsg {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {st c : DY.Bytes} (hs : NoDhsBPk interp S0 g st) (hc : NoDhsBPk interp S0 g c) :
    NoDhsBPk interp S0 g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hc y h2

private theorem noDhsBPk_spqrRecvState {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {st m : DY.Bytes} (hs : NoDhsBPk interp S0 g st) (hm : NoDhsBPk interp S0 g m) :
    NoDhsBPk interp S0 g (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S0)
        (concretizeAll interp S0 g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hs y h1
  · exact hm y h2

private theorem noDhsBPk_symDec {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {k iv ct pt : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some pt) (hct : NoDhsBPk interp S0 g ct) :
    NoDhsBPk interp S0 g pt := by
  rw [DY.SymEnc.symDec_eq_some k iv ct pt hdec] at hct
  intro y hy
  apply hct y
  unfold gamma' at hy ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S0 g)]
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hy))

private theorem noDhsBPk_trialTerms {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hExtra : ∀ u ∈ ctx.extra, NoDhsBPk interp S0 g u)
    (hCt : NoDhsBPk interp S0 g msg.ciphertext)
    (hSeed : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey ∧
      NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey ∧
      NoDhsBPk interp S0 g (trMsgKeys salt seed).iv ∧
      NoDhsBPk interp S0 g (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, NoDhsBPk interp S0 g t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with hex | hsd
  · exact hExtra t hex
  · cases hs : ctx.seed? with
    | none => rw [hs] at hsd; cases hsd
    | some seed =>
      rw [hs] at hsd
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hsd
      obtain ⟨hck, hmk, hiv, hmac⟩ := hSeed seed hs salt hsalt
      rcases List.mem_append.mp ht_s with ht_main | ht_dec
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_main
        rcases ht_main with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht_dec; cases ht_dec
        | some pt =>
          rw [hdec] at ht_dec; simp only [Option.toList, List.mem_singleton] at ht_dec; subst ht_dec
          exact noDhsBPk_symDec hdec hCt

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
    noDhsBPk_lit _ (by rw [ofByteArray_toUTF8_eq_shift]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hb1_g : gamma interp S0 g (litByte 1) = [0x01#8] := gamma_litByte_eq interp S0 g 1
  have hb2_g : gamma interp S0 g (litByte 2) = [0x02#8] := gamma_litByte_eq interp S0 g 2
  have hb3_g : gamma interp S0 g (litByte 3) = [0x03#8] := gamma_litByte_eq interp S0 g 3
  have hb1_m : NoDhsBPk interp S0 g (litByte 1) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hb2_m : NoDhsBPk interp S0 g (litByte 2) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hb3_m : NoDhsBPk interp S0 g (litByte 3) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hw1_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
      wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1_g]
  have hw2_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
      wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2_g]
  have hw3_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
      wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3_g]
  have hw1_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) :=
    noDhsBPk_concat hwmk_m hb1_m (by rw [hwmk_g, hb1_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hw2_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) :=
    noDhsBPk_concat hwmk_m hb2_m (by rw [hwmk_g, hb2_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hw3_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) :=
    noDhsBPk_concat hwmk_m hb3_m (by rw [hwmk_g, hb3_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hm_prk : NoDhsBPk interp S0 g (hmac salt seed) :=
    noDhsBPk_kdf hReal hsalt_m hseed_m (by
      rw [hsalt_g, hseed_g, hprk]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi base prk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 hbase _))
  have hg_prk : gamma interp S0 g (hmac salt seed) = prk := by
    rw [gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk]
  have hm_ck : NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey :=
    noDhsBPk_kdf hReal hm_prk hw1_m (by
      rw [hg_prk, hw1_g, hck]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 1) ck) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_ck : gamma interp S0 g (trMsgKeys salt seed).cipherKey = ck := by
    change gamma interp S0 g (hmac (hmac salt seed) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))) = ck
    rw [gamma_hmac_real S0 g hReal, hg_prk, hw1_g, hck]
  have hm_c2 : NoDhsBPk interp S0 g
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))) :=
    noDhsBPk_concat hm_ck hw2_m (by
      rw [hg_ck, hw2_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (ck ++ (wmkLblFast ++ [0x02#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_mk : NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey := by
    change NoDhsBPk interp S0 g
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
    exact noDhsBPk_kdf hReal hm_prk hm_c2 (by
      rw [hg_prk, gamma_concat, hg_ck, hw2_g, hmk]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 2) mk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_mk : gamma interp S0 g (trMsgKeys salt seed).macKey = mk := by
    change gamma interp S0 g (hmac (hmac salt seed)
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))) = mk
    rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, hg_ck, hw2_g, hmk]
  have hm_c3 : NoDhsBPk interp S0 g
      (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))) :=
    noDhsBPk_concat hm_mk hw3_m (by
      rw [hg_mk, hw3_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (mk ++ (wmkLblFast ++ [0x03#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_iv : NoDhsBPk interp S0 g (trMsgKeys salt seed).iv := by
    change NoDhsBPk interp S0 g
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))))
    exact noDhsBPk_kdf hReal hm_prk hm_c3 (by
      rw [hg_prk, gamma_concat, hg_mk, hw3_g, hiv]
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
  have hwmk_g : gamma interp S0 g (lit "WhisperMessageKeys") = wmkLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; decide +kernel
  have hwmk_m : NoDhsBPk interp S0 g (lit "WhisperMessageKeys") :=
    noDhsBPk_lit _ (by
      rw [ofByteArray_toUTF8_eq_shift]
      exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hb1_g : gamma interp S0 g (litByte 1) = [0x01#8] := gamma_litByte_eq interp S0 g 1
  have hb2_g : gamma interp S0 g (litByte 2) = [0x02#8] := gamma_litByte_eq interp S0 g 2
  have hb3_g : gamma interp S0 g (litByte 3) = [0x03#8] := gamma_litByte_eq interp S0 g 3
  have hb1_m : NoDhsBPk interp S0 g (litByte 1) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hb2_m : NoDhsBPk interp S0 g (litByte 2) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hb3_m : NoDhsBPk interp S0 g (litByte 3) :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have hw1_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
      wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1_g]
  have hw2_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
      wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2_g]
  have hw3_g : gamma interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
      wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3_g]
  have hw1_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) :=
    noDhsBPk_concat hwmk_m hb1_m (by rw [hwmk_g, hb1_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hw2_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) :=
    noDhsBPk_concat hwmk_m hb2_m (by rw [hwmk_g, hb2_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hw3_m : NoDhsBPk interp S0 g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) :=
    noDhsBPk_concat hwmk_m hb3_m (by rw [hwmk_g, hb3_g]; exact ne_dhsBPk_of_len_ne32 (by decide +kernel))
  have hm_prk : NoDhsBPk interp S0 g (hmac salt seed) :=
    noDhsBPk_kdf hReal hsalt_m hseed_m (by
      rw [hsalt_g, hseed_g, hprk]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi base prk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 hbase _))
  have hg_prk : gamma interp S0 g (hmac salt seed) = prk := by
    rw [gamma_hmac_real S0 g hReal, hsalt_g, hseed_g, hprk]
  have hm_ck : NoDhsBPk interp S0 g (trMsgKeys salt seed).cipherKey :=
    noDhsBPk_kdf hReal hm_prk hw1_m (by
      rw [hg_prk, hw1_g, hck]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 1) ck) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_ck : gamma interp S0 g (trMsgKeys salt seed).cipherKey = ck := by
    change gamma interp S0 g (hmac (hmac salt seed) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))) = ck
    rw [gamma_hmac_real S0 g hReal, hg_prk, hw1_g, hck]
  have hm_c2 : NoDhsBPk interp S0 g
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))) :=
    noDhsBPk_concat hm_ck hw2_m (by
      rw [hg_ck, hw2_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (ck ++ (wmkLblFast ++ [0x02#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_mk : NoDhsBPk interp S0 g (trMsgKeys salt seed).macKey := by
    change NoDhsBPk interp S0 g
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
    exact noDhsBPk_kdf hReal hm_prk hm_c2 (by
      rw [hg_prk, gamma_concat, hg_ck, hw2_g, hmk]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 2) mk) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hg_mk : gamma interp S0 g (trMsgKeys salt seed).macKey = mk := by
    change gamma interp S0 g (hmac (hmac salt seed)
      (DY.Concat.concat (trMsgKeys salt seed).cipherKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))) = mk
    rw [gamma_hmac_real S0 g hReal, hg_prk, gamma_concat, hg_ck, hw2_g, hmk]
  have hm_c3 : NoDhsBPk interp S0 g
      (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))) :=
    noDhsBPk_concat hm_mk hw3_m (by
      rw [hg_mk, hw3_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (mk ++ (wmkLblFast ++ [0x03#8]))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_iv : NoDhsBPk interp S0 g (trMsgKeys salt seed).iv := by
    change NoDhsBPk interp S0 g
      (DY.KdfExtract.kdfExtract (hmac salt seed)
        (DY.Concat.concat (trMsgKeys salt seed).macKey (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))))
    exact noDhsBPk_kdf hReal hm_prk hm_c3 (by
      rw [hg_prk, gamma_concat, hg_mk, hw3_g, hiv]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi (base + 3) iv) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 (by omega) _))
  have hm_bw : NoDhsBPk interp S0 g (DY.Concat.concat b w) :=
    noDhsBPk_concat hb_m hw_m (by
      rw [hb_g, hw_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (bsB ++ bsW)) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_abw : NoDhsBPk interp S0 g (DY.Concat.concat a (DY.Concat.concat b w)) :=
    noDhsBPk_concat ha_m hm_bw (by
      rw [ha_g, gamma_concat, hb_g, hw_g]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkNai (bsA ++ (bsB ++ bsW))) (by simp [tgLit])) rfl (mkNai_shapeTag_ne18 _))
  have hm_fmac : NoDhsBPk interp S0 g
      (hmac (trMsgKeys salt seed).macKey (DY.Concat.concat a (DY.Concat.concat b w))) :=
    noDhsBPk_kdf hReal hm_mk hm_abw (by
      rw [hg_mk, gamma_concat, ha_g, gamma_concat, hb_g, hw_g, hfmac]
      exact ne_dhsBPk_of_cand_ne18 (hsub (mkAi macBase fmac) (by simp [tgLit])) rfl (mkAi_shapeTag_ne18 hmacBase _))
  have hm_mac : NoDhsBPk interp S0 g (computeMac (trMsgKeys salt seed).macKey a b w) :=
    noDhsBPk_trunc8 hm_fmac
  exact ⟨hm_ck, hm_mk, hm_iv, hm_mac⟩

private theorem noDhsBPk_bool_mem {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    NoDhsBPk interp S0 g p ∧ (gamma interp S0 g p).length = 1 := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 1 := by unfold ofByteArray; simp [hsz]
  refine ⟨noDhsBPk_lit ba (ne_dhsBPk_of_len_ne32 (by omega)), ?_⟩
  rw [gamma_literalToBytes_eq]; exact hlen

private theorem noDhsBPk_slowNat_mem {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} : ∀ (n : Nat) {p : DY.Bytes},
    p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
    NoDhsBPk interp S0 g p ∧ (gamma interp S0 g p).length = 1
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact noDhsBPk_bool_mem false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact noDhsBPk_bool_mem true h1
    · exact noDhsBPk_slowNat_mem n h2

private theorem noDhsBPk_slowNat_len {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} : ∀ (n : Nat),
    (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).map
      fun p => (gamma interp S0 g p).length).sum = n + 1
  | 0 => by
    rw [slowNat_serialize_zero]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton false
    rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
  | n + 1 => by
    rw [slowNat_serialize_succ, List.map_append, List.sum_append]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton true
    rw [hser, noDhsBPk_slowNat_len n]
    simp [gamma_literalToBytes_eq, ofByteArray, hsz]; omega

private theorem noDhsBPk_uint32_mem {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    NoDhsBPk interp S0 g p ∧ (gamma interp S0 g p).length = 4 := by
  obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 4 := by unfold ofByteArray; simp [hsz]
  refine ⟨noDhsBPk_lit ba (ne_dhsBPk_of_len_ne32 (by omega)), ?_⟩
  rw [gamma_literalToBytes_eq]; exact hlen

private theorem noDhsBPk_slowString_short {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} (s : String)
    (hpos : 0 < (shiftUtf8HwBytes s).length) (hlt : (shiftUtf8HwBytes s).length < 32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    NoDhsBPk interp S0 g p ∧ 0 < (gamma interp S0 g p).length := by
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · obtain ⟨hm, hl⟩ := noDhsBPk_slowNat_mem _ hnat
    exact ⟨hm, by omega⟩
  · refine ⟨noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by rw [ofByteArray_toUTF8_eq_shift]; omega)), ?_⟩
    rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]; exact hpos

private theorem noDhsBPk_concatPrefixes_short {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, NoDhsBPk interp S0 g p) →
      NoDhsBPk interp S0 g tail →
      (ps.map fun p => (gamma interp S0 g p).length).sum + (gamma interp S0 g tail).length < 32 →
      NoDhsBPk interp S0 g (_root_.Comparse.concatPrefixes ps tail) ∧
      (gamma interp S0 g (_root_.Comparse.concatPrefixes ps tail)).length =
        (ps.map fun p => (gamma interp S0 g p).length).sum + (gamma interp S0 g tail).length
  | [], tail, _, ht, _ => by rw [concatPrefixes_nil]; simp [ht]
  | p :: ps, tail, hps, ht, hlt => by
    rw [concatPrefixes_cons]
    simp only [List.map_cons, List.sum_cons] at hlt ⊢
    have hrest := noDhsBPk_concatPrefixes_short
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht (by omega)
    have hlen : (gamma interp S0 g p ++
        gamma interp S0 g (_root_.Comparse.concatPrefixes ps tail)).length =
        (gamma interp S0 g p).length +
        ((ps.map fun q => (gamma interp S0 g q).length).sum + (gamma interp S0 g tail).length) := by
      rw [List.length_append, hrest.2]
    refine ⟨noDhsBPk_concat (hps p List.mem_cons_self) hrest.1
        (ne_dhsBPk_of_len_ne32 (by omega)), ?_⟩
    rw [gamma_concat, hlen]; omega

private theorem noDhsBPk_concatPrefixes_ge32 {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, NoDhsBPk interp S0 g p ∧ 0 < (gamma interp S0 g p).length) →
      NoDhsBPk interp S0 g tail →
      32 ≤ (gamma interp S0 g tail).length →
      NoDhsBPk interp S0 g (_root_.Comparse.concatPrefixes ps tail) ∧
      32 ≤ (gamma interp S0 g (_root_.Comparse.concatPrefixes ps tail)).length
  | [], tail, _, ht, hge => by rw [concatPrefixes_nil]; exact ⟨ht, hge⟩
  | p :: ps, tail, hps, ht, hge => by
    rw [concatPrefixes_cons]
    have ⟨hp_m, hp_pos⟩ := hps p List.mem_cons_self
    have ⟨hrest_m, hrest_ge⟩ := noDhsBPk_concatPrefixes_ge32
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht hge
    refine ⟨noDhsBPk_concat hp_m hrest_m (ne_dhsBPk_of_len_ne32 (by simp [List.length_append]; omega)), ?_⟩
    rw [gamma_concat, List.length_append]; omega

private theorem noDhsBPk_pqxdh {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsk_m : NoDhsBPk interp S0 g ls.state.sk)
    (hsk_ge : 32 ≤ (gamma interp S0 g ls.state.sk).length) :
    NoDhsBPk interp S0 g (DY.Comparse.serialize ls) := by
  have hc := cert_n20_non18_lits
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have halice_len : (shiftUtf8HwBytes "alice").length = 5 := hc.1.2
  have hbob_len : (shiftUtf8HwBytes "bob").length = 3 := hc.2
  rw [serialize_local_pqxdh_eq_bridge]
  refine (noDhsBPk_concatPrefixes_ge32 (fun p hp => ?_) hsk_m hsk_ge).1
  simp only [List.mem_append] at hp
  rcases hp with h1 | h2 | h3
  · rcases hpart with hp' | hp' <;> rw [hp'] at h1
    · exact noDhsBPk_slowString_short "alice" (by omega) (by omega) h1
    · exact noDhsBPk_slowString_short "bob" (by omega) (by omega) h1
  · obtain ⟨hm, hl⟩ := noDhsBPk_bool_mem _ h2; exact ⟨hm, by omega⟩
  · obtain ⟨hm, hl⟩ := noDhsBPk_bool_mem _ h3; exact ⟨hm, by omega⟩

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
  have hc := cert_n20_non18_lits
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have halice_len : (shiftUtf8HwBytes "alice").length = 5 := hc.1.2
  have hbob_len : (shiftUtf8HwBytes "bob").length = 3 := hc.2
  have hno0100 := (cert_n20_pk_uniq (mkAi 18 lit_dhsBPk) (by simp [pkCandsN20])).2.1
  intro y hy
  rcases serialize_localTR_memo interp S0 g ls hy with ⟨p, hp, hmp⟩ | ⟨_, hsuf⟩
  · have hrecvTail : ∀ c : RecvChain, c.rIdx < 20 → NoDhsBPk interp S0 g (recvTailTerm c) := by
      intro c hc_lt
      unfold recvTailTerm
      have hemp_l : (gamma interp S0 g Comparse.BytesLike.empty).length = 0 := by
        change (gamma interp S0 g (DY.Literal.literalToBytes .empty)).length = 0
        rw [gamma_literalToBytes_eq]; rfl
      have hemp_m : NoDhsBPk interp S0 g Comparse.BytesLike.empty :=
        noDhsBPk_lit .empty (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
      have hu_sum : (((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize
          c.index).map fun q => (gamma interp S0 g q).length).sum = 4 := by
        obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton c.index
        rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
      refine (noDhsBPk_concatPrefixes_short (fun q hq => ?_) hemp_m ?_).1
      · rcases List.mem_append.mp hq with h1 | h2
        · exact (noDhsBPk_uint32_mem c.index h1).1
        · exact (noDhsBPk_slowNat_mem c.rIdx h2).1
      · rw [List.map_append, List.sum_append, hu_sum, noDhsBPk_slowNat_len c.rIdx, hemp_l]; omega
    have hancM : NoDhsBPk interp S0 g (stateAnchorPair ls).1 ∧ NoDhsBPk interp S0 g (stateAnchorPair ls).2 := by
      unfold stateAnchorPair; rw [hlast]
      have hcm := List.mem_of_getLast? hlast
      exact ⟨hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hcm, by simp⟩)),
        hrecvTail cLast (hrc cLast hcm)⟩
    have hm_p : NoDhsBPk interp S0 g p := by
      unfold trStateProxyRoots at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
      rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact (noDhsBPk_bool_mem true h).1
      · exact (noDhsBPk_bool_mem false h).1
      · rcases hp1 with h' | h' <;> rw [h'] at h
        · exact (noDhsBPk_slowString_short "alice" (by omega) (by omega) h).1
        · exact (noDhsBPk_slowString_short "bob" (by omega) (by omega) h).1
      · rcases hp2 with h' | h' <;> rw [h'] at h
        · exact (noDhsBPk_slowString_short "alice" (by omega) (by omega) h).1
        · exact (noDhsBPk_slowString_short "bob" (by omega) (by omega) h).1
      · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact (noDhsBPk_uint32_mem _ h).1
      · exact (noDhsBPk_uint32_mem _ h).1
      · subst h; exact hcore _ (by simp)
      · exact (noDhsBPk_slowNat_mem _ h).1
      · rcases h with rfl | rfl | rfl | rfl
        · exact hcore _ (by simp)
        · exact noDhsBPk_lit .empty (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
        · exact hancM.1
        · exact hancM.2
      · obtain ⟨c, hc_mem, hcm⟩ := h
        rcases hcm with ((rfl | rfl) | h1) | h2
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩))
        · exact hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩))
        · exact (noDhsBPk_uint32_mem _ h1).1
        · exact (noDhsBPk_slowNat_mem _ h2).1
    exact hm_p y hmp
  · intro heq
    have h01 := List.IsSuffix.trans
      (suffix_0100_of_stateAnchorPair (interp := interp) (S0 := S0) (g := g) hlast hr) (heq ▸ hsuf)
    exact hno0100 h01

private structure Non18NeDhsBPk : Prop where
  aliceId : setup.aliceId ≠ lit_dhsBPk
  bobId : setup.bobId ≠ lit_dhsBPk
  spk : setup.spk ≠ lit_dhsBPk
  d67 : dagBytes 67 ≠ lit_dhsBPk
  d69 : dagBytes 69 ≠ lit_dhsBPk
  d71 : dagBytes 71 ≠ lit_dhsBPk
  d72 : dagBytes 72 ≠ lit_dhsBPk
  d127 : dagBytes 127 ≠ lit_dhsBPk
  ikAPk : lit_ikAPk ≠ lit_dhsBPk
  ikBPk : lit_ikBPk ≠ lit_dhsBPk
  spkBPk : lit_spkBPk ≠ lit_dhsBPk
  ekPk : lit_ekPk ≠ lit_dhsBPk
  dhsAPk : lit_dhsAPk ≠ lit_dhsBPk
  dh1 : lit_dh1 ≠ lit_dhsBPk
  dh2 : lit_dh2 ≠ lit_dhsBPk
  dh3 : lit_dh3 ≠ lit_dhsBPk
  dhInit : lit_dhInit ≠ lit_dhsBPk
  dhBob : lit_dhBob ≠ lit_dhsBPk
  dhSelfA : lit_dhSelfA ≠ lit_dhsBPk
  pqPrk : lit_pqPrk ≠ lit_dhsBPk
  keysRk : lit_keysRk ≠ lit_dhsBPk
  keysCk : lit_keysCk ≠ lit_dhsBPk
  keysPqr : lit_keysPqr ≠ lit_dhsBPk
  stA0Prk : lit_stA0Prk ≠ lit_dhsBPk
  stA0Rk : lit_stA0Rk ≠ lit_dhsBPk
  stA0Cks : lit_stA0Cks ≠ lit_dhsBPk
  seed1 : lit_seed1 ≠ lit_dhsBPk
  stA1Cks : lit_stA1Cks ≠ lit_dhsBPk
  seed2 : lit_seed2 ≠ lit_dhsBPk
  stA2Cks : lit_stA2Cks ≠ lit_dhsBPk
  stBPrk : lit_stBPrk ≠ lit_dhsBPk
  rkB3 : lit_rkB3 ≠ lit_dhsBPk
  cksB3 : lit_cksB3 ≠ lit_dhsBPk
  selfAPrk : lit_selfAPrk ≠ lit_dhsBPk
  selfARk : lit_selfARk ≠ lit_dhsBPk
  selfACkr : lit_selfACkr ≠ lit_dhsBPk
  selfASeed : lit_selfASeed ≠ lit_dhsBPk
  selfACk1 : lit_selfACk1 ≠ lit_dhsBPk
  zero32 : List.replicate 32 0x00#8 ≠ lit_dhsBPk
  ff32 : List.replicate 32 0xff#8 ≠ lit_dhsBPk

private theorem non18_ne_dhsBPk : Non18NeDhsBPk := by
  have hc := cert_n20_non18_lits
  simp only [Bool.and_eq_true] at hc
  have hall := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  simp only [non18LitsN20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hall
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40⟩ := hall
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40⟩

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
  noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel))

private theorem noDhsBPk_spqrB2A_local {interp : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} :
    NoDhsBPk interp S0 g spqrB2A :=
  noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by decide +kernel))

private theorem tg36_sub_cleanMaster :
    ∀ c ∈ tgLit 36 41 lit_tg36_prk lit_tg36_ck lit_tg36_mk lit_tg36_iv lit_tg36_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))))))

private theorem tg45_sub_cleanMaster :
    ∀ c ∈ tgLit 45 50 lit_tg45_prk lit_tg45_ck lit_tg45_mk lit_tg45_iv lit_tg45_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 121), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))))))

private theorem tg72_sub_cleanMaster :
    ∀ c ∈ tgLit 72 76 lit_tg72_prk lit_tg72_ck lit_tg72_mk lit_tg72_iv lit_tg72_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))

private theorem tg78_sub_cleanMaster :
    ∀ c ∈ tgLit 78 82 lit_tg78_prk lit_tg78_ck lit_tg78_mk lit_tg78_iv lit_tg78_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hc))))

private theorem tg84_sub_cleanMaster :
    ∀ c ∈ tgLit 84 88 lit_tg84_prk lit_tg84_ck lit_tg84_mk lit_tg84_iv lit_tg84_fmac
        ([0x05#8] ++ lit_ikBPk) ([0x05#8] ++ lit_ikAPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hc)))

private theorem tg90_sub_cleanMaster :
    ∀ c ∈ tgLit 90 94 lit_tg90_prk lit_tg90_ck lit_tg90_mk lit_tg90_iv lit_tg90_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc))

private theorem tg96_sub_cleanMaster :
    ∀ c ∈ tgLit 96 100 lit_tg96_prk lit_tg96_ck lit_tg96_mk lit_tg96_iv lit_tg96_fmac
        ([0x05#8] ++ lit_ikAPk) ([0x05#8] ++ lit_ikBPk) (dagBytes 106), c ∈ cleanMasterCsLit :=
  fun _ hc => List.mem_append_right _ (List.mem_append_right _ hc)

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
  have ne18 := non18_ne_dhsBPk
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
  have hlenA : (gamma interp' S0 (gClean g) ikASkClean).length = 32 := by rw [gn.ikASk]; exact hl_aId
  have hlenB : (gamma interp' S0 (gClean g) ikBSkClean).length = 32 := by rw [gn.ikBSk]; exact hl_bId
  have hlenS : (gamma interp' S0 (gClean g) spkBSkClean).length = 32 := by rw [gn.spkBSk]; exact hl_spk
  have hlen22 : (gamma interp' S0 (gClean g) (randTerm 22 32)).length = 32 := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_67
  have hlen23 : (gamma interp' S0 (gClean g) (randTerm 23 32)).length = 32 := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_69
  have hlen24 : (gamma interp' S0 (gClean g) (randTerm 24 32)).length = 32 := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_72
  have hlen45 : (gamma interp' S0 (gClean g) dhsBClean).length = 32 := by
    unfold dhsBClean; rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]; exact hl_127
  have hlb1 : gamma interp' S0 (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp' S0 (gClean g) 1
  have hlb2 : gamma interp' S0 (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp' S0 (gClean g) 2
  have hlb3 : gamma interp' S0 (gClean g) (litByte 3) = [0x03#8] := gamma_litByte_eq interp' S0 (gClean g) 3
  have hlb5 : gamma interp' S0 (gClean g) (litByte 5) = [0x05#8] := gamma_litByte_eq interp' S0 (gClean g) 5
  have mLb : ∀ b : UInt8, NoDhsBPk interp' S0 (gClean g) (litByte b) := fun b =>
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by simp [ofByteArray]))
  have mZero : NoDhsBPk interp' S0 (gClean g) DY.Spqr.zeroKey :=
    noDhsBPk_lit _ (by rw [ofByteArray_zero32_eq]; exact ne18.zero32)
  have mDisc : NoDhsBPk interp' S0 (gClean g) DY.Libsignal.PQXDH.discontinuity :=
    noDhsBPk_lit _ (by rw [ofByteArray_ff32_eq]; exact ne18.ff32)
  have hpqLbl_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit
    rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift, shiftUtf8_pqxdh_eq]
  have hwrLbl_g : gamma interp' S0 (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift, shiftUtf8_wr_eq]
  have mPqLbl : NoDhsBPk interp' S0 (gClean g) DY.Libsignal.PQXDH.pqxdhLabel :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by rw [ofByteArray_toUTF8_eq_shift, shiftUtf8_pqxdh_eq]; exact hl_pqLbl))
  have mWrLbl : NoDhsBPk interp' S0 (gClean g) (lit "WhisperRatchet") :=
    noDhsBPk_lit _ (ne_dhsBPk_of_len_ne32 (by rw [ofByteArray_toUTF8_eq_shift, shiftUtf8_wr_eq]; exact hl_wrLbl))
  have mIkA : NoDhsBPk interp' S0 (gClean g) ikASkClean :=
    noDhsBPk_rand (by decide) (by
      rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
      change gamma interp' S0 (gClean g) ikASkClean ≠ lit_dhsBPk
      rw [gn.ikASk]; exact ne18.aliceId)
  have mIkB : NoDhsBPk interp' S0 (gClean g) ikBSkClean :=
    noDhsBPk_rand (by decide) (by
      rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
      change gamma interp' S0 (gClean g) ikBSkClean ≠ lit_dhsBPk
      rw [gn.ikBSk]; exact ne18.bobId)
  have mSpkB : NoDhsBPk interp' S0 (gClean g) spkBSkClean :=
    noDhsBPk_rand (by decide) (by
      rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
      change gamma interp' S0 (gClean g) spkBSkClean ≠ lit_dhsBPk
      rw [gn.spkBSk]; exact ne18.spk)
  have mPqskB : NoDhsBPk interp' S0 (gClean g) pqskBClean :=
    noDhsBPk_rand (by decide) (by
      rw [← gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
      change gamma interp' S0 (gClean g) pqskBClean ≠ lit_dhsBPk
      rw [hb.pqskB.1]; exact ne_dhsBPk_of_len_ne32 hl_pqsk)
  have m22 : NoDhsBPk interp' S0 (gClean g) (randTerm 22 32) :=
    noDhsBPk_rand (by decide) ne18.d67
  have m23 : NoDhsBPk interp' S0 (gClean g) (randTerm 23 32) :=
    noDhsBPk_rand (by decide) ne18.d69
  have m24 : NoDhsBPk interp' S0 (gClean g) (randTerm 24 32) :=
    noDhsBPk_rand (by decide) ne18.d72
  have m31 : NoDhsBPk interp' S0 (gClean g) (randTerm 31 32) :=
    noDhsBPk_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_pt1)
  have m32 : NoDhsBPk interp' S0 (gClean g) (coins1Clean 64) :=
    noDhsBPk_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_c1)
  have m38 : NoDhsBPk interp' S0 (gClean g) (randTerm 38 32) :=
    noDhsBPk_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_pt2)
  have m39 : NoDhsBPk interp' S0 (gClean g) (coins2Clean 64) :=
    noDhsBPk_rand (by decide) (ne_dhsBPk_of_len_ne32 hl_c2)
  have m45 : NoDhsBPk interp' S0 (gClean g) dhsBClean :=
    noDhsBPk_rand (by decide) ne18.d127
  have hpkA_ne : x25519PubBytesFast (gamma interp' S0 (gClean g) ikASkClean) ≠ lit_dhsBPk := by
    rw [gn.ikASk, cert_ikAPk]; exact ne18.ikAPk
  have hpkB_ne : x25519PubBytesFast (gamma interp' S0 (gClean g) ikBSkClean) ≠ lit_dhsBPk := by
    rw [gn.ikBSk, cert_ikBPk]; exact ne18.ikBPk
  have hpkS_ne : x25519PubBytesFast (gamma interp' S0 (gClean g) spkBSkClean) ≠ lit_dhsBPk := by
    rw [gn.spkBSk, cert_spkBPk]; exact ne18.spkBPk
  have hpk22_ne : x25519PubBytesFast (gamma interp' S0 (gClean g) (randTerm 22 32)) ≠ lit_dhsBPk := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519PubBytesFast (dagBytes 67) ≠ lit_dhsBPk
    rw [cert_ekPk]; exact ne18.ekPk
  have hpk24_ne : x25519PubBytesFast (gamma interp' S0 (gClean g) (randTerm 24 32)) ≠ lit_dhsBPk := by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519PubBytesFast (dagBytes 72) ≠ lit_dhsBPk
    rw [cert_dhsAPk]; exact ne18.dhsAPk
  have mPkA : NoDhsBPk interp' S0 (gClean g) (dhPk ikASkClean) := noDhsBPk_dhPk hReal hlenA mIkA hpkA_ne
  have mPkB : NoDhsBPk interp' S0 (gClean g) (dhPk ikBSkClean) := noDhsBPk_dhPk hReal hlenB mIkB hpkB_ne
  have mPkS : NoDhsBPk interp' S0 (gClean g) spkBPkClean := noDhsBPk_dhPk hReal hlenS mSpkB hpkS_ne
  have mEk : NoDhsBPk interp' S0 (gClean g) oClean.ek := by
    rw [oClean_eq_pure]; exact noDhsBPk_dhPk hReal hlen22 m22 hpk22_ne
  have mPk24 : NoDhsBPk interp' S0 (gClean g) (dhPk (randTerm 24 32)) := noDhsBPk_dhPk hReal hlen24 m24 hpk24_ne
  have mKemPk : NoDhsBPk interp' S0 (gClean g) pqpkBClean := noDhsBPk_kemPk mPqskB
  have mCt : NoDhsBPk interp' S0 (gClean g) oClean.ct := by
    rw [oClean_eq_pure]
    intro y hy
    have hbytes : (gamma' interp' S0 (gClean g)
        ({ pk := pqpkBClean, entropy := randTerm 23 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack).bytes =
        dagBytes 70 := by
      have ho : oClean.ct = ({ pk := pqpkBClean, entropy := randTerm 23 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack := by
        rw [oClean_eq_pure]; rfl
      rw [← ho]; exact hb.ct.1
    change y ∈ (gamma' interp' S0 (gClean g)
        ({ pk := pqpkBClean, entropy := randTerm 23 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
    unfold gamma' at hy hbytes
    rw [DY.Bytes.rec_eq (concretizeKemEncap interp') (concretizeAll interp' S0 (gClean g))] at hy hbytes
    dsimp only [concretizeKemEncap] at hy hbytes
    have he32' : ((randTerm 23 32).rec (concretizeAll interp' S0 (gClean g))).bytes.length = 32 := hlen23
    simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy hbytes
    rcases hy with hy0 | h1 | h2
    · rw [hy0]; exact ne_dhsBPk_of_len_ne32 (hbytes.symm ▸ hl70)
    · exact mKemPk y h1
    · exact m23 y h2
  have mKemSs : NoDhsBPk interp' S0 (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 := by
    intro y hy
    have hbytes : (gamma' interp' S0 (gClean g)
        ({ pk := pqpkBClean, entropy := randTerm 23 32 } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).bytes =
        dagBytes 71 := gn.kemSs
    change y ∈ (gamma' interp' S0 (gClean g)
        ({ pk := pqpkBClean, entropy := randTerm 23 32 } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
    unfold gamma' at hy hbytes
    rw [DY.Bytes.rec_eq (concretizeKemSS interp' S0) (concretizeAll interp' S0 (gClean g))] at hy hbytes
    dsimp only [concretizeKemSS] at hy hbytes
    have he32' : ((randTerm 23 32).rec (concretizeAll interp' S0 (gClean g))).bytes.length = 32 := hlen23
    simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy hbytes
    rcases hy with hy0 | h1 | h2
    · rw [hy0]; exact hbytes.symm ▸ ne18.d71
    · exact mKemPk y h1
    · exact m23 y h2
  have mDh1 := noDhsBPk_agree_dhPk hc hReal hlenA hlenS mIkA mSpkB hpkA_ne hpkS_ne (by
    rw [gn.ikASk, gn.spkBSk, cert_spkBPk, cert_dh1]; exact ne18.dh1)
  have mDh2 := noDhsBPk_agree_dhPk hc hReal hlen22 hlenB m22 mIkB hpk22_ne hpkB_ne (by
    rw [gn.ikBSk, cert_ikBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 67) lit_ikBPk ≠ lit_dhsBPk
    rw [cert_dh2]; exact ne18.dh2)
  have mDh3 := noDhsBPk_agree_dhPk hc hReal hlen22 hlenS m22 mSpkB hpk22_ne hpkS_ne (by
    rw [gn.spkBSk, cert_spkBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 67) lit_spkBPk ≠ lit_dhsBPk
    rw [cert_dh3]; exact ne18.dh3)
  have mDhInit := noDhsBPk_agree_dhPk hc hReal hlen24 hlenS m24 mSpkB hpk24_ne hpkS_ne (by
    rw [gn.spkBSk, cert_spkBPk, gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 72) lit_spkBPk ≠ lit_dhsBPk
    rw [cert_dhInit]; exact ne18.dhInit)
  have mDhSelfA := noDhsBPk_agree_dhPk hc hReal hlen24 hlen24 m24 m24 hpk24_ne hpk24_ne (by
    rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
    change x25519DhBytesFast (dagBytes 72) (x25519PubBytesFast (dagBytes 72)) ≠ lit_dhsBPk
    rw [cert_dhsAPk, cert_dhSelfA]; exact ne18.dhSelfA)
  have mDhBob : NoDhsBPk interp' S0 (gClean g) (DY.X25519.agree (dhPk (randTerm 24 32)) dhsBClean) := by
    rw [hNoFlip]
    intro y hy
    have hpk24_len : (gamma interp' S0 (gClean g) (dhPk (randTerm 24 32))).length = 32 := by
      rw [gn.dhsAPk]; exact hl_dhsAPk
    rw [gamma'_dh_pack_real S0 (gClean g) hReal hpk24_len hlen45] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · change x25519DhBytesFast (gamma interp' S0 (gClean g) dhsBClean)
        (gamma interp' S0 (gClean g) (dhPk (randTerm 24 32))) ≠ lit_dhsBPk
      rw [gn.dhsAPk]
      unfold dhsBClean; rw [gamma_randTerm_nz interp' S0 (gClean g) (by decide)]
      change x25519DhBytesFast (dagBytes 127) lit_dhsAPk ≠ lit_dhsBPk
      rw [cert_dhBob]; exact ne18.dhBob
    · exact mPk24 y h1
    · exact m45 y h2
  have hdisc_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.discontinuity = List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq, ofByteArray_ff32_eq]
  have hzero_g : gamma interp' S0 (gClean g) DY.Libsignal.PQXDH.zeroSalt = List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.PQXDH.zeroSalt; rw [gamma_literalToBytes_eq, ofByteArray_zero32_eq]
  have mIkm3 := noDhsBPk_concat mDh3 mKemSs
    (ne_dhsBPk_of_len_ne32 (by rw [gn.dh3, gn.kemSs, List.length_append]; omega))
  have mIkm2 := noDhsBPk_concat mDh2 mIkm3
    (ne_dhsBPk_of_len_ne32 (by rw [gn.dh2, gamma_concat, gn.dh3, gn.kemSs]; simp [List.length_append]; omega))
  have mIkm1 := noDhsBPk_concat mDh1 mIkm2
    (ne_dhsBPk_of_len_ne32 (by rw [gn.dh1, gamma_concat, gamma_concat, gn.dh2, gn.dh3, gn.kemSs]; simp [List.length_append]; omega))
  have mIkm := noDhsBPk_concat mDisc mIkm1
    (ne_dhsBPk_of_len_ne32 (by
      rw [hdisc_g, gamma_concat, gamma_concat, gamma_concat, gn.dh1, gn.dh2, gn.dh3, gn.kemSs,
          List.length_append, List.length_append, List.length_append, List.length_append,
          List.length_replicate, hl_dh1, hl_dh2, hl_dh3, hl_kemSs]
      decide))
  have hpqPrk_g : gamma interp' S0 (gClean g)
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) = lit_pqPrk := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    rw [gamma_hmac_real S0 (gClean g) hReal, hzero_g, gamma_concat, gamma_concat, gamma_concat,
        gamma_concat, hdisc_g, gn.dh1, gn.dh2, gn.dh3, gn.kemSs, cert_pqPrk]
  have mPqPrk : NoDhsBPk interp' S0 (gClean g)
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) := by
    unfold hmac DY.Libsignal.PQXDH.pqxdhIkm
    refine noDhsBPk_kdf hReal mZero mIkm ?_
    rw [hzero_g, gamma_concat, gamma_concat, gamma_concat, gamma_concat, hdisc_g,
        gn.dh1, gn.dh2, gn.dh3, gn.kemSs, cert_pqPrk]
    exact ne18.pqPrk
  have mKeysRk : NoDhsBPk interp' S0 (gClean g) oClean.keys.rk := by
    rw [oClean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2))
      (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 1)))
    refine noDhsBPk_kdf hReal mPqPrk
      (noDhsBPk_concat mPqLbl (mLb 1) (ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g, hlb1]; exact hl_pq1))) ?_
    rw [hpqPrk_g, gamma_concat, hpqLbl_g, hlb1, cert_keysRk]; exact ne18.keysRk
  have mKeysCk : NoDhsBPk interp' S0 (gClean g) oClean.keys.ck := by
    rw [oClean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2))
      (DY.Concat.concat oCleanPure.keys.rk (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 2))))
    refine noDhsBPk_kdf hReal mPqPrk
      (noDhsBPk_concat (oClean_eq_pure ▸ mKeysRk)
        (noDhsBPk_concat mPqLbl (mLb 2) (ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g, hlb2]; exact hl_pq2)))
        (ne_dhsBPk_of_len_ne32 (by
          rw [← oClean_eq_pure, gn.keysRk, gamma_concat, hpqLbl_g, hlb2]
          simp [List.length_append]; omega))) ?_
    rw [hpqPrk_g, gamma_concat, gamma_concat, ← oClean_eq_pure, gn.keysRk, hpqLbl_g, hlb2, cert_keysCk]
    exact ne18.keysCk
  have mKeysPqr : NoDhsBPk interp' S0 (gClean g) oClean.keys.pqr := by
    rw [oClean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac DY.Libsignal.PQXDH.zeroSalt (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2))
      (DY.Concat.concat oCleanPure.keys.ck (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 3))))
    refine noDhsBPk_kdf hReal mPqPrk
      (noDhsBPk_concat (oClean_eq_pure ▸ mKeysCk)
        (noDhsBPk_concat mPqLbl (mLb 3) (ne_dhsBPk_of_len_ne32 (by rw [hpqLbl_g, hlb3]; exact hl_pq3)))
        (ne_dhsBPk_of_len_ne32 (by
          rw [← oClean_eq_pure, gn.keysCk, gamma_concat, hpqLbl_g, hlb3]
          simp [List.length_append]; omega))) ?_
    rw [hpqPrk_g, gamma_concat, gamma_concat, ← oClean_eq_pure, gn.keysCk, hpqLbl_g, hlb3, cert_keysPqr]
    exact ne18.keysPqr
  have mSerA : NoDhsBPk interp' S0 (gClean g) stA0Clean.myIk := by
    rw [stA0Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.Concat.concat (litByte 5) (dhPk ikASkClean))
    exact noDhsBPk_concat (mLb 5) mPkA
      (ne_dhsBPk_of_len_ne32 (by rw [hlb5, gn.ikAPk, List.length_append, List.length_singleton]; omega))
  have mSerB : NoDhsBPk interp' S0 (gClean g) stA0Clean.peerIk := by
    rw [stA0Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.Concat.concat (litByte 5) (dhPk ikBSkClean))
    exact noDhsBPk_concat (mLb 5) mPkB
      (ne_dhsBPk_of_len_ne32 (by rw [hlb5, gn.ikBPk, List.length_append, List.length_singleton]; omega))
  have hstA0Prk_g : gamma interp' S0 (gClean g)
      (hmac oCleanPure.keys.rk (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32))) = lit_stA0Prk := by
    rw [gamma_hmac_real S0 (gClean g) hReal, ← oClean_eq_pure, gn.keysRk, gn.dhInit, cert_stA0Prk]
  have mStA0Prk : NoDhsBPk interp' S0 (gClean g)
      (hmac oCleanPure.keys.rk (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32))) := by
    unfold hmac
    refine noDhsBPk_kdf hReal (oClean_eq_pure ▸ mKeysRk) mDhInit ?_
    rw [← oClean_eq_pure, gn.keysRk, gn.dhInit, cert_stA0Prk]; exact ne18.stA0Prk
  have mStA0Rk : NoDhsBPk interp' S0 (gClean g) stA0Clean.rk := by
    rw [stA0Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac oCleanPure.keys.rk (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32)))
      (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
    refine noDhsBPk_kdf hReal mStA0Prk
      (noDhsBPk_concat mWrLbl (mLb 1) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb1]; exact hl_wr1))) ?_
    rw [hstA0Prk_g, gamma_concat, hwrLbl_g, hlb1, cert_stA0Rk]; exact ne18.stA0Rk
  have mStA0Cks : NoDhsBPk interp' S0 (gClean g) stA0Clean.cks := by
    rw [stA0Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac oCleanPure.keys.rk (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 24 32)))
      (DY.Concat.concat stA0CleanPure.rk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2))))
    refine noDhsBPk_kdf hReal mStA0Prk
      (noDhsBPk_concat (stA0Clean_eq_pure ▸ mStA0Rk)
        (noDhsBPk_concat mWrLbl (mLb 2) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb2]; exact hl_wr2)))
        (ne_dhsBPk_of_len_ne32 (by
          rw [← stA0Clean_eq_pure, gn.stA0Rk, gamma_concat, hwrLbl_g, hlb2]
          simp [List.length_append]; omega))) ?_
    rw [hstA0Prk_g, gamma_concat, gamma_concat, ← stA0Clean_eq_pure, gn.stA0Rk, hwrLbl_g, hlb2, cert_stA0Cks]
    exact ne18.stA0Cks
  have mStA0Sid : NoDhsBPk interp' S0 (gClean g) stA0Clean.sid := by
    rw [stA0Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.Concat.concat (dhPk (randTerm 24 32)) oCleanPure.keys.rk)
    exact noDhsBPk_concat mPk24 (oClean_eq_pure ▸ mKeysRk)
      (ne_dhsBPk_of_len_ne32 (by rw [gn.dhsAPk, ← oClean_eq_pure, gn.keysRk, List.length_append]; omega))
  have mSpqrA0 : NoDhsBPk interp' S0 (gClean g) stA0Clean.spqr := by
    rw [stA0Clean_eq_pure]; exact noDhsBPk_spqrInit (oClean_eq_pure ▸ mKeysPqr) noDhsBPk_spqrA2B_local
  have mSpqrA1 : NoDhsBPk interp' S0 (gClean g) (spqrA1Clean 64) :=
    noDhsBPk_spqrSendState mSpqrA0 m32
  have mSalt1 : NoDhsBPk interp' S0 (gClean g) (salt1Clean 64) :=
    noDhsBPk_spqrSend_key mSpqrA0 m32
  have mPqm1 : NoDhsBPk interp' S0 (gClean g) (pqm1Clean 64) :=
    noDhsBPk_spqrSendMsg mSpqrA0 m32
  have mSpqrA2 : NoDhsBPk interp' S0 (gClean g) (spqrA2Clean 64 64) :=
    noDhsBPk_spqrSendState mSpqrA1 m39
  have mSalt2 : NoDhsBPk interp' S0 (gClean g) (salt2Clean 64 64) :=
    noDhsBPk_spqrSend_key mSpqrA1 m39
  have mPqm2 : NoDhsBPk interp' S0 (gClean g) (pqm2Clean 64 64) :=
    noDhsBPk_spqrSendMsg mSpqrA1 m39
  have mSeed1 : NoDhsBPk interp' S0 (gClean g) (kdfCk stA0Clean.cks).2 := by
    unfold kdfCk hmac; dsimp only
    exact noDhsBPk_kdf hReal mStA0Cks (mLb 1) (by rw [gn.stA0Cks, hlb1, cert_seed1]; exact ne18.seed1)
  have mStA1Cks : NoDhsBPk interp' S0 (gClean g) (stA1Clean 64).cks := by
    rw [stA1Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract stA0CleanPure.cks (litByte 2))
    exact noDhsBPk_kdf hReal (stA0Clean_eq_pure ▸ mStA0Cks) (mLb 2)
      (by rw [← stA0Clean_eq_pure, gn.stA0Cks, hlb2, cert_stA1Cks]; exact ne18.stA1Cks)
  have mSeed2 : NoDhsBPk interp' S0 (gClean g) (kdfCk (stA1Clean 64).cks).2 := by
    unfold kdfCk hmac; dsimp only
    exact noDhsBPk_kdf hReal mStA1Cks (mLb 1) (by rw [gn.stA1Cks, hlb1, cert_seed2]; exact ne18.seed2)
  have mStA2Cks : NoDhsBPk interp' S0 (gClean g) (stA2Clean 64 64).cks := by
    rw [stA2Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract stA1CleanPure.cks (litByte 2))
    exact noDhsBPk_kdf hReal (stA1Clean_eq_pure ▸ mStA1Cks) (mLb 2)
      (by rw [← stA1Clean_eq_pure, gn.stA1Cks, hlb2, cert_stA2Cks]; exact ne18.stA2Cks)
  have hstBPrk_g : gamma interp' S0 (gClean g)
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean)) = lit_stBPrk := by
    rw [gamma_hmac_real S0 (gClean g) hReal, ← stA0Clean_eq_pure, gn.stA0Rk, gn.dhBob, cert_stBPrk]
  have mStBPrk : NoDhsBPk interp' S0 (gClean g)
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean)) := by
    unfold hmac
    refine noDhsBPk_kdf hReal (stA0Clean_eq_pure ▸ mStA0Rk) mDhBob ?_
    rw [← stA0Clean_eq_pure, gn.stA0Rk, gn.dhBob, cert_stBPrk]; exact ne18.stBPrk
  have mRkB3 : NoDhsBPk interp' S0 (gClean g) rkB3Clean := by
    rw [rkB3Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean))
      (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
    refine noDhsBPk_kdf hReal mStBPrk
      (noDhsBPk_concat mWrLbl (mLb 1) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb1]; exact hl_wr1))) ?_
    rw [hstBPrk_g, gamma_concat, hwrLbl_g, hlb1, cert_rkB3]; exact ne18.rkB3
  have mCksB3 : NoDhsBPk interp' S0 (gClean g) cksB3Clean := by
    rw [cksB3Clean_eq_pure]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) dhsBClean))
      (DY.Concat.concat rkB3CleanPure (DY.Concat.concat (lit "WhisperRatchet") (litByte 2))))
    refine noDhsBPk_kdf hReal mStBPrk
      (noDhsBPk_concat (rkB3Clean_eq_pure ▸ mRkB3)
        (noDhsBPk_concat mWrLbl (mLb 2) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb2]; exact hl_wr2)))
        (ne_dhsBPk_of_len_ne32 (by
          rw [← rkB3Clean_eq_pure, gn.rkB3, gamma_concat, hwrLbl_g, hlb2]
          simp [List.length_append]; omega))) ?_
    rw [hstBPrk_g, gamma_concat, gamma_concat, ← rkB3Clean_eq_pure, gn.rkB3, hwrLbl_g, hlb2, cert_cksB3]
    exact ne18.cksB3
  have mSpqrB3 : NoDhsBPk interp' S0 (gClean g) (spqrB3Clean 64 64) := by
    rw [spqrB3Clean_eq_pure]
    exact noDhsBPk_spqrRecvState
      (noDhsBPk_spqrInit (oClean_eq_pure ▸ mKeysPqr) noDhsBPk_spqrB2A_local)
      (pqm2Clean_eq_pure ▸ mPqm2)
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
  have hrk1_eq : (msg1Clean 64).ratchetKey = dhPk (randTerm 24 32) := by
    rw [msg1Clean_eq_pure]; rfl
  have hselfPrk_g : gamma interp' S0 (gClean g)
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32))) =
      lit_selfAPrk := by
    rw [gamma_hmac_real S0 (gClean g) hReal, ← stA0Clean_eq_pure, gn.stA0Rk, gn.dhSelfA, cert_selfAPrk]
  have mSelfPrk : NoDhsBPk interp' S0 (gClean g)
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32))) := by
    unfold hmac
    refine noDhsBPk_kdf hReal (stA0Clean_eq_pure ▸ mStA0Rk) mDhSelfA ?_
    rw [← stA0Clean_eq_pure, gn.stA0Rk, gn.dhSelfA, cert_selfAPrk]; exact ne18.selfAPrk
  have mSelfARk : NoDhsBPk interp' S0 (gClean g)
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 := by
    rw [stA0Clean_eq_pure, hrk1_eq]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32)))
      (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
    refine noDhsBPk_kdf hReal mSelfPrk
      (noDhsBPk_concat mWrLbl (mLb 1) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb1]; exact hl_wr1))) ?_
    rw [hselfPrk_g, gamma_concat, hwrLbl_g, hlb1, cert_selfARk]; exact ne18.selfARk
  have mSelfACkr : NoDhsBPk interp' S0 (gClean g)
      (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 := by
    have hselfARk_pure : (createChain stA0CleanPure.rk (dhPk (randTerm 24 32)) (randTerm 24 32)).1 =
        (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 := by
      rw [stA0Clean_eq_pure, hrk1_eq]; rfl
    rw [stA0Clean_eq_pure, hrk1_eq]
    change NoDhsBPk interp' S0 (gClean g) (DY.KdfExtract.kdfExtract
      (hmac stA0CleanPure.rk (DY.Libsignal.PQXDH.agree (dhPk (randTerm 24 32)) (randTerm 24 32)))
      (DY.Concat.concat (createChain stA0CleanPure.rk (dhPk (randTerm 24 32)) (randTerm 24 32)).1
        (DY.Concat.concat (lit "WhisperRatchet") (litByte 2))))
    refine noDhsBPk_kdf hReal mSelfPrk
      (noDhsBPk_concat (hselfARk_pure.symm ▸ mSelfARk)
        (noDhsBPk_concat mWrLbl (mLb 2) (ne_dhsBPk_of_len_ne32 (by rw [hwrLbl_g, hlb2]; exact hl_wr2)))
        (ne_dhsBPk_of_len_ne32 (by
          rw [hselfARk_pure, gn.selfARk, gamma_concat, hwrLbl_g, hlb2]
          simp [List.length_append]; omega))) ?_
    rw [hselfPrk_g, gamma_concat, gamma_concat, hselfARk_pure, gn.selfARk, hwrLbl_g, hlb2, cert_selfACkr]
    exact ne18.selfACkr
  have mSelfASeed : NoDhsBPk interp' S0 (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 := by
    unfold kdfCk hmac; dsimp only
    exact noDhsBPk_kdf hReal mSelfACkr (mLb 1)
      (by rw [gn.selfACkr, hlb1, cert_selfASeed]; exact ne18.selfASeed)
  have mSelfACk1 : NoDhsBPk interp' S0 (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 := by
    unfold kdfCk hmac; dsimp only
    exact noDhsBPk_kdf hReal mSelfACkr (mLb 2)
      (by rw [gn.selfACkr, hlb2, cert_selfACk1]; exact ne18.selfACk1)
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
  have hserA_g : gamma interp' S0 (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans dag28_eq_serA
  have hserB_g : gamma interp' S0 (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans dag31_eq_serB
  have htg36_ck_g : gamma interp' S0 (gClean g) (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).cipherKey = lit_tg36_ck := by
    unfold trMsgKeys hkdfBlock1; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, gamma_hmac_real S0 (gClean g) hReal, gamma_concat,
        hb.salt1.1, gn.seed1, hwmk, hlb1, cert_tg36_prk, cert_tg36_ck]
  have htg36_iv_g : gamma interp' S0 (gClean g) (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).iv = lit_tg36_iv := by
    unfold trMsgKeys hkdfBlock3 hkdfBlock2 hkdfBlock1; dsimp only
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hb.salt1.1, gn.seed1, hwmk,
      hlb1, hlb2, hlb3, cert_tg36_prk, cert_tg36_ck, cert_tg36_mk, cert_tg36_iv]
  have htg45_ck_g : gamma interp' S0 (gClean g) (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).cipherKey = lit_tg45_ck := by
    unfold trMsgKeys hkdfBlock1; dsimp only
    rw [gamma_hmac_real S0 (gClean g) hReal, gamma_hmac_real S0 (gClean g) hReal, gamma_concat,
        hb.salt2.1, gn.seed2, hwmk, hlb1, cert_tg45_prk, cert_tg45_ck]
  have htg45_iv_g : gamma interp' S0 (gClean g) (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).iv = lit_tg45_iv := by
    unfold trMsgKeys hkdfBlock3 hkdfBlock2 hkdfBlock1; dsimp only
    simp only [gamma_hmac_real S0 (gClean g) hReal, gamma_concat, hb.salt2.1, gn.seed2, hwmk,
      hlb1, hlb2, hlb3, cert_tg45_prk, cert_tg45_ck, cert_tg45_mk, cert_tg45_iv]
  have hmk1_k := noDhsBPk_trMsgKeys hReal (base := 36) (macBase := 41)
    (bsA := [0x05#8] ++ lit_ikAPk) (bsB := [0x05#8] ++ lit_ikBPk) (bsW := dagBytes 106)
    (fmac := lit_tg36_fmac) (by decide)
    hb.salt1.1 ms.mSalt1 gn.seed1 ms.mSeed1 cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv
    tg36_sub_cleanMaster
  have hmk2_k := noDhsBPk_trMsgKeys hReal (base := 45) (macBase := 50)
    (bsA := [0x05#8] ++ lit_ikAPk) (bsB := [0x05#8] ++ lit_ikBPk) (bsW := dagBytes 121)
    (fmac := lit_tg45_fmac) (by decide)
    hb.salt2.1 ms.mSalt2 gn.seed2 ms.mSeed2 cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv
    tg45_sub_cleanMaster
  have mCt1 : NoDhsBPk interp' S0 (gClean g) (msg1Clean 64).ciphertext := by
    have hct1_eq : (msg1Clean 64).ciphertext =
        DY.SymEnc.symEnc (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).cipherKey
          (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).iv (randTerm 31 32) := by
      rw [msg1Clean_eq_pure, salt1Clean_eq_pure, stA0Clean_eq_pure]; rfl
    rw [hct1_eq]
    refine noDhsBPk_symEnc hReal (by rw [htg36_ck_g]; exact hl_tg36_ck)
      (by rw [htg36_iv_g, hl_tg36_iv]; omega) hmk1_k.1 hmk1_k.2.2 ms.m31 ?_
    rw [← hct1_eq, hb.ct1.1]; exact hl105
  have mWire1 : NoDhsBPk interp' S0 (gClean g) (msg1Clean 64).wire := by
    have hw1_eq : (msg1Clean 64).wire =
        DY.TrWire.trWireMsg messageVersion (dhPk (randTerm 24 32)) 0 0
          (msg1Clean 64).ciphertext (pqm1Clean 64) DY.TrWire.canonicalVariation := by
      rw [msg1Clean_eq_pure, pqm1Clean_eq_pure]; rfl
    rw [hw1_eq]
    refine noDhsBPk_trWireMsg _ _ _ _ _ _ _ ms.mPk24 mCt1 ms.mPqm1 ?_
    rw [← hw1_eq, hb.wire1.1]; exact hl106
  have mMac1 : NoDhsBPk interp' S0 (gClean g) (msg1Clean 64).mac := by
    have hmac1_eq : (msg1Clean 64).mac =
        computeMac (trMsgKeys (salt1Clean 64) (kdfCk stA0Clean.cks).2).macKey
          stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire := by
      rw [msg1Clean_eq_pure, salt1Clean_eq_pure, stA0Clean_eq_pure]; rfl
    rw [hmac1_eq]
    exact (noDhsBPk_trialGroup hReal (base := 36) (macBase := 41) (by decide) (by decide)
      hb.salt1.1 ms.mSalt1 gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB hb.wire1.1 mWire1
      cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac
      tg36_sub_cleanMaster).2.2.2
  have mM1 : NoDhsBPk interp' S0 (gClean g) (m1Clean 64) := by
    have hm1_eq : m1Clean 64 = DY.Concat.concat (msg1Clean 64).wire (msg1Clean 64).mac := by
      rw [m1Clean_eq_pure, msg1Clean_eq_pure]; rfl
    rw [hm1_eq]
    refine noDhsBPk_concat mWire1 mMac1 (ne_dhsBPk_of_len_ne32 ?_)
    rw [← gamma_concat, ← hm1_eq, hb.m1.1]; exact hl110
  have mCt2 : NoDhsBPk interp' S0 (gClean g) (msg2Clean 64 64).ciphertext := by
    have hct2_eq : (msg2Clean 64 64).ciphertext =
        DY.SymEnc.symEnc (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).cipherKey
          (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).iv (randTerm 38 32) := by
      rw [msg2Clean_eq_pure, salt2Clean_eq_pure, stA1Clean_eq_pure]; rfl
    rw [hct2_eq]
    refine noDhsBPk_symEnc hReal (by rw [htg45_ck_g]; exact hl_tg45_ck)
      (by rw [htg45_iv_g, hl_tg45_iv]; omega) hmk2_k.1 hmk2_k.2.2 ms.m38 ?_
    rw [← hct2_eq, hb.ct2.1]; exact hl120
  have mWire2 : NoDhsBPk interp' S0 (gClean g) (msg2Clean 64 64).wire := by
    have hw2_eq : (msg2Clean 64 64).wire =
        DY.TrWire.trWireMsg messageVersion (dhPk (randTerm 24 32)) 1 0
          (msg2Clean 64 64).ciphertext (pqm2Clean 64 64) DY.TrWire.canonicalVariation := by
      rw [msg2Clean_eq_pure, pqm2Clean_eq_pure]; rfl
    rw [hw2_eq]
    refine noDhsBPk_trWireMsg _ _ _ _ _ _ _ ms.mPk24 mCt2 ms.mPqm2 ?_
    rw [← hw2_eq, hb.wire2.1]; exact hl121
  have mMac2 : NoDhsBPk interp' S0 (gClean g) (msg2Clean 64 64).mac := by
    have hmac2_eq : (msg2Clean 64 64).mac =
        computeMac (trMsgKeys (salt2Clean 64 64) (kdfCk (stA1Clean 64).cks).2).macKey
          stA0Clean.myIk stA0Clean.peerIk (msg2Clean 64 64).wire := by
      rw [msg2Clean_eq_pure, salt2Clean_eq_pure, stA1Clean_eq_pure, stA0Clean_eq_pure]; rfl
    rw [hmac2_eq]
    exact (noDhsBPk_trialGroup hReal (base := 45) (macBase := 50) (by decide) (by decide)
      hb.salt2.1 ms.mSalt2 gn.seed2 ms.mSeed2 hserA_g ms.mSerA hserB_g ms.mSerB hb.wire2.1 mWire2
      cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv cert_tg45_fmac
      tg45_sub_cleanMaster).2.2.2
  have mM2 : NoDhsBPk interp' S0 (gClean g) (m2Clean 64 64) := by
    have hm2_eq : m2Clean 64 64 = DY.Concat.concat (msg2Clean 64 64).wire (msg2Clean 64 64).mac := by
      rw [m2Clean_eq_pure, msg2Clean_eq_pure]; rfl
    rw [hm2_eq]
    refine noDhsBPk_concat mWire2 mMac2 (ne_dhsBPk_of_len_ne32 ?_)
    rw [← gamma_concat, ← hm2_eq, hb.m2.1]; exact hl125
  have mStA0 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA0Clean_eq_pure]
    refine noDhsBPk_localTR _
      (cLast := { ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 })
      rfl (by decide) (Or.inl rfl) (Or.inr rfl)
      (fun c hc => by simp only [stA0CleanPure, List.mem_singleton] at hc; subst hc; decide) ?_
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
    · exact stA0Clean_eq_pure ▸ ms.mSerA
    · exact stA0Clean_eq_pure ▸ ms.mSerB
    · exact stA0Clean_eq_pure ▸ ms.mStA0Rk
    · exact ms.m24
    · exact stA0Clean_eq_pure ▸ ms.mStA0Cks
    · exact stA0Clean_eq_pure ▸ ms.mStA0Sid
    · exact stA0Clean_eq_pure ▸ ms.mSpqrA0
    · simp only [stA0CleanPure, List.mem_singleton] at hc; subst hc
      rcases hcm with rfl | rfl
      · exact ms.mPkS
      · exact oClean_eq_pure ▸ ms.mKeysCk
  have mStA1 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA1Clean 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA1Clean_eq_pure]
    refine noDhsBPk_localTR _
      (cLast := { ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 })
      rfl (by decide) (Or.inl rfl) (Or.inr rfl)
      (fun c hc => by simp only [stA1CleanPure, localEncState, stA0CleanPure, List.mem_singleton] at hc; subst hc; decide) ?_
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.myIk; exact stA0Clean_eq_pure ▸ ms.mSerA
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.peerIk; exact stA0Clean_eq_pure ▸ ms.mSerB
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.rk; exact stA0Clean_eq_pure ▸ ms.mStA0Rk
    · exact ms.m24
    · exact stA1Clean_eq_pure ▸ ms.mStA1Cks
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.sid; exact stA0Clean_eq_pure ▸ ms.mStA0Sid
    · change NoDhsBPk interp' S0 (gClean g) spqrA1CleanPure; exact spqrA1Clean_eq_pure ▸ ms.mSpqrA1
    · simp only [stA1CleanPure, localEncState, stA0CleanPure, List.mem_singleton] at hc; subst hc
      rcases hcm with rfl | rfl
      · exact ms.mPkS
      · exact oClean_eq_pure ▸ ms.mKeysCk
  have mStA2 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"alice", stA2Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stA2Clean_eq_pure]
    refine noDhsBPk_localTR _
      (cLast := { ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 })
      rfl (by decide) (Or.inl rfl) (Or.inr rfl)
      (fun c hc => by simp only [stA2CleanPure, stA1CleanPure, localEncState, stA0CleanPure, List.mem_singleton] at hc; subst hc; decide) ?_
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.myIk; exact stA0Clean_eq_pure ▸ ms.mSerA
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.peerIk; exact stA0Clean_eq_pure ▸ ms.mSerB
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.rk; exact stA0Clean_eq_pure ▸ ms.mStA0Rk
    · exact ms.m24
    · exact stA2Clean_eq_pure ▸ ms.mStA2Cks
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.sid; exact stA0Clean_eq_pure ▸ ms.mStA0Sid
    · change NoDhsBPk interp' S0 (gClean g) spqrA2CleanPure; exact spqrA2Clean_eq_pure ▸ ms.mSpqrA2
    · simp only [stA2CleanPure, stA1CleanPure, localEncState, stA0CleanPure, List.mem_singleton] at hc; subst hc
      rcases hcm with rfl | rfl
      · exact ms.mPkS
      · exact oClean_eq_pure ▸ ms.mKeysCk
  have mStB3 : NoDhsBPk interp' S0 (gClean g)
      (DY.Comparse.serialize (⟨"bob", stB3Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    rw [stB3Clean_eq_pure]
    refine noDhsBPk_localTR _ (cLast := recvChainB3CleanPure) rfl (by decide) (Or.inr rfl) (Or.inl rfl)
      (fun c hc => by simp only [stB3CleanPure, recvChainB3CleanPure, List.mem_singleton] at hc; subst hc; decide) ?_
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.peerIk; exact stA0Clean_eq_pure ▸ ms.mSerB
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.myIk; exact stA0Clean_eq_pure ▸ ms.mSerA
    · change NoDhsBPk interp' S0 (gClean g) rkB3CleanPure; exact rkB3Clean_eq_pure ▸ ms.mRkB3
    · exact ms.m45
    · change NoDhsBPk interp' S0 (gClean g) cksB3CleanPure; exact cksB3Clean_eq_pure ▸ ms.mCksB3
    · change NoDhsBPk interp' S0 (gClean g) stA0CleanPure.sid; exact stA0Clean_eq_pure ▸ ms.mStA0Sid
    · change NoDhsBPk interp' S0 (gClean g) spqrB3CleanPure; exact spqrB3Clean_eq_pure ▸ ms.mSpqrB3
    · simp only [stB3CleanPure, recvChainB3CleanPure, List.mem_singleton] at hc; subst hc
      rcases hcm with rfl | rfl
      · exact ms.mPk24
      · exact stA2Clean_eq_pure ▸ ms.mStA2Cks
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
        rcases whisperTrials_c1_cases_local hp hspk_ne_dhs_γ ctx hctx with
          ⟨hpIk, hmIk, hex1 | hex2, hseed_eq⟩ | ⟨hex_eq, _, hseed_eq⟩ | ⟨hpIk, hmIk, hex_eq, hseed_eq⟩
        · refine noDhsBPk_trialTerms ?_ mm.mCt1 ?_ t ht_ctx
          · intro u hu; rw [hex1] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact ms.mSelfARk
            · exact ms.mSelfACkr
            · exact ms.mSelfACk1
          · intro seed hs salt hsalt
            rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
            rcases hsalt with rfl | rfl | rfl
            · exact noDhsBPk_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
                hb.zero32.1 ms.mZero gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv
                cert_tg72_fmac tg72_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
                hb.salt1.1 ms.mSalt1 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv
                cert_tg78_fmac tg78_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
                hb.salt2.1 ms.mSalt2 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv
                cert_tg84_fmac tg84_sub_cleanMaster
        · refine noDhsBPk_trialTerms ?_ mm.mCt1 ?_ t ht_ctx
          · intro u hu; rw [hex2] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact ms.mSelfACkr
            · exact ms.mSelfACk1
          · intro seed hs salt hsalt
            rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
            rcases hsalt with rfl | rfl | rfl
            · exact noDhsBPk_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
                hb.zero32.1 ms.mZero gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv
                cert_tg72_fmac tg72_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
                hb.salt1.1 ms.mSalt1 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv
                cert_tg78_fmac tg78_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
                hb.salt2.1 ms.mSalt2 gn.selfASeed ms.mSelfASeed hserB_g ms.mSerB hserA_g ms.mSerA
                hb.wire1.1 mm.mWire1 cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv
                cert_tg84_fmac tg84_sub_cleanMaster
        · refine noDhsBPk_trialTerms ?_ mm.mCt1 ?_ t ht_ctx
          · intro u hu; rw [hex_eq, List.mem_singleton] at hu; subst hu; exact ms.mStA2Cks
          · intro _ hs; rw [hseed_eq] at hs; cases hs
        · refine noDhsBPk_trialTerms ?_ mm.mCt1 ?_ t ht_ctx
          · intro u hu; rw [hex_eq] at hu; cases hu
          · intro seed hs salt hsalt
            rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
            rcases hsalt with rfl | rfl | rfl
            · exact noDhsBPk_trialGroup hReal (base := 90) (macBase := 94) (by decide) (by decide)
                hb.zero32.1 ms.mZero gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
                hb.wire1.1 mm.mWire1 cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv
                cert_tg90_fmac tg90_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 36) (macBase := 41) (by decide) (by decide)
                hb.salt1.1 ms.mSalt1 gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
                hb.wire1.1 mm.mWire1 cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv
                cert_tg36_fmac tg36_sub_cleanMaster
            · exact noDhsBPk_trialGroup hReal (base := 96) (macBase := 100) (by decide) (by decide)
                hb.salt2.1 ms.mSalt2 gn.seed1 ms.mSeed1 hserA_g ms.mSerA hserB_g ms.mSerB
                hb.wire1.1 mm.mWire1 cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv
                cert_tg96_fmac tg96_sub_cleanMaster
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
      rcases whisperTrials_c1_cases_local hp hspk_ne_dhs_γ ctx hctx with
        ⟨hpIk, hmIk, hex1 | hex2, hseed_eq⟩ | ⟨hex_eq, _, hseed_eq⟩ | ⟨hpIk, hmIk, hex_eq, hseed_eq⟩
      · refine safeMemoBytes_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hex1] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact safeMemoReal_to_bytes hb.selfARk.2
          · exact safeMemoReal_to_bytes hb.selfACkr.2
          · exact safeMemoReal_to_bytes hb.selfACk1.2
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeMemoBytes_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
              hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
              hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
              hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
      · refine safeMemoBytes_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hex2] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact safeMemoReal_to_bytes hb.selfACkr.2
          · exact safeMemoReal_to_bytes hb.selfACk1.2
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeMemoBytes_trialGroup hReal (base := 72) (macBase := 76) (by decide) (by decide)
              hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 78) (macBase := 82) (by decide) (by decide)
              hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 84) (macBase := 88) (by decide) (by decide)
              hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2)
              gn.selfASeed (safeMemoReal_to_bytes hb.selfASeed.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
      · refine safeMemoBytes_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hex_eq, List.mem_singleton] at hu; subst hu
          exact safeMemoReal_to_bytes hb.stA2Cks.2
        · intro _ hs; rw [hseed_eq] at hs; cases hs
      · refine safeMemoBytes_trialTerms ?_ (safeMemoReal_to_bytes hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hex_eq] at hu; cases hu
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs; subst hs; rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeMemoBytes_trialGroup hReal (base := 90) (macBase := 94) (by decide) (by decide)
              hb.zero32.1 (safeMemoReal_to_bytes hb.zero32.2)
              gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv cert_tg90_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 36) (macBase := 41) (by decide) (by decide)
              hb.salt1.1 (safeMemoReal_to_bytes hb.salt1.2)
              gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
          · exact safeMemoBytes_trialGroup hReal (base := 96) (macBase := 100) (by decide) (by decide)
              hb.salt2.1 (safeMemoReal_to_bytes hb.salt2.2)
              gn.seed1 (safeMemoReal_to_bytes hb.seed1.2)
              hserA_g (safeMemoReal_to_bytes hb.serIkA.2)
              hserB_g (safeMemoReal_to_bytes hb.serIkB.2)
              hb.wire1.1 (safeMemoReal_to_bytes hb.wire1.2)
              cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv cert_tg96_fmac
              (fun c hc => by unfold cleanMasterCsLit; simp only [List.mem_append]; tauto)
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
