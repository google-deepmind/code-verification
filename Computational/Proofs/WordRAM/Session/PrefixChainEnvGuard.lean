/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness -- proof-setup: allow-public-import holesP appears in public Regime A/B witness statements
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub -- proof-setup: allow-public-import CompiledHaltedPrefixWordsForNative, SessLeafMPrimBoundB, PrefixSessMPrimRAMWithinSlack, SessionPrefixChainInLeafClassesSlack, sessMPrimLeafPredsEqOn appear in public #67 closer signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChainTight -- proof-setup: allow-public-import dynSessionRAMFamilyTight, dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight, dynFig8XS, dynSessionMapsAt, SessMixMapsPurePreds appear in public #67 closer signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, sessAllPrimCap appear in public #67 closer signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget and SessRedsStaticCapsAt appear in public budget-parametric #67 closers
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, and SessRedsRelocCapsAt appear in public policy-parametric #67 closers
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessBankedChain
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim
import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard
import Computational.Proofs.WordRAM.Session.TightAdviceCoinTight

/-!
# Unconditional `#67 COMP-SESS-1` Prefix-Chain Guard Assembler (`PrefixChainEnvGuard`)

**Not trusted.** Completes the `0`-hypothesis `#67 COMP-SESS-1` prefix-to-Session `8`-hop banked
chain assembly over `MPrimGA ℓ Pt` (combining `PrefixChainEnvGuardCore` + `PrefixChainEnvGuardShim`
with `BankedSessionChain`, `BankedSessionChainTight`, `DynSessionLinkClosed`, and
`HaltedPrefixPrologueSub`), with **zero** open guard hypotheses, **zero** `Fits w c_pref` cap, and
**zero** `n ≤ ramWireMax` cap:

1. **Prefix-Query Preservation, Hybrid Ambient Semantics, & Leaf-Coupling Closers (`§1`)**:
   * `hybStep1_prefixQB`, `hybStep2Shared_prefixQB`, `hybCoin1_prefixQB`, `hybCoin2_prefixQB`:
     each chain transducer stage emits only `.inr spq` (zero `.inl ⟨mpq⟩` prefix queries), preserving
     the Stage-2 prefix query bound `q_sub` with `0` added queries across all `8` hops.
   * `isQueryBoundP_cls0_of_pref_and_chain_{adv,coin}`: combines the exact prefix query cap
     `c_exec + q` (from `hybProl_prefixQueries_le_{adv,coin}`, independent of `c_pref`!) with the
     chain-only `AmbPrimWords` query cap `c_acc` (or `c_acc + c_map`) into Class-0 query cap
     `(c_exec + q) + c_acc` — which both fits `Fits w` unconditionally and satisfies
     `(c_exec + q) + c_acc ≤ c_pref + sessionPrimCap ℓ qep qInst`.
   * `hyb_mprimOracleLeaf_close` & `hyb_mprimCoinLeaf_close`: discharge `sessMPrimLeafPredsEqOn`
     directly from `hybGuardClose{AdvSub,Coin1,Coin2}` via `SessPrimCapDeadBranch` dead-branch
     transport (`mprimAllCapBudget ℓ`) + `simMPrim{Adv,Coin}_hybToMPrim*` + `hybProl_sim_*_eq_l3` +
     `stage1Ctx_joint_oa_ram`.
2. **Fixed-`HybS0` `8`-Hop Hybrid Chain Engine (`§2`)**:
   * `HybChainEnv`, `HybChainNodeHonest`, `HybChainNode`, `hybChainBase`, `hybChainRefuse`,
     `hybChainStep1`, `hybChainStep2`, `hybChainCloseAdv`, `hybChainCloseCoin1`,
     `hybChainCloseCoin2`: instantiates every `1`- to `8`-hop Session reduction over
     `HybS0 w ℓ Pt`, discharging `HybCompGuardBudget` and `hybGuardClose*` inside
     `(sessionTimeH ℓ qep qInst T_ki n, sessionDescH sessionAdviceBudget D_B, c_pref + sessionPrimCap ℓ qep qInst)`
     using `580 * c_exec + 18 * c_exec = 598 * c_exec ≤ 600 * c_exec` inside `T_ki`.
3. **Full `35`-Leaf `sessMixMapsPurePreds_hyb` Assembly (`§3`)**:
   * Closes all `11` fields (`35` leaves) of `SessMixMapsPurePreds` directly into
     `sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H`.
4. **Public `#67 COMP-SESS-1` Closers & Closed `0`-Binder `X25519Pt` Witnesses (`§4`)**:
   * `sessMixMapsPurePreds_of_prefixSlack_phaseSpecs`
   * `sessionPrefixChainSlack_of_phaseSpecs` & `sessionPrefixChainSlack_of_phaseSpecs_zero`
   * `hSessFamSlack_of_phaseSpecs` & `hSessFamSlack_of_phaseSpecs_zero`
   * `sessLeafMPrimBoundB_of_words_and_phaseSpecs` & `sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero`
   * `prefixChainEnvGuard_witness_regimeA` (`w = 64, n = 2 ^ 20, qep = 4, q = 4, ℓ = 1024`) and
     `prefixChainEnvGuard_witness_regimeB` (`w = 192, n = 2 ^ 130 > ramWireMax, qep = 64, q = 64,
     ℓ = 999999`, NO `n ≤ ramWireMax`), both `0`-binder real-hook `X25519Pt` witnesses.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (prependIdsSlot)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes SessAdv fsRatchetCostBudgetN prefixAdvAvg prefixPrfAvg
  prefixPrgAvg ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN
  spkLeakRedUBudgetN spkSwapHybridCount stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (CkaGA MPrimGA ModelPrimBundle MultiSlotWireGA PrngGA PtPrfGA
  SaltPrfGA SessGA SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin SessionGroupAndKemOK
  ckaAnsBudget cliSessPrimsA fsQA fsRatchetCostBudgetA mprimAnsBudget multiSlotWireAnsBudget
  prngAnsBudget ptPrfAnsBudget ratchetCostBudgetA ratchetFsAdapterBudgetA saltPrfAnsBudget
  sessPrimAnsBudget sessionAdviceBudget sessionAnsSlack sessionCostSum sessionDescH
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH simMPrimAdv
  simMPrimCoin spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx PrngG PtPrfG SaltPrfG
  SessG SessPrimArgs SessionRAMFamily SessionRAMReds SlotG advWire advWire2 coinWire
  coinWire2 fsQ gameOf runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (FsAdv)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMCfg
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalRAMPhase linkOverhead natFieldBits
  packBits ramInstrBits ramLinkFactor ramProgramBits ramWireMax restrictAnsAt specAnsAt stepFuel
  unpackWords wordsFor)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (sessPrimImpl sessPrimSpec)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives Setup primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  deqOnAnsAt sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (PrefixSessMPrimRAMWithinSlack
  RAMPhaseHaltsTimedWords SessionPrefixChainInLeafClassesSlack prefixSessMPrimRAMWithinSlack_witness
  stage2SessExtraGlue witZeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness (holesP holes_cwf
  holes_lawful holes_ptW holes_sess holes_spqr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (Stage1Ctx
  advQuerySitesAux_lt_pow_of_bits deqOnAnsAt_prefixAdvAvg_of_joint liftMP_adv liftMP_coin
  liftStage1Pair liftStage1Pair_fst liftStage1ToOut mprim_shortAnsNonempty prefixChainSlot_ext
  prefixCtxInitP0 prefixCtxInitP0_pres sessLeafMPrimBoundB_of_words_and_sessFamSlack
  shortAnsNonemptyAt_mprim shortAnsNonemptyAt_mprim_leaf simMPrimAdv_eq_simPrimAdv
  stage1Ctx_joint_oa_ram stage2Comp)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB
  SessMixMapsPurePreds deq_bind_of_joint)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack (
  CompiledHaltedPrefixWordsForNative)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_domain
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsPubG_domain
  lawful_prngG_domain lawful_ptPrfG_domain lawful_saltPrfG_domain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  SubMatchesSkel SubSkel TopPrologue ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop
  ambCoinStage1Loop capInrChal coinPhaseCost coinTopEnv_l3 ctxExtendedInitP0
  eqOnAnsAt_simPrimAdv_of_short isQueryBoundP_map_iff isQueryBoundP_mono_pred
  isQueryBoundP_restrictAnsAt shortAnsNonemptyAt_sum skelOfAdvSub
  targetRAMWithin_mono topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec StageInSmall Step1Spec Step2Spec advSubToWhere ambEnvLiftSupp_l3Adv
  ambEnvLiftSupp_l3Coin ambEval1 ambEval2Shared ambHandleLoop ambPostCont ambStage1LoopShared
  ambStage2Cont passAInCodeLen shortAnsAt_of_pair_encode_append stageGameQueryGlue stageInCodeLen
  stagePhaseCost stagePrimQueryGlue stageUnitLen stageUnitLen2_le_desc step1AdvSub step1CodeLen
  step1RawBridgeOff step2AdvSubCore step2AdvSubShared step2CodeLen step2RawBridgeOff
  support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode ambEnv_l3Adv ambEnv_l3Coin passAInStepBound stageInBits stageInStepBound
  upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum fA linkRegs packBits_nil ramInstrBits_ge_six regALen regAOut regAPtr regRetIdx
  regSrcB regTmp1 unpackWords_congr wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv liftPrimInrCoin simPrimAdv
  simPrimCoin)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux compileAdvUnit)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (FsPrivMixInPreds
  FsSlotAuthMixInPreds SessLeafPreds)
open Computational.Proofs.WordRAM.Session.AutoSessBankedChain (SessMixDriver
  chainCloseAdv_time_le chainCloseCoin1_time_le chainCloseCoin2_time_le chainStep1_timeStep_le
  chainStep2_timeStep_le chainTime_add_step le_bufBound_of_le_768 q_lt_pow64_and_immCapC
  refuseStep_time_le_gen sessMixMapsPurePreds_gen stage_timeBank_and_wTime_gen)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PassAFitsProp
  compileAdvUnit_len_le_two_bits isQueryBoundP_simPrimAdv_inr passAFits_of_le_256
  refuseBounds_sessionChain sessAdv1Spec_to_step1Spec_ctx sessAdv2Spec_to_step2Spec_ctx
  sessGuardDescSlack sessGuardTimeSlack sessionChainGeom_of_widthOK sessionChainSlotWords
  sessionCostSum_ge_quad_and_lin sessionLayerBudgets_le sessionTimeH_ge_parts
  shortAnsNonemptyAt_ckaG shortAnsNonemptyAt_of_falseAnsGame shortAnsNonemptyAt_prngG
  shortAnsNonemptyAt_ptPrfG shortAnsNonemptyAt_saltPrfG sigmaAppend_ckaG sigmaAppend_prngG
  sigmaAppend_ptPrfG sigmaAppend_saltPrfG stageUnitLen_le_two_bits
  subMatchesSkel_step1_congr subMatchesSkel_step2Shared_congr)
open Computational.Proofs.WordRAM.Session.BankedSessionChainTight (
  sessionGameAnsBound_zero_eq_ansSlack sessionPrefixChainInLeafClassesSlack_tight_of_dynMaps
  sessionRedsPhaseSpecs_of_gameAnsBound_zero)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessAmbAdvSem SessCoin1Spec SessCoin2Spec SessCoinTopSem SessionRedsPhaseSpecs
  coin1_sim_eq_runCoin coin2_sim_eq_runCoin2 encode_prefixCtx_eq encode_prefixCtx_length
  eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP eqOnHonest eqOnHonest_of_eqOnAnsAt
  refuseCorrB0_sim_eqOnHonest refuseCorrB0_step1Spec sessAllPrimCap sessAmbAdvSem_l3Adv
  sessCoin1Spec_to_coin1Spec sessCoin2Spec_to_coin2Spec sessCoinTopSem_l3 sessFig8AnsCap
  sessFig8AnsCap_le_max sessFig8AnsCap_pos sessFig8AnsMax sessFig8DFAnsCap
  sessFig8DFAnsCap_le_max sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred sessFsAnsCap
  sessFsAnsCap_le_max sessFsAnsCap_pos sessFsAnsMax sessFsQPred sessPhaseTimeK
  sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimePub sessPhaseTimeSlot sessPhaseTimeStd
  sessPubAnsCap sessPubAnsCap_le_max sessPubAnsCap_pos sessPubAnsMax sessPubQPred
  sessQueryMaxCka sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng sessQueryMaxPtPrf
  sessQueryMaxPub sessQueryMaxSaltPrf sessQueryMaxSlot sessQueryMaxWire sessRefuseCtCap
  sessSlotAnsCap sessSlotAnsCap_le_max sessSlotAnsCap_pos sessSlotAnsMax sessSlotQPred
  sessionDynIn_len_bv256 sessionDynIn_len_rc sessionDynIn_len_s_rc sessionDynIn_len_unit
  sessionRedsPhaseSpecs_real_witness sessionStageIn_fits_and_small
  slotToHybridHopIndex_lt_fsHopBound step1_sim_eqOnAnsAt_runAdv step2Shared_sim_eqOnAnsAt_runAdv2
  tighten1 tighten2 unpackWords_ctx512_of_ctx768)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed (exists_tightSessionRAMLinkWAbs
  exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMFamilyTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq Classes WFits)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybBase HybS0 hybAdvPrologue
  hybAdvPrologue_callerBase hybAdvPrologue_codeLen_le hybAdvPrologue_comp hybAdvPrologue_instrBitsBound
  hybAdvPrologue_numCallers hybAdvPrologue_subTime hybAdvPrologue_totalBudget hybAdvSubOfStage2_adv
  hybAdvSubOfStage2_adv_aInLen hybAdvSubOfStage2_adv_comp hybAdvSubOfStage2_adv_instrBitsBound
  hybAdvSubOfStage2_adv_timeBudget hybAdvSubOfStage2_coin hybAdvSubOfStage2_coin_aInLen
  hybAdvSubOfStage2_coin_comp hybAdvSubOfStage2_coin_instrBitsBound
  hybAdvSubOfStage2_coin_timeBudget hybAmbEnv_adv hybBaseBudget hybCoinPrologue
  hybCoinPrologue_callerBase hybCoinPrologue_codeLen_le hybCoinPrologue_comp hybCoinPrologue_instrBitsBound
  hybCoinPrologue_numCallers hybCoinPrologue_subTime hybCoinPrologue_totalBudget hybCoinTopEnv
  hybImpl hybLiftMP_adv hybLiftMP_coin hybPrimQueryGlue hybProl_noChal_adv hybProl_prefixQueries_le_adv
  hybProl_prefixQueries_le_coin hybProl_sim_adv_eq_l3 hybProl_sim_coin_eq_l3 hybProl_zero_inr_adv
  hybProl_zero_inr_coin hybS0CapBudget hybSkelOfStage2 hybSkelOfStage2_codeLen_le
  hybSkelOfStage2_instrBitsBound hybSkelOfStage2_numCallers hybStage2SubTimeBudget hybToStage1Ctx
  liftMPrimToHybS0 liftMPrimToHybS0_zero_inr prefixSessMPrimRAMWithinSlack_compress2
  shortAnsAt_hybBase_iff shortAnsNonemptyAt_hybS0Cap simPrimAdv_hybImpl_liftMPrimToHybS0
  subMatchesSkel_hybStage2_adv subMatchesSkel_hybStage2_coin)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (hybAmbLiftWords_adv
  hybAmbLiftWords_coin hybChainOfId hybChainOfSum hybChainWords_capInrChal
  hybChainWords_zero_coin_of_noChain hybChainWords_zero_of_noChain hybCoin1_chainWords_restrictAnsAt
  hybCoin2_chainWords_restrictAnsAt hybCoinTopLiftWords hybCompGuardBudget_mono
  hybCompGuardBudget_of_chain_pref_chal_adv hybCompGuardBudget_of_chain_pref_coin
  hybGuardCloseAdvSub hybGuardCloseCoin1 hybGuardCloseCoin2 hybStep1_chainWords_restrictAnsAt
  hybStep2Shared_chainWords_restrictAnsAt hybToMPrimAdv hybToMPrimCoin isQueryBoundP_capInrChal_hyb
  simMPrimAdv_hybToMPrimAdv simMPrimCoin_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (allGameQueriesShortOn_of_sub_eq
  prependIdsSlotParams_boundsOK prependIdsSlot_sessAdv1Spec runAdv_prependIdsSlot_eqOnAnsAt)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords ambPrimWords_bind_add
  ambPrimWords_mono chainGuard_fits_and_slack_le guardChainB0 guardQLenMax guardQWordsMax
  sessionRedsPhaseSpecs_to_allCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget mprim_shortAnsAt_allCap sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget
  simMPrimAdv_eqOnAnsAt_of_allCap simMPrimCoin_eq_of_eqOnAnsAt_allCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (abortOnceCost
  guardClass0Spec_l3Adv guardClass0Spec_l3Coin isScannedL3Adv isScannedL3Coin)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (SessChainBudget SessRedsStaticCapsAt
  red1Bits red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  Red2CoinCap Red2RelocCap SessRelocBudget SessRedsRelocCapsAt StageRelocPolicy
  refuseCorrB0Transducer_len_eq)
open Computational.Proofs.WordRAM.Session.TightAdviceCoinTight (dummyEmptyRed1_coinCap
  withZeroHop2Prg)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard

/-! ## §1. Prefix-Query Preservation, Hybrid Ambient Semantics, & Leaf-Coupling Closers -/

section PrefixQBAndSemantics

/-- Hybrid chain-only word cap `guardQWordsMax ℓ qep qInst n - 1`, so
`w * (hybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n`. -/
private def hybQWordsMax (ℓ qep qInst n : ℕ) : ℕ :=
  guardQWordsMax ℓ qep qInst n - 1

private theorem hybQWordsMax_add_one (ℓ qep qInst n : ℕ) :
    hybQWordsMax ℓ qep qInst n + 1 = guardQWordsMax ℓ qep qInst n := by
  unfold hybQWordsMax guardQWordsMax
  omega

private theorem hybQWordsMax_phase_le {ℓ qep q qInst n c_map qF n_red : ℕ}
    (hqInst : q ≤ qInst) (hc : c_map ≤ sessionCostSum ℓ qep qInst)
    (hqF : qF ≤ q + 2) (hnR : n_red ≤ sessionIOBound ℓ qep n) :
    258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ hybQWordsMax ℓ qep qInst n := by
  have hMul : (qF + 1) * (n_red + 1) ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hPos : 3 ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ sessionIOBound ℓ qep n + 1)
  unfold hybQWordsMax guardQWordsMax
  generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
  generalize (qF + 1) * (n_red + 1) = P1 at hMul ⊢
  generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = P2 at hMul hPos ⊢
  clear * - hc hMul hPos
  omega

private theorem hybAdv_liftSupp {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftSupp (hybAmbEnv_adv w ℓ Pt W_leaf bChal) :=
  ambEnvLiftSupp_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal

private theorem hybCoin_liftSupp {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) :
    AmbEnvLiftSupp (hybCoinTopEnv w ℓ Pt).AE :=
  ambEnvLiftSupp_l3Coin (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

private def hybBaseImpl {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybBase (w - 1) ℓ Pt) ProbComp
  | ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | ⟨.inr spq⟩ =>
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq

private theorem hybBaseImpl_short {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ∀ bq a, a ∈ support (hybBaseImpl (w := w) MP bq) →
      ShortAnsAt (HybBase (w - 1) ℓ Pt) (hybBaseBudget ℓ) bq a := by
  intro ⟨mpq⟩ a ha
  have hMp := mprim_shortAnsAt_allCap hPt MP hP hSpqr mpq a (by
    rcases mpq with pq₀ | spq <;> exact ha)
  exact (shortAnsAt_hybBase_iff mpq a).2
    (le_trans hMp (Nat.add_le_add_left (mprimAllCapBudget_le_mprimAnsBudget ℓ mpq) _))

private theorem hybAdv_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    SessAmbAdvSem (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessAmbAdvSem_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal
    (hybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (hybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)
  unfold hybAmbEnv_adv hybS0CapBudget
  convert h using 1
  funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl

private theorem hybCoin_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    SessCoinTopSem (hybCoinTopEnv w ℓ Pt)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessCoinTopSem_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)
    (hybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (hybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)
  unfold hybCoinTopEnv hybS0CapBudget
  convert h using 1
  funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl

private theorem isQueryBoundP_qbind_p {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : spec.Domain) (mx : spec.Range q → OracleComp spec α)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx) P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ a, IsQueryBoundP (mx a) P (if P q then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P q mx n

private theorem isQueryBoundP_bind_zero_left {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {k : α → OracleComp spec β} {n : ℕ}
    (hm : IsQueryBoundP m P 0) (hk : ∀ a ∈ support m, IsQueryBoundP (k a) P n) :
    IsQueryBoundP (m >>= k) P n := by
  induction m using OracleComp.inductionOn with
  | pure a =>
      rw [pure_bind]
      exact hk a (by simp)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hm
      have hNot : ¬ P q := hm.1.resolve_right (by omega)
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hNot, fun r => ?_⟩
      simp only [hNot, ↓reduceIte]
      exact ih r (by simpa [hNot] using hm.2 r) fun a ha =>
        hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

private theorem isQueryBoundP_bind_pure_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {n : ℕ} (f : α → β)
    (hm : IsQueryBoundP m P n) :
    IsQueryBoundP (m >>= fun a => pure (f a)) P n := by
  induction m using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hm
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨hm.1, fun r => ih r (hm.2 r)⟩

/-- Predicate matching prefix (`HybBase`) queries in `unifSpec + specAnsAt (HybS0 w ℓ Pt + G) ...`. -/
private def hybPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG) :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
    match d with | .inl (.inl _) => true | _ => false) q = true

/-- Predicate matching prefix (`HybBase`) queries in `unifSpec + specAnsAt (HybS0 w ℓ Pt) ...`. -/
private def hybPrefPredCoin (w ℓ : ℕ) (Pt : Type) :
    (unifSpec + HybS0 w ℓ Pt).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
    match d with | .inl _ => true | _ => false) q = true

private instance {w ℓ : ℕ} {Pt : Type} {ιG : Type} {G : OracleSpec.{0, 0} ιG} :
    DecidablePred (hybPrefPredSum w ℓ Pt G) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private instance {w ℓ : ℕ} {Pt : Type} :
    DecidablePred (hybPrefPredCoin w ℓ Pt) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- Transfers an `MPrimGA` query bound on `stage2Comp` (at `mprimAnsBudget ℓ`) to a `HybBase`
prefix query bound on `liftMPrimToHybS0 w ℓ` (at `hybS0CapBudget w ℓ`). -/
private theorem isQueryBoundP_liftMPrimToHybS0_pref {w ℓ nAns q_sub : ℕ} {Pt : Type} [BitCodec Pt]
    {α : Type} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α}
    (hX : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) X)
      (fun q => q matches .inr (.inl _)) q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (liftMPrimToHybS0 w ℓ X))
      (hybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub := by
  induction X using OracleComp.inductionOn generalizing q_sub with
  | pure _ => simp [liftMPrimToHybS0]
  | query_bind q mx ih =>
      rcases q with u | (mpq | sq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hX
        rw [isQueryBoundP_qbind_p] at hX
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (Fin (u + 1))) >>=
              fun v => liftMPrimToHybS0 w ℓ (mx v))) _ q_sub
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        rw [isQueryBoundP_qbind_p]
        refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun v => ?_⟩
        simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]
        exact ih v (by simpa using hX.2 v)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX
        rw [isQueryBoundP_qbind_p] at hX
        have hPos : 0 < q_sub := hX.1.resolve_left (by simp)
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inl (.inl ⟨mpq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range mpq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ q_sub
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        refine ⟨Or.inr hPos, fun a => ?_⟩
        simp only [hybPrefPredSum, liftPred, ↓reduceIte]
        have hShM : ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (.inl mpq) a.1 := by
          have h1 := (shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget w ℓ)
            (fun _ => nAns) (.inl ⟨mpq⟩) a.1).1 a.2
          have h2 := (shortAnsAt_sum_inl_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
            (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) ⟨mpq⟩ a.1).1 h1
          exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ)
            (fun _ => nAns) mpq a.1).2 ((shortAnsAt_hybBase_iff mpq a.1).1 h2)
        have hNext := hX.2 ⟨a.1, hShM⟩
        simp only [↓reduceIte] at hNext
        exact ih a.1 hNext
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX
        rw [isQueryBoundP_qbind_p] at hX
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inr sq)) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((SessGA ℓ).Range sq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ q_sub
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => ?_⟩
        simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]
        have hShS : ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (.inr sq) a.1 :=
          (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ)
            (fun _ => nAns) sq a.1).2
            ((shortAnsAt_sum_inr_iff (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget w ℓ)
              (fun _ => nAns) sq a.1).1 a.2)
        exact ih a.1 (by simpa using hX.2 ⟨a.1, hShS⟩)

/-- Lifted chain-stage phases on `hybAmbEnv_adv` make ZERO prefix (`.inl ⟨mpq⟩`) queries. -/
private theorem isQueryBoundP_hybLiftComp_adv_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW₀ ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW₀) (W : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bChal : W_leaf.Domain → ℕ) (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybAmbEnv_adv w ℓ Pt W_leaf bChal).liftComp W X))
      (hybPrefPredSum w ℓ Pt W) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [hybAmbEnv_adv, ambEnv_l3Adv]
  | query_bind q mx ih =>
      rcases q with u | (spq | wq)
      · simp only [hybAmbEnv_adv, ambEnv_l3Adv,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun v => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih v⟩
      · simp only [hybAmbEnv_adv, ambEnv_l3Adv,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1⟩
      · simp only [hybAmbEnv_adv, ambEnv_l3Adv,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1⟩

/-- Lifted chain-stage phases on `(hybCoinTopEnv w ℓ Pt).AE` make ZERO prefix (`.inl ⟨mpq⟩`) queries. -/
private theorem isQueryBoundP_hybLiftComp_coin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybCoinTopEnv w ℓ Pt).AE.liftComp W X))
      (hybPrefPredSum w ℓ Pt W) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [hybCoinTopEnv, coinTopEnv_l3, ambEnv_l3Coin]
  | query_bind q mx ih =>
      rcases q with u | (spq | wq)
      · simp only [hybCoinTopEnv, coinTopEnv_l3, ambEnv_l3Coin,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun v => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih v⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, ambEnv_l3Coin,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, ambEnv_l3Coin,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => by
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1⟩

/-- Lifted top-level coin phases on `hybCoinTopEnv w ℓ Pt` make ZERO prefix (`.inl ⟨mpq⟩`) queries. -/
private theorem isQueryBoundP_hybLiftCoin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X))
      (hybPrefPredCoin w ℓ Pt) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [hybCoinTopEnv, coinTopEnv_l3]
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun v => by
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih v⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        exact ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun a => by
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1⟩

private theorem support_restrictAnsAt_liftCoin_hyb_p {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} {α : Type}
    (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
      ((hybCoinTopEnv w ℓ Pt).liftCoin X))) :
    a ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure x => simpa [hybCoinTopEnv, coinTopEnv_l3] using ha
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt,
          mem_support_bind_iff] at ha ⊢
        obtain ⟨v, hv, h2⟩ := ha
        exact ⟨v, hv, ih v h2⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3,
          simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          mem_support_bind_iff] at ha ⊢
        obtain ⟨r, _, h2⟩ := ha
        have hSh : ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) spq r.1 :=
          (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
            (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) spq r.1).1 r.2
        exact ⟨⟨r.1, hSh⟩, by simp, ih r.1 h2⟩

/-- 1-stage `ambEval1` preserves prefix query count `q_sub` with `0` added prefix queries. -/
private theorem hybStep1_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW')
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (hybPrefPredSum w ℓ Pt W) 0)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {q_sub : ℕ}
    (hSubPref : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a))
        (hybPrefPredSum w ℓ Pt G_in) q_sub)
    (x_out : outIn) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (hybPrefPredSum w ℓ Pt G_out) q_sub := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  let S_in := unifSpec + specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out)
  have hFinP : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
            R.finishP R.tFin snap (ws.cAOut.encode b)) >>= fun (outBits, _) =>
              pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredSum w ℓ Pt G_out) 0 := fun _ snap b => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (hLiftZero G_out ansG_out _)
  have hLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
      (snap : RAMSnapshot R.r),
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      Inv fuel snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (b, snap₁) =>
              AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
                R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
                fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredSum w ℓ Pt G_out) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel snap _ _ _
        simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinP fuel snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel snap hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel snap (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel snap
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel snap
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)) hNext hInv
        · cases fuel with
          | zero =>
              simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinP 0 snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel' =>
              simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
              rw [isQueryBoundP_qbind_p] at hP
              obtain ⟨hHS, _, _⟩ := S.hStep fuel' snap hInv gq hqP hgqFit
              simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]
              rw [simulateQ_bind]
              refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p hp => ?_
              obtain ⟨hLen, hSig, hInv'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHS p (hLiftSupp.1 _ hp)
              have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
              let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
              have hNext := hP.2 a_in
              simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
              exact ih _ q_rem fuel' p.2 (hShNext _ hShAns) hNext hInv'
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  dsimp only [ambEval1]
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hLiftSupp.1 _ hp₀)
  exact hLoop _ q_sub qFuel p₀.2 (sub.hShort _) (hSubPref _) hInv₀

/-- Shared-fuel 2-stage `ambEval2Shared` preserves prefix query count `q_sub` with `0` added. -/
private theorem hybStep2Shared_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW')
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (hybPrefPredSum w ℓ Pt W) 0)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt + G_out) (sessPrimSpec ℓ Pt + G_out)
      T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Computational.Proofs.WordRAM.Link.BankedChainStages.Step2Spec AE ansG_in n_in nAns_in
      ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn inMode paMode
      qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    {q_sub : ℕ}
    (hSubPref : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a))
        (hybPrefPredSum w ℓ Pt G_in) q_sub)
    (x_out : outIn) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (hybPrefPredSum w ℓ Pt G_out) q_sub := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)))
        (hybPrefPredSum w ℓ Pt G_out) 0 := fun snap b => by
    dsimp only [ambPostCont]
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (hLiftZero G_out ansG_out _)
  have hCDP : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
              R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (fuel, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (hybPrefPredSum w ℓ Pt G_out) 0 := fun fuel snap b => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p _ => ?_
    simp only [pure_bind, ambStage2Cont]
    exact hFinP p.2 b
  have hPostLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel fuel_inv : ℕ)
      (snap : RAMSnapshot R.r),
      fuel ≤ fuel_inv →
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      InvPost fuel_inv snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel snap >>=
            ambPostCont AE.liftComp R w RAMMacros.none ws))
        (hybPrefPredSum w ℓ Pt G_out) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem _ _ snap _ _ _ _
        simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinP snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel fuel_inv snap hFuelLe hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel fuel_inv snap hFuelLe (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel fuel_inv snap hFuelLe
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel fuel_inv snap hFuelLe
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)) hNext hInv
        · cases fuel with
          | zero =>
              simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinP snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel' =>
              cases fuel_inv with
              | zero => omega
              | succ fi' =>
                  simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                    OracleComp.construct_query_bind] at hSh
                  obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
                  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
                  rw [isQueryBoundP_qbind_p] at hP
                  obtain ⟨hHS, _, _⟩ := S.hPost fi' snap hInv gq hqP hgqFit
                  simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]
                  rw [simulateQ_bind]
                  refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p hp => ?_
                  obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHS p (hLiftSupp.1 _ hp)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                  have hNext := hP.2 a_in
                  simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                  exact ih _ q_rem fuel' fi' p.2 (Nat.le_of_succ_le_succ hFuelLe) (hShNext _ hShAns) hNext hInv'
  have hPreLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
      (snap : RAMSnapshot R.r),
      fuel ≤ qFuel →
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      InvPre fuel snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel snap >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (hybPrefPredSum w ℓ Pt G_out) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel snap _ _ _ _
        simp only [ambStage1LoopShared, OracleComp.construct_pure]
        exact isQueryBoundP_mono_nat (hCDP fuel snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel snap hFuelLe hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel snap hFuelLe (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel snap hFuelLe
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2)) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredSum, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2
              ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel snap hFuelLe
            (hSh a.1 ((shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2)) hNext hInv
        · cases fuel with
          | zero =>
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind]
              exact isQueryBoundP_mono_nat (hCDP 0 snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel' =>
              simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
              rw [isQueryBoundP_qbind_p] at hP
              obtain ⟨hHPr, _, _⟩ := S.hPre fuel' snap hInv gq hqP hgqFit
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
              rw [simulateQ_bind]
              refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p hp => ?_
              have hPPost := support_restrictAnsAt_evalRAMPhase_of_halts hHPr p (hLiftSupp.1 _ hp)
              cases hOut : p.1 with
              | nil =>
                  simp only [hOut] at hPPost
                  obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                  have hSig' : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ [] := by simpa using hSig
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig'
                  let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq [], (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                  have hNext := hP.2 a_in
                  simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                  exact ih _ q_rem fuel' p.2 (Nat.le_of_succ_le hFuelLe) (hShNext _ hShAns) hNext hInv'
              | cons b rest =>
                  simp only [hOut] at hPPost
                  cases b with
                  | false =>
                      obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                      have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                      let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq rest, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                      have hNext := hP.2 a_in
                      simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                      exact ih _ q_rem fuel' p.2 (Nat.le_of_succ_le hFuelLe) (hShNext _ hShAns) hNext hInv'
                  | true =>
                      obtain ⟨hHRes, _, _⟩ := hPPost
                      simp only [pure_bind, ambStage2Cont]
                      rw [simulateQ_bind]
                      refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p₂ hp₂ => ?_
                      obtain ⟨hLen2, hSig2, hInvPost⟩ :=
                        support_restrictAnsAt_evalRAMPhase_of_halts hHRes p₂ (hLiftSupp.1 _ hp₂)
                      have hShAns := shortAnsAt_of_pair_encode_append hLen2 hSig2
                      let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq p₂.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                      have hNext := hP.2 a_in
                      simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                      exact hPostLoop (mx _) q_rem fuel' qFuel p₂.2 (Nat.le_of_succ_le hFuelLe)
                        (hShNext _ hShAns) hNext hInvPost
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  dsimp only [ambEval2Shared]
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left (hLiftZero G_out ansG_out _) fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hLiftSupp.1 _ hp₀)
  exact hPreLoop _ q_sub qFuel p₀.2 le_rfl (sub.hShort _) (hSubPref _) hInv₀

/-- 1-stage `ambCoinEval1` preserves prefix query count `q_sub` with `0` added prefix queries. -/
private theorem hybCoin1_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Computational.Proofs.WordRAM.Link.BankedChainLinkers.Coin1Spec
      (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (o : Ctx) {q_sub : ℕ}
    (hSubPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ()))
      (hybPrefPredSum w ℓ Pt G_in) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel))
      (hybPrefPredCoin w ℓ Pt) q_sub := by
  let CE := hybCoinTopEnv w ℓ Pt
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            snap (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredCoin w ℓ Pt) 0 := fun snap b => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (isQueryBoundP_hybLiftCoin_pref_zero _)
  have hLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
      (snap : RAMSnapshot R.r),
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      Inv o fuel snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (b, snap₁) =>
              CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
                snap₁ (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredCoin w ℓ Pt) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem _ snap _ _ _
        simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinP snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel snap hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel snap (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel snap (hSh a.1 a.2) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel snap (hSh a.1 a.2) hNext hInv
        · cases fuel with
          | zero =>
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinP snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel' =>
              simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
              rw [isQueryBoundP_qbind_p] at hP
              obtain ⟨hHS, _, _⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]
              rw [simulateQ_bind]
              refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p hp => ?_
              obtain ⟨hLen, hSig, hInv'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_hyb_p _ hp)
              have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
              let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
              have hNext := hP.2 a_in
              simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
              exact ih _ q_rem fuel' p.2 (hShNext _ hShAns) hNext hInv'
  obtain ⟨hHI, _, _⟩ := S.hInit o rc
  dsimp only [ambCoinEval1]
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p₀ hp₀ => ?_
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
    (support_restrictAnsAt_liftCoin_hyb_p _ hp₀)
  exact hLoop _ q_sub qFuel p₀.2 ((sub o).hShort ()) hSubPref hInv₀

/-- 2-stage `ambCoinEval2` preserves prefix query count `q_sub` with `0` added prefix queries. -/
private theorem hybCoin2_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Computational.Proofs.WordRAM.Link.BankedChainLinkers.Coin2Spec
      (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (o : Ctx) {q_sub : ℕ}
    (hSubPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ()))
      (hybPrefPredSum w ℓ Pt G_in) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel₁ qFuel₂))
      (hybPrefPredCoin w ℓ Pt) q_sub := by
  let CE := hybCoinTopEnv w ℓ Pt
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            snap (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredCoin w ℓ Pt) 0 := fun snap b => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (isQueryBoundP_hybLiftCoin_pref_zero _)
  have hCDP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.chDoneP R.tCD
              snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            Computational.Proofs.WordRAM.Link.BankedChainLinkers.ambCoinEval2Cont R CE.liftCoin w
              RAMMacros.none ws qFuel₂))
        (hybPrefPredCoin w ℓ Pt) 0 := fun snap b => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p _ => ?_
    simp only [pure_bind, Computational.Proofs.WordRAM.Link.BankedChainLinkers.ambCoinEval2Cont]
    exact hFinP p.2 b
  have hPostLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel₂ : ℕ)
      (snap : RAMSnapshot R.r),
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      InvPost o fuel₂ snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel₂ snap >>=
            fun (b, snap₂) =>
              CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
                snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
                fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (hybPrefPredCoin w ℓ Pt) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem _ snap _ _ _
        simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinP snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel₂ snap hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel₂ snap (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel₂ snap (hSh a.1 a.2) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel₂ snap (hSh a.1 a.2) hNext hInv
        · cases fuel₂ with
          | zero =>
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinP snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel₂' =>
              simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
              rw [isQueryBoundP_qbind_p] at hP
              obtain ⟨hHS, _, _⟩ := S.hPost o fuel₂' snap hInv gq hgqFit hqP
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]
              rw [simulateQ_bind]
              refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p hp => ?_
              obtain ⟨hLen, hSig, hInv'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_hyb_p _ hp)
              have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
              let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
              have hNext := hP.2 a_in
              simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
              exact ih _ q_rem fuel₂' p.2 (hShNext _ hShAns) hNext hInv'
  have hPreLoop : ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel₁ : ℕ)
      (snap : RAMSnapshot R.r),
      Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere
        (HybS0 w ℓ Pt) G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (hybPrefPredSum w ℓ Pt G_in) q_rem →
      InvPre o fuel₁ snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (hybPrefPredCoin w ℓ Pt) q_rem := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem _ snap _ _ _
        simp only [ambCoinStage1Loop, OracleComp.construct_pure]
        exact isQueryBoundP_mono_nat (hCDP snap b) (Nat.zero_le _)
    | query_bind q mx ih =>
        intro q_rem fuel₁ snap hSh hP hInv
        rcases q with u | ((hmpq | spq) | gq)
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun r => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          exact ih r q_rem fuel₁ snap (hSh r) (by simpa [hybPrefPredSum, liftPred] using hP.2 r) hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          have hPos : 0 < q_rem := hP.1.resolve_left (by simp [hybPrefPredSum, liftPred])
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inr hPos, fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inl hmpq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hNext
          exact ih a.1 (q_rem - 1) fuel₁ snap (hSh a.1 a.2) hNext hInv
        · simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
            OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
          rw [isQueryBoundP_qbind_p] at hP
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          rw [isQueryBoundP_qbind_p]
          refine ⟨Or.inl (by simp [hybPrefPredCoin, liftPred]), fun a => ?_⟩
          simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte, ← simulateQ_bind]
          let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl (.inr spq)) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 a.2⟩
          have hNext := hP.2 a_in
          simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
          exact ih a.1 q_rem fuel₁ snap (hSh a.1 a.2) hNext hInv
        · cases fuel₁ with
          | zero =>
              simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]
              exact isQueryBoundP_mono_nat (hCDP snap ws.cAOut.defaultVal) (Nat.zero_le _)
          | succ fuel₁' =>
              simp only [Computational.Proofs.WordRAM.Link.BankedChainStages.AllGameQueriesShortWhere,
                OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
              rw [isQueryBoundP_qbind_p] at hP
              obtain ⟨hHPr, _, _⟩ := S.hPre o fuel₁' snap hInv gq hgqFit hqP
              simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
              rw [simulateQ_bind]
              refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p hp => ?_
              have hPPost := support_restrictAnsAt_evalRAMPhase_of_halts hHPr p
                (support_restrictAnsAt_liftCoin_hyb_p _ hp)
              cases hOut : p.1 with
              | nil =>
                  simp only [hOut] at hPPost
                  obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                  have hSig' : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ [] := by simpa using hSig
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig'
                  let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq [], (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                  have hNext := hP.2 a_in
                  simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                  exact ih _ q_rem fuel₁' p.2 (hShNext _ hShAns) hNext hInv'
              | cons b rest =>
                  simp only [hOut] at hPPost
                  cases b with
                  | false =>
                      obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                      have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                      let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq rest, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                      have hNext := hP.2 a_in
                      simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                      exact ih _ q_rem fuel₁' p.2 (hShNext _ hShAns) hNext hInv'
                  | true =>
                      obtain ⟨hHRes, _, _⟩ := hPPost
                      simp only [pure_bind, ambCoinEval2Cont]
                      rw [simulateQ_bind]
                      refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p₂ hp₂ => ?_
                      obtain ⟨hLen2, hSig2, hInvPost⟩ :=
                        support_restrictAnsAt_evalRAMPhase_of_halts hHRes p₂
                          (support_restrictAnsAt_liftCoin_hyb_p _ hp₂)
                      have hShAns := shortAnsAt_of_pair_encode_append hLen2 hSig2
                      let a_in : (specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq p₂.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                      have hNext := hP.2 a_in
                      simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
                      exact hPostLoop (mx _) q_rem qFuel₂ p₂.2 (hShNext _ hShAns) hNext hInvPost
  obtain ⟨hHI, _, _⟩ := S.hInit o rc
  dsimp only [ambCoinEval2]
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left (isQueryBoundP_hybLiftCoin_pref_zero _) fun p₀ hp₀ => ?_
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
    (support_restrictAnsAt_liftCoin_hyb_p _ hp₀)
  exact hPreLoop _ q_sub qFuel₁ p₀.2 ((sub o).hShort ()) hSubPref hInv₀

/-- Combines prefix query count (`qPref`) and chain-only `AmbPrimWords` (`qChain`) into a total
Class-0 query bound (`qPref + qChain`) for challenger mode (`.twoSum`). -/
private theorem isQueryBoundP_cls0_of_pref_and_chain_adv {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qPref qChain wEx : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) α}
    (hPref : IsQueryBoundP t (hybPrefPredSum w ℓ Pt W_leaf) qPref)
    (hChain : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred (clsPredTwoSum 0) q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      rcases q with u | ((hmpq | spq) | wq)
      · refine ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
        have hpv := hPref.2 v; simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hpv
        exact ih v hpv (hChain v)
      · have hPos : 0 < qPref := hPref.1.resolve_left (by simp [hybPrefPredSum, liftPred])
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        have hpa := hPref.2 a; simp only [hybPrefPredSum, liftPred, ↓reduceIte] at hpa
        simp only [liftPred, clsPredTwoSum]
        rw [show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
        exact ih a hpa (hChain a)
      · dsimp only [hybChainOfSum] at hChain
        obtain ⟨hq0, _, _, hCont⟩ := hChain
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        have hpa := hPref.2 a; simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        simp only [liftPred, clsPredTwoSum]
        rw [show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
        exact ih a hpa (hCont a)
      · dsimp only [hybChainOfSum] at hChain
        refine ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun a => ?_⟩
        have hpa := hPref.2 a; simp only [hybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte]
        exact ih a hpa (hChain a)

/-- Combines prefix query count (`qPref`) and chain-only `AmbPrimWords` (`qChain`) into a total
Class-0 query bound (`qPref + qChain`) for PRG coin mode (`.one`). -/
private theorem isQueryBoundP_cls0_of_pref_and_chain_coin {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qPref qChain wEx : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hPref : IsQueryBoundP t (hybPrefPredCoin w ℓ Pt) qPref)
    (hChain : AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred (clsPredOne 0) q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      rcases q with u | (hmpq | spq)
      · refine ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
        have hpv := hPref.2 v; simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte] at hpv
        exact ih v hpv (hChain v)
      · have hPos : 0 < qPref := hPref.1.resolve_left (by simp [hybPrefPredCoin, liftPred])
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        have hpa := hPref.2 a; simp only [hybPrefPredCoin, liftPred, ↓reduceIte] at hpa
        simp only [liftPred, clsPredOne]
        rw [show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
        exact ih a hpa (hChain a)
      · dsimp only [hybChainOfId] at hChain
        obtain ⟨hq0, _, _, hCont⟩ := hChain
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        have hpa := hPref.2 a; simp only [hybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        simp only [liftPred, clsPredOne]
        rw [show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
        exact ih a hpa (hCont a)

/-- **Hybrid Post-`hybGuardCloseAdvSub` Leaf Closer (`hyb_mprimOracleLeaf_close`):**
converts the guarded `MPrimGA ℓ Pt + W_leaf` target program from `hybGuardCloseAdvSub` directly
into `SessMPrimOracleAdvRAMWithin` + `deqOnAnsAt bChal (prefixAdvAvg oa_ram D_ram) B_ram`. -/
private theorem hyb_mprimOracleLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_chal q_chal_max q_prim c_H : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type}
    {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx} {f_ctx : Y → Ctx}
    (hCtxDeq : oa_ctx =ᵈ f_ctx <$> oa_ram)
    {prolComp : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Ctx}
    (hProlSim : simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) prolComp =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx))
    {G_ctx : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool}
    {D_ram : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hLeafEq : ∀ y ∈ support oa_ram,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx (f_ctx y)))
        (D_ram y))
    {g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool}
    (hQChal : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal)
    (hQPrim : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) T_linked (q_chal + q_prim) D_linked g')
    (hEqG : eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (g' ()) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (prolComp >>= G_ctx)))
    (hqChalMax : q_chal ≤ q_chal_max)
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram) B_ram := by
  let B_ram := simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (g' ())
  have hQChal' : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal_max :=
    isQueryBoundP_mono_nat hQChal hqChalMax
  have hQPrim' : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) c_H :=
    isQueryBoundP_mono_nat hQPrim hQ
  have hQB_B : IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max := by
    dsimp only [B_ram]
    rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub.simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_mono_pred
      (isQueryBoundP_simPrimAdv_inr
        (fun q : (MPrimGA ℓ Pt).Domain =>
          match q with
          | .inl p => primImpl MP.P p
          | .inr p => sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
              MP.sP.decT MP.sP.lam p)
        (isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl))
      (by rintro (_ | _) h <;> simp at h ⊢) le_rfl
  have hWithin : SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram :=
    ⟨g',
      isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      isQueryBoundP_mono_pred hQPrim' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      targetRAMWithin_mono hTgt hT (Nat.add_le_add hqChalMax hQ) hD, rfl⟩
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal B_ram
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) := by
    have h1 := simMPrimAdv_eqOnAnsAt_of_allCap hPt MP hP hSpqr W_leaf bChal hEqG
    rw [simMPrimAdv_hybToMPrimAdv w ℓ MP W_leaf] at h1
    simpa only [B_ram, prefixAdvAvg, simulateQ_bind, hProlSim] using h1
  let J : ProbComp (Y × Ctx) := (fun y => (y, f_ctx y)) <$> oa_ram
  have hJ1 : Prod.fst <$> J =ᵈ oa_ram := by
    dsimp only [J]; rw [Functor.map_map]; simp
  have hJ2 : Prod.snd <$> J =ᵈ oa_ctx := by
    dsimp only [J]; rw [Functor.map_map]; exact hCtxDeq.symm
  have hDeqAvg : deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram)
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) :=
    deqOnAnsAt_prefixAdvAvg_of_joint J hJ1 hJ2 D_ram _ fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      exact (deqOnAnsAt.of_eqOnAnsAt (hLeafEq y hy)).symm
  exact ⟨B_ram, hQB_B, hWithin, hDeqAvg.trans (deqOnAnsAt.of_eqOnAnsAt hEqB).symm⟩

/-- **Hybrid Post-`hybGuardCloseCoin{1,2}` Leaf Closer (`hyb_mprimCoinLeaf_close`):**
converts the guarded `MPrimGA ℓ Pt` target program from `hybGuardCloseCoin1` / `hybGuardCloseCoin2`
directly into `SessMPrimPrgAdvRAMWithin` + `prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc`. -/
private theorem hyb_mprimCoinLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_prim c_H : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type}
    {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx} {f_ctx : Y → Ctx}
    (hCtxDeq : oa_ctx =ᵈ f_ctx <$> oa_ram)
    {prolComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Ctx}
    (hProlSim : ∀ rc, simulateQ (simPrimCoin (hybImpl (w := w) MP)) (prolComp rc) = oa_ctx)
    {G_coin : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool}
    {D_ram : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCoinEq : ∀ y ∈ support oa_ram, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin (f_ctx y) rc) = D_ram y rc)
    {g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool}
    (hQPrim : ∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ)
      T_linked q_prim D_linked g')
    (hEqG : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)
        (g' rc) (simulateQ (hybToMPrimCoin w ℓ Pt) (prolComp rc >>= fun o => G_coin o rc)))
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc := by
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simMPrimCoin ℓ Pt MP) (g' rc)
  have hWithin : SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram :=
    ⟨g', fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ,
      targetRAMWithin_mono hTgt hT hQ hD, fun _ _ => rfl⟩
  refine ⟨B_ram, hWithin, fun rc hrc => ?_⟩
  have hEqCoin : B_ram rc =
      (oa_ctx >>= fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) := by
    have h1 := simMPrimCoin_eq_of_eqOnAnsAt_allCap hPt MP hP hSpqr (hEqG rc hrc)
    rw [simMPrimCoin_hybToMPrimCoin w ℓ MP, simulateQ_bind, hProlSim rc] at h1
    exact h1
  rw [hEqCoin]
  let J : ProbComp (Y × Ctx) := (fun y => (y, f_ctx y)) <$> oa_ram
  have hJ1 : Prod.fst <$> J =ᵈ oa_ram := by
    dsimp only [J]; rw [Functor.map_map]; simp
  have hJ2 : Prod.snd <$> J =ᵈ oa_ctx := by
    dsimp only [J]; rw [Functor.map_map]; exact hCtxDeq.symm
  exact deq_bind_of_joint J hJ1 hJ2 (fun y => D_ram y rc)
    (fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [hCoinEq y hy rc]

end PrefixQBAndSemantics


/-! ## §2. Fixed-`HybS0` `8`-Hop Hybrid Chain Engine -/

section HybChainEngine

/-- Compressed Stage-1/Stage-2 hybrid chain environment over `HybS0 w ℓ Pt` (all `8` hops,
`0` open guard hypotheses, `0` `Fits w c_pref`, `0` `n ≤ ramWireMax`). -/
private structure HybChainEnv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {w n qep q qInst T_ki D_B c_pref : ℕ}
    {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St))
    (A_sm_ram : PrefixCtx × St → SessAdv ℓ) where
  hLawPt : LawfulBitCodec Pt
  kPt : ℕ
  hkPt : kPt ≤ 512
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hqInst : q ≤ qInst
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hnMin : sessionWireMin ≤ n
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)
  hFitsDB : Fits w D_B
  hBaseAq : ∀ y ∈ support oa_ram, MakesAtMostQueries (A_sm_ram y) q
  hBaseFit : ∀ y ∈ support oa_ram,
    MainSecurity.AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram y)
  r' : ℕ
  T_exec : ℕ
  c_exec : ℕ
  W_mp : ℕ
  Sp : ℕ
  p₁ : RAMProgram r'
  p₂ : RAMProgram r'
  encSt : St → RAMSnapshot r'
  ctx₀ : PrefixCtx
  hr' : r' + 4096 < immCapC
  hBits : ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B
  hSlack : T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki
  hcExecLe : c_exec ≤ c_pref
  hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
    (RAMSnapshot.empty r') []
  hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
    (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
    (fun out snap₁ t₁ q₁ w₁ =>
      (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
      ∃ T₂ c₂ W₂ : ℕ,
        t₁ + T₂ ≤ T_exec ∧
        q₁ + c₂ ≤ c_exec ∧
        w₁ + W₂ ≤ W_mp ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)) snap₁ [] ∧
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q + c₂) Sp
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
          snap₁ [] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
          (fun rawLen bs =>
            match bs with
            | false :: _ => True
            | _ => rawLen ≤ sessionIOBound ℓ qep n + 1 ∧
                ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
          p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
          snap₁ [])
    (RAMSnapshot.empty r') []
  hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
    (fun _ bs => bs.head? = some false) p₁ T_exec
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
    (RAMSnapshot.empty r') []
  hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
    IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
      p₁ maxTime₁ (RAMSnapshot.empty r') []) (fun q' => q' matches .inr (.inr _)) 0 ∧
    IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
      p₁ maxTime₁ (RAMSnapshot.empty r') [] >>= fun res =>
        MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          p₂ maxTime₂ res.2 [])
      (fun q' => q' matches .inr (.inr _)) q ∧
    IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
      p₁ maxTime₁ (RAMSnapshot.empty r') [] >>= fun res =>
        MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          p₂ maxTime₂ res.2 [])
      (fun q' => q' matches .inr (.inl _)) c_pref
  oa_ctx : ProbComp (Stage1Ctx (Pt := Pt) ℓ r' w T_exec c_exec W_mp q Sp
    (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) p₂)
  hCtxDeq : oa_ctx =ᵈ (fun y : PrefixCtx × St =>
    liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q) (Sp := Sp) (n_sess := sessionIOBound ℓ qep n)
      (nAns := sessionGameAnsBound ℓ qep n) (p₂ := p₂) (y.1, encSt y.2)) <$> oa_ram
  hProlSim_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW),
    simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
      (liftStage1ToOut (liftMP_adv W_leaf) (ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
          (W_mp := W_mp) (q_sm := q) (Sp := Sp) (n_sess := sessionIOBound ℓ qep n)
          (nAns := sessionGameAnsBound ℓ qep n) (p₂ := p₂) ctx₀ <$>
          MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            p₁ T_exec (RAMSnapshot.empty r') [])) =
    (liftM oa_ctx : OracleComp (unifSpec + W_leaf) _)
  hProlSim_coin :
    simulateQ (simMPrimCoin ℓ Pt MP)
      (liftStage1ToOut liftMP_coin (ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
          (W_mp := W_mp) (q_sm := q) (Sp := Sp) (n_sess := sessionIOBound ℓ qep n)
          (nAns := sessionGameAnsBound ℓ qep n) (p₂ := p₂) ctx₀ <$>
          MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            p₁ T_exec (RAMSnapshot.empty r') [])) = oa_ctx
  hStage2Eq : ∀ y ∈ support oa_ram,
    eqOnAnsAt (spec := SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (A_sm_ram y)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (stage2Comp p₂
          (liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
            (W_mp := W_mp) (q_sm := q) (Sp := Sp) (n_sess := sessionIOBound ℓ qep n)
            (nAns := sessionGameAnsBound ℓ qep n) (p₂ := p₂) (y.1, encSt y.2)) ()))

private abbrev HybChainEnv.Ctx
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : Type :=
  Stage1Ctx (Pt := Pt) ℓ E.r' w E.T_exec E.c_exec E.W_mp q E.Sp
    (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) E.p₂

private abbrev HybChainEnv.slotW
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (_E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : ℕ :=
  sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)

private abbrev HybChainEnv.P_args
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (_E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : SessPrimArgs ℓ Pt :=
  ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩

private noncomputable def HybChainEnv.f_ctx
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (y : PrefixCtx × St) : E.Ctx :=
  liftStage1Pair (y.1, E.encSt y.2)

private theorem HybChainEnv.f_ctx_fst
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (y : PrefixCtx × St) : (E.f_ctx y).1 = y.1 :=
  liftStage1Pair_fst _

private theorem HybChainEnv.hPtLe
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
  fun p => (E.hPtEq p).le.trans E.hkPt

private theorem HybChainEnv.geom_and_exec_bounds
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) :
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let slotWords := sessionChainSlotWords w ℓ q nIO
    Nonempty (BankGeom w slotWords) ∧
    E.T_exec + 1 ≤ bankSz w ∧
    E.T_exec * (w + 1) + w < 2 ^ w ∧
    wordsFor w (nIO + nAns + 2) ≤ slotWords ∧
    Fits w (nIO + nAns + 2) ∧
    wordsFor w 768 ≤ slotWords ∧
    wordsFor w 512 ≤ 2 * slotWords ∧
    1 + wordsFor w 512 ≤ 4 * bankSz w ∧
    (advQuerySitesAux 0 E.p₁).length < 2 ^ w ∧
    (advQuerySitesAux 0 E.p₂).length < 2 ^ w ∧
    nAns ≤ nIO ∧
    1 ≤ nAns := by
  intro nIO nAns slotWords
  obtain ⟨G_geom, hTH_bank, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hSlotLo : wordsFor w (2 * nIO + 4096) ≤ slotWords := by
    dsimp only [slotWords]
    unfold sessionChainSlotWords
    exact le_trans (wordsFor_mono w (by
      have : 4096 ≤ 2 ^ 29 * (q + 3) := by
        have : 3 ≤ q + 3 := by omega
        calc 4096 ≤ 2 ^ 29 * 3 := by decide
          _ ≤ 2 ^ 29 * (q + 3) := Nat.mul_le_mul_left _ this
      omega)) (Nat.le_add_right _ 16)
  obtain ⟨_, hSlotG, hSlot768, hSlot512, hBank512, hFitTot⟩ :=
    prefixChainSlot_ext E.hWin E.hW hSlotLo
  have hTKi_le_TH : T_ki ≤ sessionTimeH ℓ qep qInst T_ki n := by
    have := sessionTimeH_ge_parts ℓ qep qInst T_ki n
    omega
  have hTExecLtBank : E.T_exec + 1 ≤ bankSz w := by
    have := E.hSlack
    omega
  have hAddrLt : (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) < 2 ^ w := by
    have hW := E.hW
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have hTExecMulW : E.T_exec * (w + 1) + w < 2 ^ w := by
    have h1 : E.T_exec * (w + 1) + w < (E.T_exec + 1) * (w + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (E.T_exec + 1) * (w + 1) ≤ (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) :=
      Nat.mul_le_mul_right _ (by have := E.hSlack; omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.le_of_lt hAddrLt)
  have hSites1 : (advQuerySitesAux 0 E.p₁).length < 2 ^ w :=
    advQuerySitesAux_lt_pow_of_bits E.p₁ (by have := E.hBits; omega) E.hFitsDB
  have hSites2 : (advQuerySitesAux 0 E.p₂).length < 2 ^ w :=
    advQuerySitesAux_lt_pow_of_bits E.p₂ (by have := E.hBits; omega) E.hFitsDB
  have hnAnsLe : nAns ≤ nIO := by dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnAnsPos : 1 ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  exact ⟨⟨G_geom⟩, hTExecLtBank, hTExecMulW, hSlotG, hFitTot, hSlot768, hSlot512, hBank512,
    hSites1, hSites2, hnAnsLe, hnAnsPos⟩

private theorem HybChainEnv.hFits_qPrim
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {c_chain : ℕ} (hc : c_chain ≤ 3 * sessionCostSum ℓ qep qInst) :
    Fits w ((E.c_exec + q) + c_chain) ∧
    (E.c_exec + q) + c_chain ≤ c_pref + sessionPrimCap ℓ qep qInst := by
  obtain ⟨G_geom, hTH_bank, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hqLeCS : q ≤ sessionCostSum ℓ qep qInst := by
    have := E.hqInst; omega
  have hcExecLeTKi : E.c_exec ≤ T_ki := by have := E.hSlack; omega
  have hBankLtPow : bankSz w < 2 ^ w := by
    unfold bankSz
    exact Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_lo; omega)
  have hFit : Fits w ((E.c_exec + q) + c_chain) := by
    unfold Fits
    omega
  have hCap : (E.c_exec + q) + c_chain ≤ c_pref + sessionPrimCap ℓ qep qInst := by
    unfold sessionPrimCap
    have := E.hcExecLe
    omega
  exact ⟨hFit, hCap⟩

private theorem HybChainEnv.hyb_initP0_pres
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (o : E.Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin E.r' → ℕ}
    (hInit : prefixCtxInitP0 w E.slotW o m₁ r₁)
    (hM : ∀ a, IsSavedMemBelow w E.slotW 0 a → m₂ a = m₁ a)
    (hR : ∀ k, r₂ k = r₁ k) :
    prefixCtxInitP0 w E.slotW o m₂ r₂ :=
  prefixCtxInitP0_pres E.geom_and_exec_bounds.2.2.2.2.2.1 o hInit hM hR

private noncomputable def HybChainEnv.baseSub_adv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) :
    AdvSubWhere (G := SessG ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit E.r' w E.slotW (prefixCtxInitP0 w E.slotW o) 0 :=
  advSubToWhere (hybAdvSubOfStage2_adv w ℓ W_leaf bChal
    (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr)
    (sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW).1 E.p₂
    E.geom_and_exec_bounds.2.1 E.geom_and_exec_bounds.2.2.1
    E.geom_and_exec_bounds.2.2.2.1 E.geom_and_exec_bounds.2.2.2.2.1
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.1 o)

private noncomputable def HybChainEnv.baseSub_coin
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (o : E.Ctx) :
    AdvSubWhere (G := SessG ℓ) (hybCoinTopEnv w ℓ Pt).AE
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit E.r' w E.slotW (prefixCtxInitP0 w E.slotW o) 0 :=
  advSubToWhere (hybAdvSubOfStage2_coin w ℓ
    (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr)
    (sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW).1 E.p₂
    E.geom_and_exec_bounds.2.1 E.geom_and_exec_bounds.2.2.1
    E.geom_and_exec_bounds.2.2.2.1 E.geom_and_exec_bounds.2.2.2.2.1
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.1 o)

private def HybChainEnv.baseSkel_adv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : SubSkel E.r' :=
  hybSkelOfStage2 (sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW).1 false 81 (by decide) E.p₂

private def HybChainEnv.baseSkel_coin
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : SubSkel E.r' :=
  hybSkelOfStage2 (sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW).1 true 325 (by decide) E.p₂

private abbrev HybChainEnv.baseInstrBits
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : ℕ :=
  512 * (E.p₂.map ramInstrBits).sum + 96000

private noncomputable abbrev HybChainEnv.baseTime
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (o : E.Ctx) : ℕ :=
  hybStage2SubTimeBudget (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) o

private abbrev HybChainEnv.dfltCtx
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) : E.Ctx :=
  (E.ctx₀, none)

private theorem HybChainEnv.prol_desc_le
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) :
    natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) + E.baseInstrBits ≤
      ramLinkFactor * D_B + 160000 := by
  have hrBits : natFieldBits E.r' ≤ 400 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 195) (by
      have h := E.hr'; unfold immCapC at h; omega)) (by decide)
  have hSum1 : (E.p₁.map ramInstrBits).sum ≤ ramProgramBits E.p₁ := by
    unfold ramProgramBits; omega
  have hSum2 : (E.p₂.map ramInstrBits).sum ≤ ramProgramBits E.p₂ := by
    unfold ramProgramBits; omega
  have hLinkGe : 512 ≤ ramLinkFactor := by unfold ramLinkFactor; decide
  have hMul : 512 * D_B ≤ ramLinkFactor * D_B := Nat.mul_le_mul_right D_B hLinkGe
  have hB := E.hBits
  dsimp only [HybChainEnv.baseInstrBits]
  have hS12 : (E.p₁.map ramInstrBits).sum + (E.p₂.map ramInstrBits).sum ≤ D_B := by omega
  have h512 : 512 * ((E.p₁.map ramInstrBits).sum + (E.p₂.map ramInstrBits).sum) ≤
      ramLinkFactor * D_B := le_trans (Nat.mul_le_mul_left 512 hS12) hMul
  calc natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
          (512 * (E.p₂.map ramInstrBits).sum + 96000)
      = natFieldBits E.r' + 512 * ((E.p₁.map ramInstrBits).sum + (E.p₂.map ramInstrBits).sum) +
          156000 := by ring
    _ ≤ 400 + ramLinkFactor * D_B + 156000 :=
          Nat.add_le_add_right (Nat.add_le_add hrBits h512) 156000
    _ ≤ ramLinkFactor * D_B + 160000 := by omega

private theorem HybChainEnv.prol_codeLen_le
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) :
    2 * (E.p₁.map ramInstrBits).sum + 116 ≤ 2 * D_B + 120 := by
  have hSum1 : (E.p₁.map ramInstrBits).sum ≤ ramProgramBits E.p₁ := by
    unfold ramProgramBits; omega
  have hB := E.hBits
  omega

private theorem HybChainEnv.prol_totB_plus_guard
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    (saveTopSlot28 : Bool) (chainExtraTime : ℕ) :
    ((if saveTopSlot28 then 11 * wordsFor w 512 + 20 else 0) +
      (E.T_exec + E.c_exec * hybPrimQueryGlue + 12 * E.W_mp + 16200) +
      (q * (hybPrimQueryGlue + stage2SessExtraGlue (sessionIOBound ℓ qep n)
        (sessionGameAnsBound ℓ qep n)) + 11 + chainExtraTime)) +
      18 * E.c_exec + 16 ≤
    T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + chainExtraTime + 1000 := by
  have hw64 : 64 ≤ w := E.hWin.1
  have hW512 : wordsFor w 512 ≤ 8 := by
    have h1 : wordsFor w 512 ≤ wordsFor 64 512 := by
      unfold wordsFor
      simp only [show ¬ w = 0 by omega, show ¬ (64 : ℕ) = 0 by decide, ↓reduceIte]
      have hDiv : (512 + w - 1) / w ≤ 8 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        omega
      have h64 : (512 + 64 - 1) / 64 = 8 := by decide
      omega
    have h64 : wordsFor 64 512 = 8 := by unfold wordsFor; decide
    omega
  have hnAnsLe : sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n :=
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.1
  have hGlue : hybPrimQueryGlue + stage2SessExtraGlue (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) ≤ 84 * (sessionIOBound ℓ qep n + 1) + 1600 := by
    unfold hybPrimQueryGlue stage2SessExtraGlue
    omega
  have hQMul := Nat.mul_le_mul_left q hGlue
  have hSl := E.hSlack
  unfold hybPrimQueryGlue at hQMul ⊢
  cases saveTopSlot28 <;> simp <;> omega

/-- Inductive hybrid coroutine node at depth `d ≤ 8` with `eqOnHonest` semantic agreement, separate
adv/coin `SubSkel`s, prefix-query preservation, and chain-only `AmbPrimWords`. -/
private structure HybChainNodeHonest
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel_adv : SubSkel E.r'
  skel_coin : SubSkel E.r'
  hCallers_adv : skel_adv.numCallers ≤ 1 + 6 * d
  hCallers_coin : skel_coin.numCallers ≤ 1 + 6 * d
  hCodeLen_adv : skel_adv.codeLen ≤ 2 * D_B + 200 + d * B.codeSlack
  hCodeLen_coin : skel_coin.codeLen ≤ 2 * D_B + 200 + d * B.codeSlack
  hInstrBits_adv : skel_adv.instrBitsBound ≤ E.baseInstrBits + instrAcc
  hInstrBits_coin : skel_coin.instrBitsBound ≤ E.baseInstrBits + instrAcc
  sub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    AdvSubWhere (G := G) (hybAmbEnv_adv w ℓ Pt W_leaf bChal) ansG n_G qPred aIn E.r' w E.slotW
      (prefixCtxInitP0 w E.slotW o) d
  sub_coin : ∀ o : E.Ctx,
    AdvSubWhere (G := G) (hybCoinTopEnv w ℓ Pt).AE ansG n_G qPred aIn E.r' w E.slotW
      (prefixCtxInitP0 w E.slotW o) d
  hMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    SubMatchesSkel skel_adv (sub_adv W_leaf bChal o)
  hMatch_coin : ∀ o : E.Ctx, SubMatchesSkel skel_coin (sub_coin o)
  hInstr_adv_dflt : (sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).instrBitsBound ≤ skel_adv.instrBitsBound
  hInstr_coin_dflt : (sub_coin E.dfltCtx).instrBitsBound ≤ skel_coin.instrBitsBound
  hAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).aInLen = outInLen
  hAIn_coin : ∀ o : E.Ctx, (sub_coin o).aInLen = outInLen
  hTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hTime_coin : ∀ o : E.Ctx,
    (sub_coin o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hPref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        (stage2Comp E.p₂ o ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_adv W_leaf bChal o).comp a))
        (hybPrefPredSum w ℓ Pt G) q_sub
  hPref_coin : ∀ (o : E.Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        (stage2Comp E.p₂ o ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_coin o).comp a))
        (hybPrefPredSum w ℓ Pt G) q_sub
  hAW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_adv W_leaf bChal o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hAW_coin : ∀ (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_coin o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hQGame_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_adv W_leaf bChal (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hQGame_coin : ∀ (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_coin (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_adv W_leaf bChal (E.f_ctx y)).comp a))
        (A_sem y a)
  hEq_coin : ∀ (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_coin (E.f_ctx y)).comp a))
        (A_sem y a)

/-- Inductive hybrid coroutine node at depth `d ≤ 8` with full `eqOnAnsAt` semantic agreement. -/
private structure HybChainNode
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel_adv : SubSkel E.r'
  skel_coin : SubSkel E.r'
  hCallers_adv : skel_adv.numCallers ≤ 1 + 6 * d
  hCallers_coin : skel_coin.numCallers ≤ 1 + 6 * d
  hCodeLen_adv : skel_adv.codeLen ≤ 2 * D_B + 200 + d * B.codeSlack
  hCodeLen_coin : skel_coin.codeLen ≤ 2 * D_B + 200 + d * B.codeSlack
  hInstrBits_adv : skel_adv.instrBitsBound ≤ E.baseInstrBits + instrAcc
  hInstrBits_coin : skel_coin.instrBitsBound ≤ E.baseInstrBits + instrAcc
  sub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    AdvSubWhere (G := G) (hybAmbEnv_adv w ℓ Pt W_leaf bChal) ansG n_G qPred aIn E.r' w E.slotW
      (prefixCtxInitP0 w E.slotW o) d
  sub_coin : ∀ o : E.Ctx,
    AdvSubWhere (G := G) (hybCoinTopEnv w ℓ Pt).AE ansG n_G qPred aIn E.r' w E.slotW
      (prefixCtxInitP0 w E.slotW o) d
  hMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    SubMatchesSkel skel_adv (sub_adv W_leaf bChal o)
  hMatch_coin : ∀ o : E.Ctx, SubMatchesSkel skel_coin (sub_coin o)
  hInstr_adv_dflt : (sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).instrBitsBound ≤ skel_adv.instrBitsBound
  hInstr_coin_dflt : (sub_coin E.dfltCtx).instrBitsBound ≤ skel_coin.instrBitsBound
  hAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).aInLen = outInLen
  hAIn_coin : ∀ o : E.Ctx, (sub_coin o).aInLen = outInLen
  hTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hTime_coin : ∀ o : E.Ctx,
    (sub_coin o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hPref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        (stage2Comp E.p₂ o ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_adv W_leaf bChal o).comp a))
        (hybPrefPredSum w ℓ Pt G) q_sub
  hPref_coin : ∀ (o : E.Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        (stage2Comp E.p₂ o ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_coin o).comp a))
        (hybPrefPredSum w ℓ Pt G) q_sub
  hAW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_adv W_leaf bChal o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hAW_coin : ∀ (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_coin o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hQGame_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_adv W_leaf bChal (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hQGame_coin : ∀ (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_coin (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_adv W_leaf bChal (E.f_ctx y)).comp a))
        (A_sem y a)
  hEq_coin : ∀ (y : PrefixCtx × St), y ∈ support oa_ram →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_coin (E.f_ctx y)).comp a))
        (A_sem y a)

private def HybChainNode.toHonest
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    {E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram}
    {P : StageRelocPolicy} {B : SessRelocBudget P}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : HybChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    HybChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff
      instrAcc A_sem where
  hd_le := N.hd_le
  skel_adv := N.skel_adv
  skel_coin := N.skel_coin
  hCallers_adv := N.hCallers_adv
  hCallers_coin := N.hCallers_coin
  hCodeLen_adv := N.hCodeLen_adv
  hCodeLen_coin := N.hCodeLen_coin
  hInstrBits_adv := N.hInstrBits_adv
  hInstrBits_coin := N.hInstrBits_coin
  sub_adv := N.sub_adv
  sub_coin := N.sub_coin
  hMatch_adv := N.hMatch_adv
  hMatch_coin := N.hMatch_coin
  hInstr_adv_dflt := N.hInstr_adv_dflt
  hInstr_coin_dflt := N.hInstr_coin_dflt
  hAIn_adv := N.hAIn_adv
  hAIn_coin := N.hAIn_coin
  hTime_adv := N.hTime_adv
  hTime_coin := N.hTime_coin
  hPref_adv := N.hPref_adv
  hPref_coin := N.hPref_coin
  hAW_adv := N.hAW_adv
  hAW_coin := N.hAW_coin
  hQGame_adv := N.hQGame_adv
  hQGame_coin := N.hQGame_coin
  hEq_adv := fun W_leaf _ _ bChal y hy a => eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_adv W_leaf bChal y hy a)
  hEq_coin := fun y hy a => eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_coin y hy a)

private def HybChainNode.mono
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    {E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram}
    {P : StageRelocPolicy} {B : SessRelocBudget P}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn]
    {outInLen d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' instrAcc instrAcc' : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : HybChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (hInstr : instrAcc ≤ instrAcc') :
    HybChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff' instrAcc'
      A_sem where
  hd_le := N.hd_le
  skel_adv := N.skel_adv
  skel_coin := N.skel_coin
  hCallers_adv := N.hCallers_adv
  hCallers_coin := N.hCallers_coin
  hCodeLen_adv := N.hCodeLen_adv
  hCodeLen_coin := N.hCodeLen_coin
  hInstrBits_adv := le_trans N.hInstrBits_adv (Nat.add_le_add_left hInstr _)
  hInstrBits_coin := le_trans N.hInstrBits_coin (Nat.add_le_add_left hInstr _)
  sub_adv := N.sub_adv
  sub_coin := N.sub_coin
  hMatch_adv := N.hMatch_adv
  hMatch_coin := N.hMatch_coin
  hInstr_adv_dflt := N.hInstr_adv_dflt
  hInstr_coin_dflt := N.hInstr_coin_dflt
  hAIn_adv := N.hAIn_adv
  hAIn_coin := N.hAIn_coin
  hTime_adv := fun W_leaf _ _ bChal o =>
    le_trans (N.hTime_adv W_leaf bChal o)
      (Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
            (Nat.mul_le_mul_right _ hn))
          (Nat.mul_le_mul_right _ hqd)) _)
  hTime_coin := fun o =>
    le_trans (N.hTime_coin o)
      (Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
            (Nat.mul_le_mul_right _ hn))
          (Nat.mul_le_mul_right _ hqd)) _)
  hPref_adv := N.hPref_adv
  hPref_coin := N.hPref_coin
  hAW_adv := fun W_leaf _ _ bChal o a =>
    ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _)
      (N.hAW_adv W_leaf bChal o a)
  hAW_coin := fun o a =>
    ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _)
      (N.hAW_coin o a)
  hQGame_adv := N.hQGame_adv
  hQGame_coin := N.hQGame_coin
  hEq_adv := N.hEq_adv
  hEq_coin := N.hEq_coin

/-- Base `d = 0` `HybChainNode` wrapping `hybAdvSubOfStage2_{adv,coin}` (`c_acc = 0`). -/
private noncomputable def hybChainBase
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P) :
    HybChainNode E B (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y) where
  hd_le := Nat.zero_le _
  skel_adv := E.baseSkel_adv
  skel_coin := E.baseSkel_coin
  hCallers_adv := by dsimp only [HybChainEnv.baseSkel_adv]; rw [hybSkelOfStage2_numCallers]
  hCallers_coin := by dsimp only [HybChainEnv.baseSkel_coin]; rw [hybSkelOfStage2_numCallers]
  hCodeLen_adv := by
    have hC : E.baseSkel_adv.codeLen ≤ 2 * (E.p₂.map ramInstrBits).sum + 188 :=
      hybSkelOfStage2_codeLen_le
    have hSum2 : (E.p₂.map ramInstrBits).sum ≤ ramProgramBits E.p₂ := by
      unfold ramProgramBits; omega
    have hB := E.hBits
    omega
  hCodeLen_coin := by
    have hC : E.baseSkel_coin.codeLen ≤ 2 * (E.p₂.map ramInstrBits).sum + 188 :=
      hybSkelOfStage2_codeLen_le
    have hSum2 : (E.p₂.map ramInstrBits).sum ≤ ramProgramBits E.p₂ := by
      unfold ramProgramBits; omega
    have hB := E.hBits
    omega
  hInstrBits_adv := by
    dsimp only [HybChainEnv.baseSkel_adv, HybChainEnv.baseInstrBits]
    rw [hybSkelOfStage2_instrBitsBound]
  hInstrBits_coin := by
    dsimp only [HybChainEnv.baseSkel_coin, HybChainEnv.baseInstrBits]
    rw [hybSkelOfStage2_instrBitsBound]
  sub_adv := fun W_leaf _ _ bChal o => E.baseSub_adv W_leaf bChal o
  sub_coin := fun o => E.baseSub_coin o
  hMatch_adv := fun W_leaf _ _ bChal o =>
    subMatchesSkel_hybStage2_adv w ℓ W_leaf bChal _ _ E.p₂ _ _ _ _ _ o
  hMatch_coin := fun o =>
    subMatchesSkel_hybStage2_coin w ℓ _ _ E.p₂ _ _ _ _ _ o
  hInstr_adv_dflt := by
    dsimp only [HybChainEnv.baseSub_adv, advSubToWhere, HybChainEnv.baseSkel_adv]
    rw [hybAdvSubOfStage2_adv_instrBitsBound, hybSkelOfStage2_instrBitsBound]
  hInstr_coin_dflt := by
    dsimp only [HybChainEnv.baseSub_coin, advSubToWhere, HybChainEnv.baseSkel_coin]
    rw [hybAdvSubOfStage2_coin_instrBitsBound, hybSkelOfStage2_instrBitsBound]
  hAIn_adv := fun _ _ _ _ _ => hybAdvSubOfStage2_adv_aInLen
  hAIn_coin := fun _ => hybAdvSubOfStage2_coin_aInLen
  hTime_adv := fun _ _ _ _ o => by
    dsimp only [HybChainEnv.baseSub_adv, advSubToWhere, HybChainEnv.baseTime]
    rw [hybAdvSubOfStage2_adv_timeBudget]
    simp
  hTime_coin := fun o => by
    dsimp only [HybChainEnv.baseSub_coin, advSubToWhere, HybChainEnv.baseTime]
    rw [hybAdvSubOfStage2_coin_timeBudget]
    simp
  hPref_adv := fun _ _ _ _ o _ hQ () => by
    dsimp only [HybChainEnv.baseSub_adv, advSubToWhere]
    rw [hybAdvSubOfStage2_adv_comp]
    exact isQueryBoundP_liftMPrimToHybS0_pref hQ
  hPref_coin := fun o _ hQ () => by
    dsimp only [HybChainEnv.baseSub_coin, advSubToWhere]
    rw [hybAdvSubOfStage2_coin_comp]
    exact isQueryBoundP_liftMPrimToHybS0_pref hQ
  hAW_adv := fun _ _ _ _ o () => by
    dsimp only [HybChainEnv.baseSub_adv, advSubToWhere]
    rw [hybAdvSubOfStage2_adv_comp]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain
      (isQueryBoundP_mono_pred (liftMPrimToHybS0_zero_inr (w := w) (ℓ := ℓ)
        (nAns := sessionGameAnsBound ℓ qep n) (stage2Comp E.p₂ o ()))
        (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  hAW_coin := fun o () => by
    dsimp only [HybChainEnv.baseSub_coin, advSubToWhere]
    rw [hybAdvSubOfStage2_coin_comp]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain
      (isQueryBoundP_mono_pred (liftMPrimToHybS0_zero_inr (w := w) (ℓ := ℓ)
        (nAns := sessionGameAnsBound ℓ qep n) (stage2Comp E.p₂ o ()))
        (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  hQGame_adv := fun W_leaf _ _ bChal y hy () => by
    have hEq : eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
          ((E.baseSub_adv W_leaf bChal (E.f_ctx y)).comp ())) (A_sm_ram y) := by
      dsimp only [HybChainEnv.baseSub_adv, advSubToWhere]
      rw [hybAdvSubOfStage2_adv_comp, simPrimAdv_hybImpl_liftMPrimToHybS0]
      exact (E.hStage2Eq y hy).symm
    unfold eqOnAnsAt at hEq
    rw [hEq]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictAnsAt (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => true)
        (isQueryBoundP_mono_pred (E.hBaseAq y hy) (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hQGame_coin := fun y hy () => by
    have hEq : eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
          ((E.baseSub_coin (E.f_ctx y)).comp ())) (A_sm_ram y) := by
      dsimp only [HybChainEnv.baseSub_coin, advSubToWhere]
      rw [hybAdvSubOfStage2_coin_comp, simPrimAdv_hybImpl_liftMPrimToHybS0]
      exact (E.hStage2Eq y hy).symm
    unfold eqOnAnsAt at hEq
    rw [hEq]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictAnsAt (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => true)
        (isQueryBoundP_mono_pred (E.hBaseAq y hy) (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hEq_adv := fun _ _ _ _ y hy () => by
    dsimp only [HybChainEnv.baseSub_adv, advSubToWhere]
    rw [hybAdvSubOfStage2_adv_comp, simPrimAdv_hybImpl_liftMPrimToHybS0]
    exact (E.hStage2Eq y hy).symm
  hEq_coin := fun y hy () => by
    dsimp only [HybChainEnv.baseSub_coin, advSubToWhere]
    rw [hybAdvSubOfStage2_coin_comp, simPrimAdv_hybImpl_liftMPrimToHybS0]
    exact (E.hStage2Eq y hy).symm

private theorem hybStage_timeBank_and_wTime
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {qF c_map tBudget : ℕ} (hqF : qF ≤ q + 2) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (htB : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
      2048 * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 2048) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  obtain ⟨_, hTH_bank, hwTH, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  exact stage_timeBank_and_wTime_gen E.hℓ E.hqInst le_rfl hTH_bank hwTH hqF hcMap htB

/-- Opaque-`G` / opaque-`R_ref` core for `hybChainRefuse`. -/
private theorem hybChainRefuse_of_transducer
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    {ansPred : (gq : G.Domain) → G.Range gq → Prop}
    {A_in A_ref : PrefixCtx × St → OracleComp (unifSpec + G) Bool}
    (N₀ : HybChainNode E B G (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_in y))
    (G_geom : BankGeom w E.slotW)
    {R_ref : OracleRAMTransducer} {hrRef : R_ref.r ≤ 256}
    {InvRef : ℕ → RAMSnapshot R_ref.r → Prop}
    (hDesc : red1Bits R_ref < 1048576)
    (hLen : red1Len R_ref ≤ 405)
    (htI : R_ref.tInit = 16)
    (htS : R_ref.tStep = (RefuseParams.mk (sessRefuseCtCap ℓ) w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) q).stepBudget)
    (htF : R_ref.tFin = 16)
    (hCallAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
      (N₀.sub_adv W_leaf bChal o).numCallers + 3 < immCapC)
    (hCallCoin : ∀ o : E.Ctx, (N₀.sub_coin o).numCallers + 3 < immCapC)
    (S_coin : ∀ o : E.Ctx,
      Step1Spec (hybCoinTopEnv w ℓ Pt).AE (fun _ => sessionGameAnsBound ℓ qep n)
        (sessionIOBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n)
        (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
        (fun _ => True) ⟨0, by decide⟩ G_geom (N₀.sub_coin o) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ InvRef)
    (S_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
      Step1Spec (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (fun _ => sessionGameAnsBound ℓ qep n)
        (sessionIOBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n)
        (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
        (fun _ => True) ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal o) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ InvRef)
    (hSimAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (y : PrefixCtx × St), y ∈ support oa_ram →
      let comp_ref := (step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal (E.f_ctx y))
        (hCallAdv W_leaf bChal (E.f_ctx y)) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
        (S_adv W_leaf bChal (E.f_ctx y))).comp ()
      eqOnHonest G (fun _ => sessionGameAnsBound ℓ qep n) ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) comp_ref) (A_ref y) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) (fun _ => sessionGameAnsBound ℓ qep n))
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) comp_ref))
        (fun q' => q'.isRight = true) q)
    (hSimCoin : ∀ (y : PrefixCtx × St), y ∈ support oa_ram →
      let comp_ref := (step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_coin (E.f_ctx y))
        (hCallCoin (E.f_ctx y)) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
        (S_coin (E.f_ctx y))).comp ()
      eqOnHonest G (fun _ => sessionGameAnsBound ℓ qep n) ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) comp_ref) (A_ref y) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) (fun _ => sessionGameAnsBound ℓ qep n))
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) comp_ref))
        (fun q' => q'.isRight = true) q) :
    Nonempty (HybChainNodeHonest E B G (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0 ansPred 1 q 0 283 1 B.refuseInstr
      (fun y () => A_ref y)) := by
  let wsRef := advWire ℓ Pt G (gameOf G) () ()
  let nextCoin := fun o : E.Ctx =>
    P.step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_coin o) (hCallCoin o)
      R_ref hrRef wsRef 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_coin o)
  let nextAdv := fun {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    P.step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o)
      R_ref hrRef wsRef 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_adv W_leaf bChal o)
  let skelAdv₁ := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin₁ := skelOfAdvSub (nextCoin E.dfltCtx)
  have hNumC : 5 * 1048576 + 10000 ≤ B.codeSlack := B.hRefuseCode
  have hNumB : P.cost1 R_ref + 127000 ≤ B.refuseInstr := B.hRefuseInstr R_ref hDesc hLen
  have uI := stageUnitLen2_le_desc E.r' ⟨0, by decide⟩ hrRef R_ref.initP
  have uH := stageUnitLen2_le_desc E.r' ⟨0, by decide⟩ hrRef R_ref.handleP
  have uF := stageUnitLen2_le_desc E.r' ⟨0, by decide⟩ hrRef R_ref.finishP
  have hCodeAdv : skelAdv₁.codeLen ≤ 2 * D_B + 200 + 1 * B.codeSlack := by
    have h0Eq : (N₀.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).codeLen = N₀.skel_adv.codeLen :=
      (N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1
    have h0Le := N₀.hCodeLen_adv
    dsimp only [skelAdv₁, skelOfAdvSub, nextAdv]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
    rw [packBits_nil, h0Eq]; simp only [List.length_nil]
    dsimp only [red1Bits] at hDesc; omega
  have hCodeCoin : skelCoin₁.codeLen ≤ 2 * D_B + 200 + 1 * B.codeSlack := by
    have h0Eq : (N₀.sub_coin E.dfltCtx).codeLen = N₀.skel_coin.codeLen :=
      (N₀.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N₀.hCodeLen_coin
    dsimp only [skelCoin₁, skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
    rw [packBits_nil, h0Eq]; simp only [List.length_nil]
    dsimp only [red1Bits] at hDesc; omega
  have hBitsAdv : skelAdv₁.instrBitsBound ≤ E.baseInstrBits + B.refuseInstr := by
    have h0D := N₀.hInstr_adv_dflt
    have h0I := N₀.hInstrBits_adv
    dsimp only [skelAdv₁, skelOfAdvSub, nextAdv]
    rw [P.step1AdvSub_instrBitsBound]
    dsimp only [stageInCodeLen, passAInCodeLen]
    rw [packBits_nil]; simp only [List.length_nil]; omega
  have hBitsCoin : skelCoin₁.instrBitsBound ≤ E.baseInstrBits + B.refuseInstr := by
    have h0D := N₀.hInstr_coin_dflt
    have h0I := N₀.hInstrBits_coin
    dsimp only [skelCoin₁, skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_instrBitsBound]
    dsimp only [stageInCodeLen, passAInCodeLen]
    rw [packBits_nil]; simp only [List.length_nil]; omega
  have hTimeRef : ∀ (subC subT : ℕ), subC ≤ 1 →
      2 + stageInStepBound w (.constBits []) +
        stagePhaseCost w subC (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) R_ref.tInit ⟨0, 0, 512, 0⟩ +
        passAInStepBound .unitAIn + 1 + subT +
        q * (sessionIOBound ℓ qep n + 21 * w +
          stagePhaseCost w subC (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) R_ref.tStep ⟨0, 1, 512, 0⟩ + 25) +
        (stagePhaseCost w subC (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) R_ref.tFin ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
      subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
    intro subC subT hSubC
    rw [htI, htS, htF]
    exact refuseStep_time_le_gen G_geom.hw_lo G_geom.hw_hi E.hℓ le_rfl
      E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.1 hSubC
  exact ⟨
    { hd_le := by decide
      skel_adv := skelAdv₁
      skel_coin := skelCoin₁
      hCallers_adv := by
        dsimp only [skelAdv₁, skelOfAdvSub, nextAdv]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]
        have := N₀.hCallers_adv; omega
      hCallers_coin := by
        dsimp only [skelCoin₁, skelOfAdvSub, nextCoin]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N₀.hMatch_coin E.dfltCtx).1]
        have := N₀.hCallers_coin; omega
      hCodeLen_adv := hCodeAdv
      hCodeLen_coin := hCodeCoin
      hInstrBits_adv := hBitsAdv
      hInstrBits_coin := hBitsCoin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
            (N₀.hMatch_adv W_leaf bChal o)
            (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
            (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N₀.hMatch_coin E.dfltCtx) (N₀.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step1AdvSub_aInLen ..
      hAIn_coin := fun _ => P.step1AdvSub_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC0 : (N₀.sub_adv W_leaf bChal o).numCallers ≤ 1 := by
          rw [(N₀.hMatch_adv W_leaf bChal o).1]; simpa using N₀.hCallers_adv
        have hT0 := N₀.hTime_adv W_leaf bChal o
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0
        dsimp only [nextAdv]
        rw [P.step1AdvSub_timeBudget]
        exact le_trans (hTimeRef _ _ hC0)
          (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _) (Nat.le_add_right _ _))
      hTime_coin := fun o => by
        have hC0 : (N₀.sub_coin o).numCallers ≤ 1 := by
          rw [(N₀.hMatch_coin o).1]; simpa using N₀.hCallers_coin
        have hT0 := N₀.hTime_coin o
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0
        dsimp only [nextCoin]
        rw [P.step1AdvSub_timeBudget]
        exact le_trans (hTimeRef _ _ hC0)
          (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _) (Nat.le_add_right _ _))
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact hybStep1_prefixQB (hybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N₀.hPref_adv W_leaf bChal o q_sub hSub) ()
      hPref_coin := fun o q_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact hybStep1_prefixQB (hybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N₀.hPref_coin o q_sub hSub) ()
      hAW_adv := fun W_leaf _ _ bChal o () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hStep := hybStep1_chainWords_restrictAnsAt
          (hybAmbLiftWords_adv w ℓ W_leaf bChal (hybQWordsMax ℓ qep qInst n))
          (S_adv W_leaf bChal o) le_rfl le_rfl le_rfl
          (by
            have hPos : 3 ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
              Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ sessionIOBound ℓ qep n + 1)
            dsimp; unfold hybQWordsMax guardQWordsMax; omega)
          (N₀.hAW_adv W_leaf bChal o) ()
        exact ambPrimWords_mono (by simp) (by simp) hStep
      hAW_coin := fun o () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hStep := hybStep1_chainWords_restrictAnsAt
          (hybAmbLiftWords_coin w ℓ (hybQWordsMax ℓ qep qInst n))
          (S_coin o) le_rfl le_rfl le_rfl
          (by
            have hPos : 3 ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
              Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ sessionIOBound ℓ qep n + 1)
            dsimp; unfold hybQWordsMax guardQWordsMax; omega)
          (N₀.hAW_coin o) ()
        exact ambPrimWords_mono (by simp) (by simp) hStep
      hQGame_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (hSimAdv W_leaf bChal y hy).2
      hQGame_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (hSimCoin y hy).2
      hEq_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (hSimAdv W_leaf bChal y hy).1
      hEq_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (hSimCoin y hy).1 }⟩

/-- Hop `0 → 1`: `refuseCorrB0Transducer` on `HybChainEnv`. -/
private theorem hybChainRefuse
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (N₀ : HybChainNode E B (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y)) :
    Nonempty (HybChainNodeHonest E B (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0
      (SessHonestAns (sessRefuseCtCap ℓ) w) 1 q 0 283 1 B.refuseInstr
      (fun y () => refuseCorrB0 (A_sm_ram y))) := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hnAnsLe : nAns ≤ nIO := E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.1
  have hnAnsPos : 1 ≤ nAns := E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst le_rfl hnAnsLe hnAnsPos hTH_bank hwTH
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, nIO, nAns, q⟩
  have hSlotN : wordsFor w nIO ≤ E.slotW :=
    (hBuf nIO (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
      (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _)))).1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hQ64, hQSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans (Nat.le_add_right q 3) (Nat.le_mul_of_pos_left _ (by decide)))
  have hQFit : Fits w q := lt_of_lt_of_le hQ64 hPow64
  have hCallAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
      (N₀.sub_adv W_leaf bChal o).numCallers + 3 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N₀.hMatch_adv W_leaf bChal o).1]
    have := N₀.hCallers_adv; unfold immCapC; omega
  have hCallCoin : ∀ o : E.Ctx, (N₀.sub_coin o).numCallers + 3 < immCapC := by
    intro o; rw [(N₀.hMatch_coin o).1]
    have := N₀.hCallers_coin; unfold immCapC; omega
  have hDesc : red1Bits (refuseCorrB0Transducer M) < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB
    dsimp only [red1Bits]
    norm_num at h0; exact h0
  have hLen : red1Len (refuseCorrB0Transducer M) ≤ 405 :=
    (refuseCorrB0Transducer_len_eq M).le
  have hNEPrim := shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe
  exact hybChainRefuse_of_transducer E B N₀ G_geom hDesc hLen rfl rfl rfl hCallAdv hCallCoin
    (fun o => refuseCorrB0_step1Spec (hybCoinTopEnv w ℓ Pt).AE (hybCoin_liftSupp w ℓ)
      E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB (N₀.sub_coin o) hSlotN
      (E.hyb_initP0_pres o) (N₀.hAIn_coin o) hQFit hQSm hRefStepB hwRefStep)
    (fun W_leaf _ _ bChal o => refuseCorrB0_step1Spec (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (hybAdv_liftSupp w ℓ W_leaf bChal) E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB
      (N₀.sub_adv W_leaf bChal o) hSlotN (E.hyb_initP0_pres o) (N₀.hAIn_adv W_leaf bChal o)
      hQFit hQSm hRefStepB hwRefStep)
    (fun W_leaf _ _ bChal y hy => refuseCorrB0_sim_eqOnHonest (P := E.P_args)
      (hybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal) M hRefB (hCallAdv W_leaf bChal (E.f_ctx y))
      (refuseCorrB0_step1Spec (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (hybAdv_liftSupp w ℓ W_leaf bChal)
        E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB (N₀.sub_adv W_leaf bChal (E.f_ctx y)) hSlotN
        (E.hyb_initP0_pres (E.f_ctx y)) (N₀.hAIn_adv W_leaf bChal (E.f_ctx y))
        hQFit hQSm hRefStepB hwRefStep)
      (E.hBaseAq y hy) (E.hBaseFit y hy) (N₀.hEq_adv W_leaf bChal y hy ()))
    (fun y hy => refuseCorrB0_sim_eqOnHonest (P := E.P_args)
      (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem M hRefB (hCallCoin (E.f_ctx y))
      (refuseCorrB0_step1Spec (hybCoinTopEnv w ℓ Pt).AE (hybCoin_liftSupp w ℓ)
        E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB (N₀.sub_coin (E.f_ctx y)) hSlotN
        (E.hyb_initP0_pres (E.f_ctx y)) (N₀.hAIn_coin (E.f_ctx y))
        hQFit hQSm hRefStepB hwRefStep)
      (E.hBaseAq y hy) (E.hBaseFit y hy) (N₀.hEq_coin y hy ()))

/-- Parametric 1-stage `HybChainNodeHonest → HybChainNode` combinator. -/
private theorem hybChainStep1
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn)
    (j : Fin 8)
    (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map tBudget outInLen capB capI : ℕ}
    {R : OracleRAMTransducer}
    (toIn : E.Ctx → outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G_in) Bool}
    (N : HybChainNodeHonest E B G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF c_acc
      nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hkIOLe : k_io ≤ 2048)
    (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 1024)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain E.r')),
      InitBelow w (prefixCtxInitP0 w E.slotW o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w E.slotW (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : E.Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w (sessionIOBound ℓ qep n) qF qOut c_map tBudget E.P_args.impl R qPredIn qPredOut ansPredIn
      (sessPrimAllCapBudget ℓ))
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red1RelocCap P capB capI R) :
    Nonempty (HybChainNode E B G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1))
      (instrAcc + capI)
      (fun y x_out =>
        runAdv E.P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y)
          (toIn (E.f_ctx y) x_out))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := by unfold Fits at hFitIn2 ⊢; omega
  obtain ⟨hSlotOut, _, _⟩ := hBuf n_out (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, hFitTot2, hBufOut1⟩ := hBuf (n_out + nAns_out) hTotOutBuf
  have hFitTotOut : Fits w (n_out + nAns_out + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.le_add_right _ 2)) (le_trans (Nat.le_add_left _ 1) hBufOut1)
  have hPassAFits := passAFits_of_le_256 (w := w) (slotWords := E.slotW) paMode hPassALe
    fun a ha => by
      obtain ⟨hS, hF, _⟩ := hBuf a (le_bufBound_of_le_768 (le_trans ha (by norm_num : 256 ≤ 768)))
      exact ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hF), hS⟩
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hQFFit : Fits w qF := lt_of_lt_of_le hQF64 hPow64
  have htBMaj : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + 2048 * (qF + 1) * (nIO + 1) + 2048 :=
    le_trans htBLe
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add_right
            (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqInLe)) _) _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkIOLe)))
        (by decide : 1024 ≤ 2048))
  obtain ⟨hTBank1, hwTime1⟩ := hybStage_timeBank_and_wTime E hqFLe hcMapLe htBMaj
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen toIn inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut hInFits hInSmall hInSpec hIn4096
      E.hyb_initP0_pres hPassAFits hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
      (N.sub_adv W_leaf bChal o).numCallers + 3 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N.hMatch_adv W_leaf bChal o).1]
    clear hPow64 hwTime1; have := N.hCallers_adv; have := j.isLt; unfold immCapC; omega
  have hCallCoin : ∀ o : E.Ctx, (N.sub_coin o).numCallers + 3 < immCapC := by
    intro o; rw [(N.hMatch_coin o).1]
    clear hPow64 hwTime1; have := N.hCallers_coin; have := j.isLt; unfold immCapC; omega
  let S_coin := fun o : E.Ctx =>
    hMakeS (hybCoinTopEnv w ℓ Pt).AE (hybCoin_liftSupp w ℓ) o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    hMakeS (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (hybAdv_liftSupp w ℓ W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : E.Ctx =>
    P.step1AdvSub j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws outInLen (toIn o) inMode paMode
      qF Q_init Q_step Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    P.step1AdvSub j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws outInLen
      (toIn o) inMode paMode qF Q_init Q_step Q_fin (S_adv W_leaf bChal o)
  let skelAdv' := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin' := skelOfAdvSub (nextCoin E.dfltCtx)
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hPaStep : passAInStepBound paMode ≤ 5400 := by
    cases paMode with
    | unitAIn => simp [passAInStepBound]
    | slotAIn aLen => change aLen ≤ 256 at hPassALe; clear hPow64 hwTime1; simp [passAInStepBound]; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost1' : P.cost1 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost1_tighten]; exact hRedCap.2
  have uI := stageUnitLen2_le_desc E.r' j hr' R'.initP
  have uH := stageUnitLen2_le_desc E.r' j hr' R'.handleP
  have uF := stageUnitLen2_le_desc E.r' j hr' R'.finishP
  have hSC := B.codeLen_le hProgB'
  have hCodeAdv : skelAdv'.codeLen ≤ 2 * D_B + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).codeLen = N.skel_adv.codeLen :=
      (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen_adv
    dsimp only [skelAdv', skelOfAdvSub, nextAdv]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear * - h0Le uI uH uF hSC hInCodeLe hPaCode; omega
  have hCodeCoin : skelCoin'.codeLen ≤ 2 * D_B + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_coin E.dfltCtx).codeLen = N.skel_coin.codeLen :=
      (N.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen_coin
    dsimp only [skelCoin', skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear * - h0Le uI uH uF hSC hInCodeLe hPaCode; omega
  have hBitsAdv : skelAdv'.instrBitsBound ≤ E.baseInstrBits + (instrAcc + capI) := by
    have h0D := N.hInstr_adv_dflt
    have h0I := N.hInstrBits_adv
    dsimp only [skelAdv', skelOfAdvSub, nextAdv]
    rw [P.step1AdvSub_instrBitsBound]
    clear * - h0D h0I hCost1' hInCodeLe hPaCode; omega
  have hBitsCoin : skelCoin'.instrBitsBound ≤ E.baseInstrBits + (instrAcc + capI) := by
    have h0D := N.hInstr_coin_dflt
    have h0I := N.hInstrBits_coin
    dsimp only [skelCoin', skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_instrBitsBound]
    clear * - h0D h0I hCost1' hInCodeLe hPaCode; omega
  let dNIO := 2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)
  let dQuad := 2 * quad_in + 1
  have hTimeStep : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      2 + stageInStepBound w inMode +
        stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound paMode + 1 + subT +
        qF * (n_in + 21 * w + stagePhaseCost w subC n_out nAns_out tStep Q_step + 25) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) :=
    fun _ _ hSubC =>
      chainStep1_timeStep_le (j := j) G_geom.hw_hi le_rfl hSubC hqFLe hInStepLe hPassALe
        hbI hbS hbF hQGI hQGS hQGF hQP hwEx hTBnd htBLe hnInSplit hnOutSplit hnAnsOutSplit
  have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
      hybQWordsMax ℓ qep qInst n :=
    le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
      (hybQWordsMax_phase_le E.hqInst hcMapLe hqFLe le_rfl)
  have hwExStep : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
    le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)
  exact ⟨
    { hd_le := j.isLt
      skel_adv := skelAdv'
      skel_coin := skelCoin'
      hCallers_adv := by
        dsimp only [skelAdv', skelOfAdvSub, nextAdv]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]
        clear hPow64 hwTime1; have := N.hCallers_adv; omega
      hCallers_coin := by
        dsimp only [skelCoin', skelOfAdvSub, nextCoin]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N.hMatch_coin E.dfltCtx).1]
        clear hPow64 hwTime1; have := N.hCallers_coin; omega
      hCodeLen_adv := hCodeAdv
      hCodeLen_coin := hCodeCoin
      hInstrBits_adv := hBitsAdv
      hInstrBits_coin := hBitsCoin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
            (N.hMatch_adv W_leaf bChal o)
            (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
            (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step1AdvSub_aInLen ..
      hAIn_coin := fun _ => P.step1AdvSub_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC : (N.sub_adv W_leaf bChal o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers_adv
        have hT1 := hTimeStep _ (N.sub_adv W_leaf bChal o).timeBudget hC
        change (nextAdv W_leaf bChal o).timeBudget ≤ _
        dsimp only [nextAdv]; rw [P.step1AdvSub_timeBudget]
        dsimp only [step1AdvSub, R', tighten1]
        exact le_trans hT1 (chainTime_add_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o => by
        have hC : (N.sub_coin o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_coin o).1]; exact N.hCallers_coin
        have hT1 := hTimeStep _ (N.sub_coin o).timeBudget hC
        change (nextCoin o).timeBudget ≤ _
        dsimp only [nextCoin]; rw [P.step1AdvSub_timeBudget]
        dsimp only [step1AdvSub, R', tighten1]
        exact le_trans hT1 (chainTime_add_step (N.hTime_coin o))
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact hybStep1_prefixQB (hybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N.hPref_adv W_leaf bChal o q_sub hSub) x_out
      hPref_coin := fun o q_sub hSub x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact hybStep1_prefixQB (hybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N.hPref_coin o q_sub hSub) x_out
      hAW_adv := fun W_leaf _ _ bChal o x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hStep := hybStep1_chainWords_restrictAnsAt
          (hybAmbLiftWords_adv w ℓ W_leaf bChal (hybQWordsMax ℓ qep qInst n))
          (S_adv W_leaf bChal o) hbI hbS hbF hqMax (N.hAW_adv W_leaf bChal o) x_out
        exact ambPrimWords_mono (by clear * - hQP; omega)
          (by
            dsimp only [nIO] at hwExStep
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear * - hwExStep hAdd; omega)
          hStep
      hAW_coin := fun o x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hStep := hybStep1_chainWords_restrictAnsAt
          (hybAmbLiftWords_coin w ℓ (hybQWordsMax ℓ qep qInst n))
          (S_coin o) hbI hbS hbF hqMax (N.hAW_coin o) x_out
        exact ambPrimWords_mono (by clear * - hQP; omega)
          (by
            dsimp only [nIO] at hwExStep
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear * - hwExStep hAdd; omega)
          hStep
      hQGame_adv := fun W_leaf _ _ bChal y hy x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (hybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal)
          hNEOut (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy)
          (N.hEq_adv W_leaf bChal y hy) x_out (hIn4096 (E.f_ctx y) x_out)).2
      hQGame_coin := fun y hy x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem
          hNEOut (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_coin y hy)
          (N.hEq_coin y hy) x_out (hIn4096 (E.f_ctx y) x_out)).2
      hEq_adv := fun W_leaf _ _ bChal y hy x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (hybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal)
          hNEOut (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy)
          (N.hEq_adv W_leaf bChal y hy) x_out (hIn4096 (E.f_ctx y) x_out)).1
      hEq_coin := fun y hy x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem
          hNEOut (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_coin y hy)
          (N.hEq_coin y hy) x_out (hIn4096 (E.f_ctx y) x_out)).1 }⟩

/-- Shared-fuel 2-stage `HybChainNode → HybChainNode` combinator. -/
private theorem hybChainStep2
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {In : Type} [BitCodec In]
    (dIn : In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map capB capI : ℕ}
    {R : TwoStageRAMTransducer}
    (toIn : E.Ctx → Unit → In)
    (inMode : StageInMode)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : HybChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (x_out : Unit) (c : RAMCfg (linkRegs rChain E.r')),
      InitBelow w (prefixCtxInitP0 w E.slotW o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w E.slotW (j.val + 1)) 0 = BitCodec.encode x_out →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : E.Ctx) (x_out : Unit), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w (sessionIOBound ℓ qep n)
      qF qOut c_map (sessPhaseTimeMulti ℓ q qF c_map (sessionIOBound ℓ qep n)) E.P_args.impl R
      qPredIn qPredOut (sessPrimAllCapBudget ℓ))
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red2RelocCap P capB capI R) :
    Nonempty (HybChainNode E B G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2444) (quadCoeff + 5) (instrAcc + capI)
      (fun y () =>
        runAdv2 E.P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y)
          (toIn (E.f_ctx y) ()))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := by unfold Fits at hFitIn2 ⊢; omega
  obtain ⟨hSlotAnsIn, _, _⟩ := hBuf nAns_in
    (le_trans hnAnsInSplit
      (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _)))
  obtain ⟨hSlotOut, _, _⟩ := hBuf n_out (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, hFitTot2, _⟩ := hBuf (n_out + nAns_out) hTotOutBuf
  have hFitTotOut : Fits w (n_out + nAns_out + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.le_add_right _ 2))
      (le_trans (Nat.le_add_left _ 1) (hBuf (n_out + nAns_out) hTotOutBuf).2.2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hQFFit : Fits w qF := lt_of_lt_of_le hQF64 hPow64
  obtain ⟨hTBank, hwTime⟩ :=
    hybStage_timeBank_and_wTime (tBudget := sessPhaseTimeMulti ℓ q qF c_map nIO) E hqFLe hcMapLe
      (by
        unfold sessPhaseTimeMulti
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_right
              (Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1100 ≤ 2048))))
          (by decide : 1024 ≤ 2048))
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', hMakeS, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessAdv2Spec_to_step2Spec_ctx E.hLawPt hLawOut dIn j G_geom 0 toIn inMode
      hSlotIn hFitIn hAnsInLe hSlotAnsIn hSlotOut hAnsOutLe hFitTotOut hBufOut
      hInFits hInSmall hInSpec hIn4096 E.hyb_initP0_pres hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
      (N.sub_adv W_leaf bChal o).numCallers + 6 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N.hMatch_adv W_leaf bChal o).1]
    clear hPow64 hwTime; have := N.hCallers_adv; have := j.isLt; unfold immCapC; omega
  have hCallCoin : ∀ o : E.Ctx, (N.sub_coin o).numCallers + 6 < immCapC := by
    intro o; rw [(N.hMatch_coin o).1]
    clear hPow64 hwTime; have := N.hCallers_coin; have := j.isLt; unfold immCapC; omega
  let S_coin := fun o : E.Ctx =>
    hMakeS (hybCoinTopEnv w ℓ Pt).AE (hybCoin_liftSupp w ℓ) o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    hMakeS (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (hybAdv_liftSupp w ℓ W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : E.Ctx =>
    P.step2AdvSubShared j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws 0 (toIn o) inMode .unitAIn
      qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    P.step2AdvSubShared j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws 0
      (toIn o) inMode .unitAIn qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_adv W_leaf bChal o)
  let skelAdv' := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin' := skelOfAdvSub (nextCoin E.dfltCtx)
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost2' : P.cost2 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost2_tighten]; exact hRedCap.2
  have u1 := stageUnitLen2_le_desc E.r' j hr' R'.initP
  have u2 := stageUnitLen2_le_desc E.r' j hr' R'.handlePreP
  have u3 := stageUnitLen2_le_desc E.r' j hr' R'.resumeP
  have u4 := stageUnitLen2_le_desc E.r' j hr' R'.handlePostP
  have u5 := stageUnitLen2_le_desc E.r' j hr' R'.chDoneP
  have u6 := stageUnitLen2_le_desc E.r' j hr' R'.finishP
  have hSC := B.codeLen_le hProgB'
  have hCodeAdv : skelAdv'.codeLen ≤ 2 * D_B + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).codeLen = N.skel_adv.codeLen :=
      (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen_adv
    dsimp only [skelAdv', skelOfAdvSub, nextAdv]
    rw [P.step2AdvSubShared_codeLen]
    dsimp only [step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear * - h0Le u1 u2 u3 u4 u5 u6 hSC hInCodeLe; omega
  have hCodeCoin : skelCoin'.codeLen ≤ 2 * D_B + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_coin E.dfltCtx).codeLen = N.skel_coin.codeLen :=
      (N.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen_coin
    dsimp only [skelCoin', skelOfAdvSub, nextCoin]
    rw [P.step2AdvSubShared_codeLen]
    dsimp only [step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear * - h0Le u1 u2 u3 u4 u5 u6 hSC hInCodeLe; omega
  have hBitsAdv : skelAdv'.instrBitsBound ≤ E.baseInstrBits + (instrAcc + capI) := by
    have h0D := N.hInstr_adv_dflt
    have h0I := N.hInstrBits_adv
    dsimp only [skelAdv', skelOfAdvSub, nextAdv]
    rw [P.step2AdvSubShared_instrBitsBound]
    dsimp only [passAInCodeLen]
    clear * - h0D h0I hCost2' hInCodeLe; omega
  have hBitsCoin : skelCoin'.instrBitsBound ≤ E.baseInstrBits + (instrAcc + capI) := by
    have h0D := N.hInstr_coin_dflt
    have h0I := N.hInstrBits_coin
    dsimp only [skelCoin', skelOfAdvSub, nextCoin]
    rw [P.step2AdvSubShared_instrBitsBound]
    dsimp only [passAInCodeLen]
    clear * - h0D h0I hCost2' hInCodeLe; omega
  have hTimeStep2 : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      4 + stageInStepBound w inMode +
        stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound .unitAIn + 1 + subT +
        qF * (n_in + 21 * w +
          max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
              (stagePhaseCost w subC n_out nAns_out tPost Q_post) +
          nAns_in + 45) +
        (stagePhaseCost w subC n_out nAns_out tRes Q_res +
          stagePhaseCost w subC n_out nAns_out tCD Q_cd + 30) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + 2444 * ((q + 3) * (nIO + 1)) +
        5 * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) :=
    fun _ _ hSubC =>
      chainStep2_timeStep_le (j := j) G_geom.hw_hi le_rfl hSubC hqFLe hInStepLe
        hbI hbPr hbR hbPo hbC hbF hQGI hQGPr hQGR hQGPo hQGC hQGF hQP hwEx hTBnd
        hnInSplit hnAnsInSplit hnOutSplit hnAnsOutSplit
  have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
      hybQWordsMax ℓ qep qInst n :=
    le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
      (hybQWordsMax_phase_le E.hqInst hcMapLe hqFLe le_rfl)
  have hwExStep : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
    le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)
  exact ⟨
    { hd_le := j.isLt
      skel_adv := skelAdv'
      skel_coin := skelCoin'
      hCallers_adv := by
        dsimp only [skelAdv', skelOfAdvSub, nextAdv]
        rw [P.step2AdvSubShared_numCallers]
        dsimp only [step2AdvSubShared, step2AdvSubCore]
        rw [(N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]
        clear hPow64 hwTime; have := N.hCallers_adv; omega
      hCallers_coin := by
        dsimp only [skelCoin', skelOfAdvSub, nextCoin]
        rw [P.step2AdvSubShared_numCallers]
        dsimp only [step2AdvSubShared, step2AdvSubCore]
        rw [(N.hMatch_coin E.dfltCtx).1]
        clear hPow64 hwTime; have := N.hCallers_coin; omega
      hCodeLen_adv := hCodeAdv
      hCodeLen_coin := hCodeCoin
      hInstrBits_adv := hBitsAdv
      hInstrBits_coin := hBitsCoin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step2Shared_congr
          (subMatchesSkel_step2Shared_congr (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
            (N.hMatch_adv W_leaf bChal o)
            (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
            (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step2Shared_congr
          (subMatchesSkel_step2Shared_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step2AdvSubShared_aInLen ..
      hAIn_coin := fun _ => P.step2AdvSubShared_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC : (N.sub_adv W_leaf bChal o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers_adv
        have hT1 := hTimeStep2 _ (N.sub_adv W_leaf bChal o).timeBudget hC
        change (nextAdv W_leaf bChal o).timeBudget ≤ _
        dsimp only [nextAdv]; rw [P.step2AdvSubShared_timeBudget]
        dsimp only [step2AdvSubShared, step2AdvSubCore, R', tighten2]; simp only [↓reduceIte]
        exact le_trans hT1 (chainTime_add_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o => by
        have hC : (N.sub_coin o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_coin o).1]; exact N.hCallers_coin
        have hT1 := hTimeStep2 _ (N.sub_coin o).timeBudget hC
        change (nextCoin o).timeBudget ≤ _
        dsimp only [nextCoin]; rw [P.step2AdvSubShared_timeBudget]
        dsimp only [step2AdvSubShared, step2AdvSubCore, R', tighten2]; simp only [↓reduceIte]
        exact le_trans hT1 (chainTime_add_step (N.hTime_coin o))
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        exact hybStep2Shared_prefixQB (hybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N.hPref_adv W_leaf bChal o q_sub hSub) ()
      hPref_coin := fun o q_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        exact hybStep2Shared_prefixQB (hybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_hybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N.hPref_coin o q_sub hSub) ()
      hAW_adv := fun W_leaf _ _ bChal o () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        have hStep := hybStep2Shared_chainWords_restrictAnsAt
          (hybAmbLiftWords_adv w ℓ W_leaf bChal (hybQWordsMax ℓ qep qInst n))
          (S_adv W_leaf bChal o) hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_adv W_leaf bChal o) ()
        exact ambPrimWords_mono (by clear * - hQP; omega)
          (by
            dsimp only [nIO] at hwExStep
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear * - hwExStep hAdd; omega)
          hStep
      hAW_coin := fun o () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        have hStep := hybStep2Shared_chainWords_restrictAnsAt
          (hybAmbLiftWords_coin w ℓ (hybQWordsMax ℓ qep qInst n))
          (S_coin o) hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_coin o) ()
        exact ambPrimWords_mono (by clear * - hQP; omega)
          (by
            dsimp only [nIO] at hwExStep
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear * - hwExStep hAdd; omega)
          hStep
      hQGame_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args)
          (hybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy ())
          (N.hEq_adv W_leaf bChal y hy ()) () (hIn4096 (E.f_ctx y) ())).2
      hQGame_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args)
          (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_coin y hy ())
          (N.hEq_coin y hy ()) () (hIn4096 (E.f_ctx y) ())).2
      hEq_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args)
          (hybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy ())
          (N.hEq_adv W_leaf bChal y hy ()) () (hIn4096 (E.f_ctx y) ())).1
      hEq_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args)
          (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_coin y hy ())
          (N.hEq_coin y hy ()) () (hIn4096 (E.f_ctx y) ())).1 }⟩

/-- Unconditional challenge-query cap for `capInrChal q_chal` under `restrictAnsAt` (no prefix-query
hypothesis required). -/
private theorem isQueryBoundP_capInrChal_chal_only {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  induction X using OracleComp.inductionOn generalizing q_chal with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        rw [isQueryBoundP_qbind_p]
        refine ⟨Or.inl (by simp [liftPred]), fun r => ?_⟩
        change IsQueryBoundP (simulateQ _ (capInrChal q_chal (mx r))) _
          (if liftPred (clsPredTwoSum 1)
              (Sum.inl u : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
            q_chal - 1 else q_chal)
        have hIf : (if liftPred (clsPredTwoSum 1)
              (Sum.inl u : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
            q_chal - 1 else q_chal) = q_chal := by simp [liftPred]
        rw [hIf]
        exact ih r q_chal
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_p]
        refine ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun a => ?_⟩
        change IsQueryBoundP (simulateQ _ (capInrChal q_chal (mx a.1))) _
          (if liftPred (clsPredTwoSum 1)
              (Sum.inr (Sum.inl pq) : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
            q_chal - 1 else q_chal)
        have hIf : (if liftPred (clsPredTwoSum 1)
              (Sum.inr (Sum.inl pq) : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
            q_chal - 1 else q_chal) = q_chal := by simp [liftPred, clsPredTwoSum]
        rw [hIf]
        exact ih a.1 q_chal
      · cases q_chal with
        | zero => simp [capInrChal]
        | succ q' =>
            simp only [capInrChal, OracleComp.construct_query_bind,
              simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
            rw [isQueryBoundP_qbind_p]
            refine ⟨Or.inr (Nat.succ_pos q'), fun a => ?_⟩
            change IsQueryBoundP (simulateQ _ (capInrChal q' (mx a.1))) _
              (if liftPred (clsPredTwoSum 1)
                  (Sum.inr (Sum.inr wq) : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
                q' + 1 - 1 else q' + 1)
            have hIf : (if liftPred (clsPredTwoSum 1)
                  (Sum.inr (Sum.inr wq) : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Domain) = true then
                q' + 1 - 1 else q' + 1) = q' := by simp [liftPred, clsPredTwoSum]
            rw [hIf]
            exact ih a.1 q'

/-- Top-level guarded hybrid oracle-leaf closer via `hybGuardCloseAdvSub` + `hyb_mprimOracleLeaf_close`. -/
private theorem hybChainCloseAdv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : HybChainNode E B W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNEW : ShortAnsNonemptyAt W_leaf bChal)
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hTotWBuf : n_W + nAns_W ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hWCase :
      (q_chal ≤ q + 3 ∧
        n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hqChalMax : q_chal ≤ q_chal_max)
    (hcAccLe : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 16050)
    (hqdLe : quadCoeff ≤ 72)
    (hInstr : instrAcc ≤ B.maxInstr) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w
        (sessionTimeH ℓ qep qInst T_ki n) (sessionDescH B.D_sess D_B)
        q_chal_max (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram fun y => A_sem y ()) B_ram := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotQA1, hFitQA2, hBufQA2⟩ := hBuf (n_W + nAns_W) hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * E.slotW :=
    le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _⟩ := hBuf nAns_W (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.add_le_add_left (by decide : 1 ≤ 2) _))
      (le_trans (Nat.le_add_left _ 1) hBufQA2)
  have hFitQA : Fits w (n_W + nAns_W + 1) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_of_lt hFitQA2)
  have hCallerLe58 : N.skel_adv.numCallers ≤ 58 := by
    clear hPow64 hPow192; have := N.hCallers_adv; have := N.hd_le; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := hybAdvPrologue w ℓ W_leaf bChal
    (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr)
    G_geom N.hd_le hCallerLe58 E.ctx₀ E.p₁ E.p₂ chainExtraTime
    E.geom_and_exec_bounds.2.1 E.geom_and_exec_bounds.2.2.1
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.1 E.hWords₁ E.hHalts₁ E.hCanon₁
    (fun m₁ m₂ =>
      ⟨isQueryBoundP_mono_pred (E.hQBs m₁ m₂).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.2 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl⟩)
  have hProlNC : prol.numCallers = 1 := hybAdvPrologue_numCallers
  have hProlBase : prol.callerBase = N.skel_adv.numCallers := hybAdvPrologue_callerBase
  have hProlIB : prol.instrBitsBound = 512 * (E.p₁.map ramInstrBits).sum + 60000 :=
    hybAdvPrologue_instrBitsBound
  have hProlSubT : ∀ o, prol.subTime o = hybStage2SubTimeBudget nIO nAns o + chainExtraTime :=
    hybAdvPrologue_subTime
  have hProlTotB : prol.totalBudget =
      (E.T_exec + E.c_exec * hybPrimQueryGlue + 12 * E.W_mp + 16200) +
        (q * (hybPrimQueryGlue + stage2SessExtraGlue nIO nAns) + 11 + chainExtraTime) :=
    hybAdvPrologue_totalBudget
  have hProlComp : prol.comp () =
      liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) (E.ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := E.T_exec) (c_exec := E.c_exec)
          (W_mp := E.W_mp) (q_sm := q) (Sp := E.Sp) (n_sess := nIO) (nAns := nAns) (p₂ := E.p₂)
          E.ctx₀ <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none E.p₁ E.T_exec
            (RAMSnapshot.empty E.r') []) :=
    hybAdvPrologue_comp
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hq2 : q_chal ≤ 2 * (q + 3) := by
    rcases hWCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
    · exact h1
  have hFitQChal : Fits w q_chal :=
    lt_of_lt_of_le (q_lt_pow64_and_immCapC E.hq32 hq2).1 hPow64
  have hCallersFit : N.skel_adv.numCallers + prol.numCallers + 1 < 2 ^ 64 := by
    rw [hProlNC]; clear hPow64 hPow192; omega
  have hProgLenSmall : 1120 + 2 * (N.skel_adv.numCallers + prol.numCallers) +
      prol.codeLen + N.skel_adv.codeLen < immCapC := by
    have hDB : D_B < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen_adv; have hd8 := N.hd_le
    have hProlCL : prol.codeLen ≤ 2 * D_B + 120 :=
      le_trans hybAdvPrologue_codeLen_le (by have := E.prol_codeLen_le; omega)
    have hd58 : d * B.codeSlack ≤ 8 * B.codeSlack := Nat.mul_le_mul_right _ hd8
    have hNum := B.hCodeImm
    rw [hProlNC]
    clear hPow64 hPow192; omega
  have hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns) :=
    shortAnsNonemptyAt_of_falseAnsGame (SessGA ℓ)
      (fun _ => E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.2)
  have hPrefRaw : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (N.sub_adv W_leaf bChal o).comp ()))
      (hybPrefPredSum w ℓ Pt W_leaf) (E.c_exec + q) := by
    rw [hProlComp]
    exact isQueryBoundP_mono_pred
      (hybProl_prefixQueries_le_adv W_leaf bChal
        (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr) hSessNE E.ctx₀ E.p₁ E.p₂
        E.hHalts₁ E.hCanon₁
        (isQueryBoundP_mono_pred (E.hQBs E.T_exec 0).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
        (fun o => (N.sub_adv W_leaf bChal o).comp ())
        (fun o q_sub hSub => isQueryBoundP_mono_pred
          (N.hPref_adv W_leaf bChal o q_sub
            (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> exact h) le_rfl) ())
          (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl))
      (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl
  have hAWProl0 : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (prol.comp ())) 0 0 := by
    rw [hProlComp]
    exact hybChainWords_zero_of_noChain
      (isQueryBoundP_mono_pred (hybProl_zero_inr_adv W_leaf bChal (E.ctx₀, none) _)
        (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  have hAWRaw : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (N.sub_adv W_leaf bChal o).comp ()))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]
    have hB := ambPrimWords_bind_add hAWProl0 fun o _ => N.hAW_adv W_leaf bChal o ()
    dsimp only [nIO]
    exact ambPrimWords_mono (by omega) (by omega) hB
  have hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (N.sub_adv W_leaf bChal o).comp ()))
      (fun q' => liftPred (clsPredTwoSum 0) q' = true) ((E.c_exec + q) + c_acc) :=
    isQueryBoundP_cls0_of_pref_and_chain_adv hPrefRaw hAWRaw
  have hPrefCap : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
      (hybPrefPredSum w ℓ Pt W_leaf) (E.c_exec + q) := by
    rw [hProlComp]
    exact isQueryBoundP_mono_pred
      (hybProl_prefixQueries_le_adv W_leaf bChal
        (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr) hSessNE E.ctx₀ E.p₁ E.p₂
        E.hHalts₁ E.hCanon₁
        (isQueryBoundP_mono_pred (E.hQBs E.T_exec 0).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
        (fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))
        (fun o q_sub hSub => isQueryBoundP_mono_pred
          (isQueryBoundP_capInrChal_hyb q_chal _
            (isQueryBoundP_mono_pred
              (N.hPref_adv W_leaf bChal o q_sub
                (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> exact h) le_rfl) ())
              (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)).1
          (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl))
      (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl
  have hChalCap : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) q_chal := by
    rw [hProlComp, simulateQ_bind]
    exact isQueryBoundP_bind_zero_left
      (hybProl_noChal_adv bChal (E.ctx₀, none) _)
      fun o _ => isQueryBoundP_capInrChal_chal_only q_chal _
  have hAWCap : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w (hybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]
    have hB := ambPrimWords_bind_add hAWProl0 fun o _ =>
      hybChainWords_capInrChal q_chal _ (N.hAW_adv W_leaf bChal o ())
    dsimp only [nIO]
    exact ambPrimWords_mono (by omega) (by omega) hB
  let B_exec := 31 * sessionCostSum ℓ qep qInst
  have hBExecLe : B_exec ≤
      6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) := by
    dsimp only [B_exec]; omega
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
    chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW hBExecLe
  have hQLenEq : w * (hybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [hybQWordsMax_add_one]
  let B₀ := 18 * E.c_exec + guardChainB0 ℓ qep qInst n B_exec
  have hGuardB :
      Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.HybCompGuardBudget
        (Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo)
        (isScannedL3Adv ℓ) (guardQLenMax w ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
          (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
        B₀ := by
    have h0 := hybCompGuardBudget_of_chain_pref_chal_adv W_leaf bChal (isScannedL3Adv ℓ) G_geom.hw_lo
      hAWCap (isQueryBoundP_mono_pred hPrefCap (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)
      hChalCap
    rw [hQLenEq] at h0
    refine hybCompGuardBudget_mono ?_ h0
    have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
    have hqInst := E.hqInst
    have hd8 := N.hd_le
    have hDMul : (4 * d) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    dsimp only [B₀, B_exec, guardChainB0, nIO] at hDMul ⊢
    clear * - hcAccLe hq2 hCSLB hqInst hDMul
    omega
  have hSubTime : ∀ o, (N.sub_adv W_leaf bChal o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_adv W_leaf bChal o) (by
      rw [hProlSubT]
      dsimp only [chainExtraTime, nIO, HybChainEnv.baseTime]
      exact (by ring : _ = _).le)
  obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseAdvSub W_leaf bChal .l3Adv (guardClass0Spec_l3Adv ℓ Pt W_leaf bChal)
      E.hPtEq E.hkPt G_geom N.hd_le hLawW
      (shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybS0Cap E.hPtLe) hNEW)
      (shortAnsNonemptyAt_mprim_leaf E.hPtLe MP E.hP E.hSpqr hNEW)
      hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
      prol N.skel_adv (N.sub_adv W_leaf bChal) hProlBase (N.hMatch_adv W_leaf bChal)
      (N.hAIn_adv W_leaf bChal) hSubTime
      ((E.c_exec + q) + c_acc) q_chal hFitQPrim hFitQChal hCallersFit E.hr' hEllFit
      hProgLenSmall hAbortFit
      (by rw [hProlComp]; exact hybProl_noChal_adv bChal (E.ctx₀, none) _)
      hQBPrim hGuardB
  have hT_le :
      8 + prol.totalBudget +
        (q_chal * topChalStepCost w (N.skel_adv.numCallers + prol.numCallers) n_W nAns_W + 10) +
        B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤
      sessionTimeH ℓ qep qInst T_ki n := by
    have hPNC : prol.numCallers ≤ 1 := by rw [hProlNC]
    have hPTB : prol.totalBudget + 18 * E.c_exec + 16 ≤
        T_ki + q * (84 * (nIO + 1) + 1600) +
          (154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
            quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
          1000 := by
      rw [hProlTotB]
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using
        E.prol_totB_plus_guard false chainExtraTime
    have hRearr :
        8 + prol.totalBudget +
          (q_chal * topChalStepCost w (N.skel_adv.numCallers + prol.numCallers) n_W nAns_W + 10) +
          B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 =
        (8 + (prol.totalBudget + 18 * E.c_exec + 16) +
          (q_chal * topChalStepCost w (N.skel_adv.numCallers + prol.numCallers) n_W nAns_W + 10)) +
          (guardChainB0 ℓ qep qInst n B_exec + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n)) := by
      dsimp only [B₀]; ring
    rw [hRearr]
    exact le_trans (Nat.add_le_add_left hSlackLe _)
      (chainCloseAdv_time_le G_geom.hw_lo E.hℓ E.hqInst N.hd_le N.hCallers_adv hPNC
        hcAccLe hnIOLe hqdLe hWCase hPTB)
  have hD_le :
      natFieldBits E.r' + prol.instrBitsBound + N.skel_adv.instrBitsBound +
        500 * (515 + 2 * (N.skel_adv.numCallers + prol.numCallers)) + 800 + 1090000 ≤
      sessionDescH B.D_sess D_B := by
    have hIB := N.hInstrBits_adv
    have hProlD := E.prol_desc_le
    have hNum := B.closeAdv_l3_le hInstr
    have hCall : 500 * (515 + 2 * (N.skel_adv.numCallers + 1)) ≤ 500 * (515 + 2 * 59) :=
      Nat.mul_le_mul_left 500
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hCallerLe58 1)) 515)
    rw [hProlIB, hProlNC]
    unfold sessionDescH
    calc natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
            N.skel_adv.instrBitsBound + 500 * (515 + 2 * (N.skel_adv.numCallers + 1)) +
            800 + 1090000
        ≤ natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
            (E.baseInstrBits + instrAcc) + 500 * (515 + 2 * 59) +
            800 + 1090000 :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add_left hIB _) hCall) 800) 1090000
      _ = (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) + E.baseInstrBits) +
            instrAcc + 500 * (515 + 2 * 59) + 800 + 1090000 := by ring
      _ ≤ (ramLinkFactor * D_B + 160000) + instrAcc +
            500 * (515 + 2 * 59) + 800 + 1090000 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right hProlD instrAcc) _) 800) 1090000
      _ = ramLinkFactor * D_B +
            (160000 + instrAcc + 500 * (515 + 2 * 59) + 800 + 1090000) := by ring
      _ ≤ ramLinkFactor * D_B + B.D_sess := Nat.add_le_add_left hNum _
  exact hyb_mprimOracleLeaf_close
    (G_ctx := fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))
    E.hPtLe MP E.hP E.hSpqr E.hCtxDeq
    (by
      rw [hProlComp]
      exact (hybProl_sim_adv_eq_l3 w ℓ MP W_leaf (E.ctx₀, none) _).trans (E.hProlSim_adv W_leaf))
    (fun y hy =>
      (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP)
        (N.hQGame_adv W_leaf bChal y hy ())).trans (N.hEq_adv W_leaf bChal y hy ()))
    (isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    (isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    hTgt hEqG hqChalMax hT_le hQ_le hD_le

/-- Top-level guarded hybrid 1-stage PRG distinguisher closer via `hybGuardCloseCoin1` +
`hyb_mprimCoinLeaf_close`. -/
private theorem hybChainCloseCoin1
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer}
    (toIn : E.Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : HybChainNodeHonest E B G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 36)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain E.r')),
      InitBelow w (prefixCtxInitP0 w E.slotW o) j.val c →
      unpackWords w c.data.mem (topSlot28 w E.slotW) 512 = BitCodec.encode rc →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn ansPredIn
      (sessPrimAllCapBudget ℓ))
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red1CoinCap capB capCoinI R)
    (hCloseD : 160000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 59) + 30000 + 1090000 ≤
      B.D_sess) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (sessionDescH B.D_sess D_B) (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y)
            (toIn (E.f_ctx y) rc')) rc =ᵈ B_ram rc := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hFitIn2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hQFFit : Fits w qF := lt_of_lt_of_le hQF64 hPow64
  obtain ⟨hTBank1, hwTime1⟩ :=
    hybStage_timeBank_and_wTime (tBudget := sessPhaseTimeStd ℓ q qF c_map nIO) E hqFLe hcMapLe
      (by
        unfold sessPhaseTimeStd
        exact Nat.add_le_add
          (Nat.add_le_add le_rfl
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2048))))
          (by decide : 1024 ≤ 2048))
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := E.r') (initP0 := prefixCtxInitP0 w E.slotW)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hInFits hInSmall
      hInSpec hIn4096 E.hyb_initP0_pres hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe58 : N.skel_coin.numCallers ≤ 58 := by
    clear hPow64 hPow192 hwTime1; have := N.hCallers_coin; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := hybCoinPrologue w ℓ
    (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr)
    G_geom j.isLt
    E.geom_and_exec_bounds.2.2.2.2.2.2.1 E.geom_and_exec_bounds.2.2.2.2.2.2.2.1
    hCallerLe58 E.ctx₀ E.p₁ E.p₂ chainExtraTime
    E.geom_and_exec_bounds.2.1 E.geom_and_exec_bounds.2.2.1
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.1 E.hWords₁ E.hHalts₁ E.hCanon₁
    (fun m₁ m₂ =>
      ⟨isQueryBoundP_mono_pred (E.hQBs m₁ m₂).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.2 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl⟩)
  have hProlNC : prol.numCallers = 1 := hybCoinPrologue_numCallers
  have hProlBase : prol.callerBase = N.skel_coin.numCallers := hybCoinPrologue_callerBase
  have hProlIB : prol.instrBitsBound = 512 * (E.p₁.map ramInstrBits).sum + 60000 :=
    hybCoinPrologue_instrBitsBound
  have hProlSubT : ∀ o, prol.subTime o = hybStage2SubTimeBudget nIO nAns o + chainExtraTime :=
    hybCoinPrologue_subTime
  have hProlTotB : prol.totalBudget =
      (11 * wordsFor w 512 + 20) +
        (E.T_exec + E.c_exec * hybPrimQueryGlue + 12 * E.W_mp + 16200) +
        (q * (hybPrimQueryGlue + stage2SessExtraGlue nIO nAns) + 11 + chainExtraTime) :=
    hybCoinPrologue_totalBudget
  have hProlComp : ∀ rc, prol.comp rc =
      liftStage1ToOut (hybLiftMP_coin w ℓ) (E.ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := E.T_exec) (c_exec := E.c_exec)
          (W_mp := E.W_mp) (q_sm := q) (Sp := E.Sp) (n_sess := nIO) (nAns := nAns) (p₂ := E.p₂)
          E.ctx₀ <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none E.p₁ E.T_exec
            (RAMSnapshot.empty E.r') []) :=
    hybCoinPrologue_comp
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hCallersFit : N.skel_coin.numCallers + prol.numCallers + 3 < 2 ^ 64 := by
    rw [hProlNC]; clear hPow64 hPow192 hwTime1; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCoinI' : (ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP) +
      10000 * (R'.initP.length + R'.handleP.length + R'.finishP.length) ≤ capCoinI := hRedCap.2
  have hProgLenSmall : 1120 + 2 * (N.skel_coin.numCallers + prol.numCallers + 3) +
      prol.codeLen + N.skel_coin.codeLen + stageInCodeLen w inMode +
      stageUnitLen E.r' j hr' R'.initP + stageUnitLen E.r' j hr' R'.handleP +
      stageUnitLen E.r' j hr' R'.finishP < immCapC := by
    have hDB : D_B < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen_coin; have hj8 := j.isLt
    have hProlCL : prol.codeLen ≤ 2 * D_B + 120 :=
      le_trans hybCoinPrologue_codeLen_le E.prol_codeLen_le
    have uI := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.initP
    have uH := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.handleP
    have uF := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.finishP
    have hd58 : j.val * B.codeSlack ≤ 7 * B.codeSlack :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj8)
    have hNum := B.hCodeImmCoin
    rw [hProlNC]
    clear * - hDB hCL hProlCL uI uH uF hd58 hNum hProgB' hInCodeLe hCallerLe58
    omega
  have hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns) :=
    shortAnsNonemptyAt_of_falseAnsGame (SessGA ℓ)
      (fun _ => E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.2)
  have hPref : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF))
        (hybPrefPredCoin w ℓ Pt) (E.c_exec + q) := fun rc => by
    rw [hProlComp]
    exact isQueryBoundP_mono_pred
      (hybProl_prefixQueries_le_coin
        (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr) hSessNE E.ctx₀ E.p₁ E.p₂
        E.hHalts₁ E.hCanon₁
        (isQueryBoundP_mono_pred (E.hQBs E.T_exec 0).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
        (fun o => ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws
          (N.sub_coin o).comp (toIn o rc) qF)
        (fun o q_sub hSub => isQueryBoundP_mono_pred
          (hybCoin1_prefixQB S_c1 o
            (N.hPref_coin o q_sub
              (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> exact h) le_rfl) ()) rc)
          (by rintro (_ | (_ | _)) h <;> exact h) le_rfl))
      (by rintro (_ | (_ | _)) h <;> exact h) le_rfl
  have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
      hybQWordsMax ℓ qep qInst n :=
    le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
      (hybQWordsMax_phase_le E.hqInst hcMapLe hqFLe le_rfl)
  have hwExStep : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
    le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)
  have hAWProl0 : ∀ rc : BitVec 256 × BitVec 256,
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (hybQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (prol.comp rc)) 0 0 :=
    fun _ => by
      rw [hProlComp]
      exact hybChainWords_zero_coin_of_noChain
        (isQueryBoundP_mono_pred (hybProl_zero_inr_coin (E.ctx₀, none) _)
          (by rintro (_ | (_ | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  have hAWCoin : ∀ rc : BitVec 256 × BitVec 256,
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (hybQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF))
        (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1))) := fun rc => by
    rw [simulateQ_bind]
    have hB := ambPrimWords_bind_add (hAWProl0 rc) fun o _ =>
      hybCoin1_chainWords_restrictAnsAt S_c1 hbI hbS hbF hqMax o (N.hAW_coin o ()) rc
    refine ambPrimWords_mono (by clear * - hQP; omega) ?_ hB
    have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (nIO + 1)) +
        (64 * c_map + 4 * ((q + 3) * (nIO + 1))) =
        64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1)) := by ring
    dsimp only [nIO] at hwExStep hAdd ⊢
    clear * - hwExStep hAdd; omega
  have hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF))
        (fun q' => liftPred (clsPredOne 0) q' = true) ((E.c_exec + q) + (c_acc + c_map)) := fun rc =>
    isQueryBoundP_cls0_of_pref_and_chain_coin (hPref rc) (hAWCoin rc)
  let B_exec := 31 * sessionCostSum ℓ qep qInst
  have hBExecLe : B_exec ≤
      6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) := by
    dsimp only [B_exec]; omega
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
    chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW hBExecLe
  have hQLenEq : w * (hybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [hybQWordsMax_add_one]
  let B₀ := 18 * E.c_exec + guardChainB0 ℓ qep qInst n B_exec
  have hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.HybCompGuardBudget
        (Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.hybTargetMap_coin w ℓ G_geom.hw_lo)
        (isScannedL3Coin ℓ) (guardQLenMax w ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF))
        B₀ := fun rc _ => by
    have h0 := hybCompGuardBudget_of_chain_pref_coin (isScannedL3Coin ℓ) G_geom.hw_lo
      (hAWCoin rc) (isQueryBoundP_mono_pred (hPref rc) (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    rw [hQLenEq] at h0
    refine hybCompGuardBudget_mono ?_ h0
    have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
    have hqInst := E.hqInst
    have hj8 := j.isLt
    have hDMul : (4 * (j.val + 1)) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    dsimp only [B₀, B_exec, guardChainB0, nIO] at hDMul ⊢
    clear * - hcAccLe hCSLB hqInst hDMul
    omega
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_coin o) (by
      rw [hProlSubT]
      dsimp only [chainExtraTime, nIO, HybChainEnv.baseTime]
      exact (by ring : _ = _).le)
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin1 .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol N.skel_coin N.sub_coin hProlBase N.hMatch_coin N.hAIn_coin hSubTime
      R' hr' ws toIn inMode qF Q_init Q_step Q_fin S_c1 ((E.c_exec + q) + (c_acc + c_map))
      hFitQPrim hCallersFit E.hr' hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  have hT_le :
      let cBase := N.skel_coin.numCallers + prol.numCallers
      8 + prol.totalBudget +
        (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
          coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35) +
        B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤
      sessionTimeH ℓ qep qInst T_ki n := by
    intro cBase
    have hCBLe : cBase ≤ 50 := by
      dsimp only [cBase]; rw [hProlNC]
      clear hPow64 hPow192 hwTime1; have := N.hCallers_coin; have := j.isLt; omega
    have hPTB : prol.totalBudget + 18 * E.c_exec + 16 ≤
        T_ki + q * (84 * (nIO + 1) + 1600) +
          (154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
            quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
          1000 := by
      rw [hProlTotB]
      simpa only [↓reduceIte] using E.prol_totB_plus_guard true chainExtraTime
    have hRearr :
        8 + prol.totalBudget +
          (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
            qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
            coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35) +
          B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 =
        (8 + (prol.totalBudget + 18 * E.c_exec + 16) +
          (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
            qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
            coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35)) +
          (guardChainB0 ℓ qep qInst n B_exec + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n)) := by
      dsimp only [B₀]; ring
    rw [hRearr]
    refine le_trans (Nat.add_le_add_left hSlackLe _) ?_
    dsimp only [R', tighten1]
    exact chainCloseCoin1_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst le_rfl hCBLe hqFLe
      hInStepLe hbI hbS hbF hQP hwEx hTBnd hnInSplit hcAccLe hnIOLe hqdLe hPTB
  have hD_le :
      natFieldBits E.r' + prol.instrBitsBound + N.skel_coin.instrBitsBound +
        (ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP) +
        10000 * (R'.initP.length + R'.handleP.length + R'.finishP.length) +
        500 * stageInCodeLen w inMode + 500 * (525 + 2 * (N.skel_coin.numCallers + prol.numCallers)) +
        30000 + 1090000 ≤
      sessionDescH B.D_sess D_B := by
    have hIB := N.hInstrBits_coin
    have hProlD := E.prol_desc_le
    have hIC : 500 * stageInCodeLen w inMode ≤ 500 * 60 := Nat.mul_le_mul_left 500 hInCodeLe
    have hCall : 500 * (525 + 2 * (N.skel_coin.numCallers + 1)) ≤ 500 * (525 + 2 * 59) :=
      Nat.mul_le_mul_left 500
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hCallerLe58 1)) 525)
    rw [hProlIB, hProlNC]
    unfold sessionDescH
    calc natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
            N.skel_coin.instrBitsBound +
            (ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP) +
            10000 * (R'.initP.length + R'.handleP.length + R'.finishP.length) +
            500 * stageInCodeLen w inMode + 500 * (525 + 2 * (N.skel_coin.numCallers + 1)) +
            30000 + 1090000
        = (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
              N.skel_coin.instrBitsBound) +
            ((ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP) +
              10000 * (R'.initP.length + R'.handleP.length + R'.finishP.length)) +
            500 * stageInCodeLen w inMode + 500 * (525 + 2 * (N.skel_coin.numCallers + 1)) +
            30000 + 1090000 := by ring
      _ ≤ (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
              (E.baseInstrBits + instrAcc)) +
            capCoinI + 500 * 60 + 500 * (525 + 2 * 59) +
            30000 + 1090000 :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add_left hIB _) hCoinI') hIC) hCall)
            30000) 1090000
      _ = (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) + E.baseInstrBits) +
            instrAcc + (capCoinI + 500 * 60 + 500 * (525 + 2 * 59) +
              30000 + 1090000) := by ring
      _ ≤ (ramLinkFactor * D_B + 160000) + instrAcc +
            (capCoinI + 500 * 60 + 500 * (525 + 2 * 59) +
              30000 + 1090000) :=
          Nat.add_le_add_right (Nat.add_le_add_right hProlD instrAcc) _
      _ = ramLinkFactor * D_B +
            (160000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 59) +
              30000 + 1090000) := by ring
      _ ≤ ramLinkFactor * D_B + B.D_sess := Nat.add_le_add_left hCloseD _
  exact hyb_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.hCtxDeq
    (fun rc => by
      rw [hProlComp]
      exact (hybProl_sim_coin_eq_l3 w ℓ MP (E.ctx₀, none) _).trans E.hProlSim_coin)
    (fun y hy rc => coin1_sim_eq_runCoin (P := E.P_args) (hybCoin_sem E.hPtLe MP E.hP E.hSpqr)
      S_c1 hStepPred htI htS htF hQP (E.f_ctx y) (N.hEq_coin y hy ()) rc)
    hQPrim hTgt hEqG hT_le hQ_le hD_le

/-- Top-level guarded hybrid 2-stage PRG distinguisher closer via `hybGuardCloseCoin2` +
`hyb_mprimCoinLeaf_close`. -/
private theorem hybChainCloseCoin2
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : TwoStageRAMTransducer}
    (toIn : E.Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : HybChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 60)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain E.r')),
      InitBelow w (prefixCtxInitP0 w E.slotW o) j.val c →
      unpackWords w c.data.mem (topSlot28 w E.slotW) 512 = BitCodec.encode rc →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn
      (sessPrimAllCapBudget ℓ))
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red2CoinCap capB capCoinI R)
    (hInstrLe : instrAcc ≤ B.fsDepth4Max + B.tierXS_I)
    (hCapC : capCoinI ≤ B.coin2_S_I) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (sessionDescH B.D_sess D_B) (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin2 E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y)
            (toIn (E.f_ctx y) rc')) rc =ᵈ B_ram rc := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hFitIn2)
  obtain ⟨hSlotAnsIn, hFitAnsIn2, _⟩ := hBuf nAns_in
    (le_trans hnAnsInSplit
      (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _)))
  have hFitAnsIn1 : Fits w (nAns_in + 1) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) nAns_in) (Nat.le_of_lt hFitAnsIn2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hQFFit : Fits w qF := lt_of_lt_of_le hQF64 hPow64
  obtain ⟨hTBank, hwTime⟩ :=
    hybStage_timeBank_and_wTime (tBudget := sessPhaseTimePrg2 ℓ q qF c_map nIO) E hqFLe hcMapLe
      (by
        unfold sessPhaseTimePrg2
        exact Nat.add_le_add
          (Nat.add_le_add_right
            (Nat.add_le_add_right
              (Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _) _)
          le_rfl)
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', S_c2, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessCoin2Spec_to_coin2Spec (r_A := E.r') (initP0 := prefixCtxInitP0 w E.slotW)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hAnsInLe hSlotAnsIn
      hFitAnsIn1 hInFits hInSmall hInSpec hIn4096 E.hyb_initP0_pres hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe58 : N.skel_coin.numCallers ≤ 58 := by
    clear hPow64 hPow192 hwTime; have := N.hCallers_coin; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := hybCoinPrologue w ℓ
    (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr)
    G_geom j.isLt
    E.geom_and_exec_bounds.2.2.2.2.2.2.1 E.geom_and_exec_bounds.2.2.2.2.2.2.2.1
    hCallerLe58 E.ctx₀ E.p₁ E.p₂ chainExtraTime
    E.geom_and_exec_bounds.2.1 E.geom_and_exec_bounds.2.2.1
    E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.1 E.hWords₁ E.hHalts₁ E.hCanon₁
    (fun m₁ m₂ =>
      ⟨isQueryBoundP_mono_pred (E.hQBs m₁ m₂).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
       isQueryBoundP_mono_pred (E.hQBs m₁ m₂).2.2 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl⟩)
  have hProlNC : prol.numCallers = 1 := hybCoinPrologue_numCallers
  have hProlBase : prol.callerBase = N.skel_coin.numCallers := hybCoinPrologue_callerBase
  have hProlIB : prol.instrBitsBound = 512 * (E.p₁.map ramInstrBits).sum + 60000 :=
    hybCoinPrologue_instrBitsBound
  have hProlSubT : ∀ o, prol.subTime o = hybStage2SubTimeBudget nIO nAns o + chainExtraTime :=
    hybCoinPrologue_subTime
  have hProlTotB : prol.totalBudget =
      (11 * wordsFor w 512 + 20) +
        (E.T_exec + E.c_exec * hybPrimQueryGlue + 12 * E.W_mp + 16200) +
        (q * (hybPrimQueryGlue + stage2SessExtraGlue nIO nAns) + 11 + chainExtraTime) :=
    hybCoinPrologue_totalBudget
  have hProlComp : ∀ rc, prol.comp rc =
      liftStage1ToOut (hybLiftMP_coin w ℓ) (E.ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := E.T_exec) (c_exec := E.c_exec)
          (W_mp := E.W_mp) (q_sm := q) (Sp := E.Sp) (n_sess := nIO) (nAns := nAns) (p₂ := E.p₂)
          E.ctx₀ <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none E.p₁ E.T_exec
            (RAMSnapshot.empty E.r') []) :=
    hybCoinPrologue_comp
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hCallersFit : N.skel_coin.numCallers + prol.numCallers + 6 < 2 ^ 64 := by
    rw [hProlNC]; clear hPow64 hPow192 hwTime; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCoinI' : (ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
      10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
        R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) ≤ capCoinI := hRedCap.2
  have hProgLenSmall : 1220 + 2 * (N.skel_coin.numCallers + prol.numCallers + 6) +
      prol.codeLen + N.skel_coin.codeLen + stageInCodeLen w inMode +
      stageUnitLen E.r' j hr' R'.initP + stageUnitLen E.r' j hr' R'.handlePreP +
      stageUnitLen E.r' j hr' R'.resumeP + stageUnitLen E.r' j hr' R'.handlePostP +
      stageUnitLen E.r' j hr' R'.chDoneP + stageUnitLen E.r' j hr' R'.finishP < immCapC := by
    have hDB : D_B < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen_coin; have hj8 := j.isLt
    have hProlCL : prol.codeLen ≤ 2 * D_B + 120 :=
      le_trans hybCoinPrologue_codeLen_le E.prol_codeLen_le
    have u1 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.initP
    have u2 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.handlePreP
    have u3 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.resumeP
    have u4 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.handlePostP
    have u5 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.chDoneP
    have u6 := stageUnitLen_le_two_bits (r_A := E.r') j hr' R'.finishP
    have hd58 : j.val * B.codeSlack ≤ 7 * B.codeSlack :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj8)
    have hNum := B.hCodeImmCoin
    rw [hProlNC]
    clear * - hDB hCL hProlCL u1 u2 u3 u4 u5 u6 hd58 hNum hProgB' hInCodeLe hCallerLe58
    omega
  have hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns) :=
    shortAnsNonemptyAt_of_falseAnsGame (SessGA ℓ)
      (fun _ => E.geom_and_exec_bounds.2.2.2.2.2.2.2.2.2.2.2)
  have hPref : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF qF))
        (hybPrefPredCoin w ℓ Pt) (E.c_exec + q) := fun rc => by
    rw [hProlComp]
    exact isQueryBoundP_mono_pred
      (hybProl_prefixQueries_le_coin
        (mprim_shortAnsNonempty E.hPtLe MP E.hP E.hSpqr) hSessNE E.ctx₀ E.p₁ E.p₂
        E.hHalts₁ E.hCanon₁
        (isQueryBoundP_mono_pred (E.hQBs E.T_exec 0).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
        (fun o => ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws
          (N.sub_coin o).comp (toIn o rc) qF qF)
        (fun o q_sub hSub => isQueryBoundP_mono_pred
          (hybCoin2_prefixQB S_c2 o
            (N.hPref_coin o q_sub
              (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> exact h) le_rfl) ()) rc)
          (by rintro (_ | (_ | _)) h <;> exact h) le_rfl))
      (by rintro (_ | (_ | _)) h <;> exact h) le_rfl
  have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
      hybQWordsMax ℓ qep qInst n :=
    le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
      (hybQWordsMax_phase_le E.hqInst hcMapLe hqFLe le_rfl)
  have hwExStep : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
    le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)
  have hAWProl0 : ∀ rc : BitVec 256 × BitVec 256,
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (hybQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (prol.comp rc)) 0 0 :=
    fun _ => by
      rw [hProlComp]
      exact hybChainWords_zero_coin_of_noChain
        (isQueryBoundP_mono_pred (hybProl_zero_inr_coin (E.ctx₀, none) _)
          (by rintro (_ | (_ | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  have hAWCoin : ∀ rc : BitVec 256 × BitVec 256,
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (hybQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF qF))
        (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1))) := fun rc => by
    rw [simulateQ_bind]
    have hB := ambPrimWords_bind_add (hAWProl0 rc) fun o _ =>
      hybCoin2_chainWords_restrictAnsAt S_c2 hbI hbPr hbR hbPo hbC hbF hqMax o (N.hAW_coin o ()) rc
    refine ambPrimWords_mono (by clear * - hQP; omega) ?_ hB
    have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (nIO + 1)) +
        (64 * c_map + 4 * ((q + 3) * (nIO + 1))) =
        64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1)) := by ring
    dsimp only [nIO] at hwExStep hAdd ⊢
    clear * - hwExStep hAdd; omega
  have hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF qF))
        (fun q' => liftPred (clsPredOne 0) q' = true) ((E.c_exec + q) + (c_acc + c_map)) := fun rc =>
    isQueryBoundP_cls0_of_pref_and_chain_coin (hPref rc) (hAWCoin rc)
  let B_exec := 31 * sessionCostSum ℓ qep qInst
  have hBExecLe : B_exec ≤
      6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) := by
    dsimp only [B_exec]; omega
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
    chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW hBExecLe
  have hQLenEq : w * (hybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [hybQWordsMax_add_one]
  let B₀ := 18 * E.c_exec + guardChainB0 ℓ qep qInst n B_exec
  have hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.HybCompGuardBudget
        (Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim.hybTargetMap_coin w ℓ G_geom.hw_lo)
        (isScannedL3Coin ℓ) (guardQLenMax w ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF qF))
        B₀ := fun rc _ => by
    have h0 := hybCompGuardBudget_of_chain_pref_coin (isScannedL3Coin ℓ) G_geom.hw_lo
      (hAWCoin rc) (isQueryBoundP_mono_pred (hPref rc) (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    rw [hQLenEq] at h0
    refine hybCompGuardBudget_mono ?_ h0
    have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
    have hqInst := E.hqInst
    have hj8 := j.isLt
    have hDMul : (4 * (j.val + 1)) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    dsimp only [B₀, B_exec, guardChainB0, nIO] at hDMul ⊢
    clear * - hcAccLe hCSLB hqInst hDMul
    omega
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_coin o) (by
      rw [hProlSubT]
      dsimp only [chainExtraTime, nIO, HybChainEnv.baseTime]
      exact (by ring : _ = _).le)
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin2 .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol N.skel_coin N.sub_coin hProlBase N.hMatch_coin N.hAIn_coin hSubTime
      R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2
      ((E.c_exec + q) + (c_acc + c_map))
      hFitQPrim hCallersFit E.hr' hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  have hT_le :
      let cBase := N.skel_coin.numCallers + prol.numCallers
      8 + prol.totalBudget +
        (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
          (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
          25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
          coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20) +
        B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤
      sessionTimeH ℓ qep qInst T_ki n := by
    intro cBase
    have hCBLe : cBase ≤ 50 := by
      dsimp only [cBase]; rw [hProlNC]
      clear hPow64 hPow192 hwTime; have := N.hCallers_coin; have := j.isLt; omega
    have hPTB : prol.totalBudget + 18 * E.c_exec + 16 ≤
        T_ki + q * (84 * (nIO + 1) + 1600) +
          (154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
            quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
          1000 := by
      rw [hProlTotB]
      simpa only [↓reduceIte] using E.prol_totB_plus_guard true chainExtraTime
    have hRearr :
        8 + prol.totalBudget +
          (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
            qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
            (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
            qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
            25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
            coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20) +
          B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 =
        (8 + (prol.totalBudget + 18 * E.c_exec + 16) +
          (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
            qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
            (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
            qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
            25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
            coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20)) +
          (guardChainB0 ℓ qep qInst n B_exec + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n)) := by
      dsimp only [B₀]; ring
    rw [hRearr]
    refine le_trans (Nat.add_le_add_left hSlackLe _) ?_
    dsimp only [R', tighten2]
    exact chainCloseCoin2_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst le_rfl hCBLe hqFLe
      hInStepLe hbI hbPr hbR hbPo hbC hbF hQP hwEx hTBnd hnInSplit hnAnsInSplit
      hcAccLe hnIOLe hqdLe hPTB
  have hD_le :
      natFieldBits E.r' + prol.instrBitsBound + N.skel_coin.instrBitsBound +
        (ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
          ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
        10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
          R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) +
        500 * stageInCodeLen w inMode + 500 * (615 + 2 * (N.skel_coin.numCallers + prol.numCallers)) +
        60000 + 1090000 ≤
      sessionDescH B.D_sess D_B := by
    have hIB := N.hInstrBits_coin
    have hProlD := E.prol_desc_le
    have hNum := B.closeCoin2_l3_le hInstrLe hCapC
    have hIC : 500 * stageInCodeLen w inMode ≤ 500 * 60 := Nat.mul_le_mul_left 500 hInCodeLe
    have hCall : 500 * (615 + 2 * (N.skel_coin.numCallers + 1)) ≤ 500 * (615 + 2 * 59) :=
      Nat.mul_le_mul_left 500
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hCallerLe58 1)) 615)
    rw [hProlIB, hProlNC]
    unfold sessionDescH
    calc natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
            N.skel_coin.instrBitsBound +
            (ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
              ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
            10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
              R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) +
            500 * stageInCodeLen w inMode + 500 * (615 + 2 * (N.skel_coin.numCallers + 1)) +
            60000 + 1090000
        = (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
              N.skel_coin.instrBitsBound) +
            ((ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
                ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
              10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
                R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length)) +
            500 * stageInCodeLen w inMode + 500 * (615 + 2 * (N.skel_coin.numCallers + 1)) +
            60000 + 1090000 := by ring
      _ ≤ (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) +
              (E.baseInstrBits + instrAcc)) +
            capCoinI + 500 * 60 + 500 * (615 + 2 * 59) +
            60000 + 1090000 :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add_left hIB _) hCoinI') hIC) hCall)
            60000) 1090000
      _ = (natFieldBits E.r' + (512 * (E.p₁.map ramInstrBits).sum + 60000) + E.baseInstrBits) +
            instrAcc + (capCoinI + 500 * 60 + 500 * (615 + 2 * 59) +
              60000 + 1090000) := by ring
      _ ≤ (ramLinkFactor * D_B + 160000) + instrAcc +
            (capCoinI + 500 * 60 + 500 * (615 + 2 * 59) +
              60000 + 1090000) :=
          Nat.add_le_add_right (Nat.add_le_add_right hProlD instrAcc) _
      _ = ramLinkFactor * D_B +
            (160000 + instrAcc + capCoinI + 500 * 60 + 500 * (615 + 2 * 59) +
              60000 + 1090000) := by ring
      _ ≤ ramLinkFactor * D_B + B.D_sess := Nat.add_le_add_left hNum _
  exact hyb_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.hCtxDeq
    (fun rc => by
      rw [hProlComp]
      exact (hybProl_sim_coin_eq_l3 w ℓ MP (E.ctx₀, none) _).trans E.hProlSim_coin)
    (fun y hy rc => coin2_sim_eq_runCoin2 (P := E.P_args) (hybCoin_sem E.hPtLe MP E.hP E.hSpqr)
      S_c2 htI htPr htR htPo htC htF hQP (E.f_ctx y) (N.hEq_coin y hy ()) rc)
    hQPrim hTgt hEqG hT_le hQ_le hD_le

end HybChainEngine


/-! ## §3. Full `35`-Leaf `sessMixMapsPurePreds_hyb` Assembly -/

section Full35LeafHybAssembly

private theorem deqOnAnsAt_prefixAdvAvg_congr {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bW : W.Domain → ℕ} {Y : Type} {oa : ProbComp Y}
    {D₁ D₂ : Y → OracleComp (unifSpec + W) Bool}
    (h : ∀ y ∈ support oa, D₁ y = D₂ y) :
    deqOnAnsAt (spec := W) bW (prefixAdvAvg oa D₂) (prefixAdvAvg oa D₁) := by
  let J : ProbComp (Y × Y) := (fun y => (y, y)) <$> oa
  exact deqOnAnsAt_prefixAdvAvg_of_joint J
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    D₂ D₁ fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [h y hy]
      exact deqOnAnsAt.of_eqOnAnsAt rfl

private theorem deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bW : W.Domain → ℕ} {Y : Type} {oa : ProbComp Y}
    {D₁ D₂ : Y → OracleComp (unifSpec + W) Bool}
    (h : ∀ y ∈ support oa, eqOnAnsAt (spec := W) bW (D₁ y) (D₂ y)) :
    deqOnAnsAt (spec := W) bW (prefixAdvAvg oa D₂) (prefixAdvAvg oa D₁) := by
  let J : ProbComp (Y × Y) := (fun y => (y, y)) <$> oa
  exact deqOnAnsAt_prefixAdvAvg_of_joint J
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    D₂ D₁ fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      exact deqOnAnsAt.of_eqOnAnsAt (h y hy).symm

private theorem deq_prefixPrgAvg_congr {Y : Type} {oa : ProbComp Y}
    {D₁ D₂ : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (h : ∀ y ∈ support oa, D₁ y = D₂ y) (rc : BitVec 256 × BitVec 256) :
    prefixPrgAvg oa D₂ rc =ᵈ prefixPrgAvg oa D₁ rc := by
  let J : ProbComp (Y × Y) := (fun y => (y, y)) <$> oa
  exact deq_bind_of_joint J
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    (fun y => D₂ y rc) (fun y => D₁ y rc) fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [h y hy]

private theorem sessMixMapsPurePreds_hyb
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_B c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (sessionDescH B.D_sess D_B) q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R)
      A_sm_ram := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hGe12 : ∀ R₀ : OracleRAMTransducer, 12 ≤ red1Bits R₀ := fun R₀ => by
    unfold red1Bits ramProgramBits natFieldBits; omega
  have h0 := hCaps.hop2PrgRedK 0 (by decide)
  have hDummy := dummyEmptyRed1_coinCap
    (le_trans (hGe12 _) h0.1) (le_trans (hGe12 _) (le_trans (Nat.le_add_right _ _) h0.2))
  let D : SessMixDriver E.Ctx (PrefixCtx × St) E.P_args w n qep q qInst
      (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) E.slotW
      oa_ram (fun y => y.1.1) (fun y => y.1.2.1) (fun y => y.1.2.2) A_sm_ram
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (sessionDescH B.D_sess D_B) q (c_pref + sessionPrimCap ℓ qep qInst))
      (sessPrimAllCapBudget ℓ) B :=
    { hLawPt := E.hLawPt
      hPtLe := E.hPtLe
      hWin := E.hWin
      hℓ := E.hℓ
      hqInst := E.hqInst
      hnRed := le_rfl
      G_geom := G_geom
      hSlot768 := (hBuf 768 (le_bufBound_of_le_768 le_rfl)).1
      ctxOf := Prod.fst
      f_ctx := E.f_ctx
      hCtxEq := fun y _ => E.f_ctx_fst y
      Node := fun G _ _ _ ansG n_G qPred aIn _ outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (HybChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      NodeHonest := fun G _ _ _ ansG n_G qPred aIn _ outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (HybChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      toHonest := fun ansPred ⟨N⟩ => ⟨N.toHonest ansPred⟩
      mono := fun ⟨N⟩ hn hqd hI => ⟨N.mono le_rfl hn hqd hI⟩
      base := ⟨hybChainBase E B⟩
      refuse := fun ⟨N₀⟩ => hybChainRefuse E B N₀
      step1 := fun hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          ⟨N⟩ hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          hFits hSmall hCode hStep hInSpec hIn4096 hPa hSpec hCapBL hRedCap =>
        hybChainStep1 E B hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          N hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          hFits hSmall hCode hStep (fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx)
          hIn4096 hPa hSpec hCapBL hRedCap
      step2 := fun hLawOut hNEOut dIn j toIn inMode
          ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap =>
        hybChainStep2 E B hLawOut hNEOut dIn j toIn inMode
          N hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          hFits hSmall hCode hStep (fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx)
          hIn4096 hSpec hCapBL hRedCap
      OracleCert := fun W _ _ bW qMax D =>
        ∃ B_ram : OracleComp (unifSpec + W) Bool,
          IsQueryBoundP B_ram (fun q' => q' matches .inr _) qMax ∧
          SessMPrimOracleAdvRAMWithin ℓ Pt W bW MP w
            (sessionTimeH ℓ qep qInst T_ki n) (sessionDescH B.D_sess D_B)
            qMax (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
          deqOnAnsAt (spec := W) bW (prefixAdvAvg oa_ram D) B_ram
      oracleCert_congr := fun ⟨B_ram, hQB, hW, hD⟩ hEq =>
        ⟨B_ram, hQB, hW, (deqOnAnsAt_prefixAdvAvg_congr hEq).trans hD⟩
      closeAdv := fun ⟨N⟩ hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI =>
        hybChainCloseAdv E B _ _ N hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI
      close_cka := fun D ⟨B_ram, hQB, hW, hD⟩ =>
        ⟨prefixAdvAvg oa_ram D, B_ram, AdvEq.refl _,
          isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hW, hD⟩
      close_prng := fun D ⟨B_ram, hQB, hW, hD⟩ =>
        ⟨prefixAdvAvg oa_ram D, B_ram, AdvEq.refl _,
          isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hW, hD⟩
      close_saltPrf := fun D ⟨B_ram, _, hW, hD⟩ =>
        ⟨prefixPrfAvg oa_ram D, B_ram, AdvEq.refl _, hW, hD⟩
      close_multiWireOtcca := fun _ D_sem ⟨B_ram, _, hW, hD⟩ hEq =>
        ⟨prefixAdvAvg oa_ram D_sem, B_ram, fun _ => by rfl, hW,
          (deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt hEq).trans hD⟩
      hPrepBounds := prependIdsSlotParams_boundsOK E.hWin E.hℓ E.hqInst E.hW le_rfl
      hPrepSpec := fun hqF =>
        prependIdsSlot_sessAdv1Spec (Pt := Pt) (c_map := 0) E.hLawPt E.hWin E.hℓ E.hqInst E.hW
          le_rfl hqF E.P_args.impl (shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe)
      hPrepRun := fun {_ _ _ _ A_slot} ⟨N6⟩ y hy => by
        have hEqSlot := N6.hEq_coin y hy ()
        have hQBSlot :
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ))
                (A_slot y ()))
              (fun q' => q'.isRight = true) (fsQ q) := by
          rw [← hEqSlot]
          exact N6.hQGame_coin y hy ()
        have hShortSlot :=
          allGameQueriesShortOn_of_sub_eq (hybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem.ambShort
            ((N6.sub_coin (E.f_ctx y)).hShort ()) hEqSlot
        exact runAdv_prependIdsSlot_eqOnAnsAt E.hLawPt E.hWin E.hℓ E.hqInst E.hW le_rfl E.P_args
          (defaultIdKey, defaultIdKey) (E.f_ctx y).1.1 (E.f_ctx y).1.2.1
          (A_slot y ()) hQBSlot hShortSlot
      close_extractPrf := fun D ⟨B_ram, _, hW, hD⟩ =>
        ⟨prefixPrfAvg oa_ram D, B_ram, AdvEq.refl _, hW, hD⟩
      CoinCert := fun D =>
        ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
          SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
            (sessionDescH B.D_sess D_B) (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
          ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
            prefixPrgAvg oa_ram D rc =ᵈ B_ram rc
      coinCert_congr := fun ⟨B_ram, hW, hD⟩ hEq =>
        ⟨B_ram, hW, fun rc hrc => (deq_prefixPrgAvg_congr hEq rc).trans (hD rc hrc)⟩
      Coin1Cap := Red1CoinCap
      Coin1CloseD := fun instrAcc capCoinI =>
        160000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 59) + 30000 + 1090000 ≤ B.D_sess
      hCoin1Cap_of_red1 := id
      hCloseD_M1 := B.closeCoin1_l3_le_M1 le_rfl le_rfl
      hCloseD_M2 := B.closeCoin1_l3_le_M2 rfl le_rfl
      closeCoin1 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap hCloseD =>
        hybChainCloseCoin1 E B dIn j toIn inMode N hnInB hnInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep (fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc)
          hIn4096 hSpec hCapBL hRedCap hCloseD
      closeCoin2 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap hInstr hCapC =>
        hybChainCloseCoin2 E B dIn j toIn inMode N hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep (fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc)
          hIn4096 hSpec hCapBL hRedCap hInstr hCapC
      close_chainPrg := fun _ h => h
      close_rootPrg := fun _ h => h
      close_expandPrg := fun _ h => h }
  exact sessMixMapsPurePreds_gen D hSpecs { hCaps with hop2PrgRedK := fun _ _ => hDummy }
    hCaps.hop2PrgRedK hPrep

end Full35LeafHybAssembly


/-! ## §4. Public `#67 COMP-SESS-1` Closers & Closed `0`-Binder `X25519Pt` Witnesses -/

section PublicClosersAndWitnesses

private theorem eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt_hyb {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam))
    {α : Type} {X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB) X Y) :
    eqOnAnsAt (spec := W) ansB
      (simulateQ (simMPrimAdv ℓ Pt MP W) X) (simulateQ (simMPrimAdv ℓ Pt MP W) Y) := by
  rw [simMPrimAdv_eq_simPrimAdv]
  exact eqOnAnsAt_simPrimAdv_of_short _
    (fun pq a ha => by rcases pq with p | p <;> exact hMp _ a ha) hEq

private theorem stageOneAsProbComp_eq_of_eqOnAnsAt_zero_hyb {ℓ nAns : ℕ} {α : Type} [Inhabited α]
    {X Y : OracleComp (unifSpec + SessGA ℓ) α}
    (hX0 : IsQueryBoundP X (fun q => q.isRight = true) 0)
    (hY0 : IsQueryBoundP Y (fun q => q.isRight = true) 0)
    (hEq : eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) X Y) :
    stageOneAsProbComp X = stageOneAsProbComp Y := by
  let proj : OracleComp (unifSpec + specAnsAt (SessGA ℓ) (fun _ => nAns)) α → ProbComp α :=
    OracleComp.construct (C := fun _ => ProbComp α)
      (fun a => pure a)
      (fun q _ rec =>
        match q with
        | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= rec
        | .inr _ => pure default)
  have hFactor : ∀ Z : OracleComp (unifSpec + SessGA ℓ) α,
      IsQueryBoundP Z (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z = proj (simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns)) Z) := by
    intro Z hZ
    induction Z using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at hZ
        rcases q with u | sq
        · unfold stageOneAsProbComp at ih ⊢
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _) =
            ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _)
          exact bind_congr fun v => ih v (by simpa using hZ.2 v)
        · exfalso
          rcases hZ.1 with hF | hLt
          · exact absurd rfl hF
          · omega
  unfold eqOnAnsAt at hEq
  rw [hFactor X hX0, hFactor Y hY0, hEq]

private theorem simMPrimAdv_liftStage1ToOut_adv_eq_liftM_hyb {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
        (liftStage1ToOut (liftMP_adv W_leaf) dflt X) =
      (liftM (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) :
        OracleComp (unifSpec + W_leaf) α) := by
  have hLiftProb : ∀ {β : Type} (u : ProbComp β)
      (k₁ : β → OracleComp (unifSpec + W_leaf) α)
      (k₂ : β → OracleComp (unifSpec + SessGA ℓ) α),
      (∀ b, k₁ b = (liftM (stageOneAsProbComp (k₂ b)) : OracleComp (unifSpec + W_leaf) α)) →
      ((liftM u : OracleComp (unifSpec + W_leaf) β) >>= k₁) =
        (liftM (stageOneAsProbComp ((liftM u : OracleComp (unifSpec + SessGA ℓ) β) >>= k₂)) :
          OracleComp (unifSpec + W_leaf) α) := by
    intro β u k₁ k₂ hk
    simp only [← liftComp_eq_liftM] at hk ⊢
    induction u using OracleComp.inductionOn with
    | pure b => simpa [stageOneAsProbComp] using hk b
    | query_bind n mu ihu =>
        have hStep : stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
                (unifSpec + SessGA ℓ) >>= k₂) =
            ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r =>
              stageOneAsProbComp (liftComp (mu r) (unifSpec + SessGA ℓ) >>= k₂)) := by
          rw [liftComp_bind, bind_assoc]
          unfold stageOneAsProbComp
          simp only [simulateQ_bind, liftComp_query]
          rfl
        change (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
            (unifSpec + W_leaf) >>= k₁) =
          liftComp (stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
              (unifSpec + SessGA ℓ) >>= k₂)) (unifSpec + W_leaf)
        rw [hStep, liftComp_bind, bind_assoc, liftComp_query, liftComp_bind, liftComp_query]
        exact bind_congr fun r => ihu r
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftStage1ToOut, stageOneAsProbComp]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      rcases q with u | (pq | _)
      · change simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inl u) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (liftMP_adv W_leaf) dflt (mx v)) = _
        rw [simulateQ_bind, simulateQ_spec_query]
        unfold stageOneAsProbComp
        simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
        change ((OracleSpec.query (spec := unifSpec + W_leaf) (.inl u) :
            OracleComp (unifSpec + W_leaf) (Fin (u + 1))) >>= _) =
          liftM ((OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= _)
        rw [← liftComp_eq_liftM, liftComp_bind, liftComp_query]
        refine bind_congr fun v => ?_
        rw [liftComp_eq_liftM]
        exact ih v (by simpa using hZero.2 v)
      · change simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
            (liftMP_adv W_leaf pq >>= fun a => liftStage1ToOut (liftMP_adv W_leaf) dflt (mx a)) = _
        dsimp only [liftMP_adv]
        rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        rcases pq with p | p
        · exact hLiftProb (primImpl MP.P p) _ _ fun a => ih a (by simpa using hZero.2 a)
        · exact hLiftProb
            (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
            _ _ fun a => ih a (by simpa using hZero.2 a)
      · exfalso
        rcases hZero.1 with hF | hLt
        · simp at hF
        · omega

private theorem simMPrimCoin_liftStage1ToOut_coin_eq_hyb {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (simMPrimCoin ℓ Pt MP) (liftStage1ToOut liftMP_coin dflt X) =
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) := by
  have hLiftProb : ∀ {β : Type} (u : ProbComp β)
      (k₁ : β → ProbComp α)
      (k₂ : β → OracleComp (unifSpec + SessGA ℓ) α),
      (∀ b, k₁ b = stageOneAsProbComp (k₂ b)) →
      (u >>= k₁) = stageOneAsProbComp ((liftM u : OracleComp (unifSpec + SessGA ℓ) β) >>= k₂) := by
    intro β u k₁ k₂ hk
    rw [← liftComp_eq_liftM (mx := u)]
    induction u using OracleComp.inductionOn with
    | pure b => simpa [stageOneAsProbComp] using hk b
    | query_bind n mu ihu =>
        have hStep : stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
                (unifSpec + SessGA ℓ) >>= k₂) =
            ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r =>
              stageOneAsProbComp (liftComp (mu r) (unifSpec + SessGA ℓ) >>= k₂)) := by
          rw [liftComp_bind, bind_assoc]
          unfold stageOneAsProbComp
          simp only [simulateQ_bind, liftComp_query]
          rfl
        change (((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu) >>= k₁) =
          stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
              (unifSpec + SessGA ℓ) >>= k₂)
        rw [hStep, bind_assoc]
        exact bind_congr fun r => ihu r
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftStage1ToOut, stageOneAsProbComp]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      rcases q with u | (pq | _)
      · change simulateQ (simMPrimCoin ℓ Pt MP)
            ((OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
                OracleComp (unifSpec + MPrimGA ℓ Pt) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut liftMP_coin dflt (mx v)) = _
        unfold stageOneAsProbComp
        simp only [simulateQ_bind, simulateQ_spec_query, simMPrimCoin, simMPrimAdv]
        exact bind_congr fun v => ih v (by simpa using hZero.2 v)
      · change simulateQ (simMPrimCoin ℓ Pt MP)
            (liftMP_coin pq >>= fun a => liftStage1ToOut liftMP_coin dflt (mx a)) = _
        dsimp only [liftMP_coin]
        rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        rcases pq with p | p
        · exact hLiftProb (primImpl MP.P p) _ _ fun a => ih a (by simpa using hZero.2 a)
        · exact hLiftProb
            (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
            _ _ fun a => ih a (by simpa using hZero.2 a)
      · exfalso
        rcases hZero.1 with hF | hLt
        · simp at hF
        · omega

private theorem hybStage1Ctx_joint_oa_ram {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    {St : Type} (encSt : St → RAMSnapshot r_A)
    (oa_ram : ProbComp (PrefixCtx × St))
    (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₁ maxTime₁ (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₁ maxTime₁ (RAMSnapshot.empty r_A) [] >>= fun res =>
          MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₁ maxTime₁ (RAMSnapshot.empty r_A) [] >>= fun res =>
          MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref)
    {g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St)}
    {g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    (hg1_zero : IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0)
    (hg1_eqAt : eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$>
        MainSecurity.evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r_A) [])
      (Prod.map id encSt <$> g₁))
    (hg1_deq : stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram)
    (hg2_eqAt : ∀ o ∈ support g₁,
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (Prod.fst <$> MainSecurity.evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
          fun out => pure (decodeOrDefault false out))
        (g₂ o))
    (hAsm_eqAt : ∀ o ∈ support oa_ram,
      eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
        (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))) :
    let raw₁ := hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀ <$>
      MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) []
    let oa_ctx : ProbComp (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :=
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) raw₁)
    oa_ctx =ᵈ (fun y : PrefixCtx × St =>
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
        (p₂ := p₂) (y.1, encSt y.2)) <$> oa_ram ∧
    (∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW),
      simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
        (liftStage1ToOut (liftMP_adv W_leaf) (ctx₀, none) raw₁) =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) _)) ∧
    simulateQ (simMPrimCoin ℓ Pt MP) (liftStage1ToOut liftMP_coin (ctx₀, none) raw₁) = oa_ctx ∧
    ∀ y ∈ support oa_ram,
      eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
        (A_sm_ram y)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (stage2Comp p₂ (liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec)
            (c_exec := c_exec) (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess)
            (nAns := nAns) (p₂ := p₂) (y.1, encSt y.2)) ())) := by
  intro raw₁ oa_ctx
  have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let phase₁ := MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
    (RAMSnapshot.empty r_A) []
  have hRawZero : IsQueryBoundP raw₁ (fun q => q matches .inr (.inr _)) 0 := by
    dsimp only [raw₁]
    rw [isQueryBoundP_map_iff]
    exact (hQBs T_exec 0).1
  have hSimEqAt := eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt_hyb ℓ MP (SessGA ℓ) (fun _ => nAns) hMp hg1_eqAt
  have hL0 : IsQueryBoundP
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁))
      (fun q => q.isRight = true) 0 := by
    rw [simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_simPrimAdv_inr _ ?_
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_mono_pred (hQBs T_exec 0).1 (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl
  have hR0 : IsQueryBoundP
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.map id encSt <$> g₁))
      (fun q => q.isRight = true) 0 := by
    rw [simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_simPrimAdv_inr _ ?_
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_mono_pred hg1_zero (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl
  have _ : Inhabited (PrefixCtx × RAMSnapshot r_A) := ⟨(witZeroPrefixCtx, RAMSnapshot.empty r_A)⟩
  have hStage1Eq :
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁)) =
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.map id encSt <$> g₁)) :=
    stageOneAsProbComp_eq_of_eqOnAnsAt_zero_hyb hL0 hR0 hSimEqAt
  have hOaCtxEq : oa_ctx =
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) <$>
        stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁)) := by
    dsimp only [oa_ctx, raw₁, hybToStage1Ctx]
    unfold stageOneAsProbComp
    rw [simulateQ_map, simulateQ_map, simulateQ_map, simulateQ_map, Functor.map_map]
  have hRhsMap : stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (Prod.map id encSt <$> g₁)) =
      Prod.map id encSt <$> stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) := by
    unfold stageOneAsProbComp
    rw [simulateQ_map, simulateQ_map]
  have hCtxDeq : oa_ctx =ᵈ (fun y : PrefixCtx × St =>
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
        (p₂ := p₂) (y.1, encSt y.2)) <$> oa_ram := by
    rw [hOaCtxEq, hStage1Eq, hRhsMap, Functor.map_map]
    exact EvalDistEq.map hg1_deq _
  have hStage2 :=
    (stage1Ctx_joint_oa_ram hPt MP hP hSpqr ctx₀ p₁ p₂ encSt oa_ram A_sm_ram
      hHalts₁ hQBs hg1_zero hg1_eqAt hg1_deq hg2_eqAt hAsm_eqAt).2.2.2
  exact ⟨hCtxDeq,
    fun W_leaf => simMPrimAdv_liftStage1ToOut_adv_eq_liftM_hyb MP W_leaf (ctx₀, none) raw₁ hRawZero,
    simMPrimCoin_liftStage1ToOut_coin_eq_hyb MP (ctx₀, none) raw₁ hRawZero,
    fun y hy => (hStage2 y hy).2⟩

private theorem mkHybChainEnv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLawPt : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {w n qep q qInst T_ki D_B c_pref : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (hFitsDB : Fits w D_B)
    {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (hPref : PrefixSessMPrimRAMWithinSlack ℓ MP w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) T_ki D_B q c_pref oa_ram A_sm_ram) :
    Nonempty (HybChainEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_B := D_B) (c_pref := c_pref) oa_ram A_sm_ram) := by
  obtain ⟨kPt, hkPt, hPtEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt
  have hDB192 : D_B < 2 ^ 192 :=
    lt_of_lt_of_le hFitsDB (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨hMQ, hFit, r', T_exec, c_exec, W_mp, p₁, p₂, encSt, Sp,
    hr', hBits, hSlack, hcExecLe, hWords₁, hHalts₁, hCanon₁, hQBs,
    ctx₀, g₁, g₂, hg1_zero, _, _, hg1_eqAt, hg1_deq, hg2_eqAt, hAsm_eqAt⟩ :=
    prefixSessMPrimRAMWithinSlack_compress2 hDB192 hPref
  obtain ⟨hCtxDeq, hProlSim_adv, hProlSim_coin, hStage2Eq⟩ :=
    hybStage1Ctx_joint_oa_ram hPtLe MP hP hSpqr ctx₀ p₁ p₂ encSt oa_ram A_sm_ram
      hHalts₁ hQBs hg1_zero hg1_eqAt hg1_deq hg2_eqAt hAsm_eqAt
  exact ⟨
    { hLawPt := hLawPt
      kPt := kPt
      hkPt := hkPt
      hPtEq := hPtEq
      hP := hP
      hSpqr := hSpqr
      hWin := hWin
      hℓ := hℓ
      hqInst := hqInst
      hq32 := hq32
      hnMin := hnMin
      hW := hW
      hFitsDB := hFitsDB
      hBaseAq := hMQ
      hBaseFit := hFit
      r' := r'
      T_exec := T_exec
      c_exec := c_exec
      W_mp := W_mp
      Sp := Sp
      p₁ := p₁
      p₂ := p₂
      encSt := encSt
      ctx₀ := ctx₀
      hr' := hr'
      hBits := hBits
      hSlack := hSlack
      hcExecLe := hcExecLe
      hWords₁ := hWords₁
      hHalts₁ := hHalts₁
      hCanon₁ := hCanon₁
      hQBs := fun m₁ m₂ =>
        ⟨isQueryBoundP_mono_pred (hQBs m₁ m₂).1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
         isQueryBoundP_mono_pred (hQBs m₁ m₂).2.1 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl,
         isQueryBoundP_mono_pred (hQBs m₁ m₂).2.2 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl⟩
      oa_ctx := _
      hCtxDeq := hCtxDeq
      hProlSim_adv := hProlSim_adv
      hProlSim_coin := hProlSim_coin
      hStage2Eq := hStage2Eq }⟩

/-- **Policy-Parametric Guarded `#67` `8`-Hop Session Chain Theorem
(`sessMixMapsPurePreds_of_prefixSlack_phaseSpecs_reloc`):**
parametric in any `StageRelocPolicy` `P`, `SessRelocBudget P` `B`, and `SessRedsRelocCapsAt P B qep q R`,
proving all `35` leaves of `SessMixMapsPurePreds` inside `(sessionTimeH, sessionDescH B.D_sess D_B,
c_pref + sessionPrimCap)` with **zero** open guard hypotheses. -/
theorem sessMixMapsPurePreds_of_prefixSlack_phaseSpecs_reloc
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLawPt : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {w n qep q qInst T_ki D_B c_pref : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (hFitsDB : Fits w D_B)
    {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (hPref : PrefixSessMPrimRAMWithinSlack ℓ MP w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) T_ki D_B q c_pref oa_ram A_sm_ram)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      R (sessionGameAnsBound ℓ qep n))
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (sessionDescH B.D_sess D_B) q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt
        ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩
        w q qep y.1.1 y.1.2.1 R)
      A_sm_ram := by
  obtain ⟨E⟩ := mkHybChainEnv hLawPt hPtFixed MP hP hSpqr hWin hℓ hqInst hq32 hnMin hW hFitsDB
    oa_ram A_sm_ram hPref
  exact sessMixMapsPurePreds_hyb E B (sessionRedsPhaseSpecs_to_allCapBudget hSpecs) hCaps hPrep

/-- **Policy-Parametric `SessionPrefixChainInLeafClassesSlack` Closer
(`sessionPrefixChainSlack_of_phaseSpecs_reloc`):**
discharges `SessionPrefixChainInLeafClassesSlack B.D_sess ℓ` on `dynSessionRAMFamilyTight` from
`SessionRedsPhaseSpecs` and `SessRedsRelocCapsAt P B`. -/
theorem sessionPrefixChainSlack_of_phaseSpecs_reloc
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hPhaseSpecs :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        let nAns := sessionGameAnsBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q)
          nAns)
    (hCaps :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessRedsRelocCapsAt P B qep q
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack B.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) := by
  refine sessionPrefixChainInLeafClassesSlack_tight_of_dynMaps B.D_sess ℓ (hDyn := ?_)
  intro hLaw hPtF P_c C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqInst hq32
    w n T_ki D_B c_pref nAns nIO hWin hnMin hW hFitD St oa_ram A_sm_ram hPref
  refine ⟨sessMixMapsPurePreds_of_prefixSlack_phaseSpecs_reloc hLaw hPtF
    ⟨P_c, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hP hSpqr hWin hOK.plain_bound hqInst hq32
    hnMin hW hFitD oa_ram A_sm_ram hPref B
    (hPhaseSpecs hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
      w n T_ki hWin hnMin hW)
    (hCaps hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
      w n T_ki hWin hnMin hW) hPrep, ?_⟩
  have hnMinIO : sessionWireMin ≤ nIO :=
    hnMin.trans (by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega)
  obtain ⟨WF, Kc, hL, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps hOK.plain_bound hLaw hPtF hWin hnMinIO
  exact ⟨WF, Kc, hL, hSlotWF C qep q, hKcSlot C qep q⟩

/-- **Unconditional `SessionPrefixChainInLeafClassesSlack` Closer (`sessionPrefixChainSlack_of_phaseSpecs`):**
discharges `SessionPrefixChainInLeafClassesSlack sessionAdviceBudget ℓ` on `dynSessionRAMFamilyTight`
solely from `#22`'s `SessionRedsPhaseSpecs` (at `n_red = sessionIOBound ℓ qep n`,
`nAns_sess = sessionGameAnsBound ℓ qep n`, default `sessAllPrimCap ℓ`), with **zero** open guard
hypotheses. -/
theorem sessionPrefixChainSlack_of_phaseSpecs
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ}
    (hPhaseSpecs :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        let nAns := sessionGameAnsBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q)
          nAns) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_phaseSpecs_reloc (SessRelocBudget.ofSessChainBudget .legacy60)
    hPhaseSpecs
    (fun hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32 w n T_ki hWin hnMin hW =>
      SessRedsRelocCapsAt.ofPhaseSpecs
        (hPhaseSpecs hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
          w n T_ki hWin hnMin hW))

/-- **Policy-Parametric `SessionPrefixChainInLeafClassesSlack` Closer from `sessionGameAnsBound ℓ qep 0`
(`sessionPrefixChainSlack_of_phaseSpecs_zero_reloc`).** -/
theorem sessionPrefixChainSlack_of_phaseSpecs_zero_reloc
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hPhaseSpecsZero :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q)
          (sessionGameAnsBound ℓ qep 0))
    (hCaps :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessRedsRelocCapsAt P B qep q
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack B.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_phaseSpecs_reloc B
    (fun hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32 w n T_ki hWin hnMin hW =>
      sessionRedsPhaseSpecs_of_gameAnsBound_zero n
        (hPhaseSpecsZero hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
          w n T_ki hWin hnMin hW))
    hCaps hPrep

/-- **Unconditional `SessionPrefixChainInLeafClassesSlack` Closer from `nAns = sessionGameAnsBound ℓ qep 0`
(`sessionPrefixChainSlack_of_phaseSpecs_zero`):**
discharges `SessionPrefixChainInLeafClassesSlack sessionAdviceBudget ℓ` from `#22`'s `n`-independent
`SessionRedsPhaseSpecs` (at `sessionGameAnsBound ℓ qep 0 = sessionAnsSlack ℓ qep`) via
`sessionRedsPhaseSpecs_of_gameAnsBound_zero`, with **zero** open guard hypotheses. -/
theorem sessionPrefixChainSlack_of_phaseSpecs_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ}
    (hPhaseSpecsZero :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q)
          (sessionGameAnsBound ℓ qep 0)) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_phaseSpecs
    (fun hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32 w n T_ki hWin hnMin hW =>
      sessionRedsPhaseSpecs_of_gameAnsBound_zero n
        (hPhaseSpecsZero hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
          w n T_ki hWin hnMin hW))

/-- **Policy-Parametric Packaged `hSessFamSlack` Closer from `sessionGameAnsBound ℓ qep 0`
(`hSessFamSlack_of_phaseSpecs_zero_reloc`).** -/
theorem hSessFamSlack_of_phaseSpecs_zero_reloc
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hPhaseSpecsZero :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q))
          (sessionGameAnsBound ℓ qep 0))
    (hCaps :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessRedsRelocCapsAt P B qep q
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q)))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClassesSlack B.D_sess ℓ D := by
  intro hℓ hLaw hPtF
  obtain ⟨WF, Kc, hLink⟩ := exists_tightSessionRAMLinkWAbs (Pt := Pt) (ℓ := ℓ) hℓ hLaw hPtF
  exact ⟨WF,
    fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n,
    Kc, hLink,
    sessionPrefixChainSlack_of_phaseSpecs_zero_reloc B
      (hPhaseSpecsZero := hPhaseSpecsZero hℓ) (hCaps := hCaps hℓ) hPrep⟩

/-- **Packaged `hSessFamSlack` Closer from `sessionGameAnsBound ℓ qep 0`
(`hSessFamSlack_of_phaseSpecs_zero`):**
combines `DynSessionLinkClosed.exists_tightSessionRAMLinkWAbs` with
`sessionPrefixChainSlack_of_phaseSpecs_zero`. -/
theorem hSessFamSlack_of_phaseSpecs_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ}
    (hPhaseSpecsZero :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q))
          (sessionGameAnsBound ℓ qep 0)) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ D := by
  intro hℓ hLaw hPtF
  obtain ⟨WF, Kc, hLink⟩ := exists_tightSessionRAMLinkWAbs (Pt := Pt) (ℓ := ℓ) hℓ hLaw hPtF
  exact ⟨WF,
    fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n,
    Kc, hLink,
    sessionPrefixChainSlack_of_phaseSpecs_zero (hPhaseSpecsZero := hPhaseSpecsZero hℓ)⟩

/-- **Policy-Parametric End-to-End `#67 COMP-SESS-1` Closer from `sessionGameAnsBound ℓ qep 0`
(`sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero_reloc`).** -/
theorem sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero_reloc
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) {P : StageRelocPolicy} (B : SessRelocBudget P) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hPhaseSpecsZero :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q))
          (sessionGameAnsBound ℓ qep 0))
    (hCaps :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessRedsRelocCapsAt P B qep q
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q)))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp B.D_sess S ℓ :=
  sessLeafMPrimBoundB_of_words_and_sessFamSlack D_comp B.D_sess S ℓ hComp
    (hSessFamSlack_of_phaseSpecs_zero_reloc B hPhaseSpecsZero hCaps hPrep)

/-- **End-to-End `#67 COMP-SESS-1` (`SessLeafMPrimBoundB`) Closer from `sessionGameAnsBound ℓ qep 0`
(`sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero`):**
reduces `SessLeafMPrimBoundB D_comp sessionAdviceBudget S ℓ` strictly to L3's B2b
(`CompiledHaltedPrefixWordsForNative D_comp S ℓ`) + `#22`'s `n`-independent `SessionRedsPhaseSpecs`
at `sessionGameAnsBound ℓ qep 0` (`= sessionAnsSlack ℓ qep`). -/
theorem sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hPhaseSpecsZero :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
        let nIO := sessionIOBound ℓ qep n
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        SessionRedsPhaseSpecs ℓ Pt w nIO qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q
            (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) nIO qep q)
            (dynFig8XS ℓ nIO q))
          (sessionGameAnsBound ℓ qep 0)) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_of_words_and_sessFamSlack D_comp (2 ^ 60) S ℓ hComp
    (hSessFamSlack_of_phaseSpecs_zero hPhaseSpecsZero)

end PublicClosersAndWitnesses

end Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard
