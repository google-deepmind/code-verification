/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight appears in public hop2-tight chain theorems
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, TopPrologue, CoinTopEnv, SessAmbAdvSem, SessCoinTopSem appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices -- proof-setup: allow-public-import DynSessionChainInLeafClasses, dynSessionMapsAt, SessMixMapsPurePreds, SessMapsPurePreds appear in public #61/#67 chain theorems
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbEnvLiftWords, AmbPrimWords, CoinTopEnvLiftWords, guardChainB0, guardQLenMax, guardQWordsMax, s0OfId, s0OfSum appear in public GuardedChainHooks
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import CompGuardBudget, GuardClass0Spec, GuardKind, GuardedCoinLeafWitness, GuardedOracleLeafWitness appear in public GuardedChainHooks
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget, SessRedsStaticCapsAt, red1Bits appear in public budget-parametric chain theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, SessRedsRelocCapsAt appear in public policy-parametric chain theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCoinTight -- proof-setup: allow-public-import withZeroHop2Prg appears in public hop2-tight chain theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessBankedChain
import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Full 8-Hop Banked Native Session Chain Linker & `#61` / `#67` Assemblers (`BankedSessionChain`)

**Not trusted.** Assembles the complete `8`-hop banked native `OracleWordRAM` Session chain linker
over banks `4..11` (with Bank-`0..3` for the external / Stage-2 adversary, Banks `12..13` for the
single `PrimHub`, and Bank-`14` for `32` shared slots), unifying **both** `#61 SESS-CHAIN-1`
(`DynSessionChainInLeafClasses`, L2 single-session) and `#67 COMP-SESS-1`
(`SessMixMapsPurePreds`, L3/Main dynamic-`(idA, idB, s)` `prefix*Avg` mixture):

1. **Universal Bank-`14` Slot Geometry & Budget Arithmetic (`§1`)**:
   * `sessionChainSlotWords w ℓ q nIO := wordsFor w (8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)) + 16`:
     accommodates all intermediate and leaf game query/answer buffers across `64 ≤ w ≤ 192` and
     unbounded `n` (`n > 2 ^ 130` in Regime B, zero `n ≤ ramWireMax`), while fitting `32` slots
     strictly inside `bankSz w = 2 ^ (w - 4)` under `RAMWidthOK w (16 * sessionTimeH …) nIO`.
   * Context-uniform `SubSkel` congruence (`subMatchesSkel_step1_congr`,
     `subMatchesSkel_step2Shared_congr`, `subMatchesSkel_weakenInit`) and `Classical.choose`-free
     context converters (`sessAdv1Spec_to_step1Spec_ctx`, `sessAdv2Spec_to_step2Spec_ctx`).
2. **Witness-First Unified `SessionChainEnv` + `PrimCapGuard` + Real-Hook `X25519Pt` Witnesses (`§2`)**:
   * `SessionChainEnv`: parametric environment decoupling the `8`-hop chain engine from whether
     `(idA, (idB, s))` and Bank-`0..3` come from static constants (`sessionChainEnv_l2`,
     `sessionChainEnv_l2_guarded`) or SC5's dynamic Stage-1/Stage-2 `HaltedPrefixPrologueSub`
     (`MPrimGA ℓ Pt`), reserving `(sessGuardTimeSlack, sessGuardDescSlack)` for SC4's post-link
     `PrimCapGuard` (`sessAllPrimCap ℓ → sessPrimAnsBudget ℓ`).
   * **Witness-first**: immediately proves `sessionChainEnv_witness_regimeA`
     (`w = 64, n = 2 ^ 20, ℓ = 1024`) and `sessionChainEnv_witness_regimeB`
     (`w = 192, n = 2 ^ 130, ℓ = 999999`, `ramWireMax < 2 ^ 130`, no `n ≤ ramWireMax`) on real
     `X25519Pt` (`cliSessPrimsA`) **before** proving the chain engine.
3. **Inductive `8`-Hop Chain Engine & `sessMixMapsPurePreds_of_phaseSpecs` (`§3`)**:
   * Tracks `(d ≤ 8, c_acc ≤ 3 * C_S, nIOCoeff ≤ 16050, quadCoeff ≤ 72)` across
     `refuseCorrB0`, `1`-stage `step1AdvSub`, shared-fuel `2`-stage `step2AdvSubShared`,
     `closeAdvSub`, `closeCoin1`, and `closeCoin2`, closing every leaf of `SessMixMapsPurePreds`
     inside `(sessionTimeH, sessionDescH sessionAdviceBudget, c_base + sessionPrimCap)` with `0`
     `capQ` wrappers on target programs.
4. **L2 Specialization, `#61` `dynSessionChain_of_phaseSpecs`, & Full `8`-Hop Regime A / B Witnesses (`§4`)**:
   * Specializes `sessMixMapsPurePreds_of_phaseSpecs` to L2 (`sessMapsPurePreds_of_phaseSpecs` and
     `sessMapsPurePreds_of_phaseSpecs_at_budget`) and `DynSessionChainInLeafClasses`
     (`dynSessionChain_of_phaseSpecs`), and proves end-to-end `8`-hop real-hook `X25519Pt`
     witnesses `sessionChain_witness_regimeA` (`ℓ = 1024, w = 64, n = 2 ^ 20`) and
     `sessionChain_witness_regimeB` (`ℓ = 999999, w = 192, n = 2 ^ 130`, `ramWireMax < 2 ^ 130`).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoGames.Ratchet.LibsignalInst (prependIdsSlot)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes SessAdv SessionMaps fsRatchetCostBudgetN
  prefixAdvAvg prefixPrfAvg prefixPrgAvg prefixWireAvg ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (CkaGA MultiSlotWireGA PrngGA PtPrfGA SaltPrfGA SessAdvA SessGA
  SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle SessionGroupAndKemOK WireGA
  ckaAnsBudget cliSessPrimsA fsQA fsRatchetCostBudgetA multiSlotWireAnsBudget prngAnsBudget
  ptPrfAnsBudget ratchetCostBudgetA ratchetFsAdapterBudgetA saltPrfAnsBudget sessGameAnsBudget
  sessPrimAnsBudget
  sessionAdviceBudget sessionAnsSlack sessionCostSum sessionDescH sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH simSessAdv simSessCoin
  spkHopBudgetA spkLeakRedUBudgetA wireAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx PrngG PtPrfG SaltPrfG
  SessG SessPrimArgs SessionRAMReds SlotG WireG advWire advWire2 coinWire coinWire2 fsQ gameOf
  runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (FsAdv)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum eqOnAnsAt
  evalOracleRAM evalRAMPhase linkOverhead natFieldBits nativeGameCodec nativeGameCodecR nativeWire
  packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits
  ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax
  restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (cka_shortAnsAt_all prng_shortAnsAt_all
  ptPrf_shortAnsAt_all saltPrf_shortAnsAt_all sessPrimImpl_shortAnsAt x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  relocTransducer1BitsCoinTight)
open Computational.Proofs.WordRAM.Session.TightAdviceCoinTight (closeCoin1Tight
  dummyEmptyRed1_coinCap guardCloseCoin1Tight relocTransducer1BitsCoinTight_le_coinCap
  withZeroHop2Prg)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_domain
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsPubG_domain
  lawful_prngG_domain lawful_ptPrfG_domain lawful_saltPrfG_domain lawful_sessG_domain
  lawful_sessPrimDomain lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  embStage immCapC liftGameToPrim primEnv_l2Adv rChain simulateQ_simPrimAdv_liftGameToPrim
  slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQSpec
  CoinTopEnv SubMatchesSkel SubSkel TopPrologue advSubWeakenInit ambCoinEval1 ambCoinEval2
  capInrChal closeAdvSub closeCoin1 closeCoin2 coinPhaseCost coinTopEnv_l2 ctxExtendedInitP0
  emptyBank0InitP0 eqOnAnsAt_simPrimAdv_of_short eq_simPrimCoin_of_eqOnAnsAt
  isQueryBoundP_mono_pred isQueryBoundP_restrictAnsAt l2AdvPrologue l2CoinPrologue lawful_x25519Pt
  ramPhaseHaltsStepAt_mono shortAnsNonemptyAt_sessPrim shortAnsNonemptyAt_sum
  shortAnsNonemptyAt_wireGA sigma_singleOracle_append sigma_sum_append skelOfAdvSub
  subMatchesSkel_self targetRAMWithin_mono topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AmbEnvLiftSupp PhaseQSpec
  SplitQWithin StageInSmall StagePhaseQBound Step1Spec Step2Spec advSubToWhere ambEnvLiftSupp_l2Adv
  ambEnvLiftSupp_l2Coin passAInCodeLen relocCallUnit_stage_length stageGameQueryGlue
  stageInCodeLen stagePhaseCost stagePrimQueryGlue stageQBufOKWhere stageUnitLen stageUnitLen2
  stageUnitLen2_le_desc step1AdvSub step1CodeLen step1RawBridgeOff step2AdvSubCore
  step2AdvSubShared step2CodeLen step2RawBridgeOff)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode advSubOfGameAdv advSubOfGameAdvAt ambEnv_l2Adv passAInStepBound stageInBits
  stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum fA linkRegs packBits_length packBits_nil ramInstrBits_ge_six regALen regAOut
  regAPtr regRetIdx regSrcB regTmp1 supportAnsAt_subset_support unpackWords_congr wordsFor_le_self
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (relocCallUnit_length_le_linear simPrimAdv
  simPrimCoin)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux
  compileAdvUnit compileAdvUnit_length_le)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (FsPrivMixInPreds
  FsSlotAuthMixInPreds SessLeafPreds SessMapsPurePreds prefixAdvAvg_pure prefixPrfAvg_pure
  prefixPrgAvg_pure prefixWireAvg_pure)
open Computational.Proofs.WordRAM.Session.AbstractBridge (sessAbstractLeafPredsEqOn)
open Computational.Proofs.WordRAM.Session.AutoSessBankedChain (SessMixDriver
  chainCloseAdv_time_le chainCloseCoin1_time_le chainCloseCoin2_time_le chainStep1_timeStep_le
  chainStep2_timeStep_le chainTime_add_step le_bufBound_of_le_768 q_lt_pow64_and_immCapC
  refuseStep_time_le_gen sessMixMapsPurePreds_gen sessMixMapsPurePreds_gen_at
  stage_timeBank_and_wTime_gen wordsFor_512_le_8)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (FalseAnsGame SessAdv1Spec SessAdv2Spec
  SessAmbAdvSem SessCoin1Spec SessCoin2Spec SessCoinTopSem SessionRedsPhaseSpecs
  allHonestQueriesWhere_of_allGameQueriesShortWhere
  coin1_isQueryBoundP_restrictAnsAt coin1_sim_eq_runCoin coin2_isQueryBoundP_restrictAnsAt
  coin2_sim_eq_runCoin2 encode_prefixCtx_eq encode_prefixCtx_length eqOnHonest
  eqOnHonest_of_eqOnAnsAt eqOnHonest_simPrimAdv_of_honest
  eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP eval1Kernel_restrictAnsAt_congr
  isQueryBoundP_of_splitQWithin isQueryBoundP_simPrimAdv_of_restrictAnsAt
  refuseCorrB0_sim_eqOnHonest refuseCorrB0_step1Spec sessAllPrimCap sessAmbAdvSem_l2Adv
  sessCoin1Spec_to_coin1Spec sessCoin2Spec_to_coin2Spec sessCoinTopSem_l2 sessFig8AnsCap
  sessFig8AnsCap_le_max sessFig8AnsCap_pos sessFig8AnsMax sessFig8DFAnsCap
  sessFig8DFAnsCap_le_max sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred sessFsAnsCap
  sessFsAnsCap_le_max sessFsAnsCap_pos sessFsAnsMax sessFsQPred sessPhaseTimeK
  sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimePub sessPhaseTimeSlot sessPhaseTimeStd
  sessPrimImpl_shortAnsAt_allCap sessPubAnsCap sessPubAnsCap_le_max sessPubAnsCap_pos
  sessPubAnsMax sessPubQPred sessQueryMaxCka sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng
  sessQueryMaxPtPrf sessQueryMaxPub sessQueryMaxSaltPrf sessQueryMaxSlot sessQueryMaxWire
  sessRefuseCtCap sessSlotAnsCap sessSlotAnsCap_le_max sessSlotAnsCap_pos sessSlotAnsMax
  sessSlotQPred sessionDynIn_len_bv256 sessionDynIn_len_rc sessionDynIn_len_s_rc
  sessionDynIn_len_unit sessionRedsPhaseSpecs_witness_regimeA
  sessionRedsPhaseSpecs_witness_regimeB sessionStageIn_fits_and_small
  shortAnsNonemptyAt_sessAllPrimCap slotToHybridHopIndex_lt_fsHopBound
  step1_isQueryBoundP_restrictAnsAt step1_sim_eqOnAnsAt_runAdv
  step2Shared_isQueryBoundP_restrictAnsAt step2Shared_sim_eqOnAnsAt_runAdv2 tighten1 tighten2
  unpackWords_ctx512_of_ctx768)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMReds)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessionChainInLeafClasses)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (allGameQueriesShortOn_of_sub_eq
  prependIdsSlotParams_boundsOK prependIdsSlot_sessAdv1Spec runAdv_prependIdsSlot_eqOnAnsAt)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (LoopInv RefuseParams SessHonestAns
  encode_prim_sessG_inr evalKernel_eq_lift_refuseCorrB0 finProg finProg_canonQueries
  finProg_eval_pure finProg_haltsStep handleProg handleProg_canonQueries
  handleProg_haltsStep_and_eval handleProg_length handleProg_pass_exec handleProg_refuse_exec
  initProg initProg_canonQueries initProg_eval_pure initProg_haltsStep liftSessToPrim rRefuse
  ramLoad_gq_eq refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt refuseHonestOnly regEpA
  regEpB shouldRefuseCorr)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbEnvLiftWords AmbPrimWords
  CoinTopEnvLiftWords ambEnvLiftWords_l2Adv ambEnvLiftWords_l2Coin ambPrimWords_capInrChal
  ambPrimWords_liftGameToPrim ambPrimWords_mono chainGuard_fits_and_slack_le
  coin1_ambPrimWords_restrictAnsAt coin2_ambPrimWords_restrictAnsAt coinTopEnvLiftWords_l2
  compGuardBudget_of_ambPrimWords_adv compGuardBudget_of_ambPrimWords_coin compressAdvProg_spec
  compressRAMProgram compressedRegs guardChainB0 guardQLenMax guardQWordsMax
  ramPhaseCanonQueriesWhere_antitone ramPhaseHaltsStepAt_antitone s0OfId s0OfSum
  sessAdv1Spec_antitone_bPrim sessCoin1Spec_antitone_bPrim sessPrimAllCapBudget_le_specsAllCap
  sessionRedsPhaseSpecs_to_allCapBudget step1_ambPrimWords_restrictAnsAt
  step2Shared_ambPrimWords_restrictAnsAt)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (CompGuardBudget GuardClass0Spec
  GuardKind GuardedCoinLeafWitness GuardedOracleLeafWitness abortOnceCost compGuardBudget_mono
  guardClass0Spec_l2Adv guardClass0Spec_l2Coin guardCloseAdvSub guardCloseCoin1 guardCloseCoin2
  isScannedL2Adv isScannedL2Coin l2_guardCoinLeaf_close l2_guardOracleLeaf_close)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (SessChainBudget SessRedsStaticCapsAt
  red1Bits red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  Red2CoinCap Red2RelocCap SessRelocBudget SessRedsRelocCapsAt StageRelocPolicy
  refuseCorrB0Transducer_len_eq)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.BankedSessionChain

/-! ## §1. Bank-`14` Slot Geometry, `ShortAnsNonemptyAt` / Sigma Helpers, & Context Converters -/

section GeometryAndHelpers

/-- `ShortAnsNonemptyAt` for any `FalseAnsGame G` whose answer budget is `≥ 1` everywhere. -/
theorem shortAnsNonemptyAt_of_falseAnsGame {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    [FalseAnsGame G] {ansG : G.Domain → ℕ} (hPos : ∀ gq, 1 ≤ ansG gq) :
    ShortAnsNonemptyAt G ansG :=
  AutoSessBankedChain.shortAnsNonemptyAt_of_falseAnsGame G hPos

theorem shortAnsNonemptyAt_ckaG {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (CkaG Pt) ckaAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_ckaG hPt

theorem shortAnsNonemptyAt_prngG {Pt : Type} [BitCodec Pt] [Inhabited Pt] :
    ShortAnsNonemptyAt (PrngG Pt) prngAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_prngG

theorem shortAnsNonemptyAt_saltPrfG :
    ShortAnsNonemptyAt SaltPrfG saltPrfAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_saltPrfG

theorem shortAnsNonemptyAt_ptPrfG {Pt : Type} [BitCodec Pt] :
    ShortAnsNonemptyAt (PtPrfG Pt) ptPrfAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_ptPrfG

theorem sigmaAppend_ckaG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (CkaG Pt).Domain) (a : (CkaG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (CkaG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_ckaG

theorem sigmaAppend_prngG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PrngG Pt).Domain) (a : (PrngG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PrngG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_prngG

theorem sigmaAppend_saltPrfG :
    ∀ (wq : SaltPrfG.Domain) (a : SaltPrfG.Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', SaltPrfG.Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_saltPrfG

theorem sigmaAppend_wireG (ℓ : ℕ) :
    ∀ (wq : (WireG ℓ).Domain) (a : (WireG ℓ).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (WireG ℓ).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_wireG ℓ

theorem sigmaAppend_ptPrfG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PtPrfG Pt).Domain) (a : (PtPrfG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PtPrfG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_ptPrfG

/-- Syntactic `.inr (.inr _)` query bound transfers directly across `simulateQ (simPrimAdv impl W)`
because `simPrimAdv` maps `.inl _` and `.inr (.inl _)` to coin-only `ProbComp` computations. -/
theorem isQueryBoundP_simPrimAdv_inr {ιA ιW : Type} {Prim_amb : OracleSpec.{0, 0} ιA}
    {W : OracleSpec.{0, 0} ιW} (impl : QueryImpl Prim_amb ProbComp) {α : Type}
    {X : OracleComp (unifSpec + (Prim_amb + W)) α} {m : ℕ}
    (h : IsQueryBoundP X (fun q => q matches .inr (.inr _)) m) :
    IsQueryBoundP (simulateQ (simPrimAdv impl W) X) (fun q => q.isRight = true) m := by
  have hLift : ∀ {β : Type} (Y : ProbComp β) {k : β → OracleComp (unifSpec + W) α} {c : ℕ},
      (∀ b, IsQueryBoundP (k b) (fun q => q.isRight = true) c) →
      IsQueryBoundP ((liftM Y : OracleComp (unifSpec + W) β) >>= k)
        (fun q => q.isRight = true) c := by
    intro β Y
    induction Y using OracleComp.inductionOn with
    | pure b =>
        intro k c hk
        simpa using hk b
    | query_bind u my ihy =>
        intro k c hk
        change IsQueryBoundP
          (((OracleSpec.query (spec := unifSpec + W) (.inl u) :
              OracleComp (unifSpec + W) (Fin (u + 1))) >>=
            fun v => (liftM (my v) : OracleComp (unifSpec + W) β)) >>= k)
          (fun q => q.isRight = true) c
        rw [bind_assoc, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun v => ihy v hk⟩
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun v => ih v (by simpa using h.2 v)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact hLift (impl pq) fun a => ih a (by simpa using h.2 a)
      · have hm : 0 < m := h.1.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hm, fun a => ih a (by simpa using h.2 a)⟩

/-- Dynamic Bank-`14` slot capacity (in `w`-bit words) covering all intermediate and leaf Session
game query/answer buffers across `64 ≤ w ≤ 192` and unbounded `n`. -/
@[expose] def sessionChainSlotWords (w ℓ q nIO : ℕ) : ℕ :=
  wordsFor w (8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)) + 16

/-- Post-link time slack reserved for `SC4`'s `PrimCapGuard` (`sessAllPrimCap ℓ → sessPrimAnsBudget ℓ`). -/
@[expose] def sessGuardTimeSlack (ℓ qep qInst n : ℕ) : ℕ :=
  16384 * sessionCostSum ℓ qep qInst +
    150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21

/-- Post-link description-bits slack reserved for `SC4`'s `PrimCapGuard`. -/
@[expose] def sessGuardDescSlack : ℕ := 2 ^ 21

/-- `sessionCostSum ℓ qep q` simultaneously dominates `102405120 * (q + 3) ^ 2` AND
`323989504 * (q + 3)` across its disjoint `ratchetCostBudgetA`, `ratchetFsAdapterBudgetA`,
and `fsRatchetCostBudgetA` summands (`maxForwardJumps = 25000`). -/
theorem sessionCostSum_ge_quad_and_lin (ℓ qep q : ℕ) :
    102405120 * (q + 3) ^ 2 + 323989504 * (q + 3) ≤ sessionCostSum ℓ qep q :=
  AutoSessBankedChain.sessionCostSum_ge_quad_and_lin ℓ qep q

/-- `sessionCostSum ℓ qep q` dominates `102404096 * (q + 3) ^ 2`. -/
theorem sessionCostSum_ge_quad (ℓ qep q : ℕ) :
    102404096 * (q + 3) ^ 2 ≤ sessionCostSum ℓ qep q :=
  AutoSessBankedChain.sessionCostSum_ge_quad ℓ qep q

/-- Explicit additive lower bound on `sessionTimeH ℓ qep qInst T_base n` separating `T_base`,
`1572864 * sessionCostSum ℓ qep qInst`, and `16384 * (qInst + 3) * (nIO + 1)`. -/
theorem sessionTimeH_ge_parts (ℓ qep qInst T_base n : ℕ) :
    T_base + 1572864 * sessionCostSum ℓ qep qInst +
      16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 ≤
      sessionTimeH ℓ qep qInst T_base n :=
  AutoSessBankedChain.sessionTimeH_ge_parts ℓ qep qInst T_base n

/-- Universal Bank-`14` geometry, bank/width ceilings, and buffer-fit helper derived directly from
`RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)` with **zero**
`n ≤ ramWireMax` restriction. -/
theorem sessionChainGeom_of_widthOK {w ℓ qep q qInst T_base n : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let T_H := sessionTimeH ℓ qep qInst T_base n
    let slotWords := sessionChainSlotWords w ℓ q nIO
    BankGeom w slotWords ∧
    T_H < bankSz w ∧
    w * T_H < 2 ^ w ∧
    (∀ L, L ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) →
      wordsFor w L ≤ slotWords ∧
      Fits w (L + 2) ∧
      1 + wordsFor w (L + 2) ≤ bankSz w) := by
  intro nIO T_H slotWords
  obtain ⟨hw64, hw192⟩ := hWin
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
    congr 1; omega
  have hAddrLt : (16 * T_H + nIO + 1) * (w + 1) < 2 ^ w := by
    dsimp only [T_H, nIO]
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le
      (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have h16w : 16 * T_H + w * T_H ≤ (16 * T_H + nIO + 1) * (w + 1) := by
    have : 16 * T_H + w * T_H ≤ 16 * T_H * (w + 1) := by
      calc 16 * T_H + w * T_H = (16 + w) * T_H := by ring
        _ ≤ (16 * (w + 1)) * T_H := Nat.mul_le_mul_right T_H (by omega)
        _ = 16 * T_H * (w + 1) := by ring
    exact le_trans this (Nat.mul_le_mul_right (w + 1) (by omega))
  have h16TH_lt : 16 * T_H < 2 ^ w := lt_of_le_of_lt (by omega) hAddrLt
  have hwTH : w * T_H < 2 ^ w := lt_of_le_of_lt (by omega) hAddrLt
  have hTH_bank : T_H < bankSz w := by omega
  clear hAddrLt hW h16w h16TH_lt
  have hParts : T_base + 1572864 * sessionCostSum ℓ qep qInst +
      16384 * ((qInst + 3) * (nIO + 1)) + 8192 ≤ T_H :=
    sessionTimeH_ge_parts ℓ qep qInst T_base n
  dsimp only [T_H, nIO, slotWords] at hTH_bank hwTH hParts ⊢
  clear nIO T_H slotWords
  generalize hnIO_eq : sessionIOBound ℓ qep n = nIO0 at hParts ⊢
  generalize hTH_eq : sessionTimeH ℓ qep qInst T_base n = T_H0 at hTH_bank hwTH hParts
  generalize hCS_eq : sessionCostSum ℓ qep qInst = C_S at hParts
  have hQuad : 102404096 * (qInst + 3) ^ 2 ≤ C_S := by
    rw [← hCS_eq]; exact sessionCostSum_ge_quad ℓ qep qInst
  clear hnIO_eq hTH_eq hCS_eq
  have hℓ1 : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  clear hℓ
  have hQLe : q + 3 ≤ qInst + 3 := by omega
  have hMaxL_lt_TH : 32 * (8 * nIO0 + 256 * ℓ + 536870912 * (q + 3) + 18) ≤ T_H0 := by
    clear hTwoW hwTH hTH_bank
    have h1 : 32 * (8 * nIO0) ≤ 16384 * ((qInst + 3) * (nIO0 + 1)) := by
      have hA : 256 * nIO0 ≤ 16384 * (3 * (nIO0 + 1)) := by omega
      exact le_trans (by omega : 32 * (8 * nIO0) ≤ 256 * nIO0)
        (le_trans hA (Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_right (nIO0 + 1) (by omega))))
    have h2 : 32 * (256 * ℓ + 536870912 * (q + 3) + 18) ≤ 1572864 * C_S := by
      have hq1 : q + 3 ≤ (qInst + 3) ^ 2 := by
        calc q + 3 ≤ qInst + 3 := hQLe
          _ ≤ (qInst + 3) * (qInst + 3) := Nat.le_mul_self _
          _ = (qInst + 3) ^ 2 := (sq (qInst + 3)).symm
      have h9 : 9 ≤ (qInst + 3) ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hℓ_bound : 8192 * ℓ + 576 ≤ 920000000 * (qInst + 3) ^ 2 := by
        calc 8192 * ℓ + 576 ≤ 8192000576 := by omega
          _ ≤ 920000000 * 9 := by norm_num
          _ ≤ 920000000 * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ h9
      have hq_le : 17179869184 * (q + 3) ≤ 17179869184 * (qInst + 3) ^ 2 :=
        Nat.mul_le_mul_left _ hq1
      have hMid : 32 * (256 * ℓ + 536870912 * (q + 3) + 18) ≤
          1572864 * (102404096 * (qInst + 3) ^ 2) := by
        calc 32 * (256 * ℓ + 536870912 * (q + 3) + 18)
            = (8192 * ℓ + 576) + 17179869184 * (q + 3) := by ring
          _ ≤ 920000000 * (qInst + 3) ^ 2 + 17179869184 * (qInst + 3) ^ 2 :=
              Nat.add_le_add hℓ_bound hq_le
          _ = 18099869184 * (qInst + 3) ^ 2 := by ring
          _ ≤ 161067716050944 * (qInst + 3) ^ 2 :=
              Nat.mul_le_mul_right _ (by norm_num)
          _ = 1572864 * (102404096 * (qInst + 3) ^ 2) := by ring
      exact le_trans hMid (Nat.mul_le_mul_left _ hQuad)
    have hDist : 32 * (8 * nIO0 + 256 * ℓ + 536870912 * (q + 3) + 18) =
        32 * (8 * nIO0) + 32 * (256 * ℓ + 536870912 * (q + 3) + 18) := by ring
    rw [hDist]
    have hPartsSwap : 16384 * ((qInst + 3) * (nIO0 + 1)) + 1572864 * C_S ≤ T_H0 := by
      calc 16384 * ((qInst + 3) * (nIO0 + 1)) + 1572864 * C_S
          = 1572864 * C_S + 16384 * ((qInst + 3) * (nIO0 + 1)) := Nat.add_comm _ _
        _ ≤ T_base + (1572864 * C_S + 16384 * ((qInst + 3) * (nIO0 + 1))) + 8192 :=
            le_trans (Nat.le_add_left _ T_base) (Nat.le_add_right _ 8192)
        _ = T_base + 1572864 * C_S + 16384 * ((qInst + 3) * (nIO0 + 1)) + 8192 := by ring
        _ ≤ T_H0 := hParts
    exact le_trans (Nat.add_le_add h1 h2) hPartsSwap
  have hWFMax := wordsFor_le_self w (8 * nIO0 + 256 * ℓ + 536870912 * (q + 3))
  have hGeom : BankGeom w (sessionChainSlotWords w ℓ q nIO0) :=
    { hw_lo := hw64
      hw_hi := hw192
      hSlot_lo := by
        unfold sessionChainSlotWords
        exact le_trans (by decide : 4 ≤ 16) (Nat.le_add_left 16 _)
      hSlot_fit := by
        unfold sessionChainSlotWords
        rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num]
        have h16_le_18 : 8 * nIO0 + 256 * ℓ + 536870912 * (q + 3) + 16 ≤
            8 * nIO0 + 256 * ℓ + 536870912 * (q + 3) + 18 :=
          Nat.add_le_add_left (by decide : 16 ≤ 18) _
        exact le_trans (Nat.mul_le_mul_left 32 (Nat.add_le_add_right hWFMax 16))
          (le_trans (Nat.mul_le_mul_left 32 h16_le_18)
            (le_trans hMaxL_lt_TH (Nat.le_of_lt hTH_bank))) }
  refine ⟨hGeom, hTH_bank, hwTH, fun L hL => ?_⟩
  rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num] at hL
  have hSlotL : wordsFor w L ≤ sessionChainSlotWords w ℓ q nIO0 := by
    unfold sessionChainSlotWords
    rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num]
    exact le_trans (wordsFor_mono w hL) (Nat.le_add_right _ 16)
  have hL_lt_TH : 1 + (L + 2) ≤ T_H0 := by
    clear hTwoW hwTH hTH_bank
    exact le_trans
      (by omega : 1 + (L + 2) ≤ 32 * (8 * nIO0 + 256 * ℓ + 536870912 * (q + 3) + 18))
      hMaxL_lt_TH
  have hFitL2 : Fits w (L + 2) := by
    unfold Fits
    have hLtBank : L + 2 < bankSz w :=
      lt_of_lt_of_le (Nat.lt_of_succ_le (by omega : L + 3 ≤ T_H0)) (Nat.le_of_lt hTH_bank)
    exact lt_of_lt_of_le hLtBank (by rw [hTwoW]; exact Nat.le_mul_of_pos_left _ (by decide))
  have hBankL2 : 1 + wordsFor w (L + 2) ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_le_self w (L + 2)) 1)
      (le_trans hL_lt_TH (Nat.le_of_lt hTH_bank))
  exact ⟨hSlotL, hFitL2, hBankL2⟩

/-- `RefuseParams.BoundsOK` and `stepBudget` bank/width bounds for
`M := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩` whenever `n_red ≤ nIO` and `nAns_sess ≤ nIO`. -/
theorem refuseBounds_sessionChain {w ℓ qep q qInst T_base n n_red nAns_sess : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (hnAns : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hnAnsPos : 1 ≤ nAns_sess)
    (hTH_bank : sessionTimeH ℓ qep qInst T_base n < bankSz w)
    (hwTH : w * sessionTimeH ℓ qep qInst T_base n < 2 ^ w) :
    let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩
    M.BoundsOK (bankSz w) ∧
    M.stepBudget ≤ bankSz w ∧
    w * M.stepBudget < 2 ^ w := by
  intro M
  obtain ⟨hw64, hw192⟩ := hWin
  have hParts0 := sessionTimeH_ge_parts ℓ qep qInst T_base n
  generalize hnIO_eq : sessionIOBound ℓ qep n = nIO at hnRed hnAns hParts0
  generalize hTH_eq : sessionTimeH ℓ qep qInst T_base n = T_H at hTH_bank hwTH hParts0
  generalize hCS_eq : sessionCostSum ℓ qep qInst = C_S at hParts0
  have hQuad : 102404096 * (qInst + 3) ^ 2 ≤ C_S := by
    rw [← hCS_eq]; exact sessionCostSum_ge_quad ℓ qep qInst
  clear hnIO_eq hTH_eq hCS_eq
  have hQLe : q + 3 ≤ qInst + 3 := by omega
  have hℓ1 : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  clear hℓ
  have hCtCap : sessRefuseCtCap ℓ < 268435456 := by
    unfold sessRefuseCtCap; omega
  have hWFCt : wordsFor w (sessRefuseCtCap ℓ) ≤ 4194304 := by
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have hqS : q + 3 ≤ (qInst + 3) ^ 2 := by
    calc q + 3 ≤ qInst + 3 := hQLe
      _ ≤ (qInst + 3) * (qInst + 3) := Nat.le_mul_self _
      _ = (qInst + 3) ^ 2 := (sq (qInst + 3)).symm
  have h9 : 9 ≤ (qInst + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hStepLeTH : M.stepBudget ≤ T_H := by
    dsimp only [M, RefuseParams.stepBudget]
    have h1 : 64 * (n_red + nAns_sess) ≤ 128 * (nIO + 1) := by omega
    have h2 : 128 * (nIO + 1) ≤ 16384 * ((qInst + 3) * (nIO + 1)) := by
      calc 128 * (nIO + 1) ≤ 16384 * (3 * (nIO + 1)) := by omega
        _ ≤ 16384 * ((qInst + 3) * (nIO + 1)) :=
            Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_right _ (by omega))
    have h3 : 32 * sessRefuseCtCap ℓ + q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) + 512 ≤
        1572864 * C_S := by
      have hqW : q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) ≤ 33554500 * (qInst + 3) ^ 2 := by
        calc q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ))
            ≤ q * 33554500 := Nat.mul_le_mul_left q (by omega)
          _ = 33554500 * q := Nat.mul_comm _ _
          _ ≤ 33554500 * (q + 3) := Nat.mul_le_mul_left 33554500 (by omega)
          _ ≤ 33554500 * (qInst + 3) ^ 2 := Nat.mul_le_mul_left 33554500 hqS
      have hMid : 32 * sessRefuseCtCap ℓ + q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) + 512 ≤
          161067716050944 * (qInst + 3) ^ 2 := by omega
      have hFact : 161067716050944 * (qInst + 3) ^ 2 =
          1572864 * (102404096 * (qInst + 3) ^ 2) := by ring
      rw [hFact] at hMid
      exact le_trans hMid (Nat.mul_le_mul_left 1572864 hQuad)
    omega
  have hMemLeTH : M.memTop ≤ T_H := by
    dsimp only [M]
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase RefuseParams.inEnd
    dsimp only
    have w1 := wordsFor_le_self w n_red
    have w2 := wordsFor_le_self w (1 + n_red)
    have w3 := wordsFor_le_self w (1 + n_red + nAns_sess)
    have w4 := wordsFor_le_self w nAns_sess
    have hIO : 8 * nIO + 32 ≤ 16384 * ((qInst + 3) * (nIO + 1)) := by
      calc 8 * nIO + 32 ≤ 16384 * (3 * (nIO + 1)) := by omega
        _ ≤ 16384 * ((qInst + 3) * (nIO + 1)) :=
            Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_right _ (by omega))
    have hQ : wordsFor w (sessRefuseCtCap ℓ) + 6 * q +
        q * (wordsFor w (sessRefuseCtCap ℓ) + 1) + 20 ≤
        1572864 * C_S := by
      have hqM : q * (wordsFor w (sessRefuseCtCap ℓ) + 1) ≤ 4194305 * (qInst + 3) ^ 2 := by
        calc q * (wordsFor w (sessRefuseCtCap ℓ) + 1)
            ≤ q * 4194305 := Nat.mul_le_mul_left q (by omega)
          _ = 4194305 * q := Nat.mul_comm _ _
          _ ≤ 4194305 * (q + 3) := Nat.mul_le_mul_left 4194305 (by omega)
          _ ≤ 4194305 * (qInst + 3) ^ 2 := Nat.mul_le_mul_left 4194305 hqS
      have h6q : 6 * q ≤ 6 * (qInst + 3) ^ 2 :=
        Nat.mul_le_mul_left 6 (le_trans (by omega : q ≤ q + 3) hqS)
      have hMid : wordsFor w (sessRefuseCtCap ℓ) + 6 * q +
          q * (wordsFor w (sessRefuseCtCap ℓ) + 1) + 20 ≤
          161067716050944 * (qInst + 3) ^ 2 := by omega
      have hFact : 161067716050944 * (qInst + 3) ^ 2 =
          1572864 * (102404096 * (qInst + 3) ^ 2) := by ring
      rw [hFact] at hMid
      exact le_trans hMid (Nat.mul_le_mul_left 1572864 hQuad)
    omega
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
    congr 1; omega
  have hSB_lt : M.stepBudget < 2 ^ w :=
    lt_of_le_of_lt hStepLeTH (lt_of_lt_of_le hTH_bank (by omega))
  refine ⟨{ w_ge := hw64
            w_le := hw192
            nAns_pos := hnAnsPos
            mem_le := le_trans hMemLeTH (Nat.le_of_lt hTH_bank)
            bank_le := le_rfl
            bits_fit := by
              have hLeSB : 1 + M.n + M.nAns + M.ctCap + 16 ≤ M.stepBudget := by
                dsimp only [M, RefuseParams.stepBudget]; omega
              exact lt_of_le_of_lt hLeSB hSB_lt },
    le_trans hStepLeTH (Nat.le_of_lt hTH_bank),
    lt_of_le_of_lt (Nat.mul_le_mul_left w hStepLeTH) hwTH⟩

private theorem length_le_ramInstrBits_sum {r : ℕ} :
    ∀ (p : RAMProgram r), p.length ≤ (p.map ramInstrBits).sum
  | [] => Nat.zero_le _
  | ins :: rest => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := ramInstrBits_ge_six ins
      have h2 := length_le_ramInstrBits_sum rest
      omega

private theorem advQuerySitesAux_len_le {r : ℕ} :
    ∀ k (p : RAMProgram r), (advQuerySitesAux k p).length ≤ p.length := by
  intro k p
  induction p generalizing k with
  | nil => exact Nat.zero_le _
  | cons ins rest ih =>
      cases ins <;> simp only [advQuerySitesAux, List.length_cons] <;>
        (have := ih (k + 1); omega)

/-- Bound `compileAdvUnit` instruction length linearly by `2 * (p_A.map ramInstrBits).sum + 2`. -/
theorem compileAdvUnit_len_le_two_bits {r_A : ℕ}
    (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB basePC qB hD flt p_A).length ≤
      2 * (p_A.map ramInstrBits).sum + 2 := by
  have hLen := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
    regRetIdx regTmp1 regSrcB basePC qB hD flt p_A
  have hSites : ∀ k (p : RAMProgram r_A),
      p.length + 11 * (advQuerySitesAux k p).length + 3 * (advHaltSitesAux k p).length ≤
        2 * (p.map ramInstrBits).sum := by
    intro k p
    induction p generalizing k with
    | nil => simp [advQuerySitesAux, advHaltSitesAux]
    | cons ins rest ih =>
        have h6 := ramInstrBits_ge_six ins
        have hrec := ih (k + 1)
        cases ins <;>
          simp only [List.length_cons, List.map_cons, List.sum_cons, advQuerySitesAux,
            advHaltSitesAux] <;>
          omega
  have h0 := hSites 0 p_A
  omega

private theorem six_mul_length_le_ramInstrBits_sum {r : ℕ} :
    ∀ (p : RAMProgram r), 6 * p.length ≤ (p.map ramInstrBits).sum
  | [] => by simp
  | instr :: rest => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := ramInstrBits_ge_six instr
      have h2 := six_mul_length_le_ramInstrBits_sum rest
      omega

/-- Bound `stageUnitLen` linearly by `5 * ramProgramBits p₀ + 20` (for `closeCoin1`/`closeCoin2`). -/
theorem stageUnitLen_le_two_bits {r₀ r_A : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (p₀ : RAMProgram r₀) :
    stageUnitLen r_A j hr₀ p₀ ≤ 5 * ramProgramBits p₀ + 20 := by
  rw [← relocCallUnit_stage_length (r_A := r_A) j hr₀ 0 0 0 0 0 0 p₀]
  have hRel := relocCallUnit_length_le_linear (r_A := r_A) (embStage j hr₀) 0 0 0 0 0 0 p₀
  have hLin := six_mul_length_le_ramInstrBits_sum p₀
  unfold ramProgramBits
  omega

/-- Two `step1AdvSub` instances over child `AdvSubWhere`s matching the same `SubSkel` have identical
`(numCallers, mkRetTargets, codeLen, entryOff, qRetOff, mkCode)` fields. -/
theorem subMatchesSkel_step1_congr {ιP ιA₁ ιA₂ ιG ιW ιOut₁ ιOut₂ ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb₁ : OracleSpec ιA₁} {Prim_amb₂ : OracleSpec ιA₂}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
    [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb₁ : Prim_amb₁.Domain → ℕ} {bAmb₂ : Prim_amb₂.Domain → ℕ}
    {ansOut₁ : spec_out₁.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₁ mode₂ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
    {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {skel₀ : SubSkel r_A}
    {sub₁ : AdvSubWhere AE₁ ansG_in n_in qPredIn aIn r_A w slotWords initP₁ j.val}
    {sub₂ : AdvSubWhere AE₂ ansG_in n_in qPredIn aIn r_A w slotWords initP₂ j.val}
    (hM₁ : SubMatchesSkel skel₀ sub₁) (hM₂ : SubMatchesSkel skel₀ sub₂)
    (hC₁ : sub₁.numCallers + 3 < immCapC) (hC₂ : sub₂.numCallers + 3 < immCapC)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn₁ toIn₂ : outIn → In}
    {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec}
    {Inv₁ Inv₂ : ℕ → RAMSnapshot R.r → Prop}
    (S₁ : Step1Spec AE₁ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R hr₀ ws
      outInLen toIn₁ inMode paMode qFuel Q_init Q_step Q_fin Inv₁)
    (S₂ : Step1Spec AE₂ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R hr₀ ws
      outInLen toIn₂ inMode paMode qFuel Q_init Q_step Q_fin Inv₂) :
    SubMatchesSkel
      (skelOfAdvSub (step1AdvSub j G_geom sub₁ hC₁ R hr₀ ws outInLen toIn₁ inMode paMode qFuel
        Q_init Q_step Q_fin S₁))
      (step1AdvSub j G_geom sub₂ hC₂ R hr₀ ws outInLen toIn₂ inMode paMode qFuel
        Q_init Q_step Q_fin S₂) := by
  obtain ⟨hn1, hr1, hc1, he1, hq1, hm1⟩ := hM₁
  obtain ⟨hn2, hr2, hc2, he2, hq2, hm2⟩ := hM₂
  dsimp only [SubMatchesSkel, skelOfAdvSub, step1AdvSub]
  rw [hn1, hr1, hc1, he1, hq1, hm1, hn2, hr2, hc2, he2, hq2, hm2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two `step2AdvSubShared` instances over child `AdvSubWhere`s matching the same `SubSkel` have
identical `(numCallers, mkRetTargets, codeLen, entryOff, qRetOff, mkCode)` fields. -/
theorem subMatchesSkel_step2Shared_congr {ιP ιA₁ ιA₂ ιG ιW ιOut₁ ιOut₂ ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb₁ : OracleSpec ιA₁} {Prim_amb₂ : OracleSpec ιA₂}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
    [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb₁ : Prim_amb₁.Domain → ℕ} {bAmb₂ : Prim_amb₂.Domain → ℕ}
    {ansOut₁ : spec_out₁.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₁ mode₂ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
    {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {skel₀ : SubSkel r_A}
    {sub₁ : AdvSubWhere AE₁ ansG_in n_in qPredIn aIn r_A w slotWords initP₁ j.val}
    {sub₂ : AdvSubWhere AE₂ ansG_in n_in qPredIn aIn r_A w slotWords initP₂ j.val}
    (hM₁ : SubMatchesSkel skel₀ sub₁) (hM₂ : SubMatchesSkel skel₀ sub₂)
    (hC₁ : sub₁.numCallers + 6 < immCapC) (hC₂ : sub₂.numCallers + 6 < immCapC)
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn₁ toIn₂ : outIn → In}
    {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre₁ InvPost₁ InvPre₂ InvPost₂ : ℕ → RAMSnapshot R.r → Prop}
    {InvFin₁ InvFin₂ : RAMSnapshot R.r → Prop}
    (S₁ : Step2Spec AE₁ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R
      hr₀ ws outInLen toIn₁ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre₁ InvPost₁ InvFin₁)
    (S₂ : Step2Spec AE₂ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R
      hr₀ ws outInLen toIn₂ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre₂ InvPost₂ InvFin₂) :
    SubMatchesSkel
      (skelOfAdvSub (step2AdvSubShared j G_geom sub₁ hC₁ R hr₀ ws outInLen toIn₁ inMode paMode
        qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₁))
      (step2AdvSubShared j G_geom sub₂ hC₂ R hr₀ ws outInLen toIn₂ inMode paMode
        qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₂) := by
  obtain ⟨hn1, hr1, hc1, he1, hq1, hm1⟩ := hM₁
  obtain ⟨hn2, hr2, hc2, he2, hq2, hm2⟩ := hM₂
  dsimp only [SubMatchesSkel, skelOfAdvSub, step2AdvSubShared, step2AdvSubCore]
  rw [hn1, hr1, hc1, he1, hq1, hm1, hn2, hr2, hc2, he2, hq2, hm2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-dependent `PassAInMode` register/slot fit predicate (avoids `match` motive generalization). -/
@[expose] def PassAFitsProp (w slotWords : ℕ) : PassAInMode → Prop
  | .unitAIn => True
  | .slotAIn aLen => Fits w aLen ∧ wordsFor w aLen ≤ slotWords

/-- Context-uniform (`o : Ctx`) AND `AmbEnv`-polymorphic converter from `SessAdv1Spec`: extracts
tight `(tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv)` **once** before quantifying over `AE` and
`o : Ctx` (zero `Classical.choose`!). -/
theorem sessAdv1Spec_to_step1Spec_ctx {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    (hLawPt : LawfulBitCodec Pt)
    (hLawOut : LawfulBitCodec G_out.Domain)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {Ctx outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn)
    {r_A w slotWords n_red qF qOut c_map tBudget : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : OracleRAMTransducer}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (outInLen : ℕ) (toIn : Ctx → outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1))
    (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hPassAFits : PassAFitsProp w slotWords paMode)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w)
    (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim) :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
      (Inv : ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop),
      let R' := tighten1 R tInit tStep tFin
      let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
      ∃ (hr' : R'.r ≤ 256),
        (∀ {ιA ιOut : Type} {Prim_amb : OracleSpec ιA} {spec_out : OracleSpec ιOut}
           [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
           [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
           {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
           {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
           (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP),
           AmbEnvLiftSupp AE →
           ∀ (o : Ctx) (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords (initP0 o) j.val),
             sub.aInLen = paMode.bitLen →
             Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R' hr' ws
               outInLen (toIn o) inMode paMode qF Q_init Q_step Q_fin Inv) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R'.r), Inv (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R'.handleP R'.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                ansPredIn gq (ws.game.decR gq outBits) ∧
                Inv fuel snap')
              snap (ws.game.encQ gq)) ∧
        tInit ≤ R.tInit ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tStep ≤ stepFuel w R.tStep R.tStepK ws.game gq) ∧
        tFin ≤ R.tFin ∧
        tInit + qF * tStep + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have h42LtW : 2 ^ 42 < 2 ^ w := lt_of_lt_of_le (by decide : 2 ^ 42 < 2 ^ 64) hPow64
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, InvX,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx, hPh⟩ := hSpec.hPhases
  have hTIB : tInit ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTFB : tFin ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  let tStep' := if qF = 0 then 0 else tStep
  have htS'_le : tStep' ≤ tStep := by dsimp [tStep']; split_ifs <;> omega
  have hMulEq : qF * tStep' = qF * tStep := by dsimp [tStep']; split_ifs with h0 <;> simp [h0]
  have hTSB : tStep' ≤ bankSz w := by
    dsimp [tStep']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le tStep) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hwTI : w * tInit < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTF : w * tFin < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTS : w * tStep' < 2 ^ w := by
    dsimp [tStep']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le tStep) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  let Inv : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvX x fuel snap
  have hStepPred : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handleP tStep' Q_step.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
            Inv fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handleP tStep'
          (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
          R.handleP tStep' Q_step snap (BitCodec.encode gq) := by
    rintro fuel snap ⟨hFuelLe, x, hx4, hInvX⟩ gq hqP hgq
    have hqF_ne : qF ≠ 0 := by omega
    have hTS_eq : tStep' = tStep := by simp [tStep', hqF_ne]
    rw [hTS_eq]
    obtain ⟨hHS, hCS, hQS⟩ := (hPh x hx4).2.1 fuel snap hInvX gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
      (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ⟨by omega, x, hx4, h4⟩⟩), hCS, hQS⟩
  refine ⟨tInit, tStep', tFin, Q_init, Q_step, Q_fin, Inv, hSpec.hr_hi, ?_,
    fun fuel snap hInv gq hqP hgq => (hStepPred fuel snap hInv gq hqP hgq).1,
    htI, fun gq hqP hgq => le_trans htS'_le (htS gq hqP hgq), htF,
    by rw [hMulEq]; exact hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ AE hLiftSupp o sub hSubAInLen
  exact
    { hLiftSupp := hLiftSupp
      hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hLawOut := hLawOut
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn
      hFitIn := hFitIn
      hSlotOut := hSlotOut
      hAnsOutLe := hAnsOutLe
      hFitTotOut := hFitTotOut
      hBufOut := hBufOut
      hInFits := hInFits
      hInSmall := hInSmall
      hInSpec := hInSpec o
      hInitP0Pres := hInitP0Pres o
      hPassAFits := by cases paMode; trivial; simpa [PassAFitsProp] using hPassAFits
      hSubAInLen := hSubAInLen
      hSitesInit := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.initP) (by omega)) h42LtW
      hSitesHandle := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.handleP) (by omega)) h42LtW
      hSitesFin := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.finishP) (by omega)) h42LtW
      hTInitBank := hTIB
      hwTInit := hwTI
      hTStepBank := hTSB
      hwTStep := hwTS
      hTFinBank := hTFB
      hwTFin := hwTF
      hQFuelFit := hQFFit
      hQFuelSmall := hQFSm
      hInit := fun x_out => by
        have hx4 := hIn4096 o x_out
        obtain ⟨⟨hHI, hCI, hQI⟩, _, _⟩ := hPh (toIn o x_out) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨by cases paMode <;> exact h.1, ⟨le_rfl, toIn o x_out, hx4, h.2⟩⟩), hCI, hQI⟩
      hStep := fun fuel snap hInv gq hqP hgq => by
        obtain ⟨hHS, hCS, hQS⟩ := hStepPred fuel snap hInv gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩), hCS, hQS⟩
      hFin := fun fuel snap ⟨_, x, hx4, hInvX⟩ b => (hPh x hx4).2.2 fuel snap hInvX b }

/-- Context-uniform (`o : Ctx`) AND `AmbEnv`-polymorphic converter from `SessAdv2Spec`: extracts
tight `(tInit, tPre, tRes, tPost, tCD, tFin, Q_*, Inv*)` **once** before quantifying over `AE` and
`o : Ctx` (zero `Classical.choose`!). -/
theorem sessAdv2Spec_to_step2Spec_ctx {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    (hLawPt : LawfulBitCodec Pt)
    (hLawOut : LawfulBitCodec G_out.Domain)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {Ctx outIn In : Type} [BitCodec outIn] [BitCodec In]
    (dIn : In)
    {r_A w slotWords n_red qF qOut c_map tBudget : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : TwoStageRAMTransducer}
    (outInLen : ℕ) (toIn : Ctx → outIn → In)
    (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hSlotAnsIn : wordsFor w nAns_in ≤ slotWords)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1))
    (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w)
    (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim) :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
      (InvPre InvPost : ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop)
      (InvFin : RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop),
      let R' := tighten2 R tInit tPre tRes tPost tCD tFin
      let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        (∀ {ιA ιOut : Type} {Prim_amb : OracleSpec ιA} {spec_out : OracleSpec ιOut}
           [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
           [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
           {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
           {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
           (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP),
           AmbEnvLiftSupp AE →
           ∀ (o : Ctx) (sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val),
             sub.aInLen = 0 →
             Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R'
               hr' ws outInLen (toIn o) inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
               InvPre InvPost InvFin) ∧
        tInit ≤ R.tInit ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tPre ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
        tRes ≤ R.tRes ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tPost ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
        tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
        tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
          Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.qGame ≤ 4 ∧ Q_pre.qGame ≤ 2 ∧ Q_res.qGame ≤ 2 ∧
        Q_post.qGame ≤ 2 ∧ Q_cd.qGame ≤ 4 ∧ Q_fin.qGame ≤ 4 ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
        Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have h42LtW : 2 ^ 42 < 2 ^ w := lt_of_lt_of_le (by decide : 2 ^ 42 < 2 ^ 64) hPow64
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
      InvPreX, InvPostX, InvFinX, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tPre' := if qF = 0 then 0 else tPre
  let tPost' := if qF = 0 then 0 else tPost
  have htPr'_le : tPre' ≤ tPre := by dsimp [tPre']; split_ifs <;> omega
  have htPo'_le : tPost' ≤ tPost := by dsimp [tPost']; split_ifs <;> omega
  have hMulMax : qF * max tPre' tPost' = qF * max tPre tPost := by
    dsimp [tPre', tPost']; split_ifs with h0 <;> simp [h0]
  have hTIB : tInit ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTRB : tRes ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTCB : tCD ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTFB : tFin ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hPrLeMax : tPre ≤ max tPre tPost := Nat.le_max_left _ _
  have hPoLeMax : tPost ≤ max tPre tPost := Nat.le_max_right _ _
  have hTPrB : tPre' ≤ bankSz w := by
    dsimp [tPre']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le (max tPre tPost)) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTPoB : tPost' ≤ bankSz w := by
    dsimp [tPost']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le (max tPre tPost)) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hwTI : w * tInit < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTR : w * tRes < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTC : w * tCD < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTF : w * tFin < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTPr : w * tPre' < 2 ^ w := by
    dsimp [tPre']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le (max tPre tPost)) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTPo : w * tPost' < 2 ^ w := by
    dsimp [tPost']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le (max tPre tPost)) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  let InvPre : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPreX x fuel snap
  let InvPost : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPostX x fuel snap
  let InvFin : RAMSnapshot R.r → Prop :=
    fun snap => ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvFinX x snap
  refine ⟨tInit, tPre', tRes, tPost', tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
    InvPre, InvPost, InvFin, hSpec.hr_hi, ?_,
    htI, fun gq hqP hgq => le_trans htPr'_le (htPr gq hqP hgq), htR,
    fun gq hqP hgq => le_trans htPo'_le (htPo gq hqP hgq), htC, htF,
    by rw [hMulMax]; exact hTBnd, hQP,
    hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF,
    hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ AE hLiftSupp o sub hSubAInLen
  exact
    { hLiftSupp := hLiftSupp
      hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hLawOut := hLawOut
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hIn2Enc := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn
      hFitIn := hFitIn
      hAnsInLe := fun gq _ hLen => hAnsInLe gq hLen
      hSlotAnsIn := hSlotAnsIn
      hSlotOut := hSlotOut
      hAnsOutLe := hAnsOutLe
      hFitTotOut := hFitTotOut
      hBufOut := hBufOut
      hInFits := hInFits
      hInSmall := hInSmall
      hInSpec := hInSpec o
      hInitP0Pres := hInitP0Pres o
      hPassAFits := trivial
      hSubAInLen := hSubAInLen
      hSitesInit := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.initP) (by omega)) h42LtW
      hSitesPre  := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.handlePreP) (by omega)) h42LtW
      hSitesRes  := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.resumeP) (by omega)) h42LtW
      hSitesPost := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.handlePostP) (by omega)) h42LtW
      hSitesCD   := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.chDoneP) (by omega)) h42LtW
      hSitesFin  := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_len_le 0 R.finishP) (by omega)) h42LtW
      hQFuel1Fit := hQFFit
      hQFuel1Small := hQFSm
      hQFuel2Fit := hQFFit
      hQFuel2Small := hQFSm
      hTInitBank := hTIB
      hwTInit := hwTI
      hTPreBank := hTPrB
      hwTPre := hwTPr
      hTResBank := hTRB
      hwTRes := hwTR
      hTPostBank := hTPoB
      hwTPost := hwTPo
      hTCDBank := hTCB
      hwTCD := hwTC
      hTFinBank := hTFB
      hwTFin := hwTF
      hInit := fun x_out => by
        have hx4 := hIn4096 o x_out
        obtain ⟨⟨hHI, hCI, hQI⟩, _, _, _, _, _⟩ := hPh (toIn o x_out) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨rfl, ⟨le_rfl, toIn o x_out, hx4, h⟩⟩), hCI, hQI⟩
      hPre := fun fuel₁' snap ⟨hFLe, x, hx4, hIPre⟩ gq hqP hgq => by
        have hqF_ne : qF ≠ 0 := by omega
        have hEq : tPre' = tPre := by simp [tPre', hqF_ne]
        dsimp only [tighten2, stepFuel]
        rw [hEq]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.1 fuel₁' snap hIPre gq hqP hgq
        refine ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h) ?_, hCP, hQP0⟩
        intro outB sn hOut
        rcases outB with _ | ⟨hd, tl⟩
        · exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
        · cases hd
          · exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
          · exact ⟨ramPhaseHaltsStepAt_mono hOut.1 le_rfl le_rfl le_rfl (fun _ h => h)
              (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨le_rfl, x, hx4, h3⟩⟩), hOut.2.1, hOut.2.2⟩
      hPost := fun fuel₂' snap ⟨hFLe, x, hx4, hIPost⟩ gq hqP hgq => by
        have hqF_ne : qF ≠ 0 := by omega
        have hEq : tPost' = tPost := by simp [tPost', hqF_ne]
        dsimp only [tighten2, stepFuel]
        rw [hEq]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.2.1 fuel₂' snap hIPost gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨by omega, x, hx4, h3⟩⟩), hCP, hQP0⟩
      hCD := fun fuel₁ snap ⟨_, x, hx4, hIPre⟩ b => by
        obtain ⟨hHC, hCC, hQC0⟩ := (hPh x hx4).2.2.2.1 fuel₁ snap hIPre b
        exact ⟨ramPhaseHaltsStepAt_mono hHC le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨x, hx4, h⟩), hCC, hQC0⟩
      hPostFin := fun fuel₂ snap ⟨_, x, hx4, hIPost⟩ =>
        ⟨x, hx4, (hPh x hx4).2.2.2.2.1 fuel₂ snap hIPost⟩
      hFin := fun snap ⟨x, hx4, hIFin⟩ b => (hPh x hx4).2.2.2.2.2 snap hIFin b }

end GeometryAndHelpers


/-! ## §2. Witness-First Unified `SessionChainEnv`, `PrimCapGuard`, & Real-Hook `X25519Pt` Witnesses -/

section ChainEnvAndWitnesses

/-- Linked native `OracleWordRAM` certificate for an oracle-queried Session leaf `W_leaf`
(`CkaG`, `PrngG`, `SaltPrfG`, `WireG`, `PtPrfG`), reserving `(T_slack, D_slack)` for post-link
target guards when `bPrim = sessAllPrimCap ℓ`. -/
@[expose] def OracleLeafWitness {ι₀ ιW Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    (W_leaf : OracleSpec.{0, 0} ιW) (bChal : W_leaf.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (w T_H D_H q_chal_max c_H : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool)
    (T_slack : ℕ := 0) (D_slack : ℕ := 0) : Prop :=
  ∃ (G_ctx : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (T_linked D_linked q_chal q_prim : ℕ),
    q_chal ≤ q_chal_max ∧
    T_linked + T_slack ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked + D_slack ≤ D_H ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀ bChal) T_linked (q_chal + q_prim) D_linked g ∧
    eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (g ()) (prolComp >>= G_ctx) ∧
    ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv ambImpl W_leaf) (G_ctx (f_ctx y)))
        (D_sem y)

/-- Linked native `OracleWordRAM` certificate for a 64-byte PRG Session leaf
(`chainPrg`, `rootPrg`, `expandPrg`), reserving `(T_slack, D_slack)` for post-link target guards. -/
@[expose] def CoinLeafWitness {ι₀ Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx)
    (w T_H D_H c_H : ℕ)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256))
    (T_slack : ℕ := 0) (D_slack : ℕ := 0) : Prop :=
  ∃ (G_ctx : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (T_linked D_linked q_prim : ℕ),
    T_linked + T_slack ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked + D_slack ≤ D_H ∧
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
    (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (prolCoinComp rc >>= fun o => G_ctx o rc)) ∧
    ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl) (G_ctx (f_ctx y) rc) = D_sem y rc

/-- Post-link `sessAllPrimCap ℓ → sessPrimAnsBudget ℓ` target guard witness (`SC4`
`SessPrimCapTargetGuard` + `SessChainGuardBridge`): unconditionally discharged from the fixed-width
`BitCodec Pt` encoding bound `∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k`. -/
structure PrimCapGuard (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (sP : SessPrimBundle ℓ Pt) (w : ℕ) : Prop where
  hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k

/-- Per-query `SessG ℓ` answer-bit budget bounded in `[1, nAns_sess]`. -/
structure SessAnsBudgetAt (ℓ nAns_sess : ℕ) where
  budget : (SessG ℓ).Domain → ℕ
  hPos : ∀ gq, 1 ≤ budget gq
  hLe : ∀ gq, budget gq ≤ nAns_sess

/-- **Unified `8`-Hop Session Chain Environment (`SessionChainEnv`):**
decouples the banks-`4..11` chain engine (`sessMixMapsPurePreds_of_phaseSpecs`) from whether
Bank-`0..3` and `(idA, (idB, s))` come from static L2 constants (`sessionChainEnv_l2*`) or
SC5's dynamic Stage-1/Stage-2 `HaltedPrefixPrologueSub` (`MPrimGA ℓ Pt`, `#67`). -/
structure SessionChainEnv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    (S₀ : OracleSpec.{0, 0} ι₀)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (bS₀ : S₀.Domain → ℕ)
    (P_args : SessPrimArgs ℓ Pt)
    (ambImpl : QueryImpl S₀ ProbComp)
    (w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ)
    (oa_ext : ProbComp Y)
    (idA_ext idB_ext : Y → IdentityKey)
    (s_ext : Y → BitVec 256)
    (A_ext : Y → SessAdv ℓ)
    (P_leaf : SessLeafPreds Pt ℓ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) where
  hLawPt : LawfulBitCodec Pt
  hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim
  hNES₀ : ShortAnsNonemptyAt S₀ bS₀
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hqInst : q ≤ qInst
  hnRed : n_red ≤ sessionIOBound ℓ qep n
  hnAns : nAns_sess ≤ sessionIOBound ℓ qep n
  hnAnsPos : 1 ≤ nAns_sess
  ansSessPkg : SessAnsBudgetAt ℓ nAns_sess :=
    ⟨fun _ => nAns_sess, fun _ => hnAnsPos, fun _ => le_rfl⟩
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)
  hFitsDB : Fits w D_base
  hFitsCExec : Fits w (c_exec + sessionPrimCap ℓ qep qInst)
  hc_exec_le : c_exec ≤ c_base
  ctxOf : Ctx → PrefixCtx
  dfltCtx : Ctx
  f_ctx : Y → Ctx
  hCtxEq : ∀ y ∈ support oa_ext, ctxOf (f_ctx y) = (idA_ext y, (idB_ext y, s_ext y))
  initP0_core : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop
  hInitCorePres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ} (o : Ctx),
    initP0_core o m₁ r₁ →
    (∀ a, a < 4 * bankSz w → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0_core o m₂ r₂
  AE_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀ (S₀ + W_leaf)
      (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
  hLiftSupp_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftSupp (AE_adv W_leaf bChal)
  hSimAmbEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    (AE_adv W_leaf bChal).simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
  hSem_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    SessAmbAdvSem (AE_adv W_leaf bChal) P_args.impl ambImpl
  CE_coin : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀
  hLiftSupp_coin : AmbEnvLiftSupp CE_coin.AE
  hSem_coin : SessCoinTopSem CE_coin P_args.impl ambImpl
  baseSkel : SubSkel r_A
  hBaseCallers : baseSkel.numCallers ≤ 1
  hBaseCodeLen : baseSkel.codeLen ≤ 2 * D_base + 200
  baseTime : Ctx → ℕ
  baseSub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := SessG ℓ) (AE_adv W_leaf bChal) ansSessPkg.budget n_red (fun _ => True)
      Unit r_A w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (ctxOf o')) initP0_core o) 0
  baseSub_coin : ∀ o : Ctx,
    AdvSubWhere (G := SessG ℓ) CE_coin.AE ansSessPkg.budget n_red (fun _ => True)
      Unit r_A w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (ctxOf o')) initP0_core o) 0
  hBaseMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel baseSkel (baseSub_adv W_leaf bChal o)
  hBaseMatch_coin : ∀ o : Ctx, SubMatchesSkel baseSkel (baseSub_coin o)
  hBaseInstr_dflt : (baseSub_coin dfltCtx).instrBitsBound ≤ baseSkel.instrBitsBound
  hBaseAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).aInLen = 0
  hBaseAIn_coin : ∀ o : Ctx, (baseSub_coin o).aInLen = 0
  hBaseTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).timeBudget ≤ baseTime o
  hBaseTime_coin : ∀ o : Ctx, (baseSub_coin o).timeBudget ≤ baseTime o
  hBaseAq : ∀ y ∈ support oa_ext, MakesAtMostQueries (A_ext y) q
  hBaseFit : ∀ y ∈ support oa_ext, AllGameQueriesFit n_red (A_ext y)
  hBaseEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    eqOnAnsAt (spec := SessG ℓ) ansSessPkg.budget
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((baseSub_adv W_leaf bChal (f_ctx y)).comp ()))
      (A_ext y)
  hBaseEq_coin : ∀ y ∈ support oa_ext,
    eqOnAnsAt (spec := SessG ℓ) ansSessPkg.budget
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((baseSub_coin (f_ctx y)).comp ()))
      (A_ext y)
  prolAdvComp : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW),
    OracleComp (unifSpec + (S₀ + W_leaf)) Ctx
  prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx
  prolAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ), depth ≤ 8 →
    (callerBase : ℕ) → callerBase ≤ 64 →
    (chainExtraTime q_chain : ℕ) →
    TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) depth
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (ctxOf o')) initP0_core) false
  prolCoin : ∀ (depth : ℕ), depth ≤ 8 →
    (callerBase : ℕ) → callerBase ≤ 64 →
    (chainExtraTime q_chain : ℕ) →
    TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) depth
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (ctxOf o')) initP0_core) true
  hProlAdv_comp : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    (prolAdv W_leaf bChal depth hd callerBase hC chainExtraTime q_chain).comp () = prolAdvComp W_leaf
  hProlCoin_comp : ∀ (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ)
    (rc : BitVec 256 × BitVec 256),
    (prolCoin depth hd callerBase hC chainExtraTime q_chain).comp rc = prolCoinComp rc
  hProlAdv_bounds : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    let prol := prolAdv W_leaf bChal depth hd callerBase hC chainExtraTime q_chain
    prol.callerBase = callerBase ∧
    prol.numCallers ≤ 1 ∧
    prol.codeLen ≤ 2 * D_base + 200 ∧
    natFieldBits r_A + prol.instrBitsBound + baseSkel.instrBitsBound ≤
      ramLinkFactor * D_base + 150000 ∧
    (∀ o : Ctx, baseTime o + chainExtraTime ≤ prol.subTime o) ∧
    prol.totalBudget ≤ T_base + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      chainExtraTime + 1000
  hProlCoin_bounds : ∀ (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    let prol := prolCoin depth hd callerBase hC chainExtraTime q_chain
    prol.callerBase = callerBase ∧
    prol.numCallers ≤ 1 ∧
    prol.codeLen ≤ 2 * D_base + 200 ∧
    natFieldBits r_A + prol.instrBitsBound + baseSkel.instrBitsBound ≤
      ramLinkFactor * D_base + 150000 ∧
    (∀ o : Ctx, baseTime o + chainExtraTime ≤ prol.subTime o) ∧
    prol.totalBudget ≤ T_base + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      chainExtraTime + 1000
  hProlAdv_noChal : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prolAdvComp W_leaf))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) 0
  hProlAdv_qb : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (runChain : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (q_chain : ℕ),
    (∀ (o : Ctx) (q_sub : ℕ),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ ansSessPkg.budget))
          ((baseSub_adv W_leaf bChal o).comp ()))
        (fun q' => q' matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (runChain o))
        (fun q' => liftPred (clsPredTwoSum 0) q' = true) (q_sub + q_chain)) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prolAdvComp W_leaf >>= runChain))
      (fun q' => liftPred (clsPredTwoSum 0) q' = true) (c_exec + q_chain)
  hProlCoin_qb : ∀ (rc : BitVec 256 × BitVec 256)
    (runCoin : Ctx → OracleComp (unifSpec + S₀) Bool) (q_chain : ℕ),
    (∀ (o : Ctx) (q_sub : ℕ),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ ansSessPkg.budget))
          ((baseSub_coin o).comp ()))
        (fun q' => q' matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (runCoin o))
        (fun q' => liftPred (clsPredOne 0) q' = true) (q_sub + q_chain)) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prolCoinComp rc >>= runCoin))
      (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + q_chain)
  close_cka : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (CkaG Pt) ckaAnsBudget ambImpl oa_ext f_ctx
      (prolAdvComp (CkaG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (2 + 2 * q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (PrngG Pt) prngAnsBudget ambImpl oa_ext f_ctx
      (prolAdvComp (PrngG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (min (2 + 2 * q) (q + 3)) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ SaltPrfG saltPrfAnsBudget ambImpl oa_ext f_ctx
      (prolAdvComp SaltPrfG) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) ambImpl oa_ext f_ctx
      (prolAdvComp (MultiSlotWireGA Pt ℓ)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext f_ctx
      (prolAdvComp (PtPrfG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (q + 1) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_leaf.expandPrg (prefixPrgAvg oa_ext D_sem)

section SessionChainEnvAccessors

variable {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ι₀ Ctx Y : Type} {S₀ : OracleSpec.{0, 0} ι₀}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bS₀ : S₀.Domain → ℕ} {P_args : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_leaf : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}

abbrev SessionChainEnv.ansSess
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim) :
    (SessG ℓ).Domain → ℕ :=
  E.ansSessPkg.budget

theorem SessionChainEnv.hAnsSessPos
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim) :
    ∀ gq, 1 ≤ E.ansSess gq :=
  E.ansSessPkg.hPos

theorem SessionChainEnv.hAnsSessLe
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim) :
    ∀ gq, E.ansSess gq ≤ nAns_sess :=
  E.ansSessPkg.hLe

end SessionChainEnvAccessors

/-- **Post-Link Target-Guard Hooks (`GuardedChainHooks`):**
upgrades any `SessionChainEnv` at `bS₀` (`sessPrimAllCapBudget ℓ` in L2, `mprimAllCapBudget ℓ` in
L3/Main) to `TargetRAMWithin` at `bS₀_head` (`sessPrimAnsBudget ℓ` / `mprimAnsBudget ℓ`) into
`P_out : SessLeafPreds Pt ℓ` without modifying `SessionChainEnv`. -/
structure GuardedChainHooks
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (P_out : SessLeafPreds Pt ℓ) where
  bS₀_head : S₀.Domain → ℕ
  kPt : ℕ
  hkPt : kPt ≤ 512
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  kindAdv : GuardKind
  kindCoin : GuardKind
  hNE_head : ShortAnsNonemptyAt S₀ bS₀_head
  hrA : r_A + 4096 < immCapC
  isScannedCoin : S₀.Domain → Bool
  hSpecCoin : GuardClass0Spec S₀ bS₀ bS₀_head kindCoin ℓ Pt (clsPredOne 0) isScannedCoin
  isScannedAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW), (S₀ + W_leaf).Domain → Bool
  hSpecAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    GuardClass0Spec (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (ansBudgetSum bS₀_head bChal)
      kindAdv ℓ Pt (clsPredTwoSum 0) (isScannedAdv W_leaf)
  hLiftW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftWords (E.AE_adv W_leaf bChal) w (guardQWordsMax ℓ qep qInst n)
  hLiftW_coin : AmbEnvLiftWords E.CE_coin.AE w (guardQWordsMax ℓ qep qInst n)
  hLiftW_topCoin : CoinTopEnvLiftWords E.CE_coin w (guardQWordsMax ℓ qep qInst n)
  B_exec : ℕ
  hBExecLe : B_exec ≤ 6800 * sessionCostSum ℓ qep qInst +
    25 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))
  hProlAdv_guardB : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (runChain : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    {q_chain wEx_chain : ℕ},
    q_chain ≤ 3 * sessionCostSum ℓ qep qInst →
    wEx_chain ≤ 192 * sessionCostSum ℓ qep qInst +
      32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) →
    (∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ)
            (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_adv W_leaf bChal o).comp ()))
        q_sub wEx_sub →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf))
        (ansBudgetSum bS₀ bChal) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (runChain o))
        (q_sub + q_chain) (wEx_sub + wEx_chain)) →
    CompGuardBudget (clsPredTwoSum 0) (isScannedAdv W_leaf)
      (guardQLenMax w ℓ qep qInst n) w
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (E.prolAdvComp W_leaf >>= runChain))
      (guardChainB0 ℓ qep qInst n B_exec)
  hProlCoin_guardB : ∀ (rc : BitVec 256 × BitVec 256),
    (BitCodec.encode rc).length ≤ sessionWireMin →
    ∀ (runCoin : Ctx → OracleComp (unifSpec + S₀) Bool) {q_chain wEx_chain : ℕ},
      q_chain ≤ 3 * sessionCostSum ℓ qep qInst →
      wEx_chain ≤ 192 * sessionCostSum ℓ qep qInst +
        32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) →
      (∀ (o : Ctx) (q_sub wEx_sub : ℕ),
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
          (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ)
              (ansBudgetSum bS₀ E.ansSess))
            ((E.baseSub_coin o).comp ()))
          q_sub wEx_sub →
        AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀) bS₀) (runCoin o))
          (q_sub + q_chain) (wEx_sub + wEx_chain)) →
      CompGuardBudget (clsPredOne 0) isScannedCoin
        (guardQLenMax w ℓ qep qInst n) w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (E.prolCoinComp rc >>= runCoin))
        (guardChainB0 ℓ qep qInst n B_exec)
  close_cka : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ bS₀_head (CkaG Pt) ckaAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (CkaG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (2 + 2 * q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ bS₀_head (PrngG Pt) prngAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PrngG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (min (2 + 2 * q) (q + 3)) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ bS₀_head SaltPrfG saltPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp SaltPrfG) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ bS₀_head (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      ambImpl oa_ext E.f_ctx (E.prolAdvComp (MultiSlotWireGA Pt ℓ)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ bS₀_head (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PtPrfG Pt)) w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (q + 1) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH (2 ^ 60) D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.expandPrg (prefixPrgAvg oa_ext D_sem)

private theorem isQueryBoundP_restrictAnsAt_liftGameToPrim {ι₀ ιG : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (G : OracleSpec.{0, 0} ιG)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bS₀ : S₀.Domain → ℕ) (ansG : G.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
        (simulateQ (liftGameToPrim S₀ G) oa))
      (fun q => q matches .inr (.inl _)) 0 := by
  let S_out := unifSpec + specAnsAt (S₀ + G) (ansBudgetSum bS₀ ansG)
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _)
          _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change IsQueryBoundP
          ((OracleSpec.query (spec := S_out) (.inr (.inr gq)) : OracleComp S_out _) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun a => ih a.1⟩

private theorem l2_oracleLeaf_close {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H q_chal_max c_H T_slack D_slack : ℕ}
    {D_sem : Unit → OracleComp (unifSpec + W_leaf) Bool}
    (hWit : OracleLeafWitness (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) W_leaf bChal
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl
      (pure ()) id (pure ()) w T_H D_H q_chal_max c_H D_sem T_slack D_slack) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q.isRight = true) q_chal_max ∧
      SessOracleAdvRAMWithin ℓ Pt W_leaf bChal sP w T_H D_H q_chal_max c_H B_ram ∧
      eqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg (pure ()) D_sem) B_ram := by
  let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
  have hPrimShort := sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT
    sP.lam
  have hSimAdvEq : simSessAdv ℓ Pt sP W_leaf = simPrimAdv P_args.impl W_leaf := by
    funext q'; rcases q' with u | (pq | wq) <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_chal, q_prim, hq_le, hT_le, hQ_le, hD_le,
      hQChal, hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram := simulateQ (simSessAdv ℓ Pt sP W_leaf) (g ())
  have hQB_B : IsQueryBoundP B_ram (fun q => q.isRight = true) q_chal_max := by
    dsimp only [B_ram]
    rw [hSimAdvEq]
    exact isQueryBoundP_mono_nat (isQueryBoundP_simPrimAdv_inr P_args.impl hQChal) hq_le
  have hWithin : SessOracleAdvRAMWithin ℓ Pt W_leaf bChal sP w T_H D_H q_chal_max c_H B_ram :=
    ⟨g, isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hq_le,
      isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hQ_le,
      targetRAMWithin_mono hTgt (le_trans (Nat.le_add_right _ _) hT_le)
        (Nat.add_le_add hq_le hQ_le) (le_trans (Nat.le_add_right _ _) hD_le), rfl⟩
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg (pure ()) D_sem) B_ram := by
    rw [prefixAdvAvg_pure]
    have h1 := eqOnAnsAt_simPrimAdv_of_short P_args.impl hPrimShort hEqG
    simp only [pure_bind] at h1
    have h2 := hLeafEq () (by simp)
    dsimp only [B_ram]
    rw [hSimAdvEq]
    exact h2.symm.trans h1.symm
  exact ⟨B_ram, hQB_B, hWithin, hEqB⟩

private theorem l2_coinLeaf_close {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H c_H T_slack D_slack : ℕ}
    {D_sem : Unit → PRGAdversary (BitVec 256 × BitVec 256)}
    (hWit : CoinLeafWitness (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ)
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl
      (pure ()) id (fun _ => pure ()) w T_H D_H c_H D_sem T_slack D_slack) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg (pure ()) D_sem rc =ᵈ B_ram rc := by
  let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
  have hPrimShort := sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT
    sP.lam
  have hSimCoinEq : simSessCoin ℓ Pt sP = simPrimCoin P_args.impl := by
    funext q'; rcases q' with u | pq <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_prim, hT_le, hQ_le, hD_le,
      hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simSessCoin ℓ Pt sP) (g rc)
  refine ⟨B_ram,
    ⟨g, fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ_le,
      targetRAMWithin_mono hTgt (le_trans (Nat.le_add_right _ _) hT_le) hQ_le
        (le_trans (Nat.le_add_right _ _) hD_le), fun _ _ => rfl⟩,
    fun rc hrc => ?_⟩
  rw [prefixPrgAvg_pure]
  have h1 := eq_simPrimCoin_of_eqOnAnsAt P_args.impl hPrimShort (hEqG rc hrc)
  simp only [pure_bind] at h1
  have h2 := hLeafEq () (by simp) rc
  have hEqProb : D_sem () rc = B_ram rc := by
    dsimp only [B_ram]
    rw [hSimCoinEq, h1, h2]
  rw [hEqProb]

private def trivialSessLeafPreds (Pt : Type) (ℓ : ℕ) : SessLeafPreds Pt ℓ where
  cka := fun _ => True
  prng := fun _ => True
  chainPrg := fun _ => True
  rootPrg := fun _ => True
  saltPrf := fun _ => True
  multiWireOtcca := fun _ => True
  expandPrg := fun _ => True
  extractPrf := fun _ => True

/-- **Constructive L2 `SessionChainEnv` Constructor at `sessPrimAnsBudget ℓ` (`sessionChainEnv_l2`):**
instantiates `SessionChainEnv` directly from an unpacked Bank-`0..3` `GameAdvRAMWithinAt` program
`p_A` (`Ctx = Y = Unit`, `oa_ext = pure ()`, `c_exec = c_base = 0`, `n_red = n`,
`nAns_sess = sessionGameAnsBound ℓ qep n`, `P_leaf = sessAbstractLeafPredsEqOn`), with **zero**
`Classical.choose` and **zero** `PrimCapGuard`! -/
private def sessionChainEnv_l2_core {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (bCap : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hLawPt : LawfulBitCodec Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bCap)
    (hPrimShort : ∀ pq a,
      a ∈ support ((⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ :
        SessPrimArgs ℓ Pt).impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bCap pq a)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (_hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    (p_A : RAMProgram r_A) (dOut : Bool) (A : SessAdv ℓ)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsSessPos : ∀ gq, 1 ≤ ansSess gq)
    (hAnsSessLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n)
    (hAq : MakesAtMostQueries A q)
    (hFitQ : AllQueriesFit n A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHaltsA : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A
      ansSess
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanonA : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A ansSess (RAMSnapshot.empty r_A) [])
    (hEqA : eqOnAnsAt (spec := SessG ℓ) ansSess
      (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) A)
    (P_leaf : SessLeafPreds Pt ℓ)
    (hCloseCka : ∀ D_sem,
      OracleLeafWitness (sessPrimSpec ℓ Pt) bCap (CkaG Pt) ckaAnsBudget
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (2 + 2 * q) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.cka (prefixAdvAvg (pure ()) D_sem))
    (hClosePrng : ∀ D_sem,
      OracleLeafWitness (sessPrimSpec ℓ Pt) bCap (PrngG Pt) prngAnsBudget
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (min (2 + 2 * q) (q + 3)) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.prng (prefixAdvAvg (pure ()) D_sem))
    (hCloseSalt : ∀ D_sem,
      OracleLeafWitness (sessPrimSpec ℓ Pt) bCap SaltPrfG saltPrfAnsBudget
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (fsQA q) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.saltPrf (prefixPrfAvg (pure ()) D_sem))
    (hCloseWire : ∀ D_sem,
      OracleLeafWitness (sessPrimSpec ℓ Pt) bCap (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (fsQA q) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.multiWireOtcca (prefixAdvAvg (pure ()) D_sem))
    (hCloseExt : ∀ D_sem,
      OracleLeafWitness (sessPrimSpec ℓ Pt) bCap (PtPrfG Pt) ptPrfAnsBudget
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (q + 1) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.extractPrf (prefixPrfAvg (pure ()) D_sem))
    (hCloseChain : ∀ D_sem,
      CoinLeafWitness (sessPrimSpec ℓ Pt) bCap
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (fun _ => pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.chainPrg (prefixPrgAvg (pure ()) D_sem))
    (hCloseRoot : ∀ D_sem,
      CoinLeafWitness (sessPrimSpec ℓ Pt) bCap
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (fun _ => pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.rootPrg (prefixPrgAvg (pure ()) D_sem))
    (hCloseExp : ∀ D_sem,
      CoinLeafWitness (sessPrimSpec ℓ Pt) bCap
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (fun _ => pure ()) w (sessionTimeH ℓ qep q T_A n)
        (sessionDescH (2 ^ 60) D_A) (0 + sessionPrimCap ℓ qep q) D_sem
        (sessGuardTimeSlack ℓ qep q n) sessGuardDescSlack →
      P_leaf.expandPrg (prefixPrgAvg (pure ()) D_sem)) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) bCap P_args P_args.impl
      w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
      P_leaf bCap := by
  intro P_args
  let T_H := sessionTimeH ℓ qep q T_A n
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let slotWords := sessionChainSlotWords w ℓ q nIO
  let ctxBits := BitCodec.encode (idA, (idB, s))
  obtain ⟨G_geom, hTH_bank, hwTH, hBufFit⟩ := sessionChainGeom_of_widthOK hWin hℓ le_rfl hW
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow := G_geom.pow_eq
  have hnAns_le : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hn_le : n ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have hnAns_pos : 1 ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  obtain ⟨hSlotTot, hFitTot2, _⟩ := hBufFit (n + nAns + 1) (by omega)
  have hFitTot : Fits w (n + nAns + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hCtxLen : ctxBits.length = 768 := encode_prefixCtx_length (idA, (idB, s))
  obtain ⟨hSlot768, _, _⟩ := hBufFit 768 (le_bufBound_of_le_768 le_rfl)
  change wordsFor w 768 ≤ slotWords at hSlot768
  have hSlotCtx : wordsFor w ctxBits.length ≤ slotWords := by rw [hCtxLen]; exact hSlot768
  have hSlot512 : wordsFor w 512 ≤ 2 * slotWords :=
    le_trans (wordsFor_mono w (by decide : 512 ≤ 768))
      (le_trans hSlot768 (Nat.le_mul_of_pos_left _ (by decide)))
  have hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w := by
    have := wordsFor_512_le_8 hw64; have := G_geom.bank_ge_four; omega
  have hPackCtxLe : (packBits w ctxBits).length ≤ 12 := by
    rw [packBits_length hw0, hCtxLen]; unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 (by omega))
  have hProgSumLe : (p_A.map ramInstrBits).sum ≤ D_A := by unfold ramProgramBits at hBitsA; omega
  have hNfbRA : natFieldBits r_A ≤ D_A := by unfold ramProgramBits at hBitsA; omega
  have hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have := advQuerySitesAux_len_le 0 p_A; have := length_le_ramInstrBits_sum p_A
    unfold Fits at hFitsDA; omega
  let CE := coinTopEnv_l2 (sessPrimSpec ℓ Pt) bCap
  let rawSubCoin := advSubToWhere (advSubOfGameAdvAt CE.AE (lawful_sessG_domain ℓ) ansSess
    hAnsSessLe p_A dOut A G_geom le_rfl hSlotTot hFitTot hSitesLt hHaltsA hCanonA hEqA hFitQ)
  let subCoin : Unit → AdvSubWhere (G := SessG ℓ) CE.AE ansSess n (fun _ => True) Unit r_A
      w slotWords
      (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) 0 :=
    fun () => advSubWeakenInit (fun h => h.1) rawSubCoin
  let skel₀ : SubSkel r_A := skelOfAdvSub (subCoin ())
  let rawSubAdv {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) :
      AdvSubWhere (G := SessG ℓ)
        (ambEnv_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal)
        ansSess n (fun _ => True) Unit r_A w slotWords
        (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) 0 :=
    advSubWeakenInit (fun h => h.1)
      (advSubToWhere
        (advSubOfGameAdvAt (ambEnv_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal)
          (lawful_sessG_domain ℓ) ansSess hAnsSessLe p_A dOut A G_geom le_rfl hSlotTot hFitTot
          hSitesLt hHaltsA hCanonA hEqA hFitQ))
  have hSkelCodeLe : skel₀.codeLen ≤ 2 * D_A + 200 := by
    dsimp only [skel₀, skelOfAdvSub, subCoin, advSubWeakenInit, rawSubCoin, advSubToWhere,
      advSubOfGameAdvAt]
    have hU := compileAdvUnit_len_le_two_bits (r_A := r_A) 0 0 0 0 p_A; omega
  have hFitsCap : Fits w (0 + sessionPrimCap ℓ qep q) := by
    have hParts := sessionTimeH_ge_parts ℓ qep q T_A n
    have hCapLe : sessionPrimCap ℓ qep q ≤ T_H := by dsimp only [T_H]; unfold sessionPrimCap; omega
    unfold Fits; rw [← hPow]; omega
  exact
    { hLawPt := hLawPt, hPtLe := hPtLe, hNEPrim := hNEPrim, hNES₀ := hNEPrim
      hWin := hWin, hℓ := hℓ, hq32 := hq32, hqInst := le_rfl
      hnRed := hn_le, hnAns := hnAns_le, hnAnsPos := hnAns_pos
      ansSessPkg := ⟨ansSess, hAnsSessPos, hAnsSessLe⟩
      hW := hW, hFitsDB := hFitsDA, hFitsCExec := hFitsCap, hc_exec_le := le_rfl
      ctxOf := fun _ => (idA, (idB, s)), dfltCtx := (), f_ctx := id, hCtxEq := fun _ _ => rfl
      initP0_core := fun _ => emptyBank0InitP0 w
      hInitCorePres := fun _ hInit hM hR =>
        ⟨fun a ha => (hM a ha).trans (hInit.1 a ha), fun k => (hR k).trans (hInit.2 k)⟩
      AE_adv := fun W_leaf _ _ bChal => ambEnv_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal
      hLiftSupp_adv := fun W_leaf _ _ bChal => ambEnvLiftSupp_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal
      hSimAmbEq_adv := fun _ _ _ _ => rfl
      hSem_adv := fun W_leaf _ _ bChal =>
        sessAmbAdvSem_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal P_args.impl hPrimShort
      CE_coin := CE
      hLiftSupp_coin := ambEnvLiftSupp_l2Coin (sessPrimSpec ℓ Pt) bCap
      hSem_coin := sessCoinTopSem_l2 (sessPrimSpec ℓ Pt) bCap P_args.impl hPrimShort
      baseSkel := skel₀
      hBaseCallers := by
        dsimp [skel₀, skelOfAdvSub, subCoin, advSubWeakenInit, rawSubCoin, advSubToWhere,
          advSubOfGameAdvAt]; decide
      hBaseCodeLen := hSkelCodeLe
      baseTime := fun _ => rawSubCoin.timeBudget
      baseSub_adv := fun W_leaf _ _ bChal _ => rawSubAdv W_leaf bChal
      baseSub_coin := subCoin
      hBaseMatch_adv := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      hBaseMatch_coin := fun () => subMatchesSkel_self _
      hBaseInstr_dflt := le_rfl
      hBaseAIn_adv := fun _ _ _ _ _ => rfl
      hBaseAIn_coin := fun _ => rfl
      hBaseTime_adv := fun _ _ _ _ _ => le_rfl
      hBaseTime_coin := fun _ => le_rfl
      hBaseAq := fun _ _ => hAq
      hBaseFit := fun _ _ => hFitQ
      hBaseEq_adv := fun _ _ _ _ () _ => by
        dsimp only [rawSubAdv, advSubWeakenInit, advSubToWhere, advSubOfGameAdvAt]
        rw [simulateQ_simPrimAdv_liftGameToPrim]; rfl
      hBaseEq_coin := fun () _ => by
        dsimp only [subCoin, advSubWeakenInit, rawSubCoin, advSubToWhere, advSubOfGameAdvAt]
        rw [simulateQ_simPrimAdv_liftGameToPrim]; rfl
      prolAdvComp := fun _ => pure ()
      prolCoinComp := fun _ => pure ()
      prolAdv := fun _ _ _ _ _ hd callerBase _ chainExtraTime q_chain =>
        l2AdvPrologue G_geom hd callerBase (rawSubCoin.timeBudget + chainExtraTime)
          (0 + q_chain) ctxBits hSlotCtx
      prolCoin := fun _ hd callerBase _ chainExtraTime q_chain =>
        l2CoinPrologue G_geom hd callerBase (rawSubCoin.timeBudget + chainExtraTime)
          (0 + q_chain) hSlot512 hBank512 ctxBits hSlotCtx
      hProlAdv_comp := fun _ _ _ _ _ _ _ _ _ _ => rfl
      hProlCoin_comp := fun _ _ _ _ _ _ _ => rfl
      hProlAdv_bounds := fun _ _ _ _ _ _ _ _ _ _ => by
        refine ⟨rfl, by dsimp [l2AdvPrologue]; decide, ?_, ?_, fun () => le_rfl, ?_⟩
        · change 3 * (packBits w ctxBits).length + 1 ≤ 2 * D_A + 200; omega
        · change natFieldBits r_A + 500 * (3 * (packBits w ctxBits).length + 1) +
            (512 * (p_A.map ramInstrBits).sum + 53456) ≤ ramLinkFactor * D_A + 150000
          unfold ramLinkFactor; omega
        · change 3 * (packBits w ctxBits).length + 1 +
            ((T_A + q * (63 * n + 21 * nAns + 2 * w + 40) + 10) + _) ≤
            T_A + q * (84 * (nIO + 1) + 1600) + _ + 1000
          have hw192 : w ≤ 192 := hWin.2
          have hGlue : 63 * n + 21 * nAns + 2 * w + 40 ≤ 84 * (nIO + 1) + 1600 := by omega
          have := Nat.mul_le_mul_left q hGlue; omega
      hProlCoin_bounds := fun _ _ _ _ _ _ => by
        have hw512 := wordsFor_512_le_8 hw64
        refine ⟨rfl, by dsimp [l2CoinPrologue]; decide, ?_, ?_, fun () => le_rfl, ?_⟩
        · change 18 + 3 * (packBits w ctxBits).length ≤ 2 * D_A + 200; omega
        · change natFieldBits r_A + 500 * (18 + 3 * (packBits w ctxBits).length) +
            (512 * (p_A.map ramInstrBits).sum + 53456) ≤ ramLinkFactor * D_A + 150000
          unfold ramLinkFactor; omega
        · change 11 * wordsFor w 512 + 3 * (packBits w ctxBits).length + 13 +
            ((T_A + q * (63 * n + 21 * nAns + 2 * w + 40) + 10) + _) ≤
            T_A + q * (84 * (nIO + 1) + 1600) + _ + 1000
          have hw192 : w ≤ 192 := hWin.2
          have hGlue : 63 * n + 21 * nAns + 2 * w + 40 ≤ 84 * (nIO + 1) + 1600 := by omega
          have := Nat.mul_le_mul_left q hGlue; omega
      hProlAdv_noChal := fun _ _ _ _ => by simp
      hProlAdv_qb := fun W_leaf _ _ bChal runChain q_chain h0 => by
        simp only [pure_bind, Nat.zero_add]
        have hSub0 := isQueryBoundP_restrictAnsAt_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ)
          bCap ansSess A
        change IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ)
                (ansBudgetSum bCap ansSess))
              ((rawSubAdv W_leaf bChal).comp ()))
            _ 0 at hSub0
        simpa only [Nat.zero_add] using h0 () 0
          (isQueryBoundP_mono_pred hSub0 (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) le_rfl)
      hProlCoin_qb := fun _ runCoin q_chain h0 => by
        simp only [pure_bind, Nat.zero_add]
        have hSub0 := isQueryBoundP_restrictAnsAt_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ)
          bCap ansSess A
        change IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ)
                (ansBudgetSum bCap ansSess))
              ((subCoin ()).comp ()))
            _ 0 at hSub0
        simpa only [Nat.zero_add] using h0 () 0
          (isQueryBoundP_mono_pred hSub0 (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) le_rfl)
      close_cka := hCloseCka, close_prng := hClosePrng, close_saltPrf := hCloseSalt
      close_multiWireOtcca := hCloseWire, close_extractPrf := hCloseExt
      close_chainPrg := hCloseChain, close_rootPrg := hCloseRoot, close_expandPrg := hCloseExp }

def sessionChainEnv_l2 {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLawPt : LawfulBitCodec Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (_hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    (p_A : RAMProgram r_A) (dOut : Bool) (A : SessAdv ℓ)
    (hAq : MakesAtMostQueries A q)
    (hFitQ : AllQueriesFit n A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHaltsA : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A
      (fun _ => sessionGameAnsBound ℓ qep n)
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanonA : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A (fun _ => sessionGameAnsBound ℓ qep n) (RAMSnapshot.empty r_A) [])
    (hEqA : eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) A) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH (2 ^ 60) D_A
    SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) P_args P_args.impl
      w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (sessPrimAnsBudget ℓ) :=
  sessionChainEnv_l2_core (sessPrimAnsBudget ℓ) hLawPt hPtLe sP
    (shortAnsNonemptyAt_sessPrim ℓ Pt hPtLe sP)
    (sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
    idA idB s hWin hℓ hq32 _hnMin hW hFitsDA p_A dOut A
    (fun _ => sessionGameAnsBound ℓ qep n)
    (fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega)
    (fun _ => le_rfl)
    hAq hFitQ hBitsA hHaltsA hCanonA hEqA
    (sessAbstractLeafPredsEqOn ℓ Pt sP w (sessionTimeH ℓ qep q T_A n) (sessionDescH (2 ^ 60) D_A) q
      (sessionPrimCap ℓ qep q))
    (fun D_sem hWit => by
      rw [Nat.zero_add] at hWit
      obtain ⟨B_ram, hQB, hWithin, hEq⟩ := l2_oracleLeaf_close (CkaG Pt) ckaAnsBudget hPtLe sP hWit
      exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
        isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hEq⟩)
    (fun D_sem hWit => by
      rw [Nat.zero_add] at hWit
      obtain ⟨B_ram, hQB, hWithin, hEq⟩ := l2_oracleLeaf_close (PrngG Pt) prngAnsBudget hPtLe sP hWit
      exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
        isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hEq⟩)
    (fun D_sem hWit => by
      rw [Nat.zero_add] at hWit
      obtain ⟨B_ram, _, hWithin, hEq⟩ := l2_oracleLeaf_close SaltPrfG saltPrfAnsBudget hPtLe sP hWit
      rw [prefixAdvAvg_pure] at hEq
      exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin,
        by simpa only [prefixPrfAvg_pure] using hEq⟩)
    (fun D_sem hWit => by
      rw [Nat.zero_add] at hWit
      obtain ⟨B_ram, _, hWithin, hEq⟩ :=
        l2_oracleLeaf_close (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) hPtLe sP hWit
      exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, fun _ => by rfl, hWithin, hEq⟩)
    (fun D_sem hWit => by
      rw [Nat.zero_add] at hWit
      obtain ⟨B_ram, _, hWithin, hEq⟩ := l2_oracleLeaf_close (PtPrfG Pt) ptPrfAnsBudget hPtLe sP hWit
      rw [prefixAdvAvg_pure] at hEq
      exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin,
        by simpa only [prefixPrfAvg_pure] using hEq⟩)
    (fun _ hWit => by rw [Nat.zero_add] at hWit; exact l2_coinLeaf_close hPtLe sP hWit)
    (fun _ hWit => by rw [Nat.zero_add] at hWit; exact l2_coinLeaf_close hPtLe sP hWit)
    (fun _ hWit => by rw [Nat.zero_add] at hWit; exact l2_coinLeaf_close hPtLe sP hWit)

/-- `D_sess`-parametric unguarded leaf closers decoupled from `SessionChainEnv` so `SessionChainEnv`
remains signature-frozen while the internal chain engine supports arbitrary advice budgets `D_sess`. -/
private structure UnguardedLeafClosersAt (D_sess : ℕ)
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (P_out : SessLeafPreds Pt ℓ) where
  close_cka : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (CkaG Pt) ckaAnsBudget ambImpl oa_ext E.f_ctx (E.prolAdvComp (CkaG Pt))
      w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (2 + 2 * q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (PrngG Pt) prngAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PrngG Pt)) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (min (2 + 2 * q) (q + 3)) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ SaltPrfG saltPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp SaltPrfG) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (MultiSlotWireGA Pt ℓ)) w (sessionTimeH ℓ qep qInst T_base n)
      (sessionDescH D_sess D_base) (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    OracleLeafWitness S₀ bS₀ (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PtPrfG Pt)) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (q + 1) (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem
      (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack →
    P_out.expandPrg (prefixPrgAvg oa_ext D_sem)

private theorem UnguardedLeafClosersAt.ofEnv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim) :
    UnguardedLeafClosersAt (2 ^ 60) E P_leaf where
  close_cka := E.close_cka
  close_prng := E.close_prng
  close_saltPrf := E.close_saltPrf
  close_multiWireOtcca := E.close_multiWireOtcca
  close_extractPrf := E.close_extractPrf
  close_chainPrg := E.close_chainPrg
  close_rootPrg := E.close_rootPrg
  close_expandPrg := E.close_expandPrg

/-- `D_sess`-parametric guarded leaf closers decoupled from `GuardedChainHooks`. -/
private structure GuardedLeafClosersAt (D_sess : ℕ)
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_gh : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (gh : GuardedChainHooks E P_gh)
    (P_out : SessLeafPreds Pt ℓ) where
  close_cka : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head (CkaG Pt) ckaAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (CkaG Pt)) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (2 + 2 * q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head (PrngG Pt) prngAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PrngG Pt)) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (min (2 + 2 * q) (q + 3)) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head SaltPrfG saltPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp SaltPrfG) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      ambImpl oa_ext E.f_ctx (E.prolAdvComp (MultiSlotWireGA Pt ℓ)) w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (fsQA q) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PtPrfG Pt)) w (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (q + 1) (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    GuardedCoinLeafWitness S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
      (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
      (c_base + sessionPrimCap ℓ qep qInst) D_sem →
    P_out.expandPrg (prefixPrgAvg oa_ext D_sem)

/-- **Constructive L2 `SessionChainEnv` + `GuardedChainHooks` + `GuardedLeafClosersAt D_sess`
Triple at `sessPrimAllCapBudget ℓ`:** instantiates `SessionChainEnv` at `bS₀ = sessPrimAllCapBudget ℓ`
on a register-compressed Bank-`0..3` program `p_A` (`hrA : r_A + 4096 < immCapC`), together with
`GuardedChainHooks` and `GuardedLeafClosersAt D_sess` upgrading every leaf from
`sessPrimAllCapBudget ℓ` to `sessPrimAnsBudget ℓ` at arbitrary `D_sess : ℕ`. -/
private def sessionChainEnv_l2_allCapBudget (D_sess : ℕ) {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLawPt : LawfulBitCodec Pt)
    {kPt : ℕ} (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ}
    (hrA : r_A + 4096 < immCapC)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (_hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    (p_A : RAMProgram r_A) (dOut : Bool) (A : SessAdv ℓ)
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hAnsSessPos : ∀ gq, 1 ≤ ansSess gq)
    (hAnsSessLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n)
    (hAq : MakesAtMostQueries A q)
    (hFitQ : AllQueriesFit n A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHaltsA : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A
      ansSess
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanonA : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A ansSess (RAMSnapshot.empty r_A) [])
    (hEqA : eqOnAnsAt (spec := SessG ℓ) ansSess
      (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) A) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH D_sess D_A
    Σ (E : SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
        P_args P_args.impl w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
        (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
        (trivialSessLeafPreds Pt ℓ) (sessPrimAllCapBudget ℓ)),
      { gh : GuardedChainHooks E (trivialSessLeafPreds Pt ℓ) //
        GuardedLeafClosersAt D_sess E gh
          (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q)) ∧
        E.ansSess = ansSess } := by
  intro P_args T_H D_H
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt
  let bCap : (sessPrimSpec ℓ Pt).Domain → ℕ := sessPrimAllCapBudget ℓ
  let nAns := sessionGameAnsBound ℓ qep n
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let E : SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) bCap
      P_args P_args.impl w n qep q q T_A D_A 0 0 n nAns r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
      (trivialSessLeafPreds Pt ℓ) bCap :=
    sessionChainEnv_l2_core bCap hLawPt hPtLe sP
      (shortAnsNonemptyAt_sessPrimAllCapBudget hPtLe)
      (sessPrimImpl_shortAnsAt_allCapBudget (ℓ := ℓ) hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
      idA idB s hWin hℓ hq32 _hnMin hW hFitsDA p_A dOut A
      ansSess hAnsSessPos hAnsSessLe
      hAq hFitQ hBitsA hHaltsA hCanonA hEqA
      (trivialSessLeafPreds Pt ℓ)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  let gh : GuardedChainHooks E (trivialSessLeafPreds Pt ℓ) :=
    { bS₀_head := sessPrimAnsBudget ℓ
      kPt := kPt
      hkPt := hkPt
      hPtEq := hPtEq
      kindAdv := .l2Adv
      kindCoin := .l2Coin
      hNE_head := shortAnsNonemptyAt_sessPrim ℓ Pt hPtLe sP
      hrA := hrA
      isScannedCoin := isScannedL2Coin ℓ
      hSpecCoin := guardClass0Spec_l2Coin ℓ Pt
      isScannedAdv := fun _ => isScannedL2Adv ℓ
      hSpecAdv := fun W_leaf _ _ bChal => guardClass0Spec_l2Adv ℓ Pt W_leaf bChal
      hLiftW_adv := fun W_leaf _ _ bChal =>
        ambEnvLiftWords_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal w (guardQWordsMax ℓ qep q n)
      hLiftW_coin := ambEnvLiftWords_l2Coin (sessPrimSpec ℓ Pt) bCap w (guardQWordsMax ℓ qep q n)
      hLiftW_topCoin := coinTopEnvLiftWords_l2 (sessPrimSpec ℓ Pt) bCap w (guardQWordsMax ℓ qep q n)
      B_exec := 0
      hBExecLe := Nat.zero_le _
      hProlAdv_guardB := by
        intro _ W_leaf _ _ bChal runChain _ _ hqC hwExC h0
        rw [show E.prolAdvComp W_leaf = pure () from rfl, pure_bind]
        have hSub0 := ambPrimWords_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ)
          bCap ansSess w (guardQWordsMax ℓ qep q n) A
        have hRun := h0 () 0 0 hSub0
        simp only [Nat.zero_add] at hRun
        have hGB := compGuardBudget_of_ambPrimWords_adv (isScannedL2Adv ℓ) hw0 hRun
        refine compGuardBudget_mono ?_ hGB
        unfold guardChainB0
        exact Nat.le_add_left _ 0 |>.trans'
          (Nat.add_le_add (Nat.mul_le_mul_left 2885 hqC) (Nat.mul_le_mul_left 3 hwExC))
      hProlCoin_guardB := by
        intro rc _ runCoin _ _ hqC hwExC h0
        rw [show E.prolCoinComp rc = pure () from rfl, pure_bind]
        have hSub0 := ambPrimWords_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ)
          bCap ansSess w (guardQWordsMax ℓ qep q n) A
        have hRun := h0 () 0 0 hSub0
        simp only [Nat.zero_add] at hRun
        have hGB := compGuardBudget_of_ambPrimWords_coin (isScannedL2Coin ℓ) hw0 hRun
        refine compGuardBudget_mono ?_ hGB
        unfold guardChainB0
        exact Nat.le_add_left _ 0 |>.trans'
          (Nat.add_le_add (Nat.mul_le_mul_left 2885 hqC) (Nat.mul_le_mul_left 3 hwExC))
      close_cka := fun _ _ => trivial
      close_prng := fun _ _ => trivial
      close_saltPrf := fun _ _ => trivial
      close_multiWireOtcca := fun _ _ => trivial
      close_extractPrf := fun _ _ => trivial
      close_chainPrg := fun _ _ => trivial
      close_rootPrg := fun _ _ => trivial
      close_expandPrg := fun _ _ => trivial }
  refine ⟨E, ⟨gh, ?_, rfl⟩⟩
  exact
    { close_cka := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        obtain ⟨B_ram, hQB, hWithin, hEq⟩ :=
          l2_guardOracleLeaf_close (CkaG Pt) ckaAnsBudget hPtLe sP hWit
        exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
          isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl,
          hWithin, hEq⟩
      close_prng := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        obtain ⟨B_ram, hQB, hWithin, hEq⟩ :=
          l2_guardOracleLeaf_close (PrngG Pt) prngAnsBudget hPtLe sP hWit
        exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
          isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl,
          hWithin, hEq⟩
      close_saltPrf := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        obtain ⟨B_ram, _, hWithin, hEq⟩ :=
          l2_guardOracleLeaf_close SaltPrfG saltPrfAnsBudget hPtLe sP hWit
        rw [prefixAdvAvg_pure] at hEq
        exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin,
          by simpa only [prefixPrfAvg_pure] using hEq⟩
      close_multiWireOtcca := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        obtain ⟨B_ram, _, hWithin, hEq⟩ :=
          l2_guardOracleLeaf_close (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) hPtLe sP hWit
        exact ⟨prefixAdvAvg (pure ()) D_sem, B_ram, fun _ => by rfl, hWithin, hEq⟩
      close_extractPrf := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        obtain ⟨B_ram, _, hWithin, hEq⟩ :=
          l2_guardOracleLeaf_close (PtPrfG Pt) ptPrfAnsBudget hPtLe sP hWit
        rw [prefixAdvAvg_pure] at hEq
        exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin,
          by simpa only [prefixPrfAvg_pure] using hEq⟩
      close_chainPrg := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        exact l2_guardCoinLeaf_close hPtLe sP hWit
      close_rootPrg := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        exact l2_guardCoinLeaf_close hPtLe sP hWit
      close_expandPrg := fun D_sem hWit => by
        rw [Nat.zero_add] at hWit
        exact l2_guardCoinLeaf_close hPtLe sP hWit }

/-! ### Witness-First Real-Hook `X25519Pt` Satisfiability for `SessionChainEnv` -/

/-- Concrete 2-instruction `[.const 1 1, .halt 0 1]` native `SessG ℓ` adversary program outputting
`[false]` (`witSessAdv ℓ`) in `3 ≤ 4` steps with `0` queries. -/
@[expose] def witSessAdv (ℓ : ℕ) : SessAdv ℓ :=
  (pure false : OracleComp (unifSpec + SessG ℓ) Bool)

private def witSessAdvProg : RAMProgram 2 :=
  [ .const 1 1, .halt 0 1 ]

private theorem witSessAdvProg_spec {ℓ w n q : ℕ} {ansBudget : (SessG ℓ).Domain → ℕ}
    (hWin : RAMWordWindow w) :
    MakesAtMostQueries (witSessAdv ℓ) q ∧
    AllQueriesFit n (witSessAdv ℓ) ∧
    ramProgramBits witSessAdvProg + (BitCodec.encode false).length ≤ 1024 ∧
    RAMPhaseHaltsStepAt (SessG ℓ) w witSessAdvProg 4 q 4 ansBudget
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty 2) [] ∧
    RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      witSessAdvProg 4 ansBudget (RAMSnapshot.empty 2) [] ∧
    eqOnAnsAt (spec := SessG ℓ) ansBudget
      (evalOracleRAM w RAMMacros.none witSessAdvProg false 4 ()) (witSessAdv ℓ) := by
  obtain ⟨hw64, _⟩ := hWin
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBankGe4 : 4 ≤ bankSz w := by
    unfold bankSz
    exact le_trans (by decide : 4 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) hPow64
  have hWf1 : wordsFor w 1 = 1 := by
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  let m₀ := writeWords (fun _ => 0) 0 [0]
  let c₀ : RAMCfg 2 := RAMCfg.mk 0 ⟨fun _ => 0, m₀⟩ 0 0 (Finset.range 1)
  have hLoad : ramLoad w (RAMSnapshot.empty 2) [] = some c₀ := by
    unfold ramLoad RAMSnapshot.empty MainSecurity.RAMData.zero
    rw [packBits_nil]
    simp [hFit0, hFit1, c₀, m₀]
  let d₁ := c₀.data.set 1 1
  let c₁ : RAMCfg 2 := RAMCfg.mk 1 d₁ 1 0 (Finset.range 1)
  let c₂ : RAMCfg 2 := RAMCfg.mk 1 d₁ 3 0 (Finset.range 1 ∪ Finset.Ico 0 1)
  have hd1_r0 : d₁.regs 0 = 0 := by simp [d₁, c₀, MainSecurity.RAMData.set]
  have hd1_r1 : d₁.regs 1 = 1 := by simp [d₁, c₀, MainSecurity.RAMData.set]
  have hs0 : ramStepWithin (spec := SessG ℓ) w RAMMacros.none 4 witSessAdvProg c₀ =
      pure (.next c₁) := by
    simp [ramStepWithin, ramStep, witSessAdvProg, c₀, c₁, d₁, ramInstrPreCost, hFit1]
  have hUnp0 : unpackWords w d₁.mem 0 1 = [false] := by
    have hm0 : d₁.mem 0 = 0 := by
      change writeWords (fun _ => 0) 0 [0] 0 = 0
      unfold writeWords; simp
    unfold unpackWords
    rw [hWf1]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add,
      hm0]
    unfold MainSecurity.wordBits
    cases w with
    | zero => omega
    | succ w' => simp
  have hs1 : ramStepWithin (spec := SessG ℓ) w RAMMacros.none 4 witSessAdvProg c₁ =
      pure (.halt [false] c₂) := by
    simp [ramStepWithin, ramStep, witSessAdvProg, c₁, c₂, ramInstrPreCost, hd1_r0, hd1_r1,
      hWf1, hFit1, hUnp0]
  have hTc₀ : ∀ a ∈ c₀.touched, a < 4 * bankSz w := by
    intro a ha; simp [c₀] at ha; subst ha; omega
  have hTc₂ : ∀ a ∈ c₂.touched, a < 4 * bankSz w := by
    intro a ha; simp [c₂] at ha; subst ha; omega
  have hCard₀ : c₀.touched.card ≤ 4 := by simp [c₀]
  have hCard₂ : c₂.touched.card ≤ 4 := by
    have : c₂.touched ⊆ Finset.range 1 := by intro a ha; simp [c₂] at ha ⊢; exact ha
    exact le_trans (Finset.card_le_card this) (by simp)
  have hBits : ramProgramBits witSessAdvProg + (BitCodec.encode false).length ≤ 1024 := by
    have b0 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 0 < 2 ^ 2)
    have b1 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 1 < 2 ^ 2)
    have b2 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 2 < 2 ^ 2)
    dsimp only [witSessAdvProg, ramProgramBits, List.length_cons, List.length_nil, List.map,
      List.sum_cons, List.sum_nil, ramInstrBits]
    change natFieldBits 2 + natFieldBits 2 +
      ((4 + natFieldBits 1 + natFieldBits 1) + (4 + natFieldBits 0 + natFieldBits 1) + 0) +
      (BitCodec.encode false).length ≤ 1024
    have hbl : (BitCodec.encode false).length = 1 := rfl
    omega
  refine ⟨by unfold CryptoGames.SM.MakesAtMostQueries witSessAdv; exact isQueryBoundP_pure _ _ _,
    trivial, hBits, ?_, ?_, ?_⟩
  · refine ⟨c₀, hLoad, by simp [c₀], by simp [c₀], hCard₀, hTc₀,
      by simp [ramQueryPreOK, witSessAdvProg, c₀], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansBudget _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [c₁], by simp [c₁], hCard₀, hTc₀,
      by simp [ramQueryPreOK, witSessAdvProg, c₁], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansBudget _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by simp [c₂], by simp [c₂], hCard₂, hTc₂, false, [], rfl⟩
  · intro cInit hL
    rw [hLoad] at hL; injection hL with hEq; subst hEq
    refine ⟨by simp [witSessAdvProg, c₀], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansBudget _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [witSessAdvProg, c₁], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansBudget _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs; trivial
  · unfold eqOnAnsAt evalOracleRAM MainSecurity.ramRunPhase
    have hEncU : BitCodec.encode () = [] := rfl
    rw [hEncU, hLoad]
    dsimp only [MainSecurity.ramRunWithin]
    rw [hs0, pure_bind]
    dsimp only
    rw [hs1, pure_bind]
    rfl

theorem witSessAdv_gameAdvRAMWithinAt {ℓ w n q : ℕ} {ansBudget : (SessG ℓ).Domain → ℕ}
    (hWin : RAMWordWindow w) :
    MakesAtMostQueries (witSessAdv ℓ) q ∧
    GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n ansBudget 4 q 1024 (witSessAdv ℓ) := by
  obtain ⟨hAq, hFit, hBits, hH, hC, hE⟩ :=
    witSessAdvProg_spec (ℓ := ℓ) (w := w) (n := n) (ansBudget := ansBudget) (q := q) hWin
  refine ⟨hAq, ⟨4, ⟨2, witSessAdvProg, false, hBits, fun () _ => ⟨hH, hC, hE⟩⟩⟩, hFit⟩

end ChainEnvAndWitnesses


/-! ## §3. Inductive `8`-Hop Chain Engine & `sessMixMapsPurePreds_of_phaseSpecs` -/

section InductiveChainEngine

/-- Monotonicity of all 5 Session per-layer native cost budgets under `q ≤ qInst`, together with
each layer's `≤ sessionCostSum ℓ qep qInst` bound and the worst-case `8`-hop sum `≤ 3 * sessionCostSum`. -/
theorem sessionLayerBudgets_le {ℓ qep q qInst : ℕ} (hq : q ≤ qInst) :
    let C_S := sessionCostSum ℓ qep qInst
    let c_rat := ratchetCostBudgetN q (qep + 1)
    let c_adp := ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
    let c_fs  := fsRatchetCostBudgetN (fsQ q) (qep + 1)
    let c_spk := spkHopBudgetN q qep ℓ
    let c_spU := spkLeakRedUBudgetN q
    c_rat ≤ C_S ∧ c_adp ≤ C_S ∧ c_fs ≤ C_S ∧ c_spk ≤ C_S ∧ c_spU ≤ C_S ∧
    c_spk + c_spU ≤ 3 * C_S ∧ 3 * c_rat + c_adp + c_fs ≤ 3 * C_S ∧
    3 * c_rat + 3 * c_adp + c_fs ≤ 3 * C_S :=
  AutoSessBankedChain.sessionLayerBudgets_le hq

/-- Inductive coroutine node at bank depth `d ≤ 8` with `eqOnHonest` semantic agreement and
`AdvSubWhere ... qPred` query invariant (used for `refuseCorrB0` at `d = 1` and as the child input
to `chainStep1` / `chainCloseCoin1`). -/
private structure ChainNodeHonest
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel : SubSkel r_A
  hCallers : skel.numCallers ≤ 1 + 6 * d
  hCodeLen : skel.codeLen ≤ 2 * D_base + 200 + d * B.codeSlack
  hInstrBits : skel.instrBitsBound ≤ E.baseSkel.instrBitsBound + instrAcc
  sub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := G) (E.AE_adv W_leaf bChal) ansG n_G qPred aIn r_A w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) d
  sub_coin : ∀ o : Ctx,
    AdvSubWhere (G := G) E.CE_coin.AE ansG n_G qPred aIn r_A w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) d
  hMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel skel (sub_adv W_leaf bChal o)
  hMatch_coin : ∀ o : Ctx, SubMatchesSkel skel (sub_coin o)
  hInstr_dflt : (sub_coin E.dfltCtx).instrBitsBound ≤ skel.instrBitsBound
  hAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (sub_adv W_leaf bChal o).aInLen = outInLen
  hAIn_coin : ∀ o : Ctx, (sub_coin o).aInLen = outInLen
  hTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (sub_adv W_leaf bChal o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hTime_coin : ∀ o : Ctx,
    (sub_coin o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hQB_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
        ((E.baseSub_adv W_leaf bChal o).comp ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
          ((sub_adv W_leaf bChal o).comp a))
        (fun q' => q' matches .inr (.inl _)) (q_sub + c_acc)
  hQB_coin : ∀ (o : Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
        ((E.baseSub_coin o).comp ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
          ((sub_coin o).comp a))
        (fun q' => q' matches .inr (.inl _)) (q_sub + c_acc)
  hAW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftWords (E.AE_adv W_leaf bChal) w (guardQWordsMax ℓ qep qInst n) →
    ∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_adv W_leaf bChal o).comp ()))
        q_sub wEx_sub →
      ∀ a : aIn,
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG)
          w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
            ((sub_adv W_leaf bChal o).comp a))
          (q_sub + c_acc)
          (wEx_sub + (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))))
  hAW_coin :
    AmbEnvLiftWords E.CE_coin.AE w (guardQWordsMax ℓ qep qInst n) →
    ∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_coin o).comp ()))
        q_sub wEx_sub →
      ∀ a : aIn,
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG)
          w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
            ((sub_coin o).comp a))
          (q_sub + c_acc)
          (wEx_sub + (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))))
  hQGame_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) ((sub_adv W_leaf bChal (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hQGame_coin : ∀ (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) ((sub_coin (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv ambImpl G) ((sub_adv W_leaf bChal (E.f_ctx y)).comp a))
        (A_sem y a)
  hEq_coin : ∀ (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv ambImpl G) ((sub_coin (E.f_ctx y)).comp a))
        (A_sem y a)

/-- Inductive coroutine node at bank depth `d ≤ 8` with full `eqOnAnsAt` semantic agreement and
`AdvSubWhere ... qPred` query invariant. -/
private structure ChainNode
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel : SubSkel r_A
  hCallers : skel.numCallers ≤ 1 + 6 * d
  hCodeLen : skel.codeLen ≤ 2 * D_base + 200 + d * B.codeSlack
  hInstrBits : skel.instrBitsBound ≤ E.baseSkel.instrBitsBound + instrAcc
  sub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := G) (E.AE_adv W_leaf bChal) ansG n_G qPred aIn r_A w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) d
  sub_coin : ∀ o : Ctx,
    AdvSubWhere (G := G) E.CE_coin.AE ansG n_G qPred aIn r_A w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
        (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) d
  hMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel skel (sub_adv W_leaf bChal o)
  hMatch_coin : ∀ o : Ctx, SubMatchesSkel skel (sub_coin o)
  hInstr_dflt : (sub_coin E.dfltCtx).instrBitsBound ≤ skel.instrBitsBound
  hAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (sub_adv W_leaf bChal o).aInLen = outInLen
  hAIn_coin : ∀ o : Ctx, (sub_coin o).aInLen = outInLen
  hTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (sub_adv W_leaf bChal o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hTime_coin : ∀ o : Ctx,
    (sub_coin o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hQB_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
        ((E.baseSub_adv W_leaf bChal o).comp ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
          ((sub_adv W_leaf bChal o).comp a))
        (fun q' => q' matches .inr (.inl _)) (q_sub + c_acc)
  hQB_coin : ∀ (o : Ctx) (q_sub : ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
        ((E.baseSub_coin o).comp ()))
      (fun q' => q' matches .inr (.inl _)) q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
          ((sub_coin o).comp a))
        (fun q' => q' matches .inr (.inl _)) (q_sub + c_acc)
  hAW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftWords (E.AE_adv W_leaf bChal) w (guardQWordsMax ℓ qep qInst n) →
    ∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_adv W_leaf bChal o).comp ()))
        q_sub wEx_sub →
      ∀ a : aIn,
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG)
          w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
            ((sub_adv W_leaf bChal o).comp a))
          (q_sub + c_acc)
          (wEx_sub + (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))))
  hAW_coin :
    AmbEnvLiftWords E.CE_coin.AE w (guardQWordsMax ℓ qep qInst n) →
    ∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_coin o).comp ()))
        q_sub wEx_sub →
      ∀ a : aIn,
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG)
          w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
            ((sub_coin o).comp a))
          (q_sub + c_acc)
          (wEx_sub + (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))))
  hQGame_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) ((sub_adv W_leaf bChal (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hQGame_coin : ∀ (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) ((sub_coin (E.f_ctx y)).comp a)))
        (fun q' => q'.isRight = true) q_game
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv ambImpl G) ((sub_adv W_leaf bChal (E.f_ctx y)).comp a))
        (A_sem y a)
  hEq_coin : ∀ (y : Y), y ∈ support oa_ext →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv ambImpl G) ((sub_coin (E.f_ctx y)).comp a))
        (A_sem y a)

private def ChainNode.toHonest
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}
    {P : StageRelocPolicy} {B : SessRelocBudget P}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen : ℕ}
    {d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : Y → aIn → OracleComp (unifSpec + G) Bool}
    (N : ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    ChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff
      instrAcc A_sem where
  hd_le := N.hd_le
  skel := N.skel
  hCallers := N.hCallers
  hCodeLen := N.hCodeLen
  hInstrBits := N.hInstrBits
  sub_adv := N.sub_adv
  sub_coin := N.sub_coin
  hMatch_adv := N.hMatch_adv
  hMatch_coin := N.hMatch_coin
  hInstr_dflt := N.hInstr_dflt
  hAIn_adv := N.hAIn_adv
  hAIn_coin := N.hAIn_coin
  hTime_adv := N.hTime_adv
  hTime_coin := N.hTime_coin
  hQB_adv := N.hQB_adv
  hQB_coin := N.hQB_coin
  hAW_adv := N.hAW_adv
  hAW_coin := N.hAW_coin
  hQGame_adv := N.hQGame_adv
  hQGame_coin := N.hQGame_coin
  hEq_adv := fun W_leaf _ _ bChal y hy a =>
    eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_adv W_leaf bChal y hy a)
  hEq_coin := fun y hy a => eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_coin y hy a)

private def ChainNode.mono
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}
    {P : StageRelocPolicy} {B : SessRelocBudget P}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen : ℕ}
    {d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' instrAcc instrAcc' : ℕ}
    {A_sem : Y → aIn → OracleComp (unifSpec + G) Bool}
    (N : ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (hInstr : instrAcc ≤ instrAcc') :
    ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff' instrAcc'
      A_sem where
  hd_le := N.hd_le
  skel := N.skel
  hCallers := N.hCallers
  hCodeLen := N.hCodeLen
  hInstrBits := le_trans N.hInstrBits (Nat.add_le_add_left hInstr _)
  sub_adv := N.sub_adv
  sub_coin := N.sub_coin
  hMatch_adv := N.hMatch_adv
  hMatch_coin := N.hMatch_coin
  hInstr_dflt := N.hInstr_dflt
  hAIn_adv := N.hAIn_adv
  hAIn_coin := N.hAIn_coin
  hTime_adv := fun W_leaf _ _ bChal o =>
    le_trans (N.hTime_adv W_leaf bChal o)
      (Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
            (Nat.mul_le_mul_right _ hn))
          (Nat.mul_le_mul_right _ hqd))
        _)
  hTime_coin := fun o =>
    le_trans (N.hTime_coin o)
      (Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
            (Nat.mul_le_mul_right _ hn))
          (Nat.mul_le_mul_right _ hqd))
        _)
  hQB_adv := fun W_leaf _ _ bChal o q_sub hSub a =>
    isQueryBoundP_mono_nat (N.hQB_adv W_leaf bChal o q_sub hSub a) (Nat.add_le_add_left hc _)
  hQB_coin := fun o q_sub hSub a =>
    isQueryBoundP_mono_nat (N.hQB_coin o q_sub hSub a) (Nat.add_le_add_left hc _)
  hAW_adv := fun W_leaf _ _ bChal hLiftW o q_sub wEx_sub hSub a =>
    ambPrimWords_mono (Nat.add_le_add_left hc _)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _) _)
      (N.hAW_adv W_leaf bChal hLiftW o q_sub wEx_sub hSub a)
  hAW_coin := fun hLiftW o q_sub wEx_sub hSub a =>
    ambPrimWords_mono (Nat.add_le_add_left hc _)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _) _)
      (N.hAW_coin hLiftW o q_sub wEx_sub hSub a)
  hQGame_adv := N.hQGame_adv
  hQGame_coin := N.hQGame_coin
  hEq_adv := N.hEq_adv
  hEq_coin := N.hEq_coin

/-- Base `d = 0` `ChainNode` wrapping `E.baseSub_adv` / `E.baseSub_coin`. -/
private def chainBase
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P) :
    ChainNode E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_ext y) where
  hd_le := Nat.zero_le _
  skel := E.baseSkel
  hCallers := by simpa using E.hBaseCallers
  hCodeLen := by simpa using E.hBaseCodeLen
  hInstrBits := by simp
  sub_adv := E.baseSub_adv
  sub_coin := E.baseSub_coin
  hMatch_adv := E.hBaseMatch_adv
  hMatch_coin := E.hBaseMatch_coin
  hInstr_dflt := E.hBaseInstr_dflt
  hAIn_adv := E.hBaseAIn_adv
  hAIn_coin := E.hBaseAIn_coin
  hTime_adv := fun W_leaf _ _ bChal o => by simpa using E.hBaseTime_adv W_leaf bChal o
  hTime_coin := fun o => by simpa using E.hBaseTime_coin o
  hQB_adv := fun _ _ _ _ _ _ h () =>
    isQueryBoundP_mono_pred h (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) (Nat.le_add_right _ 0)
  hQB_coin := fun _ _ h () =>
    isQueryBoundP_mono_pred h (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) (Nat.le_add_right _ 0)
  hAW_adv := fun _ _ _ _ _ _ _ _ h () => by simpa using h
  hAW_coin := fun _ _ _ _ h () => by simpa using h
  hQGame_adv := fun W_leaf _ _ bChal y hy () => by
    have hEq := E.hBaseEq_adv W_leaf bChal y hy
    unfold eqOnAnsAt at hEq
    rw [hEq]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictAnsAt E.ansSess (fun _ => true)
        (isQueryBoundP_mono_pred (E.hBaseAq y hy)
          (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hQGame_coin := fun y hy () => by
    have hEq := E.hBaseEq_coin y hy
    unfold eqOnAnsAt at hEq
    rw [hEq]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictAnsAt E.ansSess (fun _ => true)
        (isQueryBoundP_mono_pred (E.hBaseAq y hy)
          (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hEq_adv := fun W_leaf _ _ bChal y hy () => E.hBaseEq_adv W_leaf bChal y hy
  hEq_coin := fun y hy () => E.hBaseEq_coin y hy

private theorem env_initP0_pres
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}
    (hInit : ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o m₁ r₁)
    (hMem : ∀ a, IsSavedMemBelow w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) 0 a →
      m₂ a = m₁ a)
    (hRegs : ∀ k, r₂ k = r₁ k) :
    ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o m₂ r₂ := by
  obtain ⟨_, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768 le_rfl)
  obtain ⟨hCore, hCtx⟩ := hInit
  refine ⟨E.hInitCorePres o hCore (fun a ha => hMem a (Or.inl ha)) hRegs, ?_⟩
  refine (unpackWords_congr w _ _ fun idx hidx => ?_).trans hCtx
  rw [encode_prefixCtx_length] at hidx
  refine hMem _ (Or.inr ?_)
  unfold ctxSlotAddr slotBase
  have := le_trans (Nat.le_of_lt hidx) hSlot768
  exact ⟨by omega, by omega⟩

private theorem refuseStep_time_le {w ℓ qep q n n_red nAns_sess subC subT : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hnR : n_red ≤ sessionIOBound ℓ qep n)
    (hnA : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hSubC : subC ≤ 1) :
    2 + stageInStepBound w (.constBits []) +
      stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ +
      passAInStepBound .unitAIn + 1 + subT +
      q * (n_red + 21 * w +
        stagePhaseCost w subC n_red nAns_sess
          (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget
          ⟨0, 1, 512, 0⟩ + 25) +
      (stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
    subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) :=
  refuseStep_time_le_gen hw64 hw192 hℓ hnR hnA hSubC

/-- Opaque-`G` and opaque-`R_ref` helper for `chainRefuse` so neither `refuseCorrB0Transducer` nor
`SessG ℓ`'s `BitCodec` tree is unfolded inside the proof term or kernel typechecker. -/
private theorem chainRefuse_of_transducer
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y ιG : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    {ansG : G.Domain → ℕ}
    {ansPred : (gq : G.Domain) → G.Range gq → Prop}
    {A_in A_ref : Y → OracleComp (unifSpec + G) Bool}
    (N₀ : ChainNode E B G ansG n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_in y))
    (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
    {R_ref : OracleRAMTransducer} {hrRef : R_ref.r ≤ 256}
    {InvRef : ℕ → RAMSnapshot R_ref.r → Prop}
    (hDesc : red1Bits R_ref < 1048576)
    (hLen : red1Len R_ref ≤ 405)
    (htI : R_ref.tInit = 16)
    (htS : R_ref.tStep = (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget)
    (htF : R_ref.tFin = 16)
    (hCallAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx),
      (N₀.sub_adv W_leaf bChal o).numCallers + 3 < immCapC)
    (hCallCoin : ∀ o : Ctx, (N₀.sub_coin o).numCallers + 3 < immCapC)
    (S_coin : ∀ o : Ctx,
      Step1Spec E.CE_coin.AE ansG n_red ansG n_red nAns_sess
        (fun _ => True) ⟨0, by decide⟩ G_geom (N₀.sub_coin o) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ InvRef)
    (S_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx),
      Step1Spec (E.AE_adv W_leaf bChal) ansG n_red ansG n_red
        nAns_sess (fun _ => True) ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal o) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ InvRef)
    (hSimAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
      let comp_ref := (step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal (E.f_ctx y))
        (hCallAdv W_leaf bChal (E.f_ctx y)) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
        (S_adv W_leaf bChal (E.f_ctx y))).comp ()
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv ambImpl G) comp_ref) (A_ref y) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) comp_ref))
        (fun q' => q'.isRight = true) q)
    (hSimCoin : ∀ (y : Y), y ∈ support oa_ext →
      let comp_ref := (step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_coin (E.f_ctx y))
        (hCallCoin (E.f_ctx y)) R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
        (S_coin (E.f_ctx y))).comp ()
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv ambImpl G) comp_ref) (A_ref y) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv ambImpl G) comp_ref))
        (fun q' => q'.isRight = true) q) :
    Nonempty (ChainNodeHonest E B G ansG n_red (fun _ => True) Unit 0
      ansPred 1 q 0 283 1 B.refuseInstr (fun y () => A_ref y)) := by
  let wsRef := advWire ℓ Pt G (gameOf G) () ()
  let nextCoin := fun o : Ctx =>
    P.step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_coin o) (hCallCoin o)
      R_ref hrRef wsRef 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_coin o)
  let nextAdv := fun {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx) =>
    P.step1AdvSub ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o)
      R_ref hrRef wsRef 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_adv W_leaf bChal o)
  let skel₁ := skelOfAdvSub (nextCoin E.dfltCtx)
  have hCodeDflt : skel₁.codeLen ≤ 2 * D_base + 200 + 1 * B.codeSlack := by
    have h0Eq : (N₀.sub_coin E.dfltCtx).codeLen = N₀.skel.codeLen := (N₀.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N₀.hCodeLen
    have uI := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.initP
    have uH := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.handleP
    have uF := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.finishP
    dsimp only [skel₁, skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
    rw [packBits_nil, h0Eq]
    simp only [List.length_nil]
    have hNum : 5 * 1048576 + 10000 ≤ B.codeSlack := B.hRefuseCode
    dsimp only [red1Bits] at hDesc
    omega
  have hBitsDflt : skel₁.instrBitsBound ≤ E.baseSkel.instrBitsBound + B.refuseInstr := by
    have h0D := N₀.hInstr_dflt
    have h0I := N₀.hInstrBits
    dsimp only [skel₁, skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_instrBitsBound]
    dsimp only [stageInCodeLen, passAInCodeLen]
    rw [packBits_nil]
    simp only [List.length_nil]
    have hNum : P.cost1 R_ref + 127000 ≤ B.refuseInstr := B.hRefuseInstr R_ref hDesc hLen
    omega
  have hTimeRef : ∀ (subC subT : ℕ), subC ≤ 1 →
      2 + stageInStepBound w (.constBits []) +
        stagePhaseCost w subC n_red nAns_sess R_ref.tInit ⟨0, 0, 512, 0⟩ +
        passAInStepBound .unitAIn + 1 + subT +
        q * (n_red + 21 * w + stagePhaseCost w subC n_red nAns_sess R_ref.tStep ⟨0, 1, 512, 0⟩ + 25) +
        (stagePhaseCost w subC n_red nAns_sess R_ref.tFin ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
      subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
    intro subC subT hSubC
    rw [htI, htS, htF]
    exact refuseStep_time_le G_geom.hw_lo G_geom.hw_hi E.hℓ E.hnRed E.hnAns hSubC
  exact ⟨
    { hd_le := by decide
      skel := skel₁
      hCallers := by
        dsimp only [skel₁, skelOfAdvSub, nextCoin]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N₀.hMatch_coin E.dfltCtx).1]
        have := N₀.hCallers; omega
      hCodeLen := hCodeDflt
      hInstrBits := hBitsDflt
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N₀.hMatch_coin E.dfltCtx) (N₀.hMatch_adv W_leaf bChal o)
            (hCallCoin E.dfltCtx) (hCallAdv W_leaf bChal o) (S_coin E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N₀.hMatch_coin E.dfltCtx) (N₀.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step1AdvSub_aInLen ..
      hAIn_coin := fun _ => P.step1AdvSub_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC0 : (N₀.sub_adv W_leaf bChal o).numCallers ≤ 1 := by
          rw [(N₀.hMatch_adv W_leaf bChal o).1]; simpa using N₀.hCallers
        have hT0 := N₀.hTime_adv W_leaf bChal o
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0
        dsimp only [nextAdv]
        rw [P.step1AdvSub_timeBudget]
        exact le_trans (hTimeRef _ _ hC0)
          (le_trans
            (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _)
            (Nat.le_add_right _ _))
      hTime_coin := fun o => by
        have hC0 : (N₀.sub_coin o).numCallers ≤ 1 := by
          rw [(N₀.hMatch_coin o).1]; simpa using N₀.hCallers
        have hT0 := N₀.hTime_coin o
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0
        dsimp only [nextCoin]
        rw [P.step1AdvSub_timeBudget]
        exact le_trans (hTimeRef _ _ hC0)
          (le_trans
            (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _)
            (Nat.le_add_right _ _))
      hQB_adv := fun W_leaf _ _ bChal o q_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hStep := (step1_isQueryBoundP_restrictAnsAt (E.hSem_adv W_leaf bChal).liftQB
          (S_adv W_leaf bChal o) (N₀.hQB_adv W_leaf bChal o q_sub hSub) ()).1
        exact isQueryBoundP_mono_nat hStep (by simp)
      hQB_coin := fun o q_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hStep := (step1_isQueryBoundP_restrictAnsAt E.hSem_coin.ambSem.liftQB
          (S_coin o) (N₀.hQB_coin o q_sub hSub) ()).1
        exact isQueryBoundP_mono_nat hStep (by simp)
      hAW_adv := fun W_leaf _ _ bChal hLiftW o q_sub wEx_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hStep := step1_ambPrimWords_restrictAnsAt hLiftW (S_adv W_leaf bChal o)
          le_rfl le_rfl le_rfl (by dsimp; unfold guardQWordsMax; omega)
          (N₀.hAW_adv W_leaf bChal hLiftW o q_sub wEx_sub hSub) ()
        exact ambPrimWords_mono (by simp) (by simp) hStep
      hAW_coin := fun hLiftW o q_sub wEx_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hStep := step1_ambPrimWords_restrictAnsAt hLiftW (S_coin o)
          le_rfl le_rfl le_rfl (by dsimp; unfold guardQWordsMax; omega)
          (N₀.hAW_coin hLiftW o q_sub wEx_sub hSub) ()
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

private def narrowAnsImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {b₁ b₂ : W.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) :
    QueryImpl (unifSpec + specAnsAt W b₂) (OracleComp (unifSpec + specAnsAt W b₁))
  | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt W b₁) (.inl u) :
      OracleComp (unifSpec + specAnsAt W b₁) (unifSpec.Range u))
  | .inr q =>
      (fun s : { a : W.Range q // ShortAnsAt W b₁ q a } =>
        (⟨s.1, le_trans s.2 (Nat.add_le_add_left (hb q) _)⟩ :
          { a : W.Range q // ShortAnsAt W b₂ q a })) <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt W b₁) (.inr q) :
        OracleComp (unifSpec + specAnsAt W b₁) { a : W.Range q // ShortAnsAt W b₁ q a })

private theorem simulateQ_narrowAnsImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {b₁ b₂ : W.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (narrowAnsImpl hb) (simulateQ (restrictAnsAt (spec := W) b₂) X) =
      simulateQ (restrictAnsAt (spec := W) b₁) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact bind_congr fun v => ih v
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change ((fun s : { a : W.Range q // ShortAnsAt W b₁ q a } =>
            (⟨s.1, le_trans s.2 (Nat.add_le_add_left (hb q) _)⟩ :
              { a : W.Range q // ShortAnsAt W b₂ q a })) <$>
            (OracleSpec.query (spec := unifSpec + specAnsAt W b₁) (.inr q) :
              OracleComp (unifSpec + specAnsAt W b₁) { a : W.Range q // ShortAnsAt W b₁ q a })) >>=
            _ = _
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact bind_congr fun s => ih s.1

private def narrowHonestAnsImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {b₁ b₂ : W.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    (honestW : (q : W.Domain) → W.Range q → Prop) :
    QueryImpl (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₂ q a))
      (OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)))
  | .inl u => (OracleSpec.query
      (spec := unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)) (.inl u) :
      OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)) _)
  | .inr q =>
      (fun s : { a : W.Range q // honestW q a ∧ ShortAnsAt W b₁ q a } =>
        (⟨s.1, s.2.1, le_trans s.2.2 (Nat.add_le_add_left (hb q) _)⟩ :
          { a : W.Range q // honestW q a ∧ ShortAnsAt W b₂ q a })) <$>
      (OracleSpec.query
        (spec := unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)) (.inr q) :
        OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)) _)

private theorem simulateQ_narrowHonestAnsImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {b₁ b₂ : W.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (narrowHonestAnsImpl hb honestW)
        (simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W b₂ q a)) X) =
      simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest]
        exact bind_congr fun v => ih v
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change ((fun s : { a : W.Range q // honestW q a ∧ ShortAnsAt W b₁ q a } =>
            (⟨s.1, s.2.1, le_trans s.2.2 (Nat.add_le_add_left (hb q) _)⟩ :
              { a : W.Range q // honestW q a ∧ ShortAnsAt W b₂ q a })) <$>
            (OracleSpec.query
              (spec := unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a))
              (.inr q) :
              OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W b₁ q a))
                { a : W.Range q // honestW q a ∧ ShortAnsAt W b₁ q a })) >>= _ = _
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact bind_congr fun s => ih s.1

private theorem eqOnHonest_mono_ans {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {b₁ b₂ : W.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {honestW : (q : W.Domain) → W.Range q → Prop} {α : Type}
    {X Y : OracleComp (unifSpec + W) α}
    (h : eqOnHonest W b₂ honestW X Y) :
    eqOnHonest W b₁ honestW X Y := by
  unfold eqOnHonest at h ⊢
  rw [← simulateQ_narrowHonestAnsImpl hb honestW X, ← simulateQ_narrowHonestAnsImpl hb honestW Y, h]

private theorem ramCanonQueriesWhere_mono_pred {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {q₁ q₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen bs, q₁ rawLen bs → q₂ rawLen bs)
    {p : RAMProgram r} {ansB : spec.Domain → ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w q₁ p maxTime ansB fuel c →
      ramCanonQueriesWhere spec w q₂ p maxTime ansB fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hCur, hStep⟩ => by
      refine ⟨?_, fun st hst => ?_⟩
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            rw [hp] at hCur
            cases ins with
            | query ptr len out outLen =>
                intro hPre
                exact hImp _ _ (hCur hPre)
            | _ => trivial
      · have hC := hStep st hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_pred hImp fuel c' hC
        | _ => trivial

private theorem ramRunHaltsAt_strengthen_of_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p maxTime Q S ansB memOK post₁ fuel c →
      (∀ out c', some (out, c') ∈ supportAnsAt ansB (ramRunWithin w RAMMacros.none p maxTime fuel c) →
        post₂ out ⟨c'.data, c'.touched⟩) →
      ramRunHaltsAt spec w p maxTime Q S ansB memOK (fun out σ => post₁ out σ ∧ post₂ out σ) fuel c
  | 0, _, h, _ => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩, hSupp =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hC := hStep st hst
        cases st with
        | fault => exact hC
        | halt out c' =>
            refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hSupp out c' ?_⟩
            unfold supportAnsAt at hst ⊢
            change some (out, c') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
              (ramStepWithin w RAMMacros.none maxTime p c >>= _))
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨.halt out c', hst, by simp⟩
        | next c' =>
            refine ramRunHaltsAt_strengthen_of_support fuel c' hC fun out c'' ho =>
              hSupp out c'' ?_
            unfold supportAnsAt at hst ho ⊢
            change some (out, c'') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
              (ramStepWithin w RAMMacros.none maxTime p c >>= _))
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨.next c', hst, ho⟩⟩

private theorem simulateQ_simPrimAdv_liftSessToPrim_local {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    {ℓ : ℕ} (primImpl : QueryImpl Prim ProbComp) {α : Type}
    (X : OracleComp (unifSpec + SessG ℓ) α) :
    simulateQ (simPrimAdv primImpl (SessG ℓ)) (simulateQ (liftSessToPrim Prim ℓ) X) = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq <;>
        (simp only [simulateQ_bind, simulateQ_spec_query, liftSessToPrim, simPrimAdv]
         exact bind_congr fun r => ih r)

/-- Per-query answer-budget `Step1Spec` for `refuseCorrB0Transducer M` at any
`ansSess : (SessG ℓ).Domain → ℕ` satisfying `∀ gq, 1 ≤ ansSess gq` and `∀ gq, ansSess gq ≤ M.nAns`. -/
private theorem refuseCorrB0_step1Spec_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιA ιOut : Type} {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLawPt : LawfulBitCodec Pt)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    {r_A slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (M : RefuseParams)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsPos : ∀ gq, 1 ≤ ansSess gq)
    (hAnsLe : ∀ gq, ansSess gq ≤ M.nAns)
    (G_geom : BankGeom M.w slotWords)
    (hB : M.BoundsOK (bankSz M.w))
    (sub : AdvSubWhere AE ansSess M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val)
    (hSlotN : wordsFor M.w M.n ≤ slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow M.w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hSubAInLen : sub.aInLen = 0)
    (hQFit : Fits M.w M.q) (hQSm : M.q < immCapC)
    (hTStepBank : M.stepBudget ≤ bankSz M.w)
    (hwTStep : M.w * M.stepBudget < 2 ^ M.w) :
    Step1Spec AE ansSess M.n ansSess M.n M.nAns (fun _ => True) j G_geom sub
      (refuseCorrB0Transducer M) (by dsimp [refuseCorrB0Transducer, rRefuse]; decide)
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (LoopInv M (bankSz M.w)) := by
  have hw64 : 64 ≤ M.w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ M.w := Nat.pow_le_pow_right (by decide) hw64
  have hFitN : Fits M.w M.n := by
    have := hB.bits_fit; unfold Fits; omega
  have hFitTot : Fits M.w (M.n + M.nAns + 1) := by
    have := hB.bits_fit; unfold Fits; omega
  have hBufOut : wordsFor M.w (M.n + M.nAns) ≤ bankSz M.w := by
    have h1 : wordsFor M.w (M.n + M.nAns) ≤ wordsFor M.w (1 + M.n + M.nAns) :=
      wordsFor_mono M.w (by omega)
    have h2 : wordsFor M.w (1 + M.n + M.nAns) ≤ M.memTop := by
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase
      omega
    exact le_trans h1 (le_trans h2 hB.mem_le)
  have h16Bank : 16 ≤ bankSz M.w := by
    unfold bankSz; have : 2 ^ 60 ≤ 2 ^ (M.w - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hw16 : M.w * 16 < 2 ^ M.w := by
    have := G_geom.hw_hi; omega
  have hNarrow : ∀ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain,
      ansBudgetSum bPrim ansSess q ≤ ansBudgetSum bPrim (fun _ => M.nAns) q := by
    rintro (pq | gq)
    · exact le_rfl
    · exact hAnsLe gq
  exact
    { hLiftSupp := hLiftSupp
      hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hLawOut := lawful_sessG_domain ℓ
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotN
      hFitIn := hFitN
      hSlotOut := hSlotN
      hAnsOutLe := fun q _ _ => hAnsLe q
      hFitTotOut := hFitTot
      hBufOut := hBufOut
      hInFits := ⟨Nat.two_pow_pos M.w, by
        rw [packBits_nil]; simp; exact le_trans (by decide : 1 ≤ 4) G_geom.bank_ge_four⟩
      hInSmall := ⟨by unfold immCapC; decide, by
        rw [packBits_nil]; simp; exact lt_of_lt_of_le (by decide : 0 < 4) G_geom.bank_ge_four⟩
      hInSpec := fun () _ _ _ => rfl
      hInitP0Pres := hInitP0Pres
      hPassAFits := trivial
      hSubAInLen := hSubAInLen
      hSitesInit := lt_of_le_of_lt (advQuerySitesAux_len_le 0 _)
        (by dsimp [refuseCorrB0Transducer]
            exact lt_of_lt_of_le (by decide : 10 < 2 ^ 64) hPow64)
      hSitesHandle := lt_of_le_of_lt (advQuerySitesAux_len_le 0 _)
        (by dsimp [refuseCorrB0Transducer]; rw [handleProg_length]
            exact lt_of_lt_of_le (by decide : 389 < 2 ^ 64) hPow64)
      hSitesFin := lt_of_le_of_lt (advQuerySitesAux_len_le 0 _)
        (by dsimp [refuseCorrB0Transducer]
            exact lt_of_lt_of_le (by decide : 6 < 2 ^ 64) hPow64)
      hTInitBank := h16Bank
      hwTInit := hw16
      hTStepBank := hTStepBank
      hwTStep := hwTStep
      hTFinBank := h16Bank
      hwTFin := hw16
      hQFuelFit := hQFit
      hQFuelSmall := hQSm
      hInit := fun () => by
        have hHI := ramPhaseHaltsStepAt_antitone hNarrow
          (initProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim)
        obtain ⟨sn₀, hEv₀⟩ := initProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB
        refine ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (by rintro _ _ ⟨rfl, hL⟩; exact ⟨rfl, hL⟩),
          ramPhaseCanonQueriesWhere_antitone hNarrow (initProg_canonQueries M), ?_⟩
        unfold StagePhaseQBound
        dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        rw [hEv₀, simulateQ_pure]
        trivial
      hStep := fun fuel snap hInv gq _ hgq => by
        have hSF : stepFuel M.w (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tStepK
            (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()).game gq = M.stepBudget := by
          simp [refuseCorrB0Transducer, stepFuel]
        rw [hSF]
        dsimp only [refuseCorrB0Transducer, advWire, gameOf, nativeGameCodec, nativeGameCodecR]
        obtain ⟨hHS_u, hEvS_u⟩ := handleProg_haltsStep_and_eval (Prim := sessPrimSpec ℓ Pt)
          (bPrim := bPrim) M hB hNEPrim snap hInv gq hgq
        have hHS_n := ramPhaseHaltsStepAt_antitone hNarrow hHS_u
        obtain ⟨c₀, hLoad, hRun_n⟩ := hHS_n
        have hRun_str := ramRunHaltsAt_strengthen_of_support
            (post₂ := fun outBits _ => outBits.length ≤ ansSess gq) M.stepBudget c₀ hRun_n
            fun out c' ho => by
          have ho' : some (out, c') ∈ supportAnsAt (ansBudgetSum bPrim ansSess)
              (ramExec (spec := sessPrimSpec ℓ Pt + SessG ℓ) M.w (handleProg M) M.stepBudget c₀) := by
            rwa [← ramRunWithin_eq_ramExec M.w (handleProg M) M.stepBudget M.stepBudget c₀
              (Nat.le_add_left _ _)]
          by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
          · obtain ⟨c_end, hExec, _, _, _, _, _, _⟩ :=
              handleProg_refuse_exec (spec := sessPrimSpec ℓ Pt + SessG ℓ) (maxTime := M.stepBudget)
                M hB snap hInv gq hgq hRef c₀ hLoad (by unfold RefuseParams.stepBudget; omega)
            rw [hExec] at ho'
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff,
              Option.some.injEq, Prod.mk.injEq] at ho'
            rw [ho'.1]
            exact hAnsPos gq
          · have hPass : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = false :=
              Bool.eq_false_iff.2 hRef
            obtain ⟨f_end, hSim_u, _⟩ :=
              handleProg_pass_exec (bPrim := bPrim) M hB snap hInv gq hgq hPass c₀ hLoad
            have hSim_n := congrArg (simulateQ (narrowAnsImpl hNarrow)) hSim_u
            rw [simulateQ_narrowAnsImpl hNarrow] at hSim_n
            simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at hSim_n
            change simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ)
                  (ansBudgetSum bPrim ansSess))
                (ramExec (spec := sessPrimSpec ℓ Pt + SessG ℓ) M.w (handleProg M) M.stepBudget c₀) =
              ((OracleSpec.query (spec := unifSpec + specAnsAt (sessPrimSpec ℓ Pt + SessG ℓ)
                    (ansBudgetSum bPrim ansSess)) (.inr (.inr gq)) :
                  OracleComp (unifSpec + specAnsAt (sessPrimSpec ℓ Pt + SessG ℓ)
                    (ansBudgetSum bPrim ansSess))
                    { a : (SessG ℓ).Range gq // ShortAnsAt (sessPrimSpec ℓ Pt + SessG ℓ)
                      (ansBudgetSum bPrim ansSess) (.inr gq) a }) >>=
                fun sub₁ =>
                  pure (some (@BitCodec.encode _ (OracleRangeCodec.codec (G := SessG ℓ) gq) sub₁.1,
                    f_end ⟨sub₁.1, le_trans sub₁.2 (Nat.add_le_add_left (hNarrow (.inr gq)) _)⟩))) at hSim_n
            rw [supportAnsAt, hSim_n, mem_support_bind_iff] at ho'
            obtain ⟨sub₁, _, hoSub⟩ := ho'
            rw [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hoSub
            rw [hoSub.1]
            have hInr := encode_prim_sessG_inr (Prim := sessPrimSpec ℓ Pt) gq sub₁.1
            have hSh : (BitCodec.encode (⟨.inr gq, sub₁.1⟩ :
                Σ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain,
                  (sessPrimSpec ℓ Pt + SessG ℓ).Range q)).length ≤
                (BitCodec.encode (.inr gq : (sessPrimSpec ℓ Pt + SessG ℓ).Domain)).length +
                  ansSess gq := by
              simpa [ShortAnsAt, ansBudgetSum] using sub₁.2
            have hDom : (BitCodec.encode (.inr gq : (sessPrimSpec ℓ Pt + SessG ℓ).Domain)).length =
                1 + (BitCodec.encode gq).length := by
              change (true :: BitCodec.encode gq).length = _
              simp; omega
            rw [hInr, hDom] at hSh
            simp only [List.length_cons, List.length_append] at hSh
            omega
        have hHS : RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SessG ℓ) M.w (handleProg M)
            M.stepBudget 1 (bankSz M.w) (ansBudgetSum bPrim ansSess)
            (fun s => ∀ a ∈ s, a < bankSz M.w)
            (fun outBits σ =>
              outBits.length ≤ ansSess gq ∧
              BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              LoopInv M (bankSz M.w) fuel σ)
            snap (BitCodec.encode gq) :=
          ramPhaseHaltsStepAt_mono ⟨c₀, hLoad, hRun_str⟩ le_rfl le_rfl le_rfl
            (fun _ h => h) (fun _ _ ⟨⟨_, hEnc, hLp⟩, hLen⟩ => ⟨hLen, hEnc, hLp⟩)
        have hCS := ramPhaseCanonQueriesWhere_antitone hNarrow
          (handleProg_canonQueries (Prim := sessPrimSpec ℓ Pt) (bPrim := bPrim) M hB snap hInv gq hgq)
        have hCS' : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SessG ℓ) M.w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SessG ℓ) M.n (fun _ => True))
            (handleProg M) M.stepBudget (ansBudgetSum bPrim ansSess) snap (BitCodec.encode gq) :=
          fun cInit hLd => ramCanonQueriesWhere_mono_pred
            (fun rawLen bs ⟨hRL, gq', hBs⟩ => by
              rw [hBs]
              change stageQBufOKWhere (sessPrimSpec ℓ Pt) (SessG ℓ) M.n (fun _ => True) rawLen
                (true :: BitCodec.encode gq')
              exact ⟨by omega, gq', trivial, rfl⟩)
            M.stepBudget cInit (hCS cInit hLd)
        refine ⟨hHS, hCS', ?_⟩
        unfold StagePhaseQBound
        rcases hEvS_u with ⟨sn', hPure⟩ | ⟨k_end, hQry⟩
        · have hPure' := congrArg (simulateQ (narrowAnsImpl hNarrow)) hPure
          rw [simulateQ_narrowAnsImpl hNarrow, simulateQ_pure] at hPure'
          rw [hPure']; trivial
        · have hQry' := congrArg (simulateQ (narrowAnsImpl hNarrow)) hQry
          rw [simulateQ_narrowAnsImpl hNarrow] at hQry'
          simp only [simulateQ_bind, simulateQ_spec_query, narrowAnsImpl,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, simulateQ_pure] at hQry'
          rw [hQry']
          simp only [SplitQWithin, OracleComp.construct_query_bind]
          exact ⟨le_rfl, fun _ => trivial⟩
      hFin := fun fuel snap hInv b => by
        have hHF := ramPhaseHaltsStepAt_antitone hNarrow
          (finProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim snap hInv b)
        obtain ⟨sn₁, hEv₁⟩ := finProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB snap hInv b
        refine ⟨ramPhaseHaltsStepAt_mono hHF le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial),
          ramPhaseCanonQueriesWhere_antitone hNarrow (finProg_canonQueries M snap _), ?_⟩
        unfold StagePhaseQBound
        dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        change SplitQWithin M.w bPrim ansSess 512
          (simulateQ (restrictAnsAt _) (evalRAMPhase M.w RAMMacros.none (finProg M) 16 snap [b])) 0 0 0
        rw [hEv₁, simulateQ_pure]
        trivial }

/-- Per-query answer-budget `eqOnHonest` hop bridge for `refuseCorrB0Transducer M`. -/
private theorem refuseCorrB0_sim_eqOnHonest_at {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιOut : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE P.impl ambImpl)
    {r_A slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8}
    (M : RefuseParams)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsLe : ∀ gq, ansSess gq ≤ M.nAns)
    {G_geom : BankGeom M.w slotWords}
    (hB : M.BoundsOK (bankSz M.w))
    {sub : AdvSubWhere AE ansSess M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC)
    {hrRef : (refuseCorrB0Transducer M).r ≤ 256}
    (S_ref : Step1Spec AE ansSess M.n ansSess M.n M.nAns (fun _ => True) j
      G_geom sub (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id
      (.constBits []) .unitAIn M.q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
      (LoopInv M (bankSz M.w)))
    {A_map : OracleComp (unifSpec + SessG ℓ) Bool}
    (hQB : MakesAtMostQueries A_map M.q)
    (hFit : AllGameQueriesFit M.n A_map)
    (hEqSub : eqOnAnsAt (spec := SessG ℓ) ansSess
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())) A_map) :
    let comp_ref := (step1AdvSub j G_geom sub hSubCallers (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ S_ref).comp ()
    eqOnHonest (SessG ℓ) ansSess (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref)
      (refuseCorrB0 A_map) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := SessG ℓ) ansSess)
        (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref))
      (fun q => q.isRight = true) M.q := by
  intro comp_ref
  let ws := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  let oa_sim := simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())
  obtain ⟨hHI, _, hQI⟩ := S_ref.hInit ()
  have hSF_ref : ∀ gq : (SessG ℓ).Domain, (fun _ => True) gq → (BitCodec.encode gq).length ≤ M.n →
      (refuseCorrB0Transducer M).tStep ≤
        stepFuel M.w (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tStepK ws.game gq :=
    fun _ _ _ => by simp [refuseCorrB0Transducer, stepFuel]
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr (qPredIn := fun _ => True)
    (ansPredIn := fun _ _ => True)
    (tInit := (refuseCorrB0Transducer M).tInit)
    (tStep := (refuseCorrB0Transducer M).tStep)
    (tFin := (refuseCorrB0Transducer M).tFin)
    (refuseCorrB0Transducer M) ws () le_rfl hSF_ref le_rfl
    (ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2))
    (fun fuel snap hInv gq hqP hgq =>
      ramPhaseHaltsStepAt_mono (S_ref.hStep fuel snap hInv gq hqP hgq).1
        (by simp [refuseCorrB0Transducer, stepFuel]) le_rfl le_rfl
        (fun _ h => h) (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩))
    (fun fuel snap hInv b => (S_ref.hFin fuel snap hInv b).1)
    (fun _ => oa_sim) (fun _ => A_map)
    (fun () => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort
      (fun _ _ => True) (sub.hShort ()))
    (fun () => eqOnHonest_of_eqOnAnsAt (fun _ _ => True) hEqSub)
  have hTgtRef :
      tighten1 (refuseCorrB0Transducer M) (refuseCorrB0Transducer M).tInit
        (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tFin =
      refuseCorrB0Transducer M := rfl
  have hStep1Eq :
      simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref =
      simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q) := by
    dsimp only [comp_ref, step1AdvSub]
    exact hSem.sim_ambEval1 (refuseCorrB0Transducer M) M.w RAMMacros.none ws sub.comp () M.q
  have hQGame0 :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ)
          (ansBudgetSum bPrim ansSess))
          ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
        (fun q => q matches .inr (.inr _)) M.q := by
    have hRaw := hQBK (fun q => q matches .inr (.inr _)) 0 1 0
      (by simp)
      (isQueryBoundP_mono_pred (isQueryBoundP_of_splitQWithin hQI).2
        (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
      (fun fuel snap hInv gq hqP hgq =>
        isQueryBoundP_mono_pred
          (isQueryBoundP_of_splitQWithin
            (by simpa [StagePhaseQBound, refuseCorrB0Transducer, stepFuel] using
              (S_ref.hStep fuel snap hInv gq hqP hgq).2.2)).2
          (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
      (fun fuel snap hInv b =>
        isQueryBoundP_mono_pred
          (isQueryBoundP_of_splitQWithin (S_ref.hFin fuel snap hInv b).2.2).2
          (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    rw [hTgtRef] at hRaw
    exact isQueryBoundP_mono_nat
      (isQueryBoundP_mono_pred hRaw (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
      (by omega)
  have hQBSem :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := SessG ℓ) ansSess)
          (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref))
        (fun q => q.isRight = true) M.q := by
    rw [hStep1Eq]
    exact isQueryBoundP_simPrimAdv_of_restrictAnsAt P.impl hSem.primShort
      (isQueryBoundP_mono_pred hQGame0 (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
  have hCongr : eqOnHonest (SessG ℓ) ansSess (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => A_map) () M.q)) :=
    eqOnHonest_of_eqOnAnsAt _ (eqOnAnsAt_simPrimAdv_of_short P.impl hSem.primShort hEqK)
  have hNarrow : ∀ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain,
      ansBudgetSum bPrim ansSess q ≤ ansBudgetSum bPrim (fun _ => M.nAns) q := by
    rintro (_ | gq)
    · exact le_rfl
    · exact hAnsLe gq
  have hRefSim : eqOnHonest (SessG ℓ) ansSess (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        (simulateQ (liftSessToPrim (sessPrimSpec ℓ Pt) ℓ) (refuseCorrB0 A_map))) := by
    refine hCongr.trans (eqOnHonest_simPrimAdv_of_honest (W_leaf := SessG ℓ)
      (ansW := ansSess) (SessHonestAns M.ctCap M.w) P.impl hSem.primShort ?_)
    have hRaw : eqOnHonest (sessPrimSpec ℓ Pt + SessG ℓ)
        (ansBudgetSum bPrim (fun _ => M.nAns))
        (refuseHonestOnly (sessPrimSpec ℓ Pt) M)
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => A_map) () M.q)
        (simulateQ (liftSessToPrim (sessPrimSpec ℓ Pt) ℓ) (refuseCorrB0 A_map)) :=
      evalKernel_eq_lift_refuseCorrB0 (Prim := sessPrimSpec ℓ Pt)
        (bPrim := bPrim) M hB A_map hQB hFit
    have hRawN := eqOnHonest_mono_ans hNarrow hRaw
    convert hRawN using 1
    funext q a
    rcases q with _ | _ <;> rfl
  rw [simulateQ_simPrimAdv_liftSessToPrim_local] at hRefSim
  rw [hStep1Eq]
  exact ⟨hRefSim, by rw [← hStep1Eq]; exact hQBSem⟩

/-- Hop `0 → 1`: `refuseCorrB0Transducer` (`nIOCoeff = 283`, `quadCoeff = 1`, `c_acc = 0`). -/
private theorem chainRefuse
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (N₀ : ChainNode E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_ext y)) :
    Nonempty (ChainNodeHonest E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0
      (SessHonestAns (sessRefuseCtCap ℓ) w) 1 q 0 283 1 B.refuseInstr
      (fun y () => refuseCorrB0 (A_ext y))) := by
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst E.hnRed E.hnAns E.hnAnsPos hTH_bank hwTH
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩
  have hSlotN : wordsFor w n_red ≤ sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n) :=
    (hBuf n_red
      (le_trans E.hnRed
        (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
          (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _))))).1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hQ64, hQSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans (Nat.le_add_right q 3) (Nat.le_mul_of_pos_left _ (by decide)))
  have hQFit : Fits w q := lt_of_lt_of_le hQ64 hPow64
  have hCallAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx),
      (N₀.sub_adv W_leaf bChal o).numCallers + 3 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N₀.hMatch_adv W_leaf bChal o).1]
    have := N₀.hCallers; unfold immCapC; omega
  have hCallCoin : ∀ o : Ctx, (N₀.sub_coin o).numCallers + 3 < immCapC := by
    intro o; rw [(N₀.hMatch_coin o).1]
    have := N₀.hCallers; unfold immCapC; omega
  have hDesc : red1Bits (refuseCorrB0Transducer M) < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB
    norm_num at h0; exact h0
  have hLen : red1Len (refuseCorrB0Transducer M) ≤ 405 :=
    le_of_eq (refuseCorrB0Transducer_len_eq M)
  exact chainRefuse_of_transducer E B N₀ G_geom hDesc hLen rfl rfl rfl hCallAdv hCallCoin
    (fun o => refuseCorrB0_step1Spec_at E.CE_coin.AE E.hLiftSupp_coin E.hLawPt E.hNEPrim
      ⟨0, by decide⟩ M E.ansSess E.hAnsSessPos E.hAnsSessLe G_geom hRefB (N₀.sub_coin o) hSlotN
      (env_initP0_pres E o) (N₀.hAIn_coin o) hQFit hQSm hRefStepB hwRefStep)
    (fun W_leaf _ _ bChal o => refuseCorrB0_step1Spec_at (E.AE_adv W_leaf bChal)
      (E.hLiftSupp_adv W_leaf bChal) E.hLawPt E.hNEPrim ⟨0, by decide⟩ M E.ansSess E.hAnsSessPos
      E.hAnsSessLe G_geom hRefB (N₀.sub_adv W_leaf bChal o) hSlotN (env_initP0_pres E o)
      (N₀.hAIn_adv W_leaf bChal o) hQFit hQSm hRefStepB hwRefStep)
    (fun W_leaf _ _ bChal y hy => refuseCorrB0_sim_eqOnHonest_at (P := P_args)
      (E.hSem_adv W_leaf bChal) M E.ansSess E.hAnsSessLe hRefB (hCallAdv W_leaf bChal (E.f_ctx y))
      (refuseCorrB0_step1Spec_at (E.AE_adv W_leaf bChal) (E.hLiftSupp_adv W_leaf bChal) E.hLawPt
        E.hNEPrim ⟨0, by decide⟩ M E.ansSess E.hAnsSessPos E.hAnsSessLe G_geom hRefB
        (N₀.sub_adv W_leaf bChal (E.f_ctx y)) hSlotN
        (env_initP0_pres E (E.f_ctx y)) (N₀.hAIn_adv W_leaf bChal (E.f_ctx y))
        hQFit hQSm hRefStepB hwRefStep)
      (E.hBaseAq y hy) (E.hBaseFit y hy) (N₀.hEq_adv W_leaf bChal y hy ()))
    (fun y hy => refuseCorrB0_sim_eqOnHonest_at (P := P_args) E.hSem_coin.ambSem M E.ansSess
      E.hAnsSessLe hRefB (hCallCoin (E.f_ctx y))
      (refuseCorrB0_step1Spec_at E.CE_coin.AE E.hLiftSupp_coin E.hLawPt E.hNEPrim ⟨0, by decide⟩
        M E.ansSess E.hAnsSessPos E.hAnsSessLe G_geom hRefB (N₀.sub_coin (E.f_ctx y)) hSlotN
        (env_initP0_pres E (E.f_ctx y)) (N₀.hAIn_coin (E.f_ctx y))
        hQFit hQSm hRefStepB hwRefStep)
      (E.hBaseAq y hy) (E.hBaseFit y hy) (N₀.hEq_coin y hy ()))

theorem passAFits_of_le_256 {w slotWords : ℕ} (paMode : PassAInMode)
    (hLe : paMode.bitLen ≤ 256)
    (hSlot : ∀ a ≤ 256, Fits w a ∧ wordsFor w a ≤ slotWords) :
    PassAFitsProp w slotWords paMode := by
  cases paMode with
  | unitAIn => trivial
  | slotAIn aLen => exact hSlot aLen hLe

private theorem stage_timeBank_and_wTime
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {qF c_map tBudget : ℕ} (hqF : qF ≤ q + 2) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (htB : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
      2048 * (qF + 1) * (n_red + 1) + 2048) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  obtain ⟨_, hTH_bank, hwTH, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  exact stage_timeBank_and_wTime_gen E.hℓ E.hqInst E.hnRed hTH_bank hwTH hqF hcMap htB

/-- Parametric 1-stage `ChainNodeHonest → ChainNode` combinator (`d = j.val → j.val + 1`,
`c_acc → c_acc + c_map`, `nIOCoeff → nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans))`,
`quadCoeff → quadCoeff + (2 * quad_in + 1)`). -/
private theorem chainStep1
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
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
    (toIn : Ctx → outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    {A_sem : Y → aIn → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNodeHonest E B G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF c_acc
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
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + 1024)
    (hInFits : StageInFits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) j.val inMode)
    (hInSmall : StageInSmall w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w
        (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
          (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) (j.val + 1) c →
      unpackWords w c.data.mem
        (upGQSlot w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (j.val + 1)) outInLen =
        BitCodec.encode x_out →
      stageInBits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) c.data.mem inMode =
        BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget P_args.impl R qPredIn qPredOut ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red1RelocCap P capB capI R) :
    Nonempty (ChainNode E B G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1))
      (instrAcc + capI)
      (fun y x_out =>
        runAdv P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y)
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
  have hPassAFits := passAFits_of_le_256 (w := w)
    (slotWords := sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) paMode hPassALe
    fun a ha => by
      obtain ⟨hS, hF, _⟩ := hBuf a (le_bufBound_of_le_768 (le_trans ha (by norm_num : 256 ≤ 768)))
      exact ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hF), hS⟩
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hQFFit : Fits w qF := lt_of_lt_of_le hQF64 hPow64
  have htBMaj : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + 2048 * (qF + 1) * (n_red + 1) + 2048 :=
    le_trans htBLe
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add_right
            (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqInLe)) _) _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkIOLe)))
        (by decide : 1024 ≤ 2048))
  obtain ⟨hTBank1, hwTime1⟩ := stage_timeBank_and_wTime E hqFLe hcMapLe htBMaj
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen toIn inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut hInFits hInSmall hInSpec hIn4096
      (env_initP0_pres E) hPassAFits hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx),
      (N.sub_adv W_leaf bChal o).numCallers + 3 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N.hMatch_adv W_leaf bChal o).1]
    clear hPow64 hwTime1; have := N.hCallers; have := j.isLt; unfold immCapC; omega
  have hCallCoin : ∀ o : Ctx, (N.sub_coin o).numCallers + 3 < immCapC := by
    intro o; rw [(N.hMatch_coin o).1]
    clear hPow64 hwTime1; have := N.hCallers; have := j.isLt; unfold immCapC; omega
  let S_coin := fun o : Ctx =>
    hMakeS E.CE_coin.AE E.hLiftSupp_coin o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx) =>
    hMakeS (E.AE_adv W_leaf bChal) (E.hLiftSupp_adv W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : Ctx =>
    P.step1AdvSub j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws outInLen (toIn o) inMode paMode
      qF Q_init Q_step Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx) =>
    P.step1AdvSub j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws outInLen
      (toIn o) inMode paMode qF Q_init Q_step Q_fin (S_adv W_leaf bChal o)
  let skel' := skelOfAdvSub (nextCoin E.dfltCtx)
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hPaStep : passAInStepBound paMode ≤ 5400 := by
    cases paMode with
    | unitAIn => simp [passAInStepBound]
    | slotAIn aLen =>
        change aLen ≤ 256 at hPassALe
        clear hPow64 hwTime1; simp [passAInStepBound]; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost1' : P.cost1 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost1_tighten]; exact hRedCap.2
  have hCodeDflt : skel'.codeLen ≤ 2 * D_base + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_coin E.dfltCtx).codeLen = N.skel.codeLen := (N.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen
    have uI := stageUnitLen2_le_desc r_A j hr' R'.initP
    have uH := stageUnitLen2_le_desc r_A j hr' R'.handleP
    have uF := stageUnitLen2_le_desc r_A j hr' R'.finishP
    have hSC := B.codeLen_le hProgB'
    dsimp only [skel', skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_codeLen]
    dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear hPow64 hwTime1 hTBank1 hQFFit hQF64 hQFSm hPassAFits hBufOut hFitTotOut hFitTot2
      hBufOut1 hSlotOut hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS hStepPred S_coin S_adv
      nextCoin nextAdv skel' hCallAdv hCallCoin
    omega
  have hBitsDflt : skel'.instrBitsBound ≤ E.baseSkel.instrBitsBound + (instrAcc + capI) := by
    have h0D := N.hInstr_dflt
    have h0I := N.hInstrBits
    dsimp only [skel', skelOfAdvSub, nextCoin]
    rw [P.step1AdvSub_instrBitsBound]
    clear hPow64 hwTime1 hTBank1 hQFFit hQF64 hQFSm hPassAFits hBufOut hFitTotOut hFitTot2
      hBufOut1 hSlotOut hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS hStepPred S_coin S_adv
      nextCoin nextAdv skel' hCallAdv hCallCoin hCodeDflt
    omega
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
      chainStep1_timeStep_le (j := j) G_geom.hw_hi E.hnRed hSubC hqFLe hInStepLe hPassALe
        hbI hbS hbF hQGI hQGS hQGF hQP hwEx hTBnd htBLe hnInSplit hnOutSplit hnAnsOutSplit
  exact ⟨
    { hd_le := j.isLt
      skel := skel'
      hCallers := by
        dsimp only [skel', skelOfAdvSub, nextCoin]
        rw [P.step1AdvSub_numCallers]
        dsimp only [step1AdvSub]
        rw [(N.hMatch_coin E.dfltCtx).1]
        clear hPow64 hwTime1; have := N.hCallers; omega
      hCodeLen := hCodeDflt
      hInstrBits := hBitsDflt
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_adv W_leaf bChal o)
            (hCallCoin E.dfltCtx) (hCallAdv W_leaf bChal o) (S_coin E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step1_congr
          (subMatchesSkel_step1_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step1AdvSub_aInLen ..
      hAIn_coin := fun _ => P.step1AdvSub_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC : (N.sub_adv W_leaf bChal o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers
        have hT1 := hTimeStep _ (N.sub_adv W_leaf bChal o).timeBudget hC
        change (nextAdv W_leaf bChal o).timeBudget ≤ _
        dsimp only [nextAdv]; rw [P.step1AdvSub_timeBudget]
        dsimp only [step1AdvSub, R', tighten1]
        exact le_trans hT1 (chainTime_add_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o => by
        have hC : (N.sub_coin o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_coin o).1]; exact N.hCallers
        have hT1 := hTimeStep _ (N.sub_coin o).timeBudget hC
        change (nextCoin o).timeBudget ≤ _
        dsimp only [nextCoin]; rw [P.step1AdvSub_timeBudget]
        dsimp only [step1AdvSub, R', tighten1]
        exact le_trans hT1 (chainTime_add_step (N.hTime_coin o))
      hQB_adv := fun W_leaf _ _ bChal o q_sub hSub x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hStep := (step1_isQueryBoundP_restrictAnsAt (E.hSem_adv W_leaf bChal).liftQB
          (S_adv W_leaf bChal o) (N.hQB_adv W_leaf bChal o q_sub hSub) x_out).1
        exact isQueryBoundP_mono_nat hStep (by clear hPow64 hwTime1; omega)
      hQB_coin := fun o q_sub hSub x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hStep := (step1_isQueryBoundP_restrictAnsAt E.hSem_coin.ambSem.liftQB
          (S_coin o) (N.hQB_coin o q_sub hSub) x_out).1
        exact isQueryBoundP_mono_nat hStep (by clear hPow64 hwTime1; omega)
      hAW_adv := fun W_leaf _ _ bChal hLiftW o q_sub wEx_sub hSub x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        have hqMax0 := (chainGuard_fits_and_slack_le (B_exec := 0) E.hWin E.hℓ E.hqInst E.hW
          (Nat.zero_le _)).1 hcMapLe hqFLe E.hnRed
        have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
            guardQWordsMax ℓ qep qInst n :=
          le_trans (Nat.add_le_add_left (Nat.div_le_div_right
            (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) hqMax0
        have hStep := step1_ambPrimWords_restrictAnsAt hLiftW (S_adv W_leaf bChal o)
          hbI hbS hbF hqMax (N.hAW_adv W_leaf bChal hLiftW o q_sub wEx_sub hSub) x_out
        have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (sessionIOBound ℓ qep n + 1) :=
          Nat.mul_le_mul (by clear hPow64 hwTime1; omega)
            (Nat.add_le_add_right E.hnRed 1)
        have hwEx' : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
            64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
          le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
        exact ambPrimWords_mono (by clear hPow64 hwTime1; omega)
          (by
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear hPow64 hwTime1; omega)
          hStep
      hAW_coin := fun hLiftW o q_sub wEx_sub hSub x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        have hqMax0 := (chainGuard_fits_and_slack_le (B_exec := 0) E.hWin E.hℓ E.hqInst E.hW
          (Nat.zero_le _)).1 hcMapLe hqFLe E.hnRed
        have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
            guardQWordsMax ℓ qep qInst n :=
          le_trans (Nat.add_le_add_left (Nat.div_le_div_right
            (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) hqMax0
        have hStep := step1_ambPrimWords_restrictAnsAt hLiftW (S_coin o)
          hbI hbS hbF hqMax (N.hAW_coin hLiftW o q_sub wEx_sub hSub) x_out
        have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (sessionIOBound ℓ qep n + 1) :=
          Nat.mul_le_mul (by clear hPow64 hwTime1; omega)
            (Nat.add_le_add_right E.hnRed 1)
        have hwEx' : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
            64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
          le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
        exact ambPrimWords_mono (by clear hPow64 hwTime1; omega)
          (by
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear hPow64 hwTime1; omega)
          hStep
      hQGame_adv := fun W_leaf _ _ bChal y hy x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := P_args) (E.hSem_adv W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy)
          (N.hEq_adv W_leaf bChal y hy) x_out (hIn4096 (E.f_ctx y) x_out)).2
      hQGame_coin := fun y hy x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := P_args) E.hSem_coin.ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_coin y hy)
          (N.hEq_coin y hy) x_out (hIn4096 (E.f_ctx y) x_out)).2
      hEq_adv := fun W_leaf _ _ bChal y hy x_out => by
        dsimp only [nextAdv]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := P_args) (E.hSem_adv W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy)
          (N.hEq_adv W_leaf bChal y hy) x_out (hIn4096 (E.f_ctx y) x_out)).1
      hEq_coin := fun y hy x_out => by
        dsimp only [nextCoin]
        rw [P.step1AdvSub_comp]
        exact (step1_sim_eqOnAnsAt_runAdv (P := P_args) E.hSem_coin.ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y)) hStepPred
          htI htS htF hQP hSpec.hQOutSem (N.hQGame_coin y hy)
          (N.hEq_coin y hy) x_out (hIn4096 (E.f_ctx y) x_out)).1 }⟩

/-- Shared-fuel 2-stage `ChainNode → ChainNode` combinator via `step2AdvSubShared`
(`d = j.val → j.val + 1`, `c_acc → c_acc + c_map`, `nIOCoeff → nIOCoeff + 2444`,
`quadCoeff → quadCoeff + 5`). -/
private theorem chainStep2
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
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
    (toIn : Ctx → Unit → In)
    (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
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
    (hInFits : StageInFits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) j.val inMode)
    (hInSmall : StageInSmall w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : Ctx) (x_out : Unit) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w
        (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
          (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) (j.val + 1) c →
      unpackWords w c.data.mem
        (upGQSlot w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (j.val + 1)) 0 =
        BitCodec.encode x_out →
      stageInBits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) c.data.mem inMode =
        BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : Unit), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w n_red qF qOut c_map
      (sessPhaseTimeMulti ℓ q qF c_map n_red) P_args.impl R qPredIn qPredOut bPrim)
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red2RelocCap P capB capI R) :
    Nonempty (ChainNode E B G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2444) (quadCoeff + 5) (instrAcc + capI)
      (fun y () =>
        runAdv2 P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y)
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
    stage_timeBank_and_wTime (tBudget := sessPhaseTimeMulti ℓ q qF c_map n_red) E hqFLe hcMapLe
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
      hInFits hInSmall hInSpec hIn4096 (env_initP0_pres E) hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx),
      (N.sub_adv W_leaf bChal o).numCallers + 6 < immCapC := by
    intro _ W_leaf _ _ bChal o
    rw [(N.hMatch_adv W_leaf bChal o).1]
    clear hPow64 hwTime; have := N.hCallers; have := j.isLt; unfold immCapC; omega
  have hCallCoin : ∀ o : Ctx, (N.sub_coin o).numCallers + 6 < immCapC := by
    intro o; rw [(N.hMatch_coin o).1]
    clear hPow64 hwTime; have := N.hCallers; have := j.isLt; unfold immCapC; omega
  let S_coin := fun o : Ctx =>
    hMakeS E.CE_coin.AE E.hLiftSupp_coin o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx) =>
    hMakeS (E.AE_adv W_leaf bChal) (E.hLiftSupp_adv W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : Ctx =>
    P.step2AdvSubShared j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws 0 (toIn o) inMode .unitAIn
      qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : Ctx) =>
    P.step2AdvSubShared j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws 0
      (toIn o) inMode .unitAIn qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_adv W_leaf bChal o)
  let skel' := skelOfAdvSub (nextCoin E.dfltCtx)
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost2' : P.cost2 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost2_tighten]; exact hRedCap.2
  have hCodeDflt : skel'.codeLen ≤ 2 * D_base + 200 + (j.val + 1) * B.codeSlack := by
    have h0Eq : (N.sub_coin E.dfltCtx).codeLen = N.skel.codeLen := (N.hMatch_coin E.dfltCtx).2.2.1
    have h0Le := N.hCodeLen
    have u1 := stageUnitLen2_le_desc r_A j hr' R'.initP
    have u2 := stageUnitLen2_le_desc r_A j hr' R'.handlePreP
    have u3 := stageUnitLen2_le_desc r_A j hr' R'.resumeP
    have u4 := stageUnitLen2_le_desc r_A j hr' R'.handlePostP
    have u5 := stageUnitLen2_le_desc r_A j hr' R'.chDoneP
    have u6 := stageUnitLen2_le_desc r_A j hr' R'.finishP
    have hSC := B.codeLen_le hProgB'
    dsimp only [skel', skelOfAdvSub, nextCoin]
    rw [P.step2AdvSubShared_codeLen]
    dsimp only [step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
    rw [h0Eq, Nat.add_mul, Nat.one_mul]
    clear hPow64 hwTime hTBank hQFFit hQF64 hQFSm hBufOut hFitTotOut hFitTot2 hSlotOut
      hSlotAnsIn hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS S_coin S_adv nextCoin nextAdv
      skel' hCallAdv hCallCoin
    omega
  have hBitsDflt : skel'.instrBitsBound ≤ E.baseSkel.instrBitsBound + (instrAcc + capI) := by
    have h0D := N.hInstr_dflt
    have h0I := N.hInstrBits
    dsimp only [skel', skelOfAdvSub, nextCoin]
    rw [P.step2AdvSubShared_instrBitsBound]
    dsimp only [passAInCodeLen]
    clear hPow64 hwTime hTBank hQFFit hQF64 hQFSm hBufOut hFitTotOut hFitTot2 hSlotOut
      hSlotAnsIn hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS S_coin S_adv nextCoin nextAdv
      skel' hCallAdv hCallCoin hCodeDflt
    omega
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
      chainStep2_timeStep_le (j := j) G_geom.hw_hi E.hnRed hSubC hqFLe hInStepLe
        hbI hbPr hbR hbPo hbC hbF hQGI hQGPr hQGR hQGPo hQGC hQGF hQP hwEx hTBnd
        hnInSplit hnAnsInSplit hnOutSplit hnAnsOutSplit
  exact ⟨
    { hd_le := j.isLt
      skel := skel'
      hCallers := by
        dsimp only [skel', skelOfAdvSub, nextCoin]
        rw [P.step2AdvSubShared_numCallers]
        dsimp only [step2AdvSubShared, step2AdvSubCore]
        rw [(N.hMatch_coin E.dfltCtx).1]
        clear hPow64 hwTime; have := N.hCallers; omega
      hCodeLen := hCodeDflt
      hInstrBits := hBitsDflt
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        P.subMatchesSkel_step2Shared_congr
          (subMatchesSkel_step2Shared_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_adv W_leaf bChal o)
            (hCallCoin E.dfltCtx) (hCallAdv W_leaf bChal o) (S_coin E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        P.subMatchesSkel_step2Shared_congr
          (subMatchesSkel_step2Shared_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
            (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => P.step2AdvSubShared_aInLen ..
      hAIn_coin := fun _ => P.step2AdvSubShared_aInLen ..
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hC : (N.sub_adv W_leaf bChal o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers
        have hT1 := hTimeStep2 _ (N.sub_adv W_leaf bChal o).timeBudget hC
        change (nextAdv W_leaf bChal o).timeBudget ≤ _
        dsimp only [nextAdv]; rw [P.step2AdvSubShared_timeBudget]
        dsimp only [step2AdvSubShared, step2AdvSubCore, R', tighten2]; simp only [↓reduceIte]
        exact le_trans hT1 (chainTime_add_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o => by
        have hC : (N.sub_coin o).numCallers ≤ 1 + 6 * j.val := by
          rw [(N.hMatch_coin o).1]; exact N.hCallers
        have hT1 := hTimeStep2 _ (N.sub_coin o).timeBudget hC
        change (nextCoin o).timeBudget ≤ _
        dsimp only [nextCoin]; rw [P.step2AdvSubShared_timeBudget]
        dsimp only [step2AdvSubShared, step2AdvSubCore, R', tighten2]; simp only [↓reduceIte]
        exact le_trans hT1 (chainTime_add_step (N.hTime_coin o))
      hQB_adv := fun W_leaf _ _ bChal o q_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        have hStep := (step2Shared_isQueryBoundP_restrictAnsAt (E.hSem_adv W_leaf bChal).liftQB
          (S_adv W_leaf bChal o) (N.hQB_adv W_leaf bChal o q_sub hSub) ()).1
        exact isQueryBoundP_mono_nat hStep (by clear hPow64 hwTime; omega)
      hQB_coin := fun o q_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        have hStep := (step2Shared_isQueryBoundP_restrictAnsAt E.hSem_coin.ambSem.liftQB
          (S_coin o) (N.hQB_coin o q_sub hSub) ()).1
        exact isQueryBoundP_mono_nat hStep (by clear hPow64 hwTime; omega)
      hAW_adv := fun W_leaf _ _ bChal hLiftW o q_sub wEx_sub hSub () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        have hqMax0 := (chainGuard_fits_and_slack_le (B_exec := 0) E.hWin E.hℓ E.hqInst E.hW
          (Nat.zero_le _)).1 hcMapLe hqFLe E.hnRed
        have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
            guardQWordsMax ℓ qep qInst n :=
          le_trans (Nat.add_le_add_left (Nat.div_le_div_right
            (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) hqMax0
        have hStep := step2Shared_ambPrimWords_restrictAnsAt hLiftW (S_adv W_leaf bChal o)
          hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_adv W_leaf bChal hLiftW o q_sub wEx_sub hSub) ()
        have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (sessionIOBound ℓ qep n + 1) :=
          Nat.mul_le_mul (by clear hPow64 hwTime; omega)
            (Nat.add_le_add_right E.hnRed 1)
        have hwEx' : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
            64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
          le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
        exact ambPrimWords_mono (by clear hPow64 hwTime; omega)
          (by
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear hPow64 hwTime; omega)
          hStep
      hAW_coin := fun hLiftW o q_sub wEx_sub hSub () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        have hqMax0 := (chainGuard_fits_and_slack_le (B_exec := 0) E.hWin E.hℓ E.hqInst E.hW
          (Nat.zero_le _)).1 hcMapLe hqFLe E.hnRed
        have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
            guardQWordsMax ℓ qep qInst n :=
          le_trans (Nat.add_le_add_left (Nat.div_le_div_right
            (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) hqMax0
        have hStep := step2Shared_ambPrimWords_restrictAnsAt hLiftW (S_coin o)
          hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_coin hLiftW o q_sub wEx_sub hSub) ()
        have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (sessionIOBound ℓ qep n + 1) :=
          Nat.mul_le_mul (by clear hPow64 hwTime; omega)
            (Nat.add_le_add_right E.hnRed 1)
        have hwEx' : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
            64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
          le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
        exact ambPrimWords_mono (by clear hPow64 hwTime; omega)
          (by
            have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by
              ring
            clear hPow64 hwTime; omega)
          hStep
      hQGame_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := P_args) (E.hSem_adv W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy ())
          (N.hEq_adv W_leaf bChal y hy ()) () (hIn4096 (E.f_ctx y) ())).2
      hQGame_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := P_args) E.hSem_coin.ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_coin y hy ())
          (N.hEq_coin y hy ()) () (hIn4096 (E.f_ctx y) ())).2
      hEq_adv := fun W_leaf _ _ bChal y hy () => by
        dsimp only [nextAdv]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := P_args) (E.hSem_adv W_leaf bChal) hNEOut
          (hCallAdv W_leaf bChal (E.f_ctx y)) (S_adv W_leaf bChal (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal y hy ())
          (N.hEq_adv W_leaf bChal y hy ()) () (hIn4096 (E.f_ctx y) ())).1
      hEq_coin := fun y hy () => by
        dsimp only [nextCoin]
        rw [P.step2AdvSubShared_comp]
        exact (step2Shared_sim_eqOnAnsAt_runAdv2 (P := P_args) E.hSem_coin.ambSem hNEOut
          (hCallCoin (E.f_ctx y)) (S_coin (E.f_ctx y))
          htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_coin y hy ())
          (N.hEq_coin y hy ()) () (hIn4096 (E.f_ctx y) ())).1 }⟩

private inductive ChainCloser (D_sess : ℕ)
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (P_out : SessLeafPreds Pt ℓ) where
  | unguarded (lc : UnguardedLeafClosersAt D_sess E P_out)
  | guarded {P_gh : SessLeafPreds Pt ℓ} (gh : GuardedChainHooks E P_gh)
      (lc : GuardedLeafClosersAt D_sess E gh P_out)

private def ChainCloser.OracleCert {D_sess : ℕ}
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}
    (CL : ChainCloser D_sess E P_out)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (q_chal_max : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool) : Prop :=
  match CL with
  | .unguarded _ =>
      OracleLeafWitness S₀ bS₀ W_leaf bChal ambImpl oa_ext E.f_ctx (E.prolAdvComp W_leaf) w
        (sessionTimeH ℓ qep qInst T_base n)
        (sessionDescH D_sess D_base)
        q_chal_max (c_base + sessionPrimCap ℓ qep qInst) D_sem
        (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack
  | .guarded gh _ =>
      GuardedOracleLeafWitness S₀ bS₀ gh.bS₀_head W_leaf bChal ambImpl oa_ext E.f_ctx
        (E.prolAdvComp W_leaf) w
        (sessionTimeH ℓ qep qInst T_base n)
        (sessionDescH D_sess D_base)
        q_chal_max (c_base + sessionPrimCap ℓ qep qInst) D_sem

private def ChainCloser.CoinCert {D_sess : ℕ}
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}
    (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  match CL with
  | .unguarded _ =>
      CoinLeafWitness S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp w
        (sessionTimeH ℓ qep qInst T_base n)
        (sessionDescH D_sess D_base)
        (c_base + sessionPrimCap ℓ qep qInst) D_sem
        (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack
  | .guarded gh _ =>
      GuardedCoinLeafWitness S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp w
        (sessionTimeH ℓ qep qInst T_base n)
        (sessionDescH D_sess D_base)
        (c_base + sessionPrimCap ℓ qep qInst) D_sem

/-- Top-level oracle-leaf closer (`ChainNode → CL.OracleCert`) via `closeAdvSub` or `guardCloseAdvSub`
+ `eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP`. -/
private theorem chainCloseAdv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (CL : ChainCloser B.D_sess E P_out)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : Y → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : ChainNode E B W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff quadCoeff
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
    (hInstrLe : instrAcc ≤ B.maxInstr) :
    CL.OracleCert W_leaf bChal q_chal_max (fun y => A_sem y ()) := by
  let nIO := sessionIOBound ℓ qep n
  let slotWords := sessionChainSlotWords w ℓ q nIO
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotQA1, hFitQA2, hBufQA2⟩ := hBuf (n_W + nAns_W) hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords :=
    le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _⟩ := hBuf nAns_W (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.add_le_add_left (by decide : 1 ≤ 2) _))
      (le_trans (Nat.le_add_left _ 1) hBufQA2)
  have hFitQA : Fits w (n_W + nAns_W + 1) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_of_lt hFitQA2)
  have hCallerLe64 : N.skel.numCallers ≤ 64 := by
    clear hPow64 hPow192; have := N.hCallers; have := N.hd_le; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prolAdv W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64 chainExtraTime c_acc
  obtain ⟨hProlCB, hProlNC, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProlAdv_bounds W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64 chainExtraTime c_acc
  have hProlCompEq := E.hProlAdv_comp W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64
    chainExtraTime c_acc
  have hcAccCap : c_acc ≤ sessionPrimCap ℓ qep qInst := by
    clear hPow64 hPow192; unfold sessionPrimCap; omega
  have hFitQPrim : Fits w (c_exec + c_acc) := by
    have h := E.hFitsCExec; unfold Fits at h ⊢; clear hPow64 hPow192; omega
  have hFitQChal : Fits w q_chal := by
    have hq2 : q_chal ≤ 2 * (q + 3) := by
      rcases hWCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
      · exact h1
    exact lt_of_lt_of_le (q_lt_pow64_and_immCapC E.hq32 hq2).1 hPow64
  have hCallersFit : N.skel.numCallers + prol.numCallers + 1 < 2 ^ 64 := by
    dsimp only [prol]; clear hPow64 hPow192; omega
  have hProgLenSmall : 1100 + 2 * (N.skel.numCallers + prol.numCallers) +
      prol.codeLen + N.skel.codeLen < immCapC := by
    have hDB : D_base < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen; have hd8 := N.hd_le
    have hd58 : d * B.codeSlack ≤ 8 * B.codeSlack := Nat.mul_le_mul_right _ hd8
    have hNum : 8 * B.codeSlack + 4 * 2 ^ 192 + 50000 < immCapC := B.hCodeImm
    dsimp only [prol]
    clear hPow64 hPow192
    omega
  have hProlNoChal := E.hProlAdv_noChal W_leaf bChal
  have hQB0 := E.hProlAdv_qb W_leaf bChal
    (fun o => (N.sub_adv W_leaf bChal o).comp ()) c_acc
    (fun o q_sub hSub =>
      isQueryBoundP_mono_pred (N.hQB_adv W_leaf bChal o q_sub hSub ())
        (by rintro (_ | (_ | _)) h <;> simp [liftPred, clsPredTwoSum] at h ⊢) le_rfl)
  rw [← hProlCompEq] at hProlNoChal hQB0
  have hSubTime : ∀ o, (N.sub_adv W_leaf bChal o).timeBudget ≤ prol.subTime o :=
    fun o => le_trans (N.hTime_adv W_leaf bChal o)
      (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le) (hProlSubT o))
  have hT_le :
      (8 + prol.totalBudget +
        (q_chal * topChalStepCost w (N.skel.numCallers + prol.numCallers) n_W nAns_W + 10)) +
      sessGuardTimeSlack ℓ qep qInst n ≤
      sessionTimeH ℓ qep qInst T_base n := by
    unfold sessGuardTimeSlack
    exact chainCloseAdv_time_le G_geom.hw_lo E.hℓ E.hqInst N.hd_le N.hCallers hProlNC
      hcAccLe hnIOLe hqdLe hWCase hProlTotB
  have hD_le :
      (natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
        500 * (515 + 2 * (N.skel.numCallers + prol.numCallers)) + 800) +
      sessGuardDescSlack ≤
      sessionDescH B.D_sess D_base := by
    have hIB := N.hInstrBits
    have hNum : 150000 + instrAcc + 500 * (515 + 2 * 65) + 800 + sessGuardDescSlack ≤
        B.D_sess := B.closeAdv_l2_le hInstrLe
    dsimp only [prol] at hProlNC hProlIB ⊢
    unfold sessionDescH
    clear hPow64 hPow192 hSlotQA1 hFitQA2 hBufQA2 hSlotQA hSlotAns hBufQA hFitQA
      hFitQPrim hFitQChal hCallersFit hProgLenSmall hProlNoChal hQB0 hSubTime
      hProlCompEq hBuf G_geom hT_le CL
    omega
  have hQ_le : c_exec + c_acc ≤ c_base + sessionPrimCap ℓ qep qInst :=
    Nat.add_le_add E.hc_exec_le hcAccCap
  have hLeafSem : ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv ambImpl W_leaf)
          (capInrChal q_chal ((N.sub_adv W_leaf bChal (E.f_ctx y)).comp ())))
        (A_sem y ()) :=
    fun y hy =>
      (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP ambImpl
        (N.hQGame_adv W_leaf bChal y hy ())).trans (N.hEq_adv W_leaf bChal y hy ())
  cases CL with
  | unguarded _ =>
      obtain ⟨g, hQChal, hQPrim, hTgt, hEqG⟩ :=
        closeAdvSub (E.AE_adv W_leaf bChal) (E.hSimAmbEq_adv W_leaf bChal) G_geom N.hd_le hLawW
          (shortAnsNonemptyAt_sum E.hNES₀ hNEW) hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
          prol N.skel (N.sub_adv W_leaf bChal) hProlCB (N.hMatch_adv W_leaf bChal)
          (N.hAIn_adv W_leaf bChal) hSubTime
          (c_exec + c_acc) q_chal hFitQPrim hFitQChal hCallersFit
          (by clear hPow64 hPow192; omega) hProlNoChal hQB0
      rw [hProlCompEq] at hEqG
      exact ⟨fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()),
        g, _, _, q_chal, c_exec + c_acc,
        hqChalMax, hT_le, hQ_le, hD_le, hQChal, hQPrim, hTgt, hEqG, hLeafSem⟩
  | guarded gh _ =>
      obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
        chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW gh.hBExecLe
      have hwExChain : 64 * c_acc + 4 * d * ((q + 3) * (nIO + 1)) ≤
          192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (nIO + 1)) :=
        Nat.add_le_add
          (calc 64 * c_acc ≤ 64 * (3 * sessionCostSum ℓ qep qInst) :=
                  Nat.mul_le_mul_left 64 hcAccLe
            _ = 192 * sessionCostSum ℓ qep qInst := by ring)
          (calc 4 * d * ((q + 3) * (nIO + 1))
              ≤ (4 * 8) * ((qInst + 3) * (nIO + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 N.hd_le)
                  (Nat.mul_le_mul_right _ (Nat.add_le_add_right E.hqInst 3))
            _ = 32 * ((qInst + 3) * (nIO + 1)) := by ring)
      have hGuardB := gh.hProlAdv_guardB W_leaf bChal
        (fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))
        hcAccLe hwExChain
        (fun o q_sub wEx_sub hSub =>
          ambPrimWords_capInrChal q_chal _
            (N.hAW_adv W_leaf bChal (gh.hLiftW_adv W_leaf bChal) o q_sub wEx_sub hSub ()))
      rw [← hProlCompEq] at hGuardB
      obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
        guardCloseAdvSub gh.kindAdv (gh.hSpecAdv W_leaf bChal) gh.hPtEq gh.hkPt
          (E.AE_adv W_leaf bChal) (E.hSimAmbEq_adv W_leaf bChal) G_geom N.hd_le hLawW
          (shortAnsNonemptyAt_sum E.hNES₀ hNEW) (shortAnsNonemptyAt_sum gh.hNE_head hNEW)
          hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
          prol N.skel (N.sub_adv W_leaf bChal) hProlCB (N.hMatch_adv W_leaf bChal)
          (N.hAIn_adv W_leaf bChal) hSubTime
          (c_exec + c_acc) q_chal hFitQPrim hFitQChal hCallersFit gh.hrA hEllFit
          hProgLenSmall hAbortFit hProlNoChal hQB0 hGuardB
      rw [hProlCompEq] at hEqG
      have hT_le' :
          8 + prol.totalBudget +
            (q_chal * topChalStepCost w (N.skel.numCallers + prol.numCallers) n_W nAns_W + 10) +
            guardChainB0 ℓ qep qInst n gh.B_exec +
            abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
          sessionTimeH ℓ qep qInst T_base n := by
        refine le_trans ?_ hT_le
        unfold sessGuardTimeSlack
        rw [Nat.add_assoc (8 + _ + _)]
        exact Nat.add_le_add_left hSlackLe _
      have hD_le' :
          natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
            500 * (515 + 2 * (N.skel.numCallers + prol.numCallers)) + 800 + 1050000 ≤
          sessionDescH B.D_sess D_base :=
        le_trans (Nat.add_le_add_left (by unfold sessGuardDescSlack; decide) _) hD_le
      exact ⟨fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()),
        g', _, _, q_chal, c_exec + c_acc,
        hqChalMax, hT_le', hQ_le, hD_le', hQChal, hQPrim, hTgt, hEqG, hLeafSem⟩

/-- Top-level 1-stage PRG distinguisher closer (`ChainNodeHonest → CL.CoinCert`) via `closeCoin1`
or `guardCloseCoin1`. -/
private theorem chainCloseCoin1
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (CL : ChainCloser B.D_sess E P_out)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer}
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNodeHonest E B G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 36)
    (hInFits : StageInFits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) j.val inMode)
    (hInSmall : StageInSmall w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w
        (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
          (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) j.val c →
      unpackWords w c.data.mem
        (topSlot28 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))) 512 =
        BitCodec.encode rc →
      stageInBits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) c.data.mem inMode =
        BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimeStd ℓ q qF c_map n_red) R qPredIn ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B)
    (hCapB : red1Bits R ≤ capB)
    (hCoinI : relocTransducer1BitsCoinTight R ≤ capCoinI + 1518)
    (hCloseD : 150000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤
      B.D_sess) :
    CL.CoinCert
      (fun y rc =>
        runCoin P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y)
          (toIn (E.f_ctx y) rc)) := by
  let nIO := sessionIOBound ℓ qep n
  let slotWords := sessionChainSlotWords w ℓ q nIO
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
    stage_timeBank_and_wTime (tBudget := sessPhaseTimeStd ℓ q qF c_map n_red) E hqFLe hcMapLe
      (by
        unfold sessPhaseTimeStd
        exact Nat.add_le_add
          (Nat.add_le_add
            (le_rfl)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2048))))
          (by decide : 1024 ≤ 2048))
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := r_A)
      (initP0 := ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core)
      E.CE_coin E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hInFits hInSmall hInSpec hIn4096
      (env_initP0_pres E) hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe64 : N.skel.numCallers ≤ 64 := by
    clear hPow64 hPow192 hwTime1; have := N.hCallers; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prolCoin (j.val + 1) j.isLt N.skel.numCallers hCallerLe64
    chainExtraTime (c_acc + c_map)
  obtain ⟨hProlCB, hProlNC, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProlCoin_bounds (j.val + 1) j.isLt N.skel.numCallers hCallerLe64
      chainExtraTime (c_acc + c_map)
  have hTotCap : c_acc + c_map ≤ sessionPrimCap ℓ qep qInst := by
    clear hPow64 hPow192 hwTime1; unfold sessionPrimCap; omega
  have hFitQPrim : Fits w (c_exec + (c_acc + c_map)) := by
    have h := E.hFitsCExec; unfold Fits at h ⊢; clear hPow64 hPow192 hwTime1; omega
  have hCallersFit : N.skel.numCallers + prol.numCallers + 3 < 2 ^ 64 := by
    dsimp only [prol]; clear hPow64 hPow192 hwTime1; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hCapB.trans hCapBLe
  have hCoinI' : relocTransducer1BitsCoinTight R' ≤ capCoinI + 1518 := hCoinI
  have hProgLenSmall : 1100 + 2 * (N.skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + N.skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr' R'.initP + stageUnitLen r_A j hr' R'.handleP +
      stageUnitLen r_A j hr' R'.finishP < immCapC := by
    have hDB : D_base < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen; have hj8 := j.isLt
    have uI := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.initP
    have uH := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handleP
    have uF := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.finishP
    have hd58 : j.val * B.codeSlack ≤ 7 * B.codeSlack :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj8)
    have hNum : 7 * B.codeSlack + 5 * B.tierL_B + 4 * 2 ^ 192 + 50000 < immCapC := B.hCodeImmCoin
    dsimp only [prol]
    clear hPow64 hPow192 hwTime1 hTBank1 hQFFit hQF64 hQFSm hFitIn hFitIn2 hSlotIn
      hBuf G_geom S_c1 hStepPred CL
    omega
  have hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF))
        (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + (c_acc + c_map)) := by
    intro rc
    have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
      hCallerLe64 chainExtraTime (c_acc + c_map) rc
    rw [hComp]
    exact E.hProlCoin_qb rc
      (fun o => ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
        (toIn o rc) qF)
      (c_acc + c_map)
      (fun o q_sub hSub => by
        have hC := coin1_isQueryBoundP_restrictAnsAt E.hSem_coin.liftQB S_c1 o
          (N.hQB_coin o q_sub hSub ()) rc
        exact isQueryBoundP_mono_pred hC
          (by rintro (_ | _) h <;> simp [liftPred, clsPredOne] at h ⊢)
          (by clear hPow64 hPow192 hwTime1; omega))
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o :=
    fun o => le_trans (N.hTime_coin o)
      (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le) (hProlSubT o))
  have hT_le :
      let cBase := N.skel.numCallers + prol.numCallers
      (8 + prol.totalBudget +
        (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
          coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35)) +
      sessGuardTimeSlack ℓ qep qInst n ≤
      sessionTimeH ℓ qep qInst T_base n := by
    intro cBase
    have hCBLe : cBase ≤ 50 := by
      dsimp only [cBase, prol] at hProlNC ⊢
      clear hPow64 hPow192 hwTime1; have := N.hCallers; have := j.isLt; omega
    dsimp only [R', tighten1]; unfold sessGuardTimeSlack
    exact chainCloseCoin1_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst E.hnRed hCBLe hqFLe
      hInStepLe hbI hbS hbF hQP hwEx hTBnd hnInSplit hcAccLe hnIOLe hqdLe hProlTotB
  have hD_le :
      (natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
        relocTransducer1BitsCoinTight R' +
        500 * stageInCodeLen w inMode + 500 * (527 + 2 * (N.skel.numCallers + prol.numCallers)) +
        500) + sessGuardDescSlack ≤
      sessionDescH B.D_sess D_base := by
    have hIB := N.hInstrBits
    dsimp only [prol] at hProlNC hProlIB ⊢
    unfold sessionDescH sessGuardDescSlack
    clear hPow64 hPow192 hwTime1 hTBank1 hQFFit hQF64 hQFSm hFitIn hFitIn2 hSlotIn
      hBuf G_geom S_c1 hStepPred hQBPrim hFitQPrim hCallersFit hProgLenSmall
      hT_le hSubTime CL
    omega
  have hQ_le : c_exec + (c_acc + c_map) ≤ c_base + sessionPrimCap ℓ qep qInst :=
    Nat.add_le_add E.hc_exec_le hTotCap
  have hLeafSem : ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl)
        (ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin (E.f_ctx y)).comp
          (toIn (E.f_ctx y) rc) qF) =
      runCoin P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y) (toIn (E.f_ctx y) rc) :=
    fun y hy rc =>
      coin1_sim_eq_runCoin (P := P_args) E.hSem_coin S_c1 hStepPred htI htS htF hQP
        (E.f_ctx y) (N.hEq_coin y hy ()) rc
  cases CL with
  | unguarded _ =>
      obtain ⟨g, hQPrim, hTgt, hEqG⟩ :=
        closeCoin1Tight E.CE_coin j G_geom E.hNES₀ prol N.skel N.sub_coin hProlCB N.hMatch_coin
          N.hAIn_coin hSubTime R' hr' ws toIn inMode qF
          Q_init Q_step Q_fin S_c1 (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit
          (by clear hPow64 hPow192 hwTime1; omega) hQBPrim
      exact ⟨fun o rc => ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
          (toIn o rc) qF,
        g, _, _, c_exec + (c_acc + c_map), hT_le, hQ_le, hD_le, hQPrim, hTgt,
        fun rc hrc => by
          have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
            hCallerLe64 chainExtraTime (c_acc + c_map) rc
          rw [← hComp]
          exact hEqG rc hrc,
        hLeafSem⟩
  | guarded gh _ =>
      obtain ⟨hKqFit, hEllFit, hAbortFit, hSlackLe⟩ :=
        chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW gh.hBExecLe
      have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
          guardQWordsMax ℓ qep qInst n :=
        le_trans (Nat.add_le_add_left (Nat.div_le_div_right
          (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) (hKqFit hcMapLe hqFLe E.hnRed)
      have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
        Nat.mul_le_mul (by clear hPow64 hPow192 hwTime1; omega) (Nat.add_le_add_right E.hnRed 1)
      have hwExStep : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
        le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
      have hwExChain : 64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1)) ≤
          192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (nIO + 1)) :=
        Nat.add_le_add
          (calc 64 * (c_acc + c_map) ≤ 64 * (3 * sessionCostSum ℓ qep qInst) :=
                  Nat.mul_le_mul_left 64 hcAccLe
            _ = 192 * sessionCostSum ℓ qep qInst := by ring)
          (calc 4 * (j.val + 1) * ((q + 3) * (nIO + 1))
              ≤ (4 * 8) * ((qInst + 3) * (nIO + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 j.isLt)
                  (Nat.mul_le_mul_right _ (Nat.add_le_add_right E.hqInst 3))
            _ = 32 * ((qInst + 3) * (nIO + 1)) := by ring)
      have hGuardB : ∀ rc : BitVec 256 × BitVec 256,
          (BitCodec.encode rc).length ≤ sessionWireMin →
          CompGuardBudget (clsPredOne 0) gh.isScannedCoin (guardQLenMax w ℓ qep qInst n) w
            (simulateQ (restrictAnsAt (spec := S₀) bS₀)
              (prol.comp rc >>= fun o =>
                ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
                  (toIn o rc) qF))
            (guardChainB0 ℓ qep qInst n gh.B_exec) := by
        intro rc hrc
        have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
          hCallerLe64 chainExtraTime (c_acc + c_map) rc
        rw [hComp]
        exact gh.hProlCoin_guardB rc hrc
          (fun o => ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
            (toIn o rc) qF)
          hcAccLe hwExChain
          (fun o q_sub wEx_sub hSub => by
            have hC := coin1_ambPrimWords_restrictAnsAt gh.hLiftW_topCoin S_c1
              hbI hbS hbF hqMax o (N.hAW_coin gh.hLiftW_coin o q_sub wEx_sub hSub ()) rc
            exact ambPrimWords_mono (by clear hPow64 hPow192 hwTime1; omega)
              (by
                dsimp only [nIO] at hwExStep ⊢
                have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                    (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                    64 * (c_acc + c_map) +
                      4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by ring
                clear hPow64 hPow192 hwTime1; omega)
              hC)
      obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
        guardCloseCoin1Tight gh.kindCoin gh.hSpecCoin gh.hPtEq gh.hkPt E.CE_coin j G_geom
          E.hNES₀ gh.hNE_head prol N.skel N.sub_coin hProlCB N.hMatch_coin N.hAIn_coin hSubTime
          R' hr' ws toIn inMode qF Q_init Q_step Q_fin S_c1 (c_exec + (c_acc + c_map))
          hFitQPrim hCallersFit gh.hrA hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
      have hT_le' :
          let cBase := N.skel.numCallers + prol.numCallers
          8 + prol.totalBudget +
            (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
              qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
              coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35) +
            guardChainB0 ℓ qep qInst n gh.B_exec +
            abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
          sessionTimeH ℓ qep qInst T_base n := by
        intro cBase
        refine le_trans ?_ hT_le
        unfold sessGuardTimeSlack
        rw [Nat.add_assoc (8 + _ + _)]
        exact Nat.add_le_add_left hSlackLe _
      have hD_le' :
          natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
            relocTransducer1BitsCoinTight R' +
            500 * stageInCodeLen w inMode +
            500 * (527 + 2 * (N.skel.numCallers + prol.numCallers)) +
            500 + 1050000 ≤
          sessionDescH B.D_sess D_base :=
        le_trans (Nat.add_le_add_left (by unfold sessGuardDescSlack; decide) _) hD_le
      exact ⟨fun o rc => ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
          (toIn o rc) qF,
        g', _, _, c_exec + (c_acc + c_map), hT_le', hQ_le, hD_le', hQPrim, hTgt,
        fun rc hrc => by
          have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
            hCallerLe64 chainExtraTime (c_acc + c_map) rc
          rw [← hComp]
          exact hEqG rc hrc,
        hLeafSem⟩

/-- Top-level 2-stage PRG distinguisher closer (`ChainNode → CL.CoinCert`) via `closeCoin2`
or `guardCloseCoin2`. -/
private theorem chainCloseCoin2
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (CL : ChainCloser B.D_sess E P_out)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : TwoStageRAMTransducer}
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc
      A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 60)
    (hInFits : StageInFits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) j.val inMode)
    (hInSmall : StageInSmall w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w
        (ctxExtendedInitP0 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
          (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core o) j.val c →
      unpackWords w c.data.mem
        (topSlot28 w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))) 512 =
        BitCodec.encode rc →
      stageInBits w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) c.data.mem inMode =
        BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map n_red) R qPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B)
    (hRedCap : Red2CoinCap capB capCoinI R)
    (hInstrLe : instrAcc ≤ B.fsDepth4Max + B.tierXS_I)
    (hCapC : capCoinI ≤ B.coin2_S_I) :
    CL.CoinCert
      (fun y rc =>
        runCoin2 P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y)
          (toIn (E.f_ctx y) rc)) := by
  let nIO := sessionIOBound ℓ qep n
  let slotWords := sessionChainSlotWords w ℓ q nIO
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
    stage_timeBank_and_wTime (tBudget := sessPhaseTimePrg2 ℓ q qF c_map n_red) E hqFLe hcMapLe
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
    sessCoin2Spec_to_coin2Spec (r_A := r_A)
      (initP0 := ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode (E.ctxOf o')) E.initP0_core)
      E.CE_coin E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hAnsInLe hSlotAnsIn hFitAnsIn1
      hInFits hInSmall hInSpec hIn4096 (env_initP0_pres E) hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe64 : N.skel.numCallers ≤ 64 := by
    clear hPow64 hPow192 hwTime; have := N.hCallers; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prolCoin (j.val + 1) j.isLt N.skel.numCallers hCallerLe64
    chainExtraTime (c_acc + c_map)
  obtain ⟨hProlCB, hProlNC, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProlCoin_bounds (j.val + 1) j.isLt N.skel.numCallers hCallerLe64
      chainExtraTime (c_acc + c_map)
  have hTotCap : c_acc + c_map ≤ sessionPrimCap ℓ qep qInst := by
    clear hPow64 hPow192 hwTime; unfold sessionPrimCap; omega
  have hFitQPrim : Fits w (c_exec + (c_acc + c_map)) := by
    have h := E.hFitsCExec; unfold Fits at h ⊢; clear hPow64 hPow192 hwTime; omega
  have hCallersFit : N.skel.numCallers + prol.numCallers + 6 < 2 ^ 64 := by
    dsimp only [prol]; clear hPow64 hPow192 hwTime; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCoinI' : (ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
      10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
        R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) ≤ capCoinI := hRedCap.2
  have hProgLenSmall : 1200 + 2 * (N.skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + N.skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr' R'.initP + stageUnitLen r_A j hr' R'.handlePreP +
      stageUnitLen r_A j hr' R'.resumeP + stageUnitLen r_A j hr' R'.handlePostP +
      stageUnitLen r_A j hr' R'.chDoneP + stageUnitLen r_A j hr' R'.finishP < immCapC := by
    have hDB : D_base < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen; have hj8 := j.isLt
    have u1 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.initP
    have u2 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handlePreP
    have u3 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.resumeP
    have u4 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handlePostP
    have u5 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.chDoneP
    have u6 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.finishP
    have hd58 : j.val * B.codeSlack ≤ 7 * B.codeSlack :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj8)
    have hNum : 7 * B.codeSlack + 5 * B.tierL_B + 4 * 2 ^ 192 + 50000 < immCapC := B.hCodeImmCoin
    dsimp only [prol]
    clear hPow64 hPow192 hwTime hTBank hQFFit hQF64 hQFSm hFitAnsIn1 hFitAnsIn2 hSlotAnsIn
      hFitIn hFitIn2 hSlotIn hBuf G_geom S_c2 CL
    omega
  have hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
              (toIn o rc) qF qF))
        (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + (c_acc + c_map)) := by
    intro rc
    have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
      hCallerLe64 chainExtraTime (c_acc + c_map) rc
    rw [hComp]
    exact E.hProlCoin_qb rc
      (fun o => ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
        (toIn o rc) qF qF)
      (c_acc + c_map)
      (fun o q_sub hSub => by
        have hC := coin2_isQueryBoundP_restrictAnsAt E.hSem_coin.liftQB S_c2 o
          (N.hQB_coin o q_sub hSub ()) rc
        exact isQueryBoundP_mono_pred hC
          (by rintro (_ | _) h <;> simp [liftPred, clsPredOne] at h ⊢)
          (by clear hPow64 hPow192 hwTime; omega))
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o :=
    fun o => le_trans (N.hTime_coin o)
      (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le) (hProlSubT o))
  have hT_le :
      let cBase := N.skel.numCallers + prol.numCallers
      (8 + prol.totalBudget +
        (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
          (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
          25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
          coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20)) +
      sessGuardTimeSlack ℓ qep qInst n ≤
      sessionTimeH ℓ qep qInst T_base n := by
    intro cBase
    have hCBLe : cBase ≤ 50 := by
      dsimp only [cBase, prol] at hProlNC ⊢
      clear hPow64 hPow192 hwTime; have := N.hCallers; have := j.isLt; omega
    dsimp only [R', tighten2]; unfold sessGuardTimeSlack
    exact chainCloseCoin2_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst E.hnRed hCBLe hqFLe
      hInStepLe hbI hbPr hbR hbPo hbC hbF hQP hwEx hTBnd hnInSplit hnAnsInSplit
      hcAccLe hnIOLe hqdLe hProlTotB
  have hD_le :
      (natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
        (ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
          ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
        10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
          R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) +
        500 * stageInCodeLen w inMode + 500 * (615 + 2 * (N.skel.numCallers + prol.numCallers)) +
        60000) + sessGuardDescSlack ≤
      sessionDescH B.D_sess D_base := by
    have hIB := N.hInstrBits
    have hNum : 150000 + instrAcc + capCoinI + 500 * 60 + 500 * (615 + 2 * 65) + 60000 +
        sessGuardDescSlack ≤ B.D_sess := B.closeCoin2_l2_le hInstrLe hCapC
    dsimp only [prol] at hProlNC hProlIB ⊢
    unfold sessionDescH
    clear hPow64 hPow192 hwTime hTBank hQFFit hQF64 hQFSm hFitAnsIn1 hFitAnsIn2 hSlotAnsIn
      hFitIn hFitIn2 hSlotIn hBuf G_geom S_c2 hQBPrim hFitQPrim hCallersFit
      hProgLenSmall hT_le hSubTime CL
    omega
  have hQ_le : c_exec + (c_acc + c_map) ≤ c_base + sessionPrimCap ℓ qep qInst :=
    Nat.add_le_add E.hc_exec_le hTotCap
  have hLeafSem : ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl)
        (ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin (E.f_ctx y)).comp
          (toIn (E.f_ctx y) rc) qF qF) =
      runCoin2 P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y) (toIn (E.f_ctx y) rc) :=
    fun y hy rc =>
      coin2_sim_eq_runCoin2 (P := P_args) E.hSem_coin S_c2 htI htPr htR htPo htC htF hQP
        (E.f_ctx y) (N.hEq_coin y hy ()) rc
  cases CL with
  | unguarded _ =>
      obtain ⟨g, hQPrim, hTgt, hEqG⟩ :=
        closeCoin2 E.CE_coin j G_geom E.hNES₀ prol N.skel N.sub_coin hProlCB N.hMatch_coin
          N.hAIn_coin hSubTime R' hr' ws toIn inMode qF qF
          Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2 (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit
          (by clear hPow64 hPow192 hwTime; omega) hQBPrim
      exact ⟨fun o rc => ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
          (toIn o rc) qF qF,
        g, _, _, c_exec + (c_acc + c_map), hT_le, hQ_le, hD_le, hQPrim, hTgt,
        fun rc hrc => by
          have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
            hCallerLe64 chainExtraTime (c_acc + c_map) rc
          rw [← hComp]
          exact hEqG rc hrc,
        hLeafSem⟩
  | guarded gh _ =>
      obtain ⟨hKqFit, hEllFit, hAbortFit, hSlackLe⟩ :=
        chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW gh.hBExecLe
      have hqMax : 258 + (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤
          guardQWordsMax ℓ qep qInst n :=
        le_trans (Nat.add_le_add_left (Nat.div_le_div_right
          (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) (hKqFit hcMapLe hqFLe E.hnRed)
      have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
        Nat.mul_le_mul (by clear hPow64 hPow192 hwTime; omega) (Nat.add_le_add_right E.hnRed 1)
      have hwExStep : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * ((q + 3) * (nIO + 1)) :=
        le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
      have hwExChain : 64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1)) ≤
          192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (nIO + 1)) :=
        Nat.add_le_add
          (calc 64 * (c_acc + c_map) ≤ 64 * (3 * sessionCostSum ℓ qep qInst) :=
                  Nat.mul_le_mul_left 64 hcAccLe
            _ = 192 * sessionCostSum ℓ qep qInst := by ring)
          (calc 4 * (j.val + 1) * ((q + 3) * (nIO + 1))
              ≤ (4 * 8) * ((qInst + 3) * (nIO + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 j.isLt)
                  (Nat.mul_le_mul_right _ (Nat.add_le_add_right E.hqInst 3))
            _ = 32 * ((qInst + 3) * (nIO + 1)) := by ring)
      have hGuardB : ∀ rc : BitVec 256 × BitVec 256,
          (BitCodec.encode rc).length ≤ sessionWireMin →
          CompGuardBudget (clsPredOne 0) gh.isScannedCoin (guardQLenMax w ℓ qep qInst n) w
            (simulateQ (restrictAnsAt (spec := S₀) bS₀)
              (prol.comp rc >>= fun o =>
                ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
                  (toIn o rc) qF qF))
            (guardChainB0 ℓ qep qInst n gh.B_exec) := by
        intro rc hrc
        have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
          hCallerLe64 chainExtraTime (c_acc + c_map) rc
        rw [hComp]
        exact gh.hProlCoin_guardB rc hrc
          (fun o => ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
            (toIn o rc) qF qF)
          hcAccLe hwExChain
          (fun o q_sub wEx_sub hSub => by
            have hC := coin2_ambPrimWords_restrictAnsAt gh.hLiftW_topCoin S_c2
              hbI hbPr hbR hbPo hbC hbF hqMax o (N.hAW_coin gh.hLiftW_coin o q_sub wEx_sub hSub ()) rc
            exact ambPrimWords_mono (by clear hPow64 hPow192 hwTime; omega)
              (by
                dsimp only [nIO] at hwExStep ⊢
                have hAdd : 64 * c_acc + 4 * j.val * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
                    (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
                    64 * (c_acc + c_map) +
                      4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by ring
                clear hPow64 hPow192 hwTime; omega)
              hC)
      obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
        guardCloseCoin2 gh.kindCoin gh.hSpecCoin gh.hPtEq gh.hkPt E.CE_coin j G_geom
          E.hNES₀ gh.hNE_head prol N.skel N.sub_coin hProlCB N.hMatch_coin N.hAIn_coin hSubTime
          R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2
          (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit gh.hrA hEllFit hProgLenSmall hAbortFit
          hQBPrim hGuardB
      have hT_le' :
          let cBase := N.skel.numCallers + prol.numCallers
          8 + prol.totalBudget +
            (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
              qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
              (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
              qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
              25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
              coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20) +
            guardChainB0 ℓ qep qInst n gh.B_exec +
            abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
          sessionTimeH ℓ qep qInst T_base n := by
        intro cBase
        refine le_trans ?_ hT_le
        unfold sessGuardTimeSlack
        rw [Nat.add_assoc (8 + _ + _)]
        exact Nat.add_le_add_left hSlackLe _
      have hD_le' :
          natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
            (ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
              ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
            10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
              R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) +
            500 * stageInCodeLen w inMode +
            500 * (615 + 2 * (N.skel.numCallers + prol.numCallers)) +
            60000 + 1050000 ≤
          sessionDescH B.D_sess D_base :=
        le_trans (Nat.add_le_add_left (by unfold sessGuardDescSlack; decide) _) hD_le
      exact ⟨fun o rc => ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp
          (toIn o rc) qF qF,
        g', _, _, c_exec + (c_acc + c_map), hT_le', hQ_le, hD_le', hQPrim, hTgt,
        fun rc hrc => by
          have hComp := E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers
            hCallerLe64 chainExtraTime (c_acc + c_map) rc
          rw [← hComp]
          exact hEqG rc hrc,
        hLeafSem⟩


private theorem oracleLeafWitness_congr {ι₀ ιW Y Ctx : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {bS₀ : S₀.Domain → ℕ}
    {W_leaf : OracleSpec.{0, 0} ιW} {bChal : W_leaf.Domain → ℕ}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ambImpl : QueryImpl S₀ ProbComp}
    {oa_ext : ProbComp Y} {f_ctx : Y → Ctx}
    {prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx}
    {w T_H D_H q_chal_max c_H T_slack D_slack : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hWit : OracleLeafWitness S₀ bS₀ W_leaf bChal ambImpl oa_ext f_ctx prolComp
      w T_H D_H q_chal_max c_H D₁ T_slack D_slack)
    (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    OracleLeafWitness S₀ bS₀ W_leaf bChal ambImpl oa_ext f_ctx prolComp
      w T_H D_H q_chal_max c_H D₂ T_slack D_slack := by
  obtain ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG, hLeaf⟩ := hWit
  exact ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG,
    fun y hy => by rw [← hEq y hy]; exact hLeaf y hy⟩

private theorem coinLeafWitness_congr {ι₀ Y Ctx : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {bS₀ : S₀.Domain → ℕ}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {ambImpl : QueryImpl S₀ ProbComp}
    {oa_ext : ProbComp Y} {f_ctx : Y → Ctx}
    {prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx}
    {w T_H D_H c_H T_slack D_slack : ℕ}
    {D₁ D₂ : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hWit : CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w T_H D_H c_H D₁ T_slack D_slack)
    (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w T_H D_H c_H D₂ T_slack D_slack := by
  obtain ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG, hLeaf⟩ := hWit
  exact ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG,
    fun y hy rc => by rw [← hEq y hy]; exact hLeaf y hy rc⟩

section ChainCloserHelpers
variable {D_sess ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ι₀ Ctx Y : Type} {S₀ : OracleSpec.{0, 0} ι₀}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bS₀ : S₀.Domain → ℕ} {P_args : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_leaf P_out : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
  {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}

private theorem ChainCloser.oracleCert_congr (CL : ChainCloser D_sess E P_out)
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {q_chal_max : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hCert : CL.OracleCert W_leaf bChal q_chal_max D₁)
    (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    CL.OracleCert W_leaf bChal q_chal_max D₂ := by
  cases CL with
  | unguarded _ => exact oracleLeafWitness_congr hCert hEq
  | guarded _ _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG,
        fun y hy => by rw [← hEq y hy]; exact hLeaf y hy⟩

private theorem ChainCloser.oracleCert_congr_eqOnAnsAt (CL : ChainCloser D_sess E P_out)
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {q_chal_max : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hCert : CL.OracleCert W_leaf bChal q_chal_max D₁)
    (hEq : ∀ y ∈ support oa_ext, eqOnAnsAt (spec := W_leaf) bChal (D₁ y) (D₂ y)) :
    CL.OracleCert W_leaf bChal q_chal_max D₂ := by
  cases CL with
  | unguarded _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG,
        fun y hy => (hLeaf y hy).trans (hEq y hy)⟩
  | guarded _ _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG,
        fun y hy => (hLeaf y hy).trans (hEq y hy)⟩

private theorem ChainCloser.coinCert_congr (CL : ChainCloser D_sess E P_out)
    {D₁ D₂ : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCert : CL.CoinCert D₁) (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    CL.CoinCert D₂ := by
  cases CL with
  | unguarded _ => exact coinLeafWitness_congr hCert hEq
  | guarded _ _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG,
        fun y hy rc => by rw [← hEq y hy]; exact hLeaf y hy rc⟩

private theorem ChainCloser.close_cka (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → OracleComp (unifSpec + CkaG Pt) Bool)
    (h : CL.OracleCert (CkaG Pt) ckaAnsBudget (2 + 2 * q) D_sem) :
    P_out.cka (prefixAdvAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_cka D_sem h | guarded _ lc => exact lc.close_cka D_sem h

private theorem ChainCloser.close_prng (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → OracleComp (unifSpec + PrngG Pt) Bool)
    (h : CL.OracleCert (PrngG Pt) prngAnsBudget (min (2 + 2 * q) (q + 3)) D_sem) :
    P_out.prng (prefixAdvAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_prng D_sem h | guarded _ lc => exact lc.close_prng D_sem h

private theorem ChainCloser.close_saltPrf (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → OracleComp (unifSpec + SaltPrfG) Bool)
    (h : CL.OracleCert SaltPrfG saltPrfAnsBudget (fsQA q) D_sem) :
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_saltPrf D_sem h | guarded _ lc => exact lc.close_saltPrf D_sem h

private theorem ChainCloser.close_multiWireOtcca (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool)
    (h : CL.OracleCert (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (fsQA q) D_sem) :
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem) := by
  cases CL with
  | unguarded lc => exact lc.close_multiWireOtcca D_sem h
  | guarded _ lc => exact lc.close_multiWireOtcca D_sem h

private theorem ChainCloser.close_extractPrf (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → OracleComp (unifSpec + PtPrfG Pt) Bool)
    (h : CL.OracleCert (PtPrfG Pt) ptPrfAnsBudget (q + 1) D_sem) :
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_extractPrf D_sem h | guarded _ lc => exact lc.close_extractPrf D_sem h

private theorem ChainCloser.close_chainPrg (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) (h : CL.CoinCert D_sem) :
    P_out.chainPrg (prefixPrgAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_chainPrg D_sem h | guarded _ lc => exact lc.close_chainPrg D_sem h

private theorem ChainCloser.close_rootPrg (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) (h : CL.CoinCert D_sem) :
    P_out.rootPrg (prefixPrgAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_rootPrg D_sem h | guarded _ lc => exact lc.close_rootPrg D_sem h

private theorem ChainCloser.close_expandPrg (CL : ChainCloser D_sess E P_out)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) (h : CL.CoinCert D_sem) :
    P_out.expandPrg (prefixPrgAvg oa_ext D_sem) := by
  cases CL with | unguarded lc => exact lc.close_expandPrg D_sem h | guarded _ lc => exact lc.close_expandPrg D_sem h

end ChainCloserHelpers

/-- Per-query `SessG ℓ` answer-budget phase specs for the `7` entry transducers of `SessionRAMReds`
(`spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`, `simFig8`, `simDeliverForge`, `epoch0Red`,
`uniformStartRed`). Decouples per-query `ansSess` (`sessGameAnsBudget ℓ qep`) from the `27`
downstream `Fig8G`/`Fig8DFG`/`FsG`/`PtPrfG` fields of `SessionRedsPhaseSpecs`. -/
structure SessEntryPhaseSpecsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (D : SessionRAMReds)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      ansSess n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ)
      ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      ansSess n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  simFig8 :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ)
      ansSess n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  simDeliverForge :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ)
      ansSess n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  epoch0Red :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  uniformStartRed :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim

theorem SessEntryPhaseSpecsAt.ofUniform {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {nAns_sess : ℕ} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim) :
    SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D (fun _ => nAns_sess) bPrim where
  spkLeakRed := h.spkLeakRed
  hop2PrgRedK := h.hop2PrgRedK
  hop2PrfRedK := h.hop2PrfRedK
  simFig8 := h.simFig8
  simDeliverForge := h.simDeliverForge
  epoch0Red := h.epoch0Red
  uniformStartRed := h.uniformStartRed

theorem SessEntryPhaseSpecsAt.to_allCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {ansSess : (SessG ℓ).Domain → ℕ}
    (h : SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D ansSess) :
    SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D ansSess (sessPrimAllCapBudget ℓ) where
  spkLeakRed := sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.spkLeakRed
  hop2PrgRedK j hj :=
    sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) (h.hop2PrgRedK j hj)
  hop2PrfRedK j hj :=
    sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) (h.hop2PrfRedK j hj)
  simFig8 := sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.simFig8
  simDeliverForge :=
    sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.simDeliverForge
  epoch0Red := sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.epoch0Red
  uniformStartRed :=
    sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.uniformStartRed

theorem sessGameAnsBudget_pos (ℓ qep : ℕ) (gq : (SessG ℓ).Domain) :
    1 ≤ sessGameAnsBudget ℓ qep gq := by
  rcases gq with (((_ | _) | _) | _) | _ <;> dsimp only [sessGameAnsBudget] <;> omega

theorem sessGameAnsBudget_le_gameAnsBound {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (qep n : ℕ)
    (gq : (SessG ℓ).Domain) :
    sessGameAnsBudget ℓ qep gq ≤ sessionGameAnsBound ℓ qep n := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    dsimp only [sessGameAnsBudget, sessionGameAnsBound, sessionAnsSlack] <;> omega

private theorem sessMixMapsPurePreds_of_closer
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf P_out : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (CL : ChainCloser B.D_sess E P_out)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hEntry : SessEntryPhaseSpecsAt ℓ Pt w n_red qep q P_args.impl R E.ansSess bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_out
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  let D : SessMixDriver Ctx Y P_args w n qep q qInst n_red nAns_sess
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      oa_ext idA_ext idB_ext s_ext A_ext P_out bPrim B :=
    { hLawPt := E.hLawPt
      hPtLe := E.hPtLe
      hWin := E.hWin
      hℓ := E.hℓ
      hqInst := E.hqInst
      hnRed := E.hnRed
      G_geom := G_geom
      hSlot768 := (hBuf 768 (le_bufBound_of_le_768 le_rfl)).1
      ctxOf := E.ctxOf
      f_ctx := E.f_ctx
      hCtxEq := E.hCtxEq
      Node := fun G _ _ _ ansG n_G qPred aIn _ outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      NodeHonest := fun G _ _ _ ansG n_G qPred aIn _ outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (ChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      toHonest := fun ansPred ⟨N⟩ => ⟨N.toHonest ansPred⟩
      mono := fun ⟨N⟩ hn hqd hI => ⟨N.mono le_rfl hn hqd hI⟩
      ansSess := E.ansSess
      base := ⟨chainBase E B⟩
      refuse := fun ⟨N₀⟩ => chainRefuse E B N₀
      step1 := fun hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          ⟨N⟩ hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          hFits hSmall hCode hStep hInSpec hIn4096 hPa hSpec hCapBL hRedCap =>
        chainStep1 E B hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          N hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          hFits hSmall hCode hStep (fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx)
          hIn4096 hPa hSpec hCapBL hRedCap
      step2 := fun hLawOut hNEOut dIn j toIn inMode
          ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap =>
        chainStep2 E B hLawOut hNEOut dIn j toIn inMode
          N hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          hFits hSmall hCode hStep (fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx)
          hIn4096 hSpec hCapBL hRedCap
      OracleCert := fun W _ _ bW qMax D => CL.OracleCert W bW qMax D
      oracleCert_congr := fun hCert hEq => CL.oracleCert_congr hCert hEq
      closeAdv := fun ⟨N⟩ hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI =>
        chainCloseAdv E B CL _ _ N hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI
      close_cka := CL.close_cka
      close_prng := CL.close_prng
      close_saltPrf := CL.close_saltPrf
      close_multiWireOtcca := fun _ D_sem hCert hEq =>
        CL.close_multiWireOtcca D_sem (CL.oracleCert_congr_eqOnAnsAt hCert hEq)
      hPrepBounds := prependIdsSlotParams_boundsOK E.hWin E.hℓ E.hqInst E.hW E.hnRed
      hPrepSpec := fun hqF =>
        prependIdsSlot_sessAdv1Spec (Pt := Pt) (c_map := 0) E.hLawPt E.hWin E.hℓ E.hqInst E.hW
          E.hnRed hqF P_args.impl E.hNEPrim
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
          allGameQueriesShortOn_of_sub_eq E.hSem_coin.ambSem.ambShort
            ((N6.sub_coin (E.f_ctx y)).hShort ()) hEqSlot
        exact runAdv_prependIdsSlot_eqOnAnsAt E.hLawPt E.hWin E.hℓ E.hqInst E.hW E.hnRed P_args
          (defaultIdKey, defaultIdKey) (E.ctxOf (E.f_ctx y)).1 (E.ctxOf (E.f_ctx y)).2.1
          (A_slot y ()) hQBSlot hShortSlot
      close_extractPrf := CL.close_extractPrf
      CoinCert := CL.CoinCert
      coinCert_congr := fun hCert hEq => CL.coinCert_congr hCert hEq
      Coin1Cap := fun capB capCoinI R =>
        red1Bits R ≤ capB ∧ relocTransducer1BitsCoinTight R ≤ capCoinI + 1518
      Coin1CloseD := fun instrAcc capCoinI =>
        150000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ B.D_sess
      hCoin1Cap_of_red1 := fun h => ⟨h.1, relocTransducer1BitsCoinTight_le_coinCap h⟩
      hCloseD_M1 := B.closeCoin1_l2_le_M1 le_rfl le_rfl
      hCloseD_M2 := B.closeCoin1_l2_le_M2 rfl le_rfl
      closeCoin1 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hCap hCloseD =>
        chainCloseCoin1 E B CL dIn j toIn inMode N hnInB hnInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep (fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc)
          hIn4096 hSpec hCapBL hCap.1 hCap.2 hCloseD
      closeCoin2 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap hInstr hCapC =>
        chainCloseCoin2 E B CL dIn j toIn inMode N hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep (fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc)
          hIn4096 hSpec hCapBL hRedCap hInstr hCapC
      close_chainPrg := CL.close_chainPrg
      close_rootPrg := CL.close_rootPrg
      close_expandPrg := CL.close_expandPrg }
  exact sessMixMapsPurePreds_gen_at D hSpecs
    hEntry.simFig8 hEntry.simDeliverForge hEntry.epoch0Red hEntry.uniformStartRed
    hEntry.spkLeakRed hEntry.hop2PrgRedK hEntry.hop2PrfRedK hCaps hHop2Cap hPrep

private theorem sessRedsRelocCapsAt_splitHop2 {P : StageRelocPolicy} {B : SessRelocBudget P}
    {qep q : ℕ} {R : SessionRAMReds} (hCaps : SessRedsRelocCapsAt P B qep q R) :
    SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R) ∧
    (∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518) := by
  have hGe12 : ∀ (R₀ : OracleRAMTransducer), 12 ≤ red1Bits R₀ := fun R₀ => by
    unfold red1Bits ramProgramBits natFieldBits; omega
  have h0 := hCaps.hop2PrgRedK 0 (by decide)
  have h12B : 12 ≤ B.tierM2_B := le_trans (hGe12 _) h0.1
  have h12I : 12 ≤ B.coin1_M2_I := le_trans (hGe12 _) (le_trans (Nat.le_add_right _ _) h0.2)
  have hDummy := dummyEmptyRed1_coinCap h12B h12I
  refine ⟨{ hCaps with hop2PrgRedK := fun _ _ => hDummy },
    fun j hj => ⟨(hCaps.hop2PrgRedK j hj).1,
      relocTransducer1BitsCoinTight_le_coinCap (hCaps.hop2PrgRedK j hj)⟩⟩

/-- **Master `8`-Hop Session Chain Theorem (`sessMixMapsPurePreds_of_phaseSpecs`, `#61` & `#67`):**
given any `SessionChainEnv` (`sessionChainEnv_l2*` for `#61`, or SC5's dynamic Stage-1/Stage-2
`HaltedPrefixPrologueSub` environment for `#67`) and any `SessionRedsPhaseSpecs` bundle `R`, links
every `1`- to `8`-hop reduction path of `SessMixMapsPurePreds` into native `OracleWordRAM` programs
inside `(sessionTimeH, sessionDescH sessionAdviceBudget, c_base + sessionPrimCap)` with **zero**
`capQ` wrappers on target programs. -/
theorem sessMixMapsPurePreds_of_phaseSpecs
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hAnsEq : E.ansSess = fun _ => nAns_sess := by rfl) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_leaf
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext :=
  let hSp := sessRedsRelocCapsAt_splitHop2 (SessRedsRelocCapsAt.ofPhaseSpecs hSpecs)
  sessMixMapsPurePreds_of_closer E (SessRelocBudget.ofSessChainBudget .legacy60)
    (.unguarded (.ofEnv E)) hSpecs (hAnsEq.symm ▸ SessEntryPhaseSpecsAt.ofUniform hSpecs) hSp.1 hSp.2

end InductiveChainEngine


/-! ## §4. L2 Specialization, `#61` `dynSessionChain_of_phaseSpecs`, & Full `8`-Hop Witnesses -/

section L2AndHeadlineBridges

/-- Single-session (`oa = pure ()`) collapse from `SessMixMapsPurePreds` to `SessMapsPurePreds`. -/
theorem sessMapsPurePreds_of_mix_pure {Pt : Type} {ℓ qep q : ℕ} {idA idB : IdentityKey}
    {s : BitVec 256} {P : SessLeafPreds Pt ℓ} {M : SessionMaps Pt ℓ} {A : SessAdv ℓ}
    (hMix : SessMixMapsPurePreds (pure ()) (fun _ => idA) (fun _ => idB) qep q (fun _ => s)
      P (fun _ => M) (fun _ => A)) :
    SessMapsPurePreds idA idB qep q s P M A where
  fig8Auth tL htL := by
    refine ⟨by simpa only [prefixAdvAvg_pure] using (hMix.fig8Auth tL htL).1,
      fun t ht => ⟨by simpa only [prefixAdvAvg_pure] using ((hMix.fig8Auth tL htL).2 t ht).1,
        fun j hj =>
          ⟨fun k hk => by
              simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
                (((hMix.fig8Auth tL htL).2 t ht).2 j hj).1 k hk,
           fun la => by
              simpa only [prefixAdvAvg_pure] using
                (((hMix.fig8Auth tL htL).2 t ht).2 j hj).2 la⟩⟩⟩
  fig8Priv i hi := by
    refine ⟨fun tL htL => ?_, ?_, ?_⟩
    · simpa only [prefixAdvAvg_pure] using (hMix.fig8Priv i hi).1 tL htL
    · exact ⟨fun k hk => by
          simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using (hMix.fig8Priv i hi).2.1.1 k hk,
        fun la => by
          simpa only [prefixAdvAvg_pure] using (hMix.fig8Priv i hi).2.1.2 la⟩
    · exact ⟨fun k hk => by
          simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using (hMix.fig8Priv i hi).2.2.1 k hk,
        fun la => by
          simpa only [prefixAdvAvg_pure] using (hMix.fig8Priv i hi).2.2.2 la⟩
  hiddenSalt2 t ht := by
    refine ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt2 t ht).1,
      by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt2 t ht).2.1,
      fun j hj =>
        ⟨fun k hk => by
            simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
              ((hMix.hiddenSalt2 t ht).2.2 j hj).1 k hk,
         fun la => by
            simpa only [prefixAdvAvg_pure] using
              ((hMix.hiddenSalt2 t ht).2.2 j hj).2 la⟩⟩
  hiddenSalt3 t ht := by
    refine ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt3 t ht).1,
      by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt3 t ht).2.1,
      fun j hj =>
        ⟨fun k hk => by
            simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
              ((hMix.hiddenSalt3 t ht).2.2 j hj).1 k hk,
         fun la => by
            simpa only [prefixAdvAvg_pure] using
              ((hMix.hiddenSalt3 t ht).2.2 j hj).2 la⟩⟩
  hiddenSaltU tL htL par hpar := by
    refine ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSaltU tL htL par hpar).1,
      fun t ht => ⟨by simpa only [prefixAdvAvg_pure] using ((hMix.hiddenSaltU tL htL par hpar).2 t ht).1,
        fun j hj =>
          ⟨fun k hk => by
              simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
                (((hMix.hiddenSaltU tL htL par hpar).2 t ht).2 j hj).1 k hk,
           fun la => by
              simpa only [prefixAdvAvg_pure] using
                (((hMix.hiddenSaltU tL htL par hpar).2 t ht).2 j hj).2 la⟩⟩⟩
  epoch0 := by simpa only [prefixPrgAvg_pure] using hMix.epoch0
  uniformStart := by simpa only [prefixPrgAvg_pure] using hMix.uniformStart
  spkLeak := by simpa only [prefixPrfAvg_pure] using hMix.spkLeak
  spkLeakU := by simpa only [prefixPrfAvg_pure] using hMix.spkLeakU
  hop2Prg j hj := by simpa only [prefixPrgAvg_pure] using hMix.hop2Prg j hj
  hop2Prf j hj := by simpa only [prefixPrfAvg_pure] using hMix.hop2Prf j hj

/-- **Single-session L2 `8`-hop chain theorem at `sessPrimAnsBudget ℓ`
(`sessMapsPurePreds_of_phaseSpecs_at_budget`):**
closes `SessMapsPurePreds` with **zero** `PrimCapGuard` when `SessionRedsPhaseSpecs` is instantiated
at `sessPrimAnsBudget ℓ`. -/
theorem sessMapsPurePreds_of_phaseSpecs_at_budget
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLawPt : LawfulBitCodec Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAnsBudget ℓ)) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH (2 ^ 60) D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A := by
  intro P_args T_H D_H
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hBitsA, hRunA⟩, hFitQ⟩ := hARAM
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hRunA () (by simp [encode_unit_length])
  let E := sessionChainEnv_l2 hLawPt hPtLe sP idA idB s hWin hℓ hq32 hnMin hW hFitsDA
    p_A dOut A hAq hFitQ hBitsA hHaltsA hCanonA hEqA
  exact sessMapsPurePreds_of_mix_pure (sessMixMapsPurePreds_of_phaseSpecs E hSpecs rfl)

/-- **Per-Query Answer-Budget Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem
(`sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget`):**
links every `1`- to `8`-hop reduction path of `SessMapsPurePreds` for any per-query `ansSess`
satisfying `∀ gq, 1 ≤ ansSess gq` and `∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n`. -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hLawPt : LawfulBitCodec Pt)
    (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsSessPos : ∀ gq, 1 ≤ ansSess gq)
    (hAnsSessLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n)
    (hGuard : PrimCapGuard ℓ Pt sP w)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n ansSess T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)
    (hEntry : SessEntryPhaseSpecsAt ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R ansSess)
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH B.D_sess D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A := by
  intro P_args T_H D_H
  obtain ⟨kPt, hkPt, hPtEq⟩ := hGuard.hPtFixed
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hBitsA, hRunA⟩, hFitQ⟩ := hARAM
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hRunA () (by simp [encode_unit_length])
  have hDA192 : D_A < 2 ^ 192 :=
    lt_of_lt_of_le hFitsDA (Nat.pow_le_pow_right (by decide) hWin.2)
  have hHaltsA0 : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A ansSess
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hHaltsA
  have hCanonA0 : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A ansSess (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hCanonA
  obtain ⟨hrA', hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A dOut () hDA192 hBitsA hHaltsA0 hCanonA0
  have hEqA' : eqOnAnsAt (spec := SessG ℓ) ansSess
      (evalOracleRAM w RAMMacros.none (compressRAMProgram p_A) dOut T_A ()) A := by
    rwa [hEvalEqA']
  obtain ⟨E, ⟨gh, lc, hAnsE⟩⟩ := sessionChainEnv_l2_allCapBudget B.D_sess hLawPt hkPt hPtEq sP idA idB s hrA'
    hWin hℓ hq32 hnMin hW hFitsDA (compressRAMProgram p_A) dOut A hAnsSessPos hAnsSessLe
    hAq hFitQ hBitsA' hHaltsA' hCanonA' hEqA'
  have hSp := sessRedsRelocCapsAt_splitHop2 hCaps
  exact sessMapsPurePreds_of_mix_pure
    (sessMixMapsPurePreds_of_closer E B (.guarded gh lc)
      (sessionRedsPhaseSpecs_to_allCapBudget hSpecs)
      (hAnsE.symm ▸ hEntry.to_allCapBudget) hSp.1 hSp.2 hPrep)

/-- **Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem
(`sessMapsPurePreds_of_phaseSpecs_reloc`):**
links every `1`- to `8`-hop reduction path of `SessMapsPurePreds` into native `OracleWordRAM`
programs inside `(sessionTimeH, sessionDescH B.D_sess D_A, sessionPrimCap)` for **any**
`StageRelocPolicy` `P`, `SessRelocBudget P` `B`, and `SessRedsRelocCapsAt P B qep q R`. -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hLawPt : LawfulBitCodec Pt)
    (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hGuard : PrimCapGuard ℓ Pt sP w)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH B.D_sess D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A :=
  sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget B hLawPt _hPtLe sP idA idB s
    (fun _ => sessionGameAnsBound ℓ qep n)
    (fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega) (fun _ => le_rfl)
    hGuard hWin hℓ hq32 hnMin hW hFitsDA hAq hARAM hSpecs
    (SessEntryPhaseSpecsAt.ofUniform hSpecs) hCaps hPrep

/-- **Per-Query Answer-Budget Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem with Tight
Site-Aware `hop2PrgRedK` (`sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget`).** -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hLawPt : LawfulBitCodec Pt)
    (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsSessPos : ∀ gq, 1 ≤ ansSess gq)
    (hAnsSessLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n)
    (hGuard : PrimCapGuard ℓ Pt sP w)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n ansSess T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)
    (hEntry : SessEntryPhaseSpecsAt ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R ansSess)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH B.D_sess D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A := by
  intro P_args T_H D_H
  obtain ⟨kPt, hkPt, hPtEq⟩ := hGuard.hPtFixed
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hBitsA, hRunA⟩, hFitQ⟩ := hARAM
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hRunA () (by simp [encode_unit_length])
  have hDA192 : D_A < 2 ^ 192 :=
    lt_of_lt_of_le hFitsDA (Nat.pow_le_pow_right (by decide) hWin.2)
  have hHaltsA0 : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A ansSess
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hHaltsA
  have hCanonA0 : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A ansSess (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hCanonA
  obtain ⟨hrA', hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A dOut () hDA192 hBitsA hHaltsA0 hCanonA0
  have hEqA' : eqOnAnsAt (spec := SessG ℓ) ansSess
      (evalOracleRAM w RAMMacros.none (compressRAMProgram p_A) dOut T_A ()) A := by
    rwa [hEvalEqA']
  obtain ⟨E, ⟨gh, lc, hAnsE⟩⟩ := sessionChainEnv_l2_allCapBudget B.D_sess hLawPt hkPt hPtEq sP idA idB s hrA'
    hWin hℓ hq32 hnMin hW hFitsDA (compressRAMProgram p_A) dOut A hAnsSessPos hAnsSessLe
    hAq hFitQ hBitsA' hHaltsA' hCanonA' hEqA'
  exact sessMapsPurePreds_of_mix_pure
    (sessMixMapsPurePreds_of_closer E B (.guarded gh lc)
      (sessionRedsPhaseSpecs_to_allCapBudget hSpecs)
      (hAnsE.symm ▸ hEntry.to_allCapBudget) hCaps hHop2Cap hPrep)

/-- **Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem with Tight Site-Aware `hop2PrgRedK`
(`sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight`):**
exact counterpart of `sessMapsPurePreds_of_phaseSpecs_reloc` where `hop2PrgRedK` is bounded under
the site-aware `relocTransducer1BitsCoinTight` budget (`2 ^ 33 = 1 GiB`!). -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hLawPt : LawfulBitCodec Pt)
    (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hGuard : PrimCapGuard ℓ Pt sP w)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH B.D_sess D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A :=
  sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget B hLawPt _hPtLe sP idA idB s
    (fun _ => sessionGameAnsBound ℓ qep n)
    (fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega) (fun _ => le_rfl)
    hGuard hWin hℓ hq32 hnMin hW hFitsDA hAq hARAM hSpecs
    (SessEntryPhaseSpecsAt.ofUniform hSpecs) hCaps hHop2Cap hPrep

/-- **Single-session L2 `8`-hop chain theorem at `sessAllPrimCap ℓ`
(`sessMapsPurePreds_of_phaseSpecs`):**
specializes `sessMixMapsPurePreds_of_phaseSpecs` via `sessionChainEnv_l2_guarded` (`PrimCapGuard`
from `SC4`) for any Bank-`0..3` `GameAdvRAMWithinAt (SessGA ℓ)` adversary `A` and any
`SessionRedsPhaseSpecs` bundle `R` at `sessAllPrimCap ℓ`. -/
theorem sessMapsPurePreds_of_phaseSpecs
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLawPt : LawfulBitCodec Pt)
    (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hGuard : PrimCapGuard ℓ Pt sP w)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A)
    {A : SessAdvA ℓ}
    (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH (2 ^ 60) D_A
    SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (dynSessionMapsAt P_args w q qep idA idB R) A :=
  sessMapsPurePreds_of_phaseSpecs_reloc (SessRelocBudget.ofSessChainBudget .legacy60) hLawPt _hPtLe
    sP idA idB s hGuard hWin hℓ hq32 hnMin hW hFitsDA hAq hARAM hSpecs
    (SessRedsRelocCapsAt.ofPhaseSpecs hSpecs)

/-- **Direct `#61 SESS-CHAIN-1` Closer (`dynSessionChain_of_phaseSpecs`):**
proves `DynSessionChainInLeafClasses sessionAdviceBudget ℓ hop2PrgF hop2PrfF` directly from
`SessionRedsPhaseSpecs` + `SessEntryPhaseSpecsAt ... (sessGameAnsBudget ℓ qep)` on
`dynSessionRAMReds` (`s1`–`s4`) + `PrimCapGuard` (`SC4`). -/
theorem dynSessionChain_of_phaseSpecs {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hop2PrgF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hGuard :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (w : ℕ), RAMWordWindow w →
        PrimCapGuard ℓ Pt ⟨C, K, Dh, encPt, encT, decT, 0⟩ w)
    (hPhaseSpecs :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
        SessionRedsPhaseSpecs ℓ Pt w n qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
            (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q)
            (dynFig8XS ℓ n q)))
    (hEntrySpecs :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
        (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
        (δ_dh : ℝ≥0∞),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
        SessEntryPhaseSpecsAt ℓ Pt w n qep q
          (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
            (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q)
            (dynFig8XS ℓ n q))
          (sessGameAnsBudget ℓ qep)) :
    DynSessionChainInLeafClasses (2 ^ 60) ℓ hop2PrgF hop2PrfF := by
  intro hLawPt hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
  obtain ⟨kPt, hk512, hkEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkEq p).le.trans hk512
  have hSp := hPhaseSpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  have hEn := hEntrySpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  exact sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget (SessRelocBudget.ofSessChainBudget .legacy60)
    hLawPt hPtLe ⟨C, K, Dh, encPt, encT, decT, 0⟩ idA idB s
    (sessGameAnsBudget ℓ qep) (sessGameAnsBudget_pos ℓ qep)
    (sessGameAnsBudget_le_gameAnsBound hOK.plain_bound qep n)
    (hGuard hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK w hWin)
    hWin hOK.plain_bound hq32 hnMin hW hFitsDA hAq hARAM hSp hEn
    (SessRedsRelocCapsAt.ofPhaseSpecs hSp)

end L2AndHeadlineBridges

end Computational.Proofs.WordRAM.Session.BankedSessionChain
