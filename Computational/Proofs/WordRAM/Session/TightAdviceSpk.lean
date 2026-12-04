/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight / dynSpkCompiledRedsTight appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap / SessChainBudget appear in exported theorem types
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps
import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
import Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps
import Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkPtPrfLiftCaps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessPcCaps
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.SpkWidthCapOps
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceS1
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Sharp Static Advice Caps for the 3 SPK Session Reductions (`TightAdviceSpk`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Exports sharp raw `(ramProgramBits, length)` caps and `SessChainBudget.tight36` caps for:
1. `(dynSessionRAMRedsTight ...).spk.spkLeakRed` (`spkLeakRed_raw_cap`, `spkLeakRed_tight36`)
2. `(dynSessionRAMRedsTight ...).spk.hop2PrgRedK j` (`hop2PrgRedK_raw_cap`, `hop2PrgRedK_tight36`)
3. `(dynSessionRAMRedsTight ...).spk.hop2PrfRedK j` (`hop2PrfRedK_raw_cap`, `hop2PrfRedK_tight36`)

Uses per-opcode sharp query-tag lengths (`TightAdviceSpkSharp`), sharp op macro/width caps
(`TightAdviceSharp`), and exact `compLitW` accounting (replacing the coarse `4 * R.size`
`~93M`-bit literal-width slack with exact `~15k–45k` bounds via `session_q_and_bits_bounds`).
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (posTy posSender posEpoch posIdx posEq orE boolEq leN maxN
  isSomeE otherE sendsInE pGet pSet maxAccGet maxAccSet healedByE maxOptE)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp GhostStT PlainT B U32 BV256 BV512 PK
  IdKey ghostPartsT smQT)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  UniformSamplerTag Var atomicSamplers atomicSessionOps atomicSig bits coinOnlyIface
  e2eSessionCodec extractPtPrfBaseIface extractPtPrfIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSpk

open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC e2eSamIfNec512C mkE2ECoinSamplers)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp
  e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL
  e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eLeakE e2eRecComp e2eRecCt e2eRecPos
  e2eRecordE e2eSafeChE e2eSafeInjE e2eSendOKE e2eTrivialE
  ratchetKeyAdmissibleE recvResultAccE recvResultRejE smRCorrE smRRecvE smRWireE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer pushEvict5E)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  coinE2ESamplers drReceiveAtomicC liftCompCoins liftExpr liftTy wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2InitBodyTrackC hop2InitPrfTrackC hop2SendAfterPreTrackC hop2StepTrackC hstBase hstMk
  hstSessionTr hstTr hstWires sendPostE2EC trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (sendGate1E2EE
  sendGate2E2EE sendPostE2EE sendPrepInE2EE spkDlArmHaltedC spkInitHaltedC spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (initKemFailTrackE
  kemOnDeliverPostE kemTrackT sessionEmbed stepKemFailSendC stepKemFailSendPairC trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins
  auxConsLazy auxIdx auxLazy auxMade auxMk auxSetBad compCoinToPrf dhTargetPtAtomicE draw256Coin
  drawBoolCoin finishHop2DHAtomicC hasSenderChainE2EE hop2AuxTy hop2BadAtE2EE hop2ChallTy
  hop2CommitE hop2DHC hop2DlArmC hop2EntryTy hop2FinishNoneC hop2FullStTy hop2IjArmC
  hop2InitAliceE2EE hop2InitGsE2EE hop2LazyC hop2LookupE hop2RecvC hop2SendHalfSomeC hop2UpdTy
  ijPostHop2E2EE needsDHE2EE pSetLocal prepHop2DHStateE2EE prfOracleMode prgCoinMode
  sendHalfRealE2EE stAux stChall stGs stMk stS)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE
  ijPostE2EE ijPreE2EE prepRecvB0StateAtomicE receiveSpkAtomicC sCurveOp sGroupOp sPtDecOp
  sPureOp sSymOp senderKeyPtAtomicE spkDlArmC spkIjArmC spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynIdKeyE elimDynComp
  elimDynExpr instDynComp instDynExpr instDynExpr_liftStaticE liftStaticC liftStaticE
  pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed elimDynInitOnlyRed
  instDynExpr_patchIdsInExpr_of_noIdPairLet mkInitOnlyDynRed patchIdPairBound patchIdPairExpr
  patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR dropSamplePtC
  liftSessBaseRed liftSessCoinBaseRed reSampEC sessBaseIface sessBaseReSampFn sessCoinBaseIface
  sessCoinBaseReSampFn sessTblC)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_liftSessCoinBase_finish_le
  compLitW_liftSessCoinBase_handle_le compLitW_liftSessCoinBase_init_le
  compNodes_liftSessCoinBase_finish_le compNodes_liftSessCoinBase_handle_le
  compNodes_liftSessCoinBase_init_le)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq hop2Coin_redQueriesIn_small
  queriesIn_unqueryPtEqC_of)
open Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
  (sessBasePtPrfQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessBaseAdv compileSessCoinBase
  extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessBase_eq reSampEC_sessCoinBase_eq)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK (dynHop2PrfRedKTier1_size_le_tight
  hop2Prf_desLen_rIn_le hop2PtPrf_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps
  (dynHop2PrgRedKTier1_size_le_tight)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK (hop2Coin_compReq_le_nodes
  hop2Prg_desLen_rIn_le)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (compNodes_unqueryPtEqC_le
  compileSessBaseAdv_hop2_eq compileSessCoinBase_hop2_eq hop2ExtCode mkHop2CoinParamsTight
  mkHop2PtPrfParamsTight ptEqTagBase? ptEqTagCoin? unqueryPtEqC unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK (dynSpkLeakRedTier1_size_le_tight
  spkLeakPt_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (hop2Prf_widthCapOps
  hop2Prg_widthCapOps spkLeak_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkPtPrfLiftCaps (compLitW_liftSessBasePt_le
  compNodes_liftSessBasePt_le reSamp_liftSessBaseRedPt_queriesIn_small)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight
  sessBasePtPrfQueryCodeTight sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessPcCaps (spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size nativeRC_reSampR_eq
  spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compLitW_elimDynComp_eq' compLitW_renameM'
  compLitW_unqueryPtEqC_eq compOpW_liftC_le compOpW_mono compOpW_renameM compOpW_unqueryPtEqC_eq
  compileRedB_tight_cap hop2ExtCode_extOpLen hop2ExtCode_extWOp_tight hop2OpLenTight liftCompLen
  liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight sessOpLenTight sessOpWTight
  sessSpqrSplit_extOpLen sessSpqrSplit_extWOp_tight tightCompLen tightCompLen_liftC_le
  tightCompLen_unqueryPtEqC_le tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (macroCompLen macroCompLen_mono
  macroExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (sessTbl_postLen6 sessTbl_postOpW0)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (compOpW_elimDynComp_le_sharp_instDyn
  liftCompLen_elimDynComp_le_sharp_instDyn sessGrpTagLenSharp sessOpWTight_le_sharp
  sessSpqrTagLenSharp sessSymTagLenSharp sharpCW sharpEW sharpEW_sOpCurve sharpEW_sOpGrp
  sharpEW_sOpPtDec sharpEW_sOpPtEnc sharpEW_sOpPure sharpEW_sOpSpqr sharpEW_sOpSym
  sharpEW_sessCurveOp sharpEW_sessGroupOp sharpEW_sessPtDecOp sharpEW_sessPtEncOp
  sharpEW_sessPureOp sharpEW_sessSpqrKemOp sharpEW_sessSymOp sharpOpMacroLDyn sharpOpWCap
  sharpPureOpMacroLDyn sharpPureOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astExprM astCompM)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (astCompM_liftCompCoins
  astCompM_renComp astCompM_wk1Comp astExprM_liftExpr astExprM_renExpr astExprM_wk1Expr
  cWeightForm_eq_ast compLitW_eq_ast liftE2ESpec)
open Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp (bits_succ_le
  liftOpMacroL_sessCoin_sharp_le liftOpMacroL_sessPt_sharp_le liftSampMacroL_ptStblCoin_sharp_le
  liftSampMacroL_ptStblPt_sharp_le sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp
  sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp sessCoinTagLenSharp
  sessCoinTagLenSharp_ptEq_ge_48 sessPtTagLenSharp sessPtTagLenSharp_ptEq_ge_48)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight cWeight_anyM cWeight_bind
  cWeight_caseOpt cWeight_caseSum cWeight_consumeFirstM cWeight_eq_hide cWeight_findM cWeight_foldM
  cWeight_ite cWeight_iter cWeight_mapM cWeight_query cWeight_ret cWeight_sample cWeight_wk1Comp
  cwHide cwHide_def eWeight eWeight_add eWeight_and eWeight_anyB eWeight_appendL eWeight_bool
  eWeight_caseOpt eWeight_caseSum eWeight_cons eWeight_divK eWeight_eqN eWeight_eq_hide
  eWeight_findB eWeight_foldrB eWeight_fst eWeight_inl eWeight_inr eWeight_ite eWeight_len
  eWeight_letE eWeight_lt eWeight_mapB eWeight_modK eWeight_mulK eWeight_nat eWeight_nil
  eWeight_none eWeight_not eWeight_op eWeight_pair eWeight_renExpr eWeight_snd eWeight_some eWeight_sub
  eWeight_take eWeight_tconst eWeight_tget eWeight_tset eWeight_unit eWeight_var eWeight_wk1Expr
  ewHide ewHide_def ew_e2eAcceptE_le ew_e2eChallContainsE_le ew_e2eEpMgmtE_le ew_e2eGsSetWin_le
  ew_e2eRecordE_le ew_e2eSafeChE_le ew_e2eSafeInjE_le ew_e2eSendOKE_le ew_e2eTrivialE_le
  ew_recvResultAccE_le ew_smRRecvE_le liftCompLen_le_macroCompLen liftOpMacroL liftQueryMacroL
  liftSampMacroL)

/-! ## §1. Transfer Lemmas & Three Generic Sharp SPK Closers -/

section GenericSpkSharp

private theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t),
      qFree tbl (e.renameM r) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, r, .op o a => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a]
  | _, _, _, r, .mulK _ a | _, _, _, r, .divK _ a | _, _, _, r, .modK _ a | _, _, _, r, .not a
  | _, _, _, r, .fst a | _, _, _, r, .snd a | _, _, _, r, .inl a | _, _, _, r, .inr a
  | _, _, _, r, .some a | _, _, _, r, .len a | _, _, _, r, .tconst a => qFree_renameM tbl r a
  | _, _, _, r, .add a b | _, _, _, r, .sub a b | _, _, _, r, .lt a b | _, _, _, r, .eqN a b
  | _, _, _, r, .and a b | _, _, _, r, .pair a b | _, _, _, r, .cons a b | _, _, _, r, .take a b
  | _, _, _, r, .appendL _ a b | _, _, _, r, .tget a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a, qFree_renameM tbl r b]
  | _, _, _, r, .findB _ a b | _, _, _, r, .anyB _ a b | _, _, _, r, .mapB _ a b
  | _, _, _, r, .letE a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a, qFree_renameM tbl _ b]
  | _, _, _, r, .ite a b c | _, _, _, r, .tset a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r a, qFree_renameM tbl r b, qFree_renameM tbl r c]
  | _, _, _, r, .caseOpt a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r a, qFree_renameM tbl r b, qFree_renameM tbl _ c]
  | _, _, _, r, .caseSum a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r a, qFree_renameM tbl _ b, qFree_renameM tbl _ c]
  | _, _, _, r, .foldrB _ a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r a, qFree_renameM tbl r b, qFree_renameM tbl _ c]

private theorem liftExprLen_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    liftExprLen tbl opL qL_op (e.renameM r) = liftExprLen tbl opL qL_op e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    cases hq : qFree tbl (.op o a) with
    | true =>
      have hq' : qFree tbl ((Expr.op o a).renameM r) = true := by rw [qFree_renameM]; exact hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl ((Expr.op o a).renameM r) = false := by rw [qFree_renameM]; exact hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
      by_cases hs : (tbl o).isSome = true
      · simp only [hs, ↓reduceDIte, iha r]
      · have hf : (tbl o).isSome = false := Bool.eq_false_iff.mpr hs
        simp only [hf, Bool.false_eq_true, ↓reduceDIte, iha r]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb r]
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | letE a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb _]
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb r, ihc r]
  | caseOpt a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb r, ihc _]
  | caseSum a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb _, ihc _]
  | foldrB _ a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree _ _ _ _ ((qFree_renameM tbl r _).trans hq),
        liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' := (qFree_renameM tbl r _).trans hq
      dsimp only [Expr.renameM, liftExprLen] at hq' ⊢
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha r, ihb r, ihc _]

private theorem liftCompLen_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      liftCompLen I E tbl stbl opL sL qL (c.renameM r) = liftCompLen I E tbl stbl opL sL qL c
  | _, _, _, r, .ret e => liftExprLen_renameM tbl opL _ r e
  | _, _, _, r, .bind c k => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftCompLen_renameM I E tbl stbl opL sL qL r c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ k]
  | _, _, _, r, .ite b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r b, qFree_renameM tbl r b,
        liftCompLen_renameM I E tbl stbl opL sL qL r c,
        liftCompLen_renameM I E tbl stbl opL sL qL r d]
  | _, _, _, r, .caseOpt b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r b, qFree_renameM tbl r b,
        liftCompLen_renameM I E tbl stbl opL sL qL r c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ d]
  | _, _, _, r, .caseSum b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r b, qFree_renameM tbl r b,
        liftCompLen_renameM I E tbl stbl opL sL qL _ c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ d]
  | _, _, _, r, .sample _ e | _, _, _, r, .query _ e => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r e, qFree_renameM tbl r e]
  | _, _, _, r, .iter _ e b | _, _, _, r, .findM _ e b | _, _, _, r, .anyM _ e b
  | _, _, _, r, .mapM _ e b => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r e, qFree_renameM tbl r e,
        liftCompLen_renameM I E tbl stbl opL sL qL _ b]
  | _, _, _, r, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r l, qFree_renameM tbl r l,
        liftCompLen_renameM I E tbl stbl opL sL qL _ p,
        liftExprLen_renameM tbl opL _ _ mk, qFree_renameM tbl _ mk]
  | _, _, _, r, .foldM _ l z f => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM tbl opL _ r l, qFree_renameM tbl r l,
        liftExprLen_renameM tbl opL _ r z, qFree_renameM tbl r z,
        liftCompLen_renameM I E tbl stbl opL sL qL _ f]

private theorem tightExprLen_congr_of_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → tightExprLen opL₁ e = tightExprLen opL₂ e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, hq => by
      dsimp only [qFree] at hq
      have hnot : (tbl o).isSome = false := by cases ho : tbl o <;> simp_all
      have ha : qFree tbl a = true := by cases ho : tbl o <;> simp_all
      dsimp only [tightExprLen]
      rw [h o hnot, tightExprLen_congr_of_qFree tbl h a ha]
  | _, _, .mulK _ a, hq | _, _, .divK _ a, hq | _, _, .modK _ a, hq | _, _, .not a, hq
  | _, _, .fst a, hq | _, _, .snd a, hq | _, _, .inl a, hq | _, _, .inr a, hq
  | _, _, .some a, hq | _, _, .len a, hq | _, _, .tconst a, hq => by
      dsimp only [tightExprLen]; rw [tightExprLen_congr_of_qFree tbl h a hq]
  | _, _, .add a b, hq | _, _, .sub a b, hq | _, _, .lt a b, hq | _, _, .eqN a b, hq
  | _, _, .and a b, hq | _, _, .pair a b, hq | _, _, .cons a b, hq | _, _, .take a b, hq
  | _, _, .appendL _ a b, hq | _, _, .findB _ a b, hq | _, _, .anyB _ a b, hq
  | _, _, .mapB _ a b, hq | _, _, .tget a b, hq | _, _, .letE a b, hq => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hq
      dsimp only [tightExprLen]
      rw [tightExprLen_congr_of_qFree tbl h a ha, tightExprLen_congr_of_qFree tbl h b hb]
  | _, _, .ite c a b, hq | _, _, .caseOpt c a b, hq | _, _, .caseSum c a b, hq
  | _, _, .foldrB _ c a b, hq | _, _, .tset c a b, hq => by
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.mp hq
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.mp hca
      dsimp only [tightExprLen]
      rw [tightExprLen_congr_of_qFree tbl h c hc, tightExprLen_congr_of_qFree tbl h a ha,
        tightExprLen_congr_of_qFree tbl h b hb]

private theorem liftExprLen_congr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL₁ qL_op e = liftExprLen tbl opL₂ qL_op e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      cases hq : qFree tbl (.op o a) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq, liftExprLen_of_qFree _ _ _ _ hq]
        exact tightExprLen_congr_of_qFree tbl h _ hq
      | false =>
        dsimp only [liftExprLen]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (tbl o).isSome = true
        · simp only [hs, ↓reduceDIte, liftExprLen_congr tbl qL_op h a]
        · have hf : (tbl o).isSome = false := Bool.eq_false_iff.mpr hs
          simp only [hf, Bool.false_eq_true, ↓reduceDIte, h o hf, liftExprLen_congr tbl qL_op h a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq, liftExprLen_of_qFree _ _ _ _ hq]
        exact tightExprLen_congr_of_qFree tbl h _ hq
      | false =>
        dsimp only [liftExprLen]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        rw [liftExprLen_congr tbl qL_op h a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq, liftExprLen_of_qFree _ _ _ _ hq]
        exact tightExprLen_congr_of_qFree tbl h _ hq
      | false =>
        dsimp only [liftExprLen]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        rw [liftExprLen_congr tbl qL_op h a, liftExprLen_congr tbl qL_op h b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b
  | _, _, .tset c a b => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq, liftExprLen_of_qFree _ _ _ _ hq]
        exact tightExprLen_congr_of_qFree tbl h _ hq
      | false =>
        dsimp only [liftExprLen]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        rw [liftExprLen_congr tbl qL_op h c, liftExprLen_congr tbl qL_op h a,
          liftExprLen_congr tbl qL_op h b]

private theorem liftCompLen_congr {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {opL₁ opL₂ : O.Op → ℕ} (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL₁ sL qL c = liftCompLen I E tbl stbl opL₂ sL qL c
  | _, _, .ret e => liftExprLen_congr tbl _ h e
  | _, _, .bind c k => by
      dsimp only [liftCompLen]
      rw [liftCompLen_congr I E tbl stbl sL qL h c, liftCompLen_congr I E tbl stbl sL qL h k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftCompLen]
      rw [liftExprLen_congr tbl _ h b, liftCompLen_congr I E tbl stbl sL qL h c,
        liftCompLen_congr I E tbl stbl sL qL h d]
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [liftCompLen]; rw [liftExprLen_congr tbl _ h e]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftCompLen]
      rw [liftExprLen_congr tbl _ h e, liftCompLen_congr I E tbl stbl sL qL h b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftCompLen]
      rw [liftExprLen_congr tbl _ h l, liftCompLen_congr I E tbl stbl sL qL h p,
        liftExprLen_congr tbl _ h mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftCompLen]
      rw [liftExprLen_congr tbl _ h l, liftExprLen_congr tbl _ h z,
        liftCompLen_congr I E tbl stbl sL qL h f]

private theorem hop2OpLenTight_eq_sess_of_unmapped {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false) :
    hop2OpLenTight o = sessOpLenTight o := by
  rcases o with ((((p | o') | o') | (o' | o')) | o')
  · rfl
  · cases o' <;> exact Bool.noConfusion h
  · cases o' <;> exact Bool.noConfusion h
  · cases o'; exact Bool.noConfusion h
  · cases o' <;> exact Bool.noConfusion h
  · exact Bool.noConfusion h

private theorem tightCompLen_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen opL sL (I := reSampI I f) qL (reSampC f c) = tightCompLen opL sL qL c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, tightCompLen]
      rw [tightCompLen_reSampC_eq f opL sL qL c, tightCompLen_reSampC_eq f opL sL qL k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, tightCompLen]; rw [tightCompLen_reSampC_eq f opL sL qL b]

private theorem compOpW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (reSampC f c) = compOpW opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW c, compOpW_reSampC_eq f opW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compOpW]; rw [compOpW_reSampC_eq f opW b]

private theorem tightCompLen_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      tightCompLen opL sL
          (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withBaseSmp J) qL
          (dropSamplePtC c h) =
        tightCompLen opL sL
          (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) qL c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      rw [tightCompLen_dropSamplePtC_eq opL sL qL c (Bool.and_eq_true_iff.mp h).1,
        tightCompLen_dropSamplePtC_eq opL sL qL k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      have ih := tightCompLen_dropSamplePtC_eq opL sL qL b h
      omega

private theorem compOpW_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      compOpW opW (dropSamplePtC c h) = compOpW opW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, compOpW]
      rw [compOpW_dropSamplePtC_eq opW c (Bool.and_eq_true_iff.mp h).1,
        compOpW_dropSamplePtC_eq opW k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, compOpW]
      have ih := compOpW_dropSamplePtC_eq opW b h
      omega

private theorem cWeight_compCoinToPrf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
    (opM opW : O.Op → ℕ) (sW : (atomicSamplers ℓ Pt).Samp → ℕ)
    (qW : (extractPtPrfIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      cWeight opM opW sW qW (compCoinToPrf c) = cWeight opM opW sW Empty.elim c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => Empty.elim g
  | _, _, .bind c k => by
      dsimp only [compCoinToPrf]
      rw [cWeight_bind, cWeight_bind, cWeight_compCoinToPrf opM opW sW qW c,
        cWeight_compCoinToPrf opM opW sW qW k]
  | _, _, .ite _ c k => by
      dsimp only [compCoinToPrf]
      rw [cWeight_ite, cWeight_ite, cWeight_compCoinToPrf opM opW sW qW c,
        cWeight_compCoinToPrf opM opW sW qW k]
  | _, _, .caseOpt _ c k => by
      dsimp only [compCoinToPrf]
      rw [cWeight_caseOpt, cWeight_caseOpt, cWeight_compCoinToPrf opM opW sW qW c,
        cWeight_compCoinToPrf opM opW sW qW k]
  | _, _, .caseSum _ c k => by
      dsimp only [compCoinToPrf]
      rw [cWeight_caseSum, cWeight_caseSum, cWeight_compCoinToPrf opM opW sW qW c,
        cWeight_compCoinToPrf opM opW sW qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compCoinToPrf]
      first
      | rw [cWeight_iter, cWeight_iter, cWeight_compCoinToPrf opM opW sW qW b]
      | rw [cWeight_findM, cWeight_findM, cWeight_compCoinToPrf opM opW sW qW b]
      | rw [cWeight_anyM, cWeight_anyM, cWeight_compCoinToPrf opM opW sW qW b]
      | rw [cWeight_mapM, cWeight_mapM, cWeight_compCoinToPrf opM opW sW qW b]
      | rw [cWeight_consumeFirstM, cWeight_consumeFirstM, cWeight_compCoinToPrf opM opW sW qW b]
      | rw [cWeight_foldM, cWeight_foldM, cWeight_compCoinToPrf opM opW sW qW b]

private theorem exprLitW_instDynExpr_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (Computational.Proofs.WordRAM.Session.DynIdBase.dynExtOps
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      exprLitW (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB e) =
        exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl _) a => exprLitW_instDynExpr_eq idA idB a
  | _, _, .op (Sum.inr (.idKey false)) a => exprLitW_instDynExpr_eq idA idB a
  | _, _, .op (Sum.inr (.idKey true)) a => exprLitW_instDynExpr_eq idA idB a
  | _, _, .op (Sum.inr (.lIds66 false)) a => exprLitW_instDynExpr_eq idA idB a
  | _, _, .op (Sum.inr (.lIds66 true)) a => exprLitW_instDynExpr_eq idA idB a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [instDynExpr, exprLitW]; rw [exprLitW_instDynExpr_eq idA idB a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [instDynExpr, exprLitW]
      rw [exprLitW_instDynExpr_eq idA idB a, exprLitW_instDynExpr_eq idA idB b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [instDynExpr, exprLitW]
      rw [exprLitW_instDynExpr_eq idA idB a, exprLitW_instDynExpr_eq idA idB b,
        exprLitW_instDynExpr_eq idA idB c]

private theorem compLitW_instDynComp_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (Computational.Proofs.WordRAM.Session.DynIdBase.dynExtOps
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t),
      compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) =
        compLitW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLitW_instDynExpr_eq idA idB e
  | _, _, .bind c k => by
      dsimp only [instDynComp, compLitW]
      rw [compLitW_instDynComp_eq idA idB c, compLitW_instDynComp_eq idA idB k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [instDynComp, compLitW]
      rw [exprLitW_instDynExpr_eq idA idB b, compLitW_instDynComp_eq idA idB c,
        compLitW_instDynComp_eq idA idB d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [instDynComp, compLitW]
      rw [exprLitW_instDynExpr_eq idA idB e, compLitW_instDynComp_eq idA idB b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [instDynComp, compLitW]
      rw [exprLitW_instDynExpr_eq idA idB l, compLitW_instDynComp_eq idA idB p,
        exprLitW_instDynExpr_eq idA idB mk]
  | _, _, .foldM _ l z f => by
      dsimp only [instDynComp, compLitW]
      rw [exprLitW_instDynExpr_eq idA idB l, exprLitW_instDynExpr_eq idA idB z,
        compLitW_instDynComp_eq idA idB f]

private theorem dynPatchInitOnlyRed_compLitW_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    compLitW R.init + compLitW R.handle + compLitW R.finish =
      compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish := by
  intro R
  have hI : compLitW R.init = compLitW R₀.init := by
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, compLitW, exprLitW,
      Expr.v0, Expr.v1]
    rw [compLitW_renameM',
      compLitW_elimDynComp_eq' (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (fun _ => rfl) (fun _ => rfl),
      ← compLitW_instDynComp_eq defaultIdKey defaultIdKey (patchIdsInComp R₀.init), hInst]
    omega
  change compLitW R.init + compLitW R₀.handle + compLitW R₀.finish = _
  omega

/-- Sharp bridge from `dynPatchInitOnlyRed` into `sharpCW` of `R₀`. -/
private theorem dynPatchInitOnlyRed_sharpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} {E : TEmbed T T'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    {stbl : SampQTbl I T'} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (hop2 : Bool)
    (qL : (withOpQ I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => qL (.inl g)) o ≤ sharpOpMacroLDyn o)
    (hsW : ∀ s, liftSampMacroL stbl 75 (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hqW : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let opL := if hop2 then hop2OpLenTight else sessOpLenTight
    let tbl := sessTbl ℓ Pt pe C K Dh encPt encT decT lam
    434 * (liftCompLen I E tbl stbl opL 75 qL R.init +
        liftCompLen I E tbl stbl opL 75 qL R.handle +
        liftCompLen I E tbl stbl opL 75 qL R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤
      sharpCW sW qW R₀.init + sharpCW sW qW R₀.handle + sharpCW sW qW R₀.finish + 20000 := by
  intro R opL tbl
  have hOpEq : ∀ o, (tbl o).isSome = false → opL o = sessOpLenTight o := by
    intro o ho
    cases hop2 with
    | false => rfl
    | true => exact hop2OpLenTight_eq_sess_of_unmapped pe o ho
  have hConI := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.init
  have hConS := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.handle
  have hConF := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.finish
  have hLI : liftCompLen I E tbl stbl sessOpLenTight 75 qL R.init ≤
      macroCompLen sharpOpMacroLDyn sW qW R₀.init + 42 := by
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftCompLen]
    rw [liftCompLen_renameM]
    have hq1 : qFree tbl (Expr.fst (.v0 : Expr _ [Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn] _)) = true := rfl
    have hq2 : qFree tbl (Expr.snd (.v1 : Expr _ [Computational.Proofs.WordRAM.Session.DynIdBase.IdsT ℓ Pt, Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn] _)) = true := rfl
    rw [liftExprLen_of_qFree _ _ _ _ hq1, liftExprLen_of_qFree _ _ _ _ hq2]
    have hElim := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl 75 qL sW qW hqOp hsW hqW
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init)
    rw [hInst] at hElim
    change tightExprLen sessOpLenTight (.fst .v0) +
        (tightExprLen sessOpLenTight (.snd .v1) +
          liftCompLen I E tbl stbl sessOpLenTight 75 qL
            (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (patchIdsInComp R₀.init)) + 6) + 6 ≤ _
    dsimp only [tightExprLen, Expr.v0, Expr.v1, tbl]
    omega
  have hLS : liftCompLen I E tbl stbl sessOpLenTight 75 qL R.handle ≤
      macroCompLen sharpOpMacroLDyn sW qW R₀.handle :=
    (liftCompLen_le_macroCompLen I E tbl stbl sessOpLenTight 75 qL R₀.handle).trans
      (macroCompLen_mono hqOp hsW hqW R₀.handle)
  have hLF : liftCompLen I E tbl stbl sessOpLenTight 75 qL R.finish ≤
      macroCompLen sharpOpMacroLDyn sW qW R₀.finish :=
    (liftCompLen_le_macroCompLen I E tbl stbl sessOpLenTight 75 qL R₀.finish).trans
      (macroCompLen_mono hqOp hsW hqW R₀.finish)
  have hWI : compOpW (sessOpWTight ℓ) R.init ≤ compOpW sharpOpWCap R₀.init := by
    refine (compOpW_mono (sessOpWTight_le_sharp hℓ) R.init).trans ?_
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, compOpW, exprOpW,
      Expr.v0, Expr.v1]
    rw [compOpW_renameM]
    have hElim := compOpW_elimDynComp_le_sharp_instDyn (I := I) defaultIdKey defaultIdKey
      (patchIdsInComp R₀.init)
    rw [hInst] at hElim
    omega
  have hWS : compOpW (sessOpWTight ℓ) R.handle ≤ compOpW sharpOpWCap R₀.handle :=
    compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.handle
  have hWF : compOpW (sessOpWTight ℓ) R.finish ≤ compOpW sharpOpWCap R₀.finish :=
    compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.finish
  dsimp only [sharpCW, cWeight]
  omega

/-- Generic sharp static cap for `mkSpkSessBaseParamsTight` PtPrf-base reductions (`spkLeakRed`). -/
private theorem spkLeakPt_sharp_of {ℓ w n q capB capL M L_lit : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R)
    (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hM : 434 * (liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          sessOpLenTight 75 sessPtTagLenSharp R.init +
        liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          sessOpLenTight 75 sessPtTagLenSharp R.handle +
        liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          sessOpLenTight 75 sessPtTagLenSharp R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ L_lit)
    (hCapL : 4803 + M / 434 ≤ capL)
    (hCapB : 2085708 + M + 3 * L_lit ≤ capB)
    (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let qc := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode
    (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
    rfl w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) sc qc
    concreteCompMapCfmCode
  let ECc := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
    (asmExtCodeC sc (clampQueryCode ptSmallTag qc) concreteCompMapCfmCode)
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  have hU := reSamp_liftSessBaseRedPt_queriesIn_small f hRO
  have hQW := sessBasePtPrfQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 hwN (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      75 sessPtTagLenSharp ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hEL : ExtOpLen sessOpLenTight E :=
    sessSpqrSplit_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    sessSpqrSplit_extWOp_tight C K Dh encPt encT decT lam hw64 (by omega) hwN
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) sessOpLenTight
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessOpWTight ℓ)
  have hLI : compLen E ECc Rl.init ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        sessOpLenTight 75 sessPtTagLenSharp R.init := by
    refine (compLen_le_tightCompLen hEL hECL Rl.init).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      sessOpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.init)
  have hLS : compLen E ECc Rl.handle ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        sessOpLenTight 75 sessPtTagLenSharp R.handle := by
    refine (compLen_le_tightCompLen hEL hECL Rl.handle).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      sessOpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.handle)
  have hLF : compLen E ECc Rl.finish ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        sessOpLenTight 75 sessPtTagLenSharp R.finish := by
    refine (compLen_le_tightCompLen hEL hECL Rl.finish).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      sessOpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.finish)
  have hWI : compOpW (sessOpWTight ℓ) Rl.init ≤ compOpW (sessOpWTight ℓ) R.init := by
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.init
  have hWS : compOpW (sessOpWTight ℓ) Rl.handle ≤ compOpW (sessOpWTight ℓ) R.handle := by
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.handle
  have hWF : compOpW (sessOpWTight ℓ) Rl.finish ≤ compOpW (sessOpWTight ℓ) R.finish := by
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.finish
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := (compNodes_liftSessBasePt_le f R).1
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle := (compNodes_liftSessBasePt_le f R).2.1
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish := (compNodes_liftSessBasePt_le f R).2.2
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := (compLitW_liftSessBasePt_le f R).1
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := (compLitW_liftSessBasePt_le f R).2.1
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := (compLitW_liftSessBasePt_le f R).2.2
  have hLitRl : compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 3 * L_lit := by omega
  have cI := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.finish hU.finish).1
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f EC₀) Rl hrIn
    (by rw [cI]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cS]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cF]; change compLen E ECc _ + 1600 ≤ _; omega)
  have qI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.init ≤ 16 * compNodes Rl.init :=
    spkLeakPt_compReq_le_nodes hw64 hw0 Rb.init
  have qS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.handle ≤ 16 * compNodes Rl.handle :=
    spkLeakPt_compReq_le_nodes hw64 hw0 Rb.handle
  have qF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.finish ≤ 16 * compNodes Rl.finish :=
    spkLeakPt_compReq_le_nodes hw64 hw0 Rb.finish
  have hEq : compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) (reSampR f Rb)
        (nativeRC E (reSampEC f EC₀) (reSampR f Rb) cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
    rw [compileRedB_reSampR f 35 w E EC₀ Rb, nativeRC_reSampR_eq f E EC₀ Rb]
    rfl
  rw [hEq]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f ptSmallTag sc qc concreteCompMapCfmCode E Rl _ hU]
  have hReq :
      (nativeRC E (reSampEC f EC₀) Rl cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).init.dst +
        compReq E ECc Rl.init ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f EC₀) Rl cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).step.dst +
        compReq E ECc Rl.handle ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f EC₀) Rl cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).fin.dst +
        compReq E ECc Rl.finish ≤ 2 ^ 192 + 2 ^ 37 := by
    refine ⟨?_, ?_, ?_⟩
    · have hq : compReq E ECc Rl.init ≤ 16 * compNodes Rl.init := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qI
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Rl.handle ≤ 16 * compNodes Rl.handle := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qS
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Rl.finish ≤ 16 * compNodes Rl.finish := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qF
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600)
    (Lbody := compLen E ECc Rl.init + compLen E ECc Rl.handle + compLen E ECc Rl.finish)
    (Wtot := (compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish) +
      (compOpW (sessOpWTight ℓ) Rl.init + compOpW (sessOpWTight ℓ) Rl.handle +
        compOpW (sessOpWTight ℓ) Rl.finish))
    (opW := sessOpWTight ℓ) E ECc Rl _
    (by omega) (by omega) hwN hEW hECW hpc hReq le_rfl le_rfl
    (by omega) (by omega) (by omega)

/-- Generic sharp static cap for `mkHop2CoinParamsTight` inline-`.ptEq` coin reductions (`hop2PrgRedK`). -/
private theorem hop2Coin_sharp_of {ℓ w n q capB capL M L_lit : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R)
    (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hM : 434 * (liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          hop2OpLenTight 75 sessCoinTagLenSharp R.init +
        liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          hop2OpLenTight 75 sessCoinTagLenSharp R.handle +
        liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          hop2OpLenTight 75 sessCoinTagLenSharp R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ L_lit)
    (hCapL : 4803 + M / 434 ≤ capL)
    (hCapB : 2085708 + M + 3 * L_lit ≤ capB)
    (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let qc := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let ECc := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
    (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)
  let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
  let Ruq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? Rl
  have hU := hop2Coin_redQueriesIn_small f ptEqTagCoin? hRO
  have hQW := sessCoinBaseQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      75 sessCoinTagLenSharp ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hEL : ExtOpLen hop2OpLenTight E :=
    hop2ExtCode_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    hop2ExtCode_extWOp_tight C K Dh encPt encT decT lam hw64 (by omega) hwN
  have hPtTag := sessCoinTagLenSharp_ptEq_ge_48 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) hop2OpLenTight
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) (sessOpWTight ℓ)
  have hLI : compLen E ECc Ruq.init ≤
      liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        hop2OpLenTight 75 sessCoinTagLenSharp R.init := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.init).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? hPtTag Rl.init).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      hop2OpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _ (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt)) _ _ _ _ _ hPostL R.init)
  have hLS : compLen E ECc Ruq.handle ≤
      liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        hop2OpLenTight 75 sessCoinTagLenSharp R.handle := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.handle).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? hPtTag Rl.handle).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      hop2OpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _ (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt)) _ _ _ _ _ hPostL R.handle)
  have hLF : compLen E ECc Ruq.finish ≤
      liftCompLen (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        hop2OpLenTight 75 sessCoinTagLenSharp R.finish := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.finish).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? hPtTag Rl.finish).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt) (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      hop2OpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _ (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt)) _ _ _ _ _ hPostL R.finish)
  have hWI : compOpW (sessOpWTight ℓ) Ruq.init ≤ compOpW (sessOpWTight ℓ) R.init := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.init) ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.init
  have hWS : compOpW (sessOpWTight ℓ) Ruq.handle ≤ compOpW (sessOpWTight ℓ) R.handle := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.handle) ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.handle
  have hWF : compOpW (sessOpWTight ℓ) Ruq.finish ≤ compOpW (sessOpWTight ℓ) R.finish := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.finish) ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.finish
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have nI := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.init
  have nS := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.handle
  have nF := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.finish
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := compNodes_liftSessCoinBase_init_le f R
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle := compNodes_liftSessCoinBase_handle_le f R
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish := compNodes_liftSessCoinBase_finish_le f R
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := compLitW_liftSessCoinBase_init_le f R
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := compLitW_liftSessCoinBase_handle_le f R
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := compLitW_liftSessCoinBase_finish_le f R
  have eI := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.init
  have eS := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.handle
  have eF := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.finish
  have hLitRuq : compLitW Ruq.init + compLitW Ruq.handle + compLitW Ruq.finish ≤ 3 * L_lit := by
    change compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.init) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.handle) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.finish) ≤ _
    omega
  have cI := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.finish hU.finish).1
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq hrIn
    (by rw [cI]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cS]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cF]; change compLen E ECc _ + 1600 ≤ _; omega)
  have qI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.init ≤ 16 * compNodes Ruq.init :=
    hop2Coin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init
  have qS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.handle ≤ 16 * compNodes Ruq.handle :=
    hop2Coin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle
  have qF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.finish ≤ 16 * compNodes Ruq.finish :=
    hop2Coin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish
  rw [compileSessCoinBase_hop2_eq hw0 R]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f coinSmallTag sc qc concreteCompMapCfmCode E Ruq _ hU]
  have hReq :
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).init.dst +
        compReq E ECc Ruq.init ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).step.dst +
        compReq E ECc Ruq.handle ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).fin.dst +
        compReq E ECc Ruq.finish ≤ 2 ^ 192 + 2 ^ 37 := by
    refine ⟨?_, ?_, ?_⟩
    · have hq : compReq E ECc Ruq.init ≤ 16 * compNodes Ruq.init := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qI
      have hn' : compNodes Ruq.init ≤ 2 * compNodes Rl.init := nI
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Ruq.handle ≤ 16 * compNodes Ruq.handle := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qS
      have hn' : compNodes Ruq.handle ≤ 2 * compNodes Rl.handle := nS
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Ruq.finish ≤ 16 * compNodes Ruq.finish := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qF
      have hn' : compNodes Ruq.finish ≤ 2 * compNodes Rl.finish := nF
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600)
    (Lbody := compLen E ECc Ruq.init + compLen E ECc Ruq.handle + compLen E ECc Ruq.finish)
    (Wtot := (compLitW Ruq.init + compLitW Ruq.handle + compLitW Ruq.finish) +
      (compOpW (sessOpWTight ℓ) Ruq.init + compOpW (sessOpWTight ℓ) Ruq.handle +
        compOpW (sessOpWTight ℓ) Ruq.finish))
    (opW := sessOpWTight ℓ) E ECc Ruq _
    (by omega) (by omega) hwN hEW hECW hpc hReq le_rfl le_rfl
    (by omega) (by omega) (by omega)

/-- Generic sharp static cap for `mkHop2PtPrfParamsTight` inline-`.ptEq` PtPrf-base reductions (`hop2PrfRedK`). -/
private theorem hop2PtPrf_sharp_of {ℓ w n q capB capL M L_lit : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R)
    (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hM : 434 * (liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          hop2OpLenTight 75 sessPtTagLenSharp R.init +
        liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          hop2OpLenTight 75 sessPtTagLenSharp R.handle +
        liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          hop2OpLenTight 75 sessPtTagLenSharp R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ L_lit)
    (hCapL : 4803 + M / 434 ≤ capL)
    (hCapB : 2085708 + M + 3 * L_lit ≤ capB)
    (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let qc := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode
    (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
    rfl w hw0
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let ECc := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
    (asmExtCodeC sc (clampQueryCode ptSmallTag qc) concreteCompMapCfmCode)
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  let Ruq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase? Rl
  have hU0 := reSamp_liftSessBaseRedPt_queriesIn_small f hRO
  have hU : RedQueriesIn (I := reSampI _ f) (fun g => ptSmallTag g = true) Ruq :=
    ⟨queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.init,
      queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.handle,
      queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.finish⟩
  have hQW := sessBasePtPrfQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 hwN (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      75 sessPtTagLenSharp ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hEL : ExtOpLen hop2OpLenTight E :=
    hop2ExtCode_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    hop2ExtCode_extWOp_tight C K Dh encPt encT decT lam hw64 (by omega) hwN
  have hPtTag := sessPtTagLenSharp_ptEq_ge_48 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) hop2OpLenTight
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessOpWTight ℓ)
  have hLI : compLen E ECc Ruq.init ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        hop2OpLenTight 75 sessPtTagLenSharp R.init := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.init).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? hPtTag Rl.init).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      hop2OpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.init)
  have hLS : compLen E ECc Ruq.handle ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        hop2OpLenTight 75 sessPtTagLenSharp R.handle := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.handle).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? hPtTag Rl.handle).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      hop2OpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.handle)
  have hLF : compLen E ECc Ruq.finish ≤
      liftCompLen (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        hop2OpLenTight 75 sessPtTagLenSharp R.finish := by
    refine (compLen_le_tightCompLen hEL hECL Ruq.finish).trans ?_
    refine (tightCompLen_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? hPtTag Rl.finish).trans ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      hop2OpLenTight 75 sessPtTagLenSharp _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) _ _ _ _ _ hPostL R.finish)
  have hWI : compOpW (sessOpWTight ℓ) Ruq.init ≤ compOpW (sessOpWTight ℓ) R.init := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.init) ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.init
  have hWS : compOpW (sessOpWTight ℓ) Ruq.handle ≤ compOpW (sessOpWTight ℓ) R.handle := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.handle) ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.handle
  have hWF : compOpW (sessOpWTight ℓ) Ruq.finish ≤ compOpW (sessOpWTight ℓ) R.finish := by
    dsimp only [Ruq, unqueryPtEqR]
    refine le_of_eq_of_le (compOpW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.finish) ?_
    dsimp only [Rl, Rb, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.finish
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have nI := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? Rl.init
  have nS := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? Rl.handle
  have nF := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagBase? Rl.finish
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := (compNodes_liftSessBasePt_le f R).1
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle := (compNodes_liftSessBasePt_le f R).2.1
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish := (compNodes_liftSessBasePt_le f R).2.2
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := (compLitW_liftSessBasePt_le f R).1
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := (compLitW_liftSessBasePt_le f R).2.1
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := (compLitW_liftSessBasePt_le f R).2.2
  have eI := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.init
  have eS := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.handle
  have eF := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagBase? Rl.finish
  have hLitRuq : compLitW Ruq.init + compLitW Ruq.handle + compLitW Ruq.finish ≤ 3 * L_lit := by
    change compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagBase? Rl.init) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagBase? Rl.handle) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagBase? Rl.finish) ≤ _
    omega
  have cI := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Ruq.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Ruq.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Ruq.finish hU.finish).1
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq hrIn
    (by rw [cI]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cS]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cF]; change compLen E ECc _ + 1600 ≤ _; omega)
  have qI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.init ≤ 16 * compNodes Ruq.init :=
    hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.init
  have qS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.handle ≤ 16 * compNodes Ruq.handle :=
    hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.handle
  have qF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq.finish ≤ 16 * compNodes Ruq.finish :=
    hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.finish
  rw [compileSessBaseAdv_hop2_eq hw0 R]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f ptSmallTag sc qc concreteCompMapCfmCode E Ruq _ hU]
  have hReq :
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).init.dst +
        compReq E ECc Ruq.init ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).step.dst +
        compReq E ECc Ruq.handle ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).fin.dst +
        compReq E ECc Ruq.finish ≤ 2 ^ 192 + 2 ^ 37 := by
    refine ⟨?_, ?_, ?_⟩
    · have hq : compReq E ECc Ruq.init ≤ 16 * compNodes Ruq.init := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qI
      have hn' : compNodes Ruq.init ≤ 2 * compNodes Rl.init := nI
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Ruq.handle ≤ 16 * compNodes Ruq.handle := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qS
      have hn' : compNodes Ruq.handle ≤ 2 * compNodes Rl.handle := nS
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
    · have hq : compReq E ECc Ruq.finish ≤ 16 * compNodes Ruq.finish := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qF
      have hn' : compNodes Ruq.finish ≤ 2 * compNodes Rl.finish := nF
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]; unfold spkSessDst; omega
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600)
    (Lbody := compLen E ECc Ruq.init + compLen E ECc Ruq.handle + compLen E ECc Ruq.finish)
    (Wtot := (compLitW Ruq.init + compLitW Ruq.handle + compLitW Ruq.finish) +
      (compOpW (sessOpWTight ℓ) Ruq.init + compOpW (sessOpWTight ℓ) Ruq.handle +
        compOpW (sessOpWTight ℓ) Ruq.finish))
    (opW := sessOpWTight ℓ) E ECc Ruq _
    (by omega) (by omega) hwN hEW hECW hpc hReq le_rfl le_rfl
    (by omega) (by omega) (by omega)

end GenericSpkSharp

/-! ## §2. Automated Sharp Weight & `compLitW` Bounds via `auto_ast` -/

section SharedSharpWeights

private def ptQWSharp (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (extractPtPrfIface ℓ Pt).Tag → ℕ :=
  fun g => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inr g)) + 12

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-! ## §3. Sharp Caps for `spkLeakRed` (`spkLeakRed_raw_cap`, `spkLeakRed_tight36`) -/

private theorem instDynComp_patch_spkInitHaltedC (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

private theorem astCompM_compCoinToPrf_cw
    (opM opW : (AOps).Op → ℕ) (sW : (atomicSamplers ℓ Pt).Samp → ℕ)
    (qW : (extractPtPrfIface ℓ Pt).Tag → ℕ)
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM (TightAdviceAstBridge.cWeightSpec (extractPtPrfIface ℓ Pt) opM opW sW qW)
        (compCoinToPrf c) =
      astCompM (TightAdviceAstBridge.cWeightSpec (coinOnlyIface ℓ Pt) opM opW sW Empty.elim) c := by
  rw [← cWeightForm_eq_ast, ← cWeightForm_eq_ast]
  exact cWeight_compCoinToPrf opM opW sW qW c

private theorem astCompM_compCoinToPrf_lit
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM (TightAdviceAstBridge.litWSpec ASig AOps (extractPtPrfIface ℓ Pt))
        (compCoinToPrf c) =
      astCompM (TightAdviceAstBridge.litWSpec ASig AOps (coinOnlyIface ℓ Pt)) c := by
  induction c with
  | ret e | sample _ e =>
      dsimp only [compCoinToPrf, astCompM]
      rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast]; rfl
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 => dsimp only [compCoinToPrf, astCompM]; rw [ih1, ih2]; rfl
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [compCoinToPrf, astCompM]
      rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast, ih1, ih2]; rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [compCoinToPrf, astCompM]
      rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast, ih]; rfl
  | consumeFirstM _ l _ mk ih =>
      dsimp only [compCoinToPrf, astCompM]
      rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast,
        ← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast, ih]; rfl
  | foldM _ l z _ ih =>
      dsimp only [compCoinToPrf, astCompM]
      rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast,
        ← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast, ih]; rfl

private theorem spkInitHaltedC_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam) ≤ 9800000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
  have h1 := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have h2 := astExprM_wk1Expr sp
  auto_ast

private theorem compLitW_spkInitHaltedC_le (idA idB : IdentityKey) :
    compLitW (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam) ≤ 400 := by
  rw [compLitW_eq_ast]
  let sp := TightAdviceAstBridge.litWSpec ASig AOps (extractPtPrfIface ℓ Pt)
  have h1 := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have h2 := astExprM_wk1Expr sp
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem spkStepHaltedC_sharp_cw_le (q qep : ℕ) :
    sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 318000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
  let spE := liftE2ESpec (extractPtPrfIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem compLitW_spkStepHaltedC_le {q qep : ℕ}
    (hbq : bits q ≤ 76) (hbc : bits qep ≤ 76) (hbc1 : bits (qep + 1) ≤ 76) :
    compLitW (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 18000 := by
  have hbq1 : bits (q + 1) ≤ 77 := (bits_succ_le q).trans (by omega)
  rw [compLitW_eq_ast]
  let sp := TightAdviceAstBridge.litWSpec ASig AOps (extractPtPrfIface ℓ Pt)
  let spE := liftE2ESpec (extractPtPrfIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

/-- **Sharp raw static cap** (`331M` bits, `762k` instrs) for `spkLeakRed` on
`dynSpkCompiledRedsTight` (definitionally equal to `(dynSessionRAMRedsTight ...).spk.spkLeakRed`). -/
theorem spkLeakRed_raw_cap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 331000000 762000
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRed := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, _, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  dsimp only [dynSpkCompiledRedsTight]
  refine spkLeakPt_sharp_of (M := 328500000) (L_lit := 19000) hWin hn hℓ hPt hw0 _
    (spkLeak_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q)
    ((dynSpkLeakRedTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans (by norm_num))
    (hop2Prf_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
      ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q)
    have hEqR : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) := by
      dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_spkInitHaltedC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    have hB := dynPatchInitOnlyRed_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (I := extractPtPrfIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (pe := TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (stbl := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt)
        (extractPtPrfBaseIface ℓ Pt))
      hℓ false sessPtTagLenSharp sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      liftOpMacroL_sessPt_sharp_le liftSampMacroL_ptStblPt_sharp_le (fun _ => le_rfl) R₀ hInst
    have hFin : sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
        (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
          ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q)).finish ≤ 500000 := by
      dsimp only [spkLeakRedRInProgHaltedReal, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
    have hI := spkInitHaltedC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    have hH := spkStepHaltedC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
      (Computational.Proofs.SessionCostedHalt.qepClamp qep q)
    refine hB.trans ?_
    rw [hEqR]
    dsimp only [spkLeakRedRInProgHaltedReal] at hFin ⊢
    omega
  · let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
      ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q)
    have hEqR : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) := by
      dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_spkInitHaltedC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsCompile.dynSpkLeakRedTier1]
    rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI := compLitW_spkInitHaltedC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    have hH := compLitW_spkStepHaltedC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hbq hbc hbc1
    have hF : compLitW (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q)).finish ≤ 100 := by
      dsimp only [spkLeakRedRInProgHaltedReal]; rw [compLitW_eq_ast]; auto_ast
    dsimp only [spkLeakRedRInProgHaltedReal] at hF ⊢
    omega

/-- **`SessChainBudget.tight36` `tierM1` static cap** (`900M` bits, `1,560k` instrs) for
`(dynSessionRAMRedsTight ...).spk.spkLeakRed`. -/
theorem spkLeakRed_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spk.spkLeakRed :=
  (spkLeakRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0).mono
    (by decide) (by decide)


/-! ## §4. Sharp Caps for `hop2PrgRedK` & `hop2PrfRedK` -/

private theorem instDynComp_patch_hop2InitBodyTrackC (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256,
      liftTy, stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE,
      initFixedSpkBobE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      idKeyPairLitE, idKeyLitE, liftExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_hop2InitPrfTrackC (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      drawBoolCoin, draw256Coin, atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }


private theorem hop2InitBodyTrackC_sharp_cw_le (idA idB : IdentityKey) (k : ℕ) :
    sharpCW sharpSampM Empty.elim
      (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k) ≤ 10000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap
    sharpSampM Empty.elim
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  auto_ast

private theorem compLitW_hop2InitBodyTrackC_le (idA idB : IdentityKey) (k : ℕ) :
    compLitW (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k) ≤ 400 := by
  rw [compLitW_eq_ast]
  let sp := TightAdviceAstBridge.litWSpec ASig AOps (coinOnlyIface ℓ Pt)
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hop2PrgStepTrackC_sharp_cw_le (q qep j : ℕ) :
    sharpCW sharpSampM Empty.elim
      (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep j) ≤ 818000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap
    sharpSampM Empty.elim
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem compLitW_hop2PrgStepTrackC_le {q qep j : ℕ}
    (hbq : bits q ≤ 76) (hbq1 : bits (q + 1) ≤ 76) (hbc : bits qep ≤ 76)
    (hbc1 : bits (qep + 1) ≤ 76) (hbj : bits j ≤ 5) :
    compLitW (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep j) ≤ 49000 := by
  have hbj1 : bits (j + 1) ≤ 6 := (bits_succ_le j).trans (by omega)
  rw [compLitW_eq_ast]
  let sp := TightAdviceAstBridge.litWSpec ASig AOps (coinOnlyIface ℓ Pt)
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hop2PrfStepTrackC_sharp_cw_le (q qep j : ℕ) :
    sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep j) ≤ 818000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap
    sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
  let spC := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap
    sharpSampM Empty.elim
  let spE := liftE2ESpec (extractPtPrfIface ℓ Pt) rfl sp
  let spEC := liftE2ESpec (coinOnlyIface ℓ Pt) rfl spC
  have hC2P := astCompM_compCoinToPrf_cw (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sharpOpMacroLDyn sharpOpWCap
    sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
  have hLE := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLEC := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl spC
  have hLCC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl spC
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hWEC := astExprM_wk1Expr spC
  have hWCC := astCompM_wk1Comp spC
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREC := astExprM_renExpr spC
  have hRCC := astCompM_renComp spC
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hREEC := astExprM_renExpr spEC
  have hRCEC := astCompM_renComp spEC
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem compLitW_hop2PrfStepTrackC_le {q qep j : ℕ}
    (hbq : bits q ≤ 76) (hbq1 : bits (q + 1) ≤ 76) (hbc : bits qep ≤ 76)
    (hbc1 : bits (qep + 1) ≤ 76) (hbj : bits j ≤ 5) :
    compLitW (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep j) ≤ 49000 := by
  have hbj1 : bits (j + 1) ≤ 6 := (bits_succ_le j).trans (by omega)
  rw [compLitW_eq_ast]
  let sp := TightAdviceAstBridge.litWSpec ASig AOps (extractPtPrfIface ℓ Pt)
  let spC := TightAdviceAstBridge.litWSpec ASig AOps (coinOnlyIface ℓ Pt)
  let spE := liftE2ESpec (extractPtPrfIface ℓ Pt) rfl sp
  let spEC := liftE2ESpec (coinOnlyIface ℓ Pt) rfl spC
  have hC2P := astCompM_compCoinToPrf_lit (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hLE := astExprM_liftExpr (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := extractPtPrfIface ℓ Pt) rfl sp
  have hLEC := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl spC
  have hLCC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl spC
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hWEC := astExprM_wk1Expr spC
  have hWCC := astCompM_wk1Comp spC
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREC := astExprM_renExpr spC
  have hRCC := astCompM_renComp spC
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hREEC := astExprM_renExpr spEC
  have hRCEC := astCompM_renComp spEC
  auto_ast

/-- **Sharp raw static cap** (`832M` bits, `1,915k` instrs) for `hop2PrgRedK j` on
`dynSpkCompiledRedsTight` (definitionally equal to `(dynSessionRAMRedsTight ...).spk.hop2PrgRedK j`). -/
theorem hop2PrgRedK_raw_cap {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1StaticCap 832000000 1915000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hbj : bits j ≤ 5 :=
    (ReductionDsl.bits_mono (by omega : j ≤ 16)).trans (by decide : bits 16 ≤ 5)
  dsimp only [dynSpkCompiledRedsTight, dynHop2CoinParamsTight]
  refine hop2Coin_sharp_of (M := 829000000) (L_lit := 50000) hWin hn hℓ hPt hw0 _
    (hop2Prg_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrgRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prg_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hEqR : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j := by
      dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    have hB := dynPatchInitOnlyRed_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (I := coinOnlyIface ℓ Pt)
      (E := Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
      (pe := Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt))
      (stbl := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
      hℓ true sessCoinTagLenSharp sharpSampM Empty.elim
      liftOpMacroL_sessCoin_sharp_le liftSampMacroL_ptStblCoin_sharp_le (fun g => Empty.elim g) R₀ hInst
    have hI := hop2InitBodyTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    have hH := hop2PrgStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hFin : sharpCW sharpSampM Empty.elim
        (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
          ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
    have hI' : sharpCW sharpSampM Empty.elim
        ((prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)).embedCoin
          (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j)) ≤
        10000000 := hI
    refine hB.trans ?_
    rw [hEqR]
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] at hFin ⊢
    omega
  · let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hEqR : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j := by
      dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrgRedKTier1]
    rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI := compLitW_hop2InitBodyTrackC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    have hH := compLitW_hop2PrgStepTrackC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hbq hbq1 hbc hbc1 hbj
    have hF : compLitW (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j).finish ≤ 100 := by
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; auto_ast
    have hI' : compLitW ((prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)).embedCoin
          (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j)) ≤ 400 := hI
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] at hF ⊢
    omega

/-- **`SessChainBudget.tight36` `tierM2` static cap** (`1,400M` bits, `2,600k` instrs) for
`(dynSessionRAMRedsTight ...).spk.hop2PrgRedK j`. -/
theorem hop2PrgRedK_tight36 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1StaticCap SessChainBudget.tight36.tierM2_B SessChainBudget.tight36.tierM2_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spk.hop2PrgRedK j) :=
  (hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj).mono
    (by decide) (by decide)

/-- **Sharp raw static cap** (`832M` bits, `1,915k` instrs) for `hop2PrfRedK j` on
`dynSpkCompiledRedsTight` (definitionally equal to `(dynSessionRAMRedsTight ...).spk.hop2PrfRedK j`). -/
theorem hop2PrfRedK_raw_cap {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1StaticCap 832000000 1915000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrfRedK j) := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hbj : bits j ≤ 5 :=
    (ReductionDsl.bits_mono (by omega : j ≤ 16)).trans (by decide : bits 16 ≤ 5)
  dsimp only [dynSpkCompiledRedsTight, dynHop2PtPrfParamsTight]
  refine hop2PtPrf_sharp_of (M := 829000000) (L_lit := 50000) hWin hn hℓ hPt hw0 _
    (hop2Prf_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrfRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prf_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hEqR : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j := by
      dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    have hB := dynPatchInitOnlyRed_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (I := extractPtPrfIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (pe := TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (stbl := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt)
        (extractPtPrfBaseIface ℓ Pt))
      hℓ true sessPtTagLenSharp sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      liftOpMacroL_sessPt_sharp_le liftSampMacroL_ptStblPt_sharp_le (fun _ => le_rfl) R₀ hInst
    have hI : sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j) ≤
        10200000 := by
      dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
      let sp := TightAdviceAstBridge.cWeightSpec (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM
        (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      let spC := TightAdviceAstBridge.cWeightSpec (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim
      have hC2P := astCompM_compCoinToPrf_cw (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sharpOpMacroLDyn sharpOpWCap
        sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
      have hWC := astCompM_wk1Comp sp
      have hRE := astExprM_renExpr sp
      have hRC := astCompM_renComp sp
      have hLEC := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl spC
      have hWEC := astExprM_wk1Expr spC
      have hREC := astExprM_renExpr spC
      auto_ast
    have hH := hop2PrfStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hFin : sharpCW sharpSampM (ptQWSharp ℓ Pt C K Dh encPt encT decT lam)
        (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
          ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
    refine hB.trans ?_
    rw [hEqR]
    dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed] at hFin ⊢
    omega
  · let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j
    have hEqR : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j := by
      dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
    have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
      rw [hEqR]
      exact instDynComp_patch_hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey j
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrfRedKTier1]
    rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI : compLitW (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam j) ≤ 400 := by
      rw [compLitW_eq_ast]
      let sp := TightAdviceAstBridge.litWSpec (atomicSig ℓ Pt)
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      let spC := TightAdviceAstBridge.litWSpec (atomicSig ℓ Pt)
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      have hC2P := astCompM_compCoinToPrf_lit (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      have hWC := astCompM_wk1Comp sp
      have hRE := astExprM_renExpr sp
      have hRC := astCompM_renComp sp
      have hLEC := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl spC
      have hWEC := astExprM_wk1Expr spC
      have hREC := astExprM_renExpr spC
      auto_ast
    have hH := compLitW_hop2PrfStepTrackC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hbq hbq1 hbc hbc1 hbj
    have hF : compLitW (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) j).finish ≤ 100 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; auto_ast
    dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed] at hF ⊢
    omega

/-- **`SessChainBudget.tight36` `tierM2` static cap** (`1,400M` bits, `2,600k` instrs) for
`(dynSessionRAMRedsTight ...).spk.hop2PrfRedK j`. -/
theorem hop2PrfRedK_tight36 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1StaticCap SessChainBudget.tight36.tierM2_B SessChainBudget.tight36.tierM2_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spk.hop2PrfRedK j) :=
  (hop2PrfRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj).mono
    (by decide) (by decide)

/-! ## §5. Combined 4-Field SPK Bundle at `SessChainBudget.tight36` -/

/-- All 4 SPK fields of `SessRedsStaticCapsAt SessChainBudget.tight36 qep q (dynSessionRAMRedsTight ...)`. -/
theorem dynSpkReds_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := SessChainBudget.tight36
    Red1StaticCap B.tierM1_B B.tierM1_L D.spk.spkLeakRed ∧
      Red1StaticCap B.tierXS_B B.tierXS_L D.spk.spkLeakRedU ∧
      (∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrgRedK j)) ∧
      (∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrfRedK j)) :=
  ⟨spkLeakRed_tight36 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    Computational.Proofs.WordRAM.Session.TightAdviceS1.spkLeakRedU_tight36 hWin hℓ hPt C K Dh
      encPt encT decT lam hw0,
    fun _ hj => hop2PrgRedK_tight36 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
    fun _ hj => hop2PrfRedK_tight36 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj⟩

end SharedSharpWeights

end Computational.Proofs.WordRAM.Session.TightAdviceSpk
