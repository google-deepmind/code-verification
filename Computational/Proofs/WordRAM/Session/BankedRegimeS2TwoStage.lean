/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessCoin2Spec, SessAdv2Spec, sessAllPrimCap, sessPhaseTimePrg2, sessPhaseTimeMulti, sessPubAnsCap, sessPubQPred, sessQueryMaxPub, sessSlotAnsCap, sessSlotQPred, sessQueryMaxSlot appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorem signatures
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unified `#22` Slice `s2` Two-Stage `Fs` Closers (`BankedRegimeS2TwoStage`)

**Not trusted.** Unified closure for all four two-stage `D.fs` Word-RAM
reductions (`prgRedZero m`, `prgRedAuth m`, `multiRed la`, `multiRedAuth la`)
via a single interface-parametric 6-phase execution engine (`Ts2WireCerts.exec_6phases`),
shared structural/cost/budget/closure pipelines, and a unified 6-arm
`hybHandlePreC` exact-extra theorem.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage

open Computational.Proofs.ReductionDsl.FsAtomicBounds (HybOps' MultiRedIface' compCostBoundUB
  exprCostBoundUB hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybResumeC_cost_le multiQC
  multiQueryMacro_cost_le multiSC multiSampMacro_cost_le prgSC prgSampMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybOpMacro hybToDen
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound
  compWkTop1 compilePureComp compilePureExpr compilePureTwoStageRed exprCostBound
  mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  eqPlainExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ
  TEmbed liftC liftC_cost_le_add liftE ovC ovG qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC
  QueryCodeCanonOn WireQDom compQFit_of_queriesIn wireQDom_bind_iff wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW
  exprFitsW gsupp numRegs regFp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
  (inlWireImpl wireEval_inlR)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec layNoNatTag
  ptEncDomSer regQ_ge13 sessDomSer_bits_coin symOpDomSer tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_exactXSum
  comp_queries_le_add_tags comp_queries_mono_tags comp_queries_one_le_cost exactXSum
  exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_renameM_eq
  hybOpMacro_eDepth_le_local hybOpMacro_lift_le_local inlR_renameM_comm
  noLIdsC_compilePureComp noLIdsC_liftStaticC noLIdsC_multiQueryMacroExt
  noLIdsC_multiSampMacroExt noLIdsE_hybOpMacroExt queries_inlR_zero_samp
  queries_renameM_eq wCost_of_compXBSum_div wCost_wireEval_queries_tag
  wCost_zero_of_one_zero wTagGame wTagPrim wTag_one_le_add)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
  (compileRed2B_nativeRC2_eq_mk exprFitsW_isCompromisedE_local fs2Kit_cost_elimDyn_le
  fs2Kit_elimDynRed2_phase_eqs fs2Kit_elimDynRed2_wrappers fs2Kit_elimDyn_transfer
  fs2Kit_hyb_callPair_exactXSum_le fs2Kit_hyb_caseStep_exactXSum_eq fs2Kit_hyb_cr_hybCompOK
  fs2Kit_hyb_hOK_le fs2Kit_layoutOK_of_elimDyn2 fs2Kit_lift_twoStage_phases
  fs2Kit_queries_elimDyn_eq fsRatchetRTSer_bits_len_le_sessPubAnsCap_local
  fsRatchetRTSer_encode_sigma_eq_local hybHandlePreC_cDepth_cBranches_le
  hybResumeC_cDepth_cBranches_le ite_neg_local ite_pos_local mul_1024_wtExtra_le_fsCoinQC_XQ
  mul_1024_wtExtra_le_slotOtccaQC_XQ nat_encode_len_le_130 nativeRC2_compilePhase_and_fuel
  ovE_sampleIdeal_ret_le_2500 sessPubQPred_to_pubQIn ts2_hQok ts2_phase_cd ts2_phase_fin
  ts2_phase_init ts2_phase_post ts2_phase_pre ts2_phase_res twoStageRed_mk_eq_phases
  wrap2_chDone wrap2_finish wrap2_handlePost wrap2_handlePre wrap2_init wrap2_resume)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
  (gsupp_ret_eq liftC_queries_game_eq liftE_queries_game_zero queries_congr_wQ ren2_env_eq ren3_env_eq
  sessAllPrimCap_eq_local shortAnsNonemptyAt_sum_default)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (primCanonC_mono_time
  qfree_pqLenGuardBlk queryPrimCanonClamp_cap)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q
  primQWithin_restrictAnsAt_iff_wCost2 splitQWithin_restrictAnsAt_iff_wCost3
  wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (GameAnsOK SessAdv2Spec
  SessCoin2Spec TwoStagePrePost sessAdv2Spec_hQOutSem_of_qGame_le sessAllPrimCap
  sessAllPrimCap_ge_1024 sessPhaseTimeMulti sessPhaseTimePrg2 sessPubAnsCap sessPubQPred
  sessQueryMaxFs sessQueryMaxPub sessQueryMaxSlot sessSendMaxPub sessSendMaxSlot
  sessSlotAnsCap sessSlotAnsCap_pos sessSlotQPred sessSlotQPred_encode_le
  shortAnsNonemptyAt_sessPrim_of_ge_1024)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
  (asmCompileComp_canonSum_on sessAllPrimCap_le_fsPrimAnsCap shortAnsAt_to_fsSlotPadA
  slotOtccaQC_canonOn stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey
  dynExtOps dynInTy elimDynComp elimDynRed2 instDynComp instDynExpr instDynRed2 noLIdsC
  pureOpLiftFs ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsMultiRedAuthExt
  dynFsMultiRedAuthExt_inst_fs dynFsMultiRedAuthR_ops dynFsMultiRedExt
  dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsPrgRedAuthExt
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZeroExt
  dynFsPrgRedZeroExt_inst_fs dynFsPrgRedZeroR_ops multiMacroBundleExt
  prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK2)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cost_inlR env_get_zero
  gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp reSampC_renameM unpadEC
  wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (liftE_of_qFree
  pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest2 fsPadIface fsPadSurj
  fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsDst fsFB
  fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap nativeRC2 slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_ok35
  fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsPreOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC cleanE
  liftC_compilePureComp_cost_le5 noOpE)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn liftC_reSampC_cost slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK
  RatchetTagMatch cBranches cDepth cDepth_compilePureComp_le_branches
  compReq_asm_le_cDepth eBranches eDepth fits_of_lt_2pow64 fsEMF_sigParse_eq_fsEMF0
  fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok
  fsRatchetRTSer_tS_ok inOK_fsHB_of_le qFree_of_noOpE)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost
  HybReach1 HybReach2 HybReachP HybRecOK HybSlotOK HybStT anyInTransitE_ok
  challengeBody_compXBSum coinSampleIdeal_ok coinSampleIdeal_sum
  corruptReceiverResumeBody_ok corruptSenderBody_ok deliverBody_ok exprExtra_of_noOpE
  findInTransitE_ok genUpToC_ok hybCompOK hybCompXBSum hybHandlePreC_ok
  hybResumeC_ok hyb_reachOK2QYT injectBody_ok liftC_bind_hyb_ok liftC_callC_noOpE_ok
  liftC_caseOpt_hyb_ok liftC_ite_hyb_ok liftC_ret_hyb_ok liftC_ret_noOpE_hyb_ok
  liftC_sampleBool_hyb_ok liftE_caseOpt_hyb_ok liftE_compileOp_ok liftE_ite_hyb_ok
  liftE_noOpE_hyb_ok mkHybMacroBundle multiInit_ok noOpE_compilePureExpr op_aeadDec_ok
  otSpecialDecC_ok otSpecialEncC_ok otSpecialEncC_sum prependNewSkippedBody_ok
  prgInit_ok prgQueryM prgQueryOps prgSampL prgSampOps slotQueryM slotQueryOps slotSampL
  slotSampOps slotSampleIdeal_ok slotSampleIdeal_sum transmitBody_compXBSum
  valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit
  SlotAdBound WireSaltCtBound coinLiftKit encode_wireSaltCtOfV_len fig8PubAdBound_mono
  fig8PubAdBound_of_enc_len fsEMF0_opX_le_fsSiteOpX liftC_noStbl_renameM plainEq_op_ok
  pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit qFree_renameM
  slotLiftKit slotLiftKit_queryDec_ok valFitsW_bv256 wireSaltCtBound_mono)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR
  coinWireAnsA flatDesConst fsCoinPadA fsSlotPadA padDomCodec padPairCodec
  redQueriesIn2_liftRestRed2_isLeft sLayPt_desFOKN_flat slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV
  slotOtccaWireBij wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose
  (compileExpr_fsEMF97_okT ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (RedGenOK2HTSum
  dynMultiRedAuth_genHTSum dynMultiRed_genHTSum dynPrgRedAuth_genHTSum
  dynPrgRedZero_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchetCCC
  fsRatchetCCF fsRatchetCCI fsRatchetCCO fsRatchetCCP fsRatchetCCR)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open _root_.CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  beqBoolE callC callE chainFromBody chainFromC challengeBody
  corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody
  encIdxBody eqAdE eqCE eqME findInTransitBody findInTransitE genStepKcBody genUpToBody
  genUpToC hsB hsCorrAt hsEnded hsInTransit hsKeysT hsLf hsTy hsWin
  hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE
  injectBody isCompromisedBody isCompromisedE mkHS orE otSpecialDecC
  otSpecialEncC prependNewSkippedBody recAd recCt recMatchesE recMsg recTy
  receiveBody removeFromTransitE revealBody senderKeyBody slotTy stTy transmitBody)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface otccaOps)
open CryptoGames.PRG.Costed (prgIface prgOps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (LCt)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum evalRAMPhase packBits stepFuel)
open _root_.ReductionDsl (AtomicBaseUnif BV256 Comp Env Expr GameCodec Iface OTCCATag Ops Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var atomicFsOps atomicSig bits coinOnlyBaseIface
  fig8PubAdOfV fig8PubAdV fsaeadRatchetCodec lctV liftRen slotAdOfV
  slotOtccaTargetIface unifSamplers wireSaltCtV)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)

/-! ## §0. Shared Context, Abbreviations, Coin Canon, and Small Bridges -/

local notation "cPSC" => clampedProtoSignalCodec
local notation "dId" => idsOf defaultIdKey defaultIdKey

private structure Ts2Ctx (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] : Prop where
  win : RAMWordWindow w
  law : LawfulBitCodec Pt
  ptF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red

section Ts2CtxHelpers
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt]

private theorem Ts2Ctx.hw0 (ctx : Ts2Ctx ℓ w n_red qep q Pt) : 0 < w := pos_of_ramWordWindow ctx.win

private theorem Ts2Ctx.hqR32 (ctx : Ts2Ctx ℓ w n_red qep q Pt) : fsQ q < 2 ^ 32 :=
  lt_trans (fsQ_lt_pow31 ctx.hq32).1 (by decide)

private theorem Ts2Ctx.hFit (ctx : Ts2Ctx ℓ w n_red qep q Pt) {n : ℕ}
    (h : n < 2 ^ 64 := by decide) : Fits w n :=
  fits_of_lt_2pow64 ctx.win h

private abbrev adv2MSlot (q : ℕ) (la : Bool) : ℕ :=
  if la then fsQ q + (maxForwardJumps + 1) else fsQ q

private theorem Ts2Ctx.hmSlot60 (ctx : Ts2Ctx ℓ w n_red qep q Pt) (la : Bool) :
    adv2MSlot q la < 2 ^ 60 := by
  have := ctx.hqR32
  change (if la then fsQ q + (25000 + 1) else fsQ q) < 2 ^ 60
  split_ifs
  all_goals omega

private theorem Ts2Ctx.hbCap (_ctx : Ts2Ctx ℓ w n_red qep q Pt) :
    ∀ o x, fsCov o = true →
      (fun pq : (sessPrimSpec ℓ Pt).Domain => sessAllPrimCap ℓ pq.1) ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
  fun o _ ho => (sessAllPrimCap_eq_local ℓ o).symm.trans_le (sessAllPrimCap_le_fsPrimAnsCap ho)

end Ts2CtxHelpers

private abbrev AtOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  atomicFsOps ℓ Pt C encT

private abbrev RCd (ℓ : ℕ) (Pt : Type) [BitCodec Pt] := fsaeadRatchetCodec ℓ Pt

private abbrev LAe (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  lAeadR C cPSC ℓ encT idOf

private abbrev LPrg (C : Crypto) := lChainPRG C.F

private abbrev LId (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) := lIdeal C cPSC ℓ encT

private abbrev HybTy (ℓ : ℕ) (Pt : Type) (t : Ty (HSig0 Pt ℓ)) := mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t

private abbrev HybCtx (ℓ : ℕ) (Pt : Type) (Γ : List (Ty (HSig0 Pt ℓ))) :=
  mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ

private abbrev T2E (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev HybI {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev C2I0 (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp (prgIface (HSig0 Pt ℓ))
    (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct) (LId ℓ Pt C encT) 1)

private abbrev A2IOt0 (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (LId ℓ Pt C encT) 1

private abbrev A2IOt (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) := HybI (A2IOt0 ℓ Pt C encT)

private abbrev OptP {α : Type} (o : Option α) (P : α → Prop) : Prop := Option.elim o True P

private theorem qFree_of_noOpE_pure {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ t} {e : Expr O₁ Γ t} (h : noOpE e = true) : qFree tbl (compilePureExpr M e) = true :=
  qFree_of_noOpE tbl (noOpE_compilePureExpr M h)

private abbrev Cost6Le (qF off cI cP cC cR cO cF : ℕ) : Prop :=
  cI ≤ 5 * (500 + qF) + off ∧ cP ≤ 5 * (60000000 + 2000 * qF) + off ∧
  cC ≤ 50 + off ∧ cR ≤ 5 * (20000 + 12000000 * qF) + off ∧ cO ≤ 100 + off ∧ cF ≤ 500 + off

section AbbrevsBitCodec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}

private abbrev Ts2Red (O : Ops (atomicSig ℓ Pt)) {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (rIn : Ty (atomicSig ℓ Pt)) :=
  TwoStageCostedReduction O I (FsPubG Pt ℓ) (RCd ℓ Pt) rIn .unit .bool .unit .unit .bool

private abbrev HybSL {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  (s : I₀_hyb.smp.Samp) → Comp (AtOps ℓ Pt C encT) I₀
    [HybTy ℓ Pt (I₀_hyb.smp.sDom s)] (HybTy ℓ Pt (I₀_hyb.smp.sTy s))

private abbrev HybQM {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  (g : I₀_hyb.Tag) → Comp (AtOps ℓ Pt C encT) I₀
    [HybTy ℓ Pt (I₀_hyb.dom g)] (HybTy ℓ Pt (I₀_hyb.cod g))

private abbrev PhaseCost6 {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)} (qF off : ℕ) (R : Ts2Red (AtOps ℓ Pt C encT) I rIn) : Prop :=
  Cost6Le qF off R.init.cost R.handlePre.cost R.chDone.cost R.resume.cost R.handlePost.cost R.finish.cost

private abbrev PhaseQ0 {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)} (R : Ts2Red (AtOps ℓ Pt C encT) I rIn) : Prop :=
  R.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  R.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.finish.queries (fun _ => 1) (fun _ => 0) = 0

private abbrev PhaseQG {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)} (wG : I.Tag → ℕ) (R : Ts2Red (AtOps ℓ Pt C encT) I rIn) : Prop :=
  R.init.queries wG (fun _ => 0) = 0 ∧ R.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
  R.chDone.queries wG (fun _ => 0) = 0 ∧ R.resume.queries wG (fun _ => 0) = 0 ∧
  R.handlePost.queries wG (fun _ => 0) = 0 ∧ R.finish.queries wG (fun _ => 0) = 0

variable {w n_red q : ℕ} [Zero Pt]

private abbrev KitRL {hw0 : 0 < w} (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    {rIn : Ty (atomicSig ℓ Pt)} (R : Ts2Red (AtOps ℓ Pt C encT) K.I₀ rIn) :=
  liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0) R)

private abbrev C2RL (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256)) :=
  fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))

private abbrev A2I0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw0 : 0 < w) :=
  slotOtccaTargetIfaceR ℓ Pt w hw0

private abbrev A2I (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)

private abbrev A2ExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) .unit

private abbrev A2RL (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R : A2ExtRed ℓ Pt C encT) :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))

private abbrev Ts2CompiledAt {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw0 : 0 < w) {rIn : Ty (atomicSig ℓ Pt)} (hInAdm : adm ℓ Pt rIn = true)
    (E : ExtCode (AtOps ℓ Pt C encT)) (EC : ExtCodeC (AtOps ℓ Pt C encT) I)
    (RL : Ts2Red (AtOps ℓ Pt C encT) I rIn) (xI xP xC xR xO xF : ℕ) : TwoStageRAMTransducer :=
  compileRed2B 35 w E EC RL
    (nativeRC2 E EC RL (fsRatchetCCI ℓ Pt rIn (adm_noTbl _ hInAdm) w hw0)
      (fsRatchetCCP ℓ Pt w hw0 n_red q) (fsRatchetCCC ℓ Pt w hw0)
      (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
      (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI xP xC xR xO xF)

end AbbrevsBitCodec

section AbbrevsHyb
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec.{0, 0} ι}

private abbrev coinSampId (idOf : Party → IdentityKey) :
    ∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
      Comp (HOps0 C ℓ encT idOf) (HybI (C2I0 ℓ Pt C encT)) Δ (.base .ct) :=
  fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := HybI (C2I0 ℓ Pt C encT))
    (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia

private abbrev advSampId (idOf : Party → IdentityKey) :
    ∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
      Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ (.base .ct) :=
  fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT)
    (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia

private abbrev advSEnc (idOf : Party → IdentityKey) :=
  some (fun {Δ} => otSpecialEncC (Γ := Δ) (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (LId ℓ Pt C encT) 1)

private abbrev advSDec (idOf : Party → IdentityKey) :=
  some (fun {Δ} => otSpecialDecC (Γ := Δ) (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (LId ℓ Pt C encT) 1)

private structure HybCfg [BitCodec Pt] (idOf : Party → IdentityKey)
    (I₀' : Iface (HSig0 Pt ℓ) T) (I₂ : Iface (atomicSig ℓ Pt) T) (rInH : Ty (HSig0 Pt ℓ)) where
  sMac : HybSL (C := C) (encT := encT) I₂ (HybI I₀')
  qMac : HybQM (C := C) (encT := encT) I₂ (HybI I₀')
  jPos : ℕ
  mSlot : ℕ
  la : Bool
  slotE : Expr (HOps0 C ℓ encT idOf) [.bool, rInH] slotTy
  sampId : ∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
    Comp (HOps0 C ℓ encT idOf) (HybI I₀') Δ (.base .ct)
  sEnc : Option (∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
    Comp (HOps0 C ℓ encT idOf) (HybI I₀') Δ (.base .ct))
  sDec : Option (∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
    Comp (HOps0 C ℓ encT idOf) (HybI I₀') Δ (.opt (.base .msg)))

section HybCfgOps
variable [BitCodec Pt] {idOf : Party → IdentityKey} {I₀' : Iface (HSig0 Pt ℓ) T}
  {I₂ : Iface (atomicSig ℓ Pt) T} {rInH : Ty (HSig0 Pt ℓ)}

private abbrev HybCfg.MB (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rInH) :
    PureMacroBundle (HOps0 C ℓ encT idOf) (AtOps ℓ Pt C encT) (HybI I₀') I₂ :=
  { baseTy := hybBaseTy
    toDen := hybToDen
    opMacro := hybOpMacro C ℓ encT idOf
    sampMacro := G.sMac
    queryMacro := G.qMac }

private abbrev HybCfg.cInit (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rInH) :
    Comp (HOps0 C ℓ encT idOf) (HybI I₀') [rInH] (.prod .unit stTy) :=
  .bind (Comp.sample (I := HybI I₀') (Sum.inr .bool) .unit) (.ret (.pair .unit (.pair (initHSE .v0) G.slotE)))

private abbrev HybCfg.cPre (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rInH) (qR : ℕ) :
    Comp (HOps0 C ℓ encT idOf) (HybI I₀') [stTy, ratchetQ]
      (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) :=
  hybHandlePreC (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I₀ := I₀') maxForwardJumps qR G.jPos G.mSlot G.la
    G.sampId G.sEnc G.sDec

private abbrev HybCfg.coreRed (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rInH) (qR : ℕ) (isAuth : Bool) :
    TwoStageCostedReduction (HOps0 C ℓ encT idOf) (HybI I₀') _ ratchetCodec rInH .unit .bool .unit .unit .bool :=
  let ae := LAe ℓ Pt C encT idOf
  let prg := LPrg C
  { σ := stTy
    π := .unit
    init := G.cInit
    handlePre := G.cPre qR
    chDone := hybChDoneC (I := HybI I₀') ae prg 1 1
    resume := hybResumeC (I₀ := I₀') ae prg 1 1 maxForwardJumps qR G.la
    handlePost := hybHandlePostC (I := HybI I₀') ae prg 1 1
    finish := if isAuth then hybFinishAuthC (I := HybI I₀') (ae := ae) (G := prg) (kPRG := 1) (kAEAD := 1)
      else hybFinishC (I := HybI I₀') ae prg 1 1 G.la }

private abbrev HybCfg.compile (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rInH) (qR : ℕ) (isAuth : Bool) :
    Ts2Red (AtOps ℓ Pt C encT) I₂ (HybTy ℓ Pt rInH) :=
  compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := rInH) (RCd ℓ Pt) G.MB (G.coreRed qR isAuth)

end HybCfgOps

private abbrev coinHybCfg [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (m : ℕ) :
    HybCfg (C := C) (encT := encT) idOf (C2I0 ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      (.prod (.base FSort.ss) (.base FSort.rs)) where
  sMac := (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro
  qMac := (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
  jPos := m / 2
  mSlot := 0
  la := isLookaheadHop m
  slotE := .inr (.inr (.pair (.nat (m / 2)) .v1))
  sampId := coinSampId idOf
  sEnc := none
  sDec := none

private abbrev advHybCfg [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (la : Bool) :
    HybCfg (C := C) (encT := encT) idOf (A2IOt0 ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) .unit where
  sMac := (multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro
  qMac := (multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
  jPos := if la then qR + (maxForwardJumps + 1) else qR
  mSlot := if la then qR + (maxForwardJumps + 1) else qR
  la := la
  slotE := .inl .unit
  sampId := advSampId idOf
  sEnc := advSEnc idOf
  sDec := advSDec idOf

end AbbrevsHyb

private abbrev All6 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut chI chO out : Ty S}
    (P : ∀ {Γ t}, Comp O I Γ t → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut chI chO out) : Prop :=
  P R.init ∧ P R.handlePre ∧ P R.chDone ∧ P R.resume ∧ P R.handlePost ∧ P R.finish

private abbrev HTrQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.base FSort.msg)

private abbrev HChQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))

private abbrev HDlQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))

private abbrev HR4 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum HDlQ HDlQ

private abbrev HR3 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit HR4

private abbrev HR2 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit HR3

private abbrev HR1 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum HChQ HR2

private abbrev PubAd (Pt : Type) := Header Pt × LibsignalMsgPublicPart

private abbrev DlIjΓ {ℓ : ℕ} {Pt : Type} : List (Ty (HSig0 Pt ℓ)) := [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ]

private abbrev dlIjEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (isIj : Bool)
    (a : PubAd Pt) (c : ℕ × LCt) (s : (HybStT ℓ Pt).denote) :
    Env (HybCtx ℓ Pt DlIjΓ) :=
  let v := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
  let s4 := if isIj then .inr v else .inl v
  .cons v (.cons s4 (.cons (.inr s4) (.cons (.inr (.inr s4)) (.cons (.inr (.inr (.inr s4)))
    (.cons s (.cons ((RCd ℓ Pt).qenc (if isIj then .inr (a, c) else .inl (.inr (a, c)))) .nil))))))

private def coinQBufOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : ℕ → List Bool → Prop :=
  fun rawLen qbs =>
    ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length

private def slotQDom2 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n_out : ℕ)
    (qPredOut : (SlotG Pt ℓ).Domain → Prop) :
    ∀ g : (A2I ℓ Pt C encT w hw0).Tag, ((A2I ℓ Pt C encT w hw0).dom g).denote → Prop
  | .inl (.inr (.inr g₀)), x =>
      let gq := (slotOtccaWireBij ℓ Pt).toQ g₀ x
      qPredOut gq ∧ (BitCodec.encode gq).length ≤ n_out
  | _, _ => True

private def advCapPair (ℓ n_red : ℕ) : ℕ := sessQueryMaxFs ℓ n_red + 2 ^ 15

private def coinXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * sessQueryMaxPub ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private def advXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * advCapPair ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private def advXR_tight (q : ℕ) : ℕ := 33000000000 * fsQ q + 2 ^ 20

private abbrev Fuel6Le (ℓ n_red q tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR : ℕ) : Prop :=
  tI ≤ 2 ^ 20 + 35 * cI + xI + 2 ^ 16 + 64 ∧
  tP ≤ fsOtherTD ℓ n_red + 35 * cP + xP + fsOtherTS ℓ q + 64 ∧
  tC ≤ 2 ^ 20 + 35 * cC + 0 + 2 ^ 16 + 64 ∧
  tR ≤ 2 ^ 20 + 35 * cR + xR + fsOtherTS ℓ q + 64 ∧
  tO ≤ fsOtherTD ℓ n_red + 35 * cO + 0 + fsOtherTS ℓ q + 64 ∧
  tF ≤ 2 ^ 20 + 35 * cF + 0 + 2 ^ 16 + 64

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote) :=
  coinDomCodecR ℓ Pt C encT w hw0

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ q' : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
        ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q') :=
  coinPairCodecR ℓ Pt C encT w hw0

section CoinCanon
variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}

private theorem fsCoinQC_canonOn [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hw192 : w ≤ 192) (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q → Prop) :
    QueryCodeCanonOn (O := AtOps ℓ Pt C encT) P (fun _ _ => True)
      (coinQBufOK ℓ Pt) w (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n) 35
      (fun g => g.isLeft = true) (fsCoinQC ℓ Pt C encT w hw0 n) := by
  let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let B := fsCoinBijR ℓ Pt C encT w hw0
  let A := fsCoinPadA ℓ Pt C encT w hw0 n
  have hDomL := lawful_sessPrimDomain ℓ Pt hPtL
  have hArm (o : { o : (AtOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true })
      (sOp : SessOp) (ser : NSerI w (aEnc ℓ Pt) regQ (I_coin.dom (.inl (.inl o))) [])
      (hadm : adm ℓ Pt (I_coin.cod (.inl (.inl o))) = true)
      (hProps : let gTag : I_coin.Tag := .inl (.inl o)
        let tCod := I_coin.cod gTag
        let hnt := adm_noTbl tCod hadm
        let cap := fsPrimAnsCap ℓ n sOp
        tyFlat tCod = true ∧ layNoNatTag (sLayPt ℓ Pt tCod hnt) = true ∧ flatDesConst tCod ≤ 1024 ∧
        (∀ x y, A gTag x y ↔ coinWireAnsA hw0 cap gTag x y) ∧
        (∀ x (y : tCod.denote),
          BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q) =
          BitCodec.encode (B.toQ gTag x) ++ (instBitCodecSessCod ℓ Pt (B.toQ gTag x).1).encode (B.ansFwd gTag x y)) ∧
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1 =
          codeQueryN (nwSerCode ser regX) (pqLenGuardBlk cap) (sLayPtDesCode w hw0 tCod hnt) (5 + ser.len + 5) 5 ∧
        (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 = (5 + ser.len + 5) + 5 + sLayPtDesLen w hw0 tCod hnt + 12 ∧
        ∀ x (y : tCod.denote), layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
          (instBitCodecSessCod ℓ Pt (B.toQ gTag x).1).encode (B.ansFwd gTag x y))
      (hbits : ∀ x, ser.bits x = BitCodec.encode (B.toQ (.inl (.inl o)) x))
      (hTime : ∀ x, 2 * (5 + ser.time x + 5) + ((ser.bits x).length + fsPrimAnsCap ℓ n sOp) + 4 +
          (66 * fsPrimAnsCap ℓ n sOp + 2 ^ 16) + 12 ≤
        35 * I_coin.qCost (.inl (.inl o)) + (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) :
      PrimCanonC (O := AtOps ℓ Pt C encT) P (fun _ _ => True) (coinQBufOK ℓ Pt) w (aEnc ℓ Pt) A
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
        (fun _ => Comp.query (I := I_coin) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * I_coin.qCost (.inl (.inl o)) + (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
    obtain ⟨hfl, hno, hfc, hAg, hSp, hCode, hLen, hLay⟩ := hProps
    let gTag : I_coin.Tag := .inl (.inl o)
    let cap := fsPrimAnsCap ℓ n sOp
    let tCod := I_coin.cod gTag
    let hnt := adm_noTbl tCod hadm
    rw [hCode, hLen]
    exact primCanonC_mono_time ((queryPrimCanonClamp_cap (O := AtOps ℓ Pt C encT) (I := I_coin) (enc := aEnc ℓ Pt)
      (A := A) (A₀ := coinWireAnsA hw0 cap) (A_g := coinWireAnsA hw0 cap) (clampTag := fun _ _ a => a)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (ser.bits x) ∧ n0 = (ser.bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap) (L := fun x => (ser.bits x).length + cap)
      hw0 gTag (fun _ a => a) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun x a ha => ⟨(hAg x a).mp ha, rfl⟩) (fun x a ha => (hAg x a).mpr ha)
      (nwSerCode_length ser regX) (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt)
      (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 ser RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)), hp.2.trans (congrArg List.length (hbits x))⟩)
      (fun x => by simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ [])
      (fun p o1 hblk => lenGuardOK
        (fun g x y => ((instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y)).length)
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => List.length_append)
        (hcapP sOp) hblk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun p o1 hb hblk => sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
        (fun i hi => keep_fp_st_ok i (Or.inl hi)) (fun _ => 66 * cap + 2 ^ 16) _
        (fun bs v ⟨hbs, hle⟩ => ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapP sOp) (hbs ▸ hle)), by
          dsimp only [tCod, gTag] at *
          omega⟩) hblk)
      (fun x y hy => ⟨_, ⟨(hLay x y).symm, hy⟩, hy, hSp x y⟩)
      (fun x y hy => by
        rw [hSp x y, List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2 P (fun _ _ => True)
        (coinQBufOK ℓ Pt) (fun x _ => ⟨B.toQ gTag x, rfl, rfl⟩)) hTime
  rintro ((⟨_ | (⟨⟩ | symOp), ho⟩ | ⟨_, hs⟩ | g₀) | r) hU
  · exact nomatch ho
  · exact hArm ⟨.inr (.inl .ptEncPk), ho⟩ .ptEnc (ptEncDomSer w regQ_ge13 []) rfl
      ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, rfl, rfl,
        fun _ y => (sLayPt_layEnc_eq_sLay _ (adm_noTbl _ rfl) y).trans (sessCodLay_layEnc .ptEnc y)⟩
      (sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl) (fun x => by
        dsimp only [fsCovPrimCode, ptEncDomSer]
        omega)
  · refine hArm ⟨.inr (.inr symOp), ho⟩ (.sym symOp) (symOpDomSer w regQ_ge13 [] symOp) (by
      cases symOp
      all_goals rfl) ?_ (sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl) (fun x => by
      dsimp only [fsCovPrimCode, symOpDomSer]
      omega)
    have h2 := sessCodLay_layEnc (ℓ := ℓ) (Pt := Pt) (.sym symOp)
    cases symOp
    all_goals
      exact ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, rfl, rfl,
        fun _ y => (sLayPt_layEnc_eq_sLay _ (adm_noTbl _ rfl) y).trans (h2 y)⟩
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

end CoinCanon

/-! ## §1. Structural Depth, `LayoutOK`, Static/Dynamic Costs, Queries, & Budgets -/

section Sec1
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

private def ExtTs2Structural
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) I₀ rIn) : Prop :=
  All6 (fun c => noLIdsC c = true) R_ext ∧
  All6 (fun c => cDepth c ≤ 450) (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext)

private theorem layoutOK_of_extTs2Structural {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (hw64 : 64 ≤ w) (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    (sc : SampCode K.padI) (qc : QueryCode K.padI) (hscR : ∀ s, sc.rS s ≤ 5) (hqcR : ∀ g, qc.rQ g ≤ 5)
    {rIn : Ty (atomicSig ℓ Pt)} (R_ext : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) K.I₀ rIn)
    (hStr : ExtTs2Structural R_ext) (hEC : K.EC = asmExtCodeC sc qc concreteCompMapCfmCode := by rfl) :
    All6 (fun c => LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (T2E ℓ w Pt C encT) K.EC c))
      (KitRL K (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext)) := by
  have hExtR : ExtR 7 (T2E ℓ w Pt C encT) := by
    rw [T2E, fsEMF_eq_fsEMF0]
    exact fsEMF0_extR ℓ Pt C encT w hw64
  exact fs2Kit_layoutOK_of_elimDyn2 K (T2E ℓ w Pt C encT)
    (fun {Γ t} cm => hEC ▸ compReq_asm_le_cDepth _ hExtR sc qc hscR hqcR cm) R_ext hStr.1 hStr.2

omit [Zero Pt] in
private theorem cDepth_sampleIdealComp_le [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ} (b : AtomicBaseUnif), Comp (AtOps ℓ Pt C encT) I Γ (.base b.sort))
    (hSamp : ∀ {Γ} (b : AtomicBaseUnif), cDepth (sampU (Γ := Γ) b) = 2) :
    cDepth (sampleIdealComp ℓ Pt C encT sampU) ≤ 35 := by
  dsimp only [sampleIdealComp, sampleU64Comp, signalEncodeSerOnlyExpr, exprWkTop1, Expr.renameM,
    lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, cDepth, eDepth]
  rw [hSamp .bv128]
  decide

private abbrev gTs2 {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (P : Prop) [Decidable P] (R : Ts2Red O I rIn) : Ts2Red O I rIn :=
  guardTwoStageRed P R .unit (.inl .none) .unit (.bool false)

omit [Zero Pt] in
private theorem extHybStructural_of [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₀' : Iface (HSig0 Pt ℓ) T}
    {I₂ : Iface (atomicSig ℓ Pt) T} {rInH : Ty (HSig0 Pt ℓ)} (P : Prop) [Decidable P]
    (G : HybCfg (C := C) (encT := encT) dId I₀' I₂ rInH)
    (hS : ∀ s, cDepth (G.sMac s) ≤ 35) (hQ : ∀ g, cDepth (G.qMac g) ≤ 35)
    (qR : ℕ) (isAuth : Bool)
    (R0 R1 : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) I₂ (HybTy ℓ Pt rInH))
    (hNo0 : All6 (fun c => noLIdsC c = true) R0) (hNo1 : All6 (fun c => noLIdsC c = true) R1)
    (hInst0 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey (gTs2 P R0) =
      gTs2 P (G.compile qR false))
    (hInst1 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey (gTs2 P R1) =
      gTs2 P (G.compile qR true))
    (hSlot : eDepth G.slotE ≤ 4 ∧ eBranches G.slotE = 1 := by
      refine ⟨?_, rfl⟩
      dsimp only [coinHybCfg, advHybCfg, eDepth, Expr.v1]
      decide)
    (hEnc : ∀ {Δ},
      let c := encIdxBody (I := HybI I₀') (LAe ℓ Pt C encT dId) (LPrg C) 1 1 G.mSlot G.sampId G.sEnc (Γ := Δ)
      cDepth c ≤ 40 ∧ cBranches c ≤ 3 := by
      intro Δ
      dsimp only [coinHybCfg, advHybCfg, encIdxBody, coinSampId, advSampId, advSEnc, otSpecialEncC, hsKeysT,
        isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
      decide)
    (hDec : ∀ {Δ},
      let c := decIdxBody (I := HybI I₀') (LAe ℓ Pt C encT dId) (LPrg C) 1 1 G.mSlot G.sDec (Γ := Δ)
      cDepth c ≤ 40 ∧ cBranches c ≤ 3 := by
      intro Δ
      dsimp only [coinHybCfg, advHybCfg, decIdxBody, advSDec, otSpecialDecC, hsKeysT, isCompromisedE,
        isCompromisedBody, hsCorrAt, aeadDecE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        cDepth, eDepth, cBranches, eBranches]
      decide) :
    ExtTs2Structural (if isAuth then gTs2 P R1 else gTs2 P R0) := by
  have hOne : ∀ (b : Bool) (R_act : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) I₂ (HybTy ℓ Pt rInH)),
      All6 (fun c => noLIdsC c = true) R_act →
      instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey (gTs2 P R_act) = gTs2 P (G.compile qR b) →
      ExtTs2Structural (gTs2 P R_act) := fun b R_act hNo hInst => by
    dsimp (config := { proj := false }) only [ExtTs2Structural]
    rw [hInst]
    by_cases hG : P
    · rw [gTs2, guardTwoStageRed, ite_pos_local hG, gTs2, guardTwoStageRed, ite_pos_local hG]
      have hM {Γ t} (c : Comp _ _ Γ t) {d br} (h : cDepth c ≤ d ∧ cBranches c ≤ br)
          (hb : 2 * d + 35 * br ≤ 450 := by decide) :=
        (cDepth_compilePureComp_le_branches G.MB (hybOpMacro_eDepth_le_local C encT dId) hS hQ c).trans
          ((Nat.add_le_add (Nat.mul_le_mul_left 2 h.1) (Nat.mul_le_mul_left 35 h.2)).trans hb)
      have hPre := hybHandlePreC_cDepth_cBranches_le (I₀ := I₀') (LAe ℓ Pt C encT dId) (LPrg C) 1 1
        maxForwardJumps qR G.jPos G.mSlot G.la G.sampId G.sEnc G.sDec (by decide) (by decide) hEnc hDec
      have hRes := hybResumeC_cDepth_cBranches_le (I₀ := I₀') (LAe ℓ Pt C encT dId) (LPrg C) 1 1
        maxForwardJumps qR G.la
      exact ⟨hNo,
        hM _ (d := 15) (br := 1) (by
          have hsd : eDepth (Γ := [(HybI I₀').smp.sTy (.inr .bool), rInH]) G.slotE ≤ 4 := hSlot.1
          have hsb : eBranches (Γ := [(HybI I₀').smp.sTy (.inr .bool), rInH]) G.slotE = 1 := hSlot.2
          dsimp only [HybCfg.cInit, initHSE, mkHS, Expr.v0, cDepth, eDepth, cBranches, eBranches]
          exact ⟨by omega, by omega⟩),
        hM _ hPre,
        hM _ (d := 15) (br := 1) (by
          dsimp only [hybChDoneC, cDepth, eDepth, cBranches, eBranches]
          decide),
        hM _ hRes,
        hM _ (d := 15) (br := 1) (by
          dsimp only [hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]
          decide), by
        cases b
        all_goals
          cases G.la
          all_goals
            exact hM _ (d := 15) (br := 1) (by
              simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [hybFinishC, hybFinishAuthC, hsLf, hsB, hsWin, orE, beqBoolE,
                Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]
              decide)⟩
    · rw [gTs2, guardTwoStageRed, ite_neg_local hG, gTs2, guardTwoStageRed, ite_neg_local hG]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      dsimp only [All6, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]
      decide
  cases isAuth
  · exact hOne false R0 hNo0 hInst0
  · exact hOne true R1 hNo1 hInst1

omit [Zero Pt] in
private theorem extCoin2Structural_prgRed [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR m : ℕ) (isAuth : Bool) :
    ExtTs2Structural (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun c => noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (fun _ => noLIdsC_liftStaticC _) (fun g => nomatch g) c
  have hS : ∀ s, cDepth ((coinHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId m).sMac s) ≤ 35 := by
    rintro ((e | ⟨⟨⟩⟩) | (_ | _ | (_ | _)))
    · exact nomatch e
    · exact cDepth_sampleIdealComp_le C encT
        (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit) (fun _ => rfl)
    all_goals
      dsimp only [coinHybCfg, prgZeroMacroBundle, cDepth, eDepth]
      decide
  exact extHybStructural_of (ℓ < 10 ^ 6 ∧ m ≤ 2 * (qR + maxForwardJumps + 1))
    (coinHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId m) hS (fun g => nomatch g) qR isAuth
    _ _ ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩ ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩
    (dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m)
    (dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m)

omit [Zero Pt] in
private theorem extAdv2Structural_multiRed [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la isAuth : Bool) :
    ExtTs2Structural (if isAuth
      then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) := by
  let G := advHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId qR la
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun c => noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT) (noLIdsC_multiQueryMacroExt C encT) c
  have hS : ∀ s, cDepth (G.sMac s) ≤ 35 := by
    rintro (⟨⟨⟩⟩ | (_ | _ | (_ | _)))
    · exact cDepth_sampleIdealComp_le C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun _ => rfl)
    all_goals
      dsimp only [G, advHybCfg, multiMacroBundle, cDepth, eDepth]
      decide
  have hQ : ∀ g, cDepth (G.qMac g) ≤ 35 := fun g => by
    cases g
    all_goals
      dsimp only [G, advHybCfg, multiMacroBundle, cDepth, eDepth]
      decide
  exact extHybStructural_of (ℓ < 10 ^ 6) (advHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId qR la) hS hQ qR isAuth
    _ _ ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩ ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩
    (dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la)
    (dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la)

omit [Zero Pt] in
private theorem ts2_inst_ext_finish [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₀' : Iface (HSig0 Pt ℓ) T} {I₂ : Iface (atomicSig ℓ Pt) T} {rIn₁ : Ty (HSig0 Pt ℓ)}
    {P : Prop} [Decidable P] (hP : P) (G : HybCfg (C := C) (encT := encT) idOf I₀' I₂ rIn₁)
    (M₁ : PureMacroBundle (HOps0 C ℓ encT idOf) (AtOps ℓ Pt C encT) (HybI I₀') I₂) (hM : M₁ = G.MB)
    {qF : ℕ} {isAuth : Bool} {R₁} (hR : R₁ = G.coreRed qF isAuth) {hQ1 hR1 lhs}
    (hEq : lhs = gTs2 P (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := rIn₁) (RCd ℓ Pt) M₁ R₁ hQ1 hR1)) :
    HEq lhs (G.compile qF isAuth) := by
  subst hM
  subst hR
  exact heq_of_eq (hEq.trans (ite_pos_local hP _ _))

omit [Zero Pt] in
private theorem ts2_inst_ext_coin [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) {qF m : ℕ} (isAuth : Bool) (hℓ : ℓ < 10 ^ 6)
    (hm : m ≤ 2 * (qF + maxForwardJumps + 1)) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qF m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qF m) =
    (coinHybCfg C encT (idsOf idA idB) m).compile qF isAuth := by
  cases isAuth
  · exact eq_of_heq (ts2_inst_ext_finish ⟨hℓ, hm⟩ (coinHybCfg C encT (idsOf idA idB) m) _ rfl rfl
      (dynFsPrgRedZeroExt_inst_fs ℓ C encT idA idB qF m))
  · exact eq_of_heq (ts2_inst_ext_finish ⟨hℓ, hm⟩ (coinHybCfg C encT (idsOf idA idB) m) _ rfl rfl
      (dynFsPrgRedAuthExt_inst_fs ℓ C encT idA idB qF m))

omit [Zero Pt] in
private theorem ts2_inst_ext_adv [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) {qF : ℕ} (la isAuth : Bool) (hℓ : ℓ < 10 ^ 6) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
      (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qF la : A2ExtRed ℓ Pt C encT)
       else dynFsMultiRedExt (Pt := Pt) ℓ C encT qF la) =
    (advHybCfg C encT (idsOf idA idB) qF la).compile qF isAuth := by
  cases isAuth
  · exact eq_of_heq (ts2_inst_ext_finish hℓ (advHybCfg C encT (idsOf idA idB) qF la) _ rfl rfl
      (dynFsMultiRedExt_inst_fs ℓ C encT idA idB qF la))
  · exact eq_of_heq (ts2_inst_ext_finish hℓ (advHybCfg C encT (idsOf idA idB) qF la) _ rfl rfl
      (dynFsMultiRedAuthExt_inst_fs ℓ C encT idA idB qF la))

private theorem hyb_static_phase_costs_of [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    (hℓ : ℓ < 10 ^ 6) {I₀' : Iface (HSig0 Pt ℓ) K.T} {rInH : Ty (HSig0 Pt ℓ)}
    (G : HybCfg (C := C) (encT := encT) idOf I₀' K.I₀ rInH)
    {sC : (HybI I₀').smp.Samp → ℕ} {qC : (HybI I₀').Tag → ℕ}
    (hS_cost : ∀ s, (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) (G.sMac s)).cost + 2 ≤ 5 * sC s)
    (hQ_cost : ∀ g, (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) (G.qMac g)).cost + 2 ≤ 5 * qC g)
    (isAuth : Bool) (hj : G.jPos ≤ fsQ q + 25002) (hm : G.mSlot ≤ fsQ q + 25002)
    (hSlotCost : exprCostBound hybOpCU G.slotE ≤ fsQ q + 50)
    (hCleanE : OptP G.sEnc fun f => ∀ {Δ} (e : Expr (HOps0 C ℓ encT idOf) Δ _), cleanE e = true → cleanC (f e) = true)
    (hCleanD : OptP G.sDec fun f => ∀ {Δ} (e : Expr (HOps0 C ℓ encT idOf) Δ _), cleanE e = true → cleanC (f e) = true)
    (hCostE : OptP G.sEnc fun f => ∀ {Δ} (x : Expr (HOps0 C ℓ encT idOf) Δ _),
      compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000)
    (hCostD : OptP G.sDec fun f => ∀ {Δ} (x : Expr (HOps0 C ℓ encT idOf) Δ _),
      compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000)
    (hS_unif : sC (.inr .bool) ≤ 20 ∧ ∀ b, sC (.inr (.base b)) ≤ 260 := by
      exact ⟨show 10 ≤ 20 by decide, fun _ => show 10 ≤ 260 by decide⟩)
    (hSBool : (K.liftC (G.sMac (.inr .bool))).queries (fun _ => 1) (fun _ => 0) = 0 := by rfl)
    (hSlotNo : noOpE G.slotE = true := by rfl) (hSlotClean : cleanE G.slotE = true := by rfl)
    (hCleanS : ∀ {Δ} (e : Expr (HOps0 C ℓ encT idOf) Δ _), cleanE e = true → cleanC (G.sampId e) = true := by
      exact fun _ h => h)
    (hCostS : ∀ {Δ} (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad))),
      compCostBoundUB hybOpCU sC qC (G.sampId ia) ≤ exprCostBoundUB hybOpCU ia + 2500000 := by
      exact fun _ => Nat.add_le_add_left (by decide) _) :
    PhaseCost6 (fsQ q) 0 (KitRL K (G.compile (fsQ q) isAuth)) ∧
    PhaseQ0 (KitRL K (G.compile (fsQ q) isAuth)) := by
  obtain ⟨sMac, qMac, jPos, mSlot, la, slotE, sampId, sEnc, sDec⟩ := G
  dsimp only at hCleanS hCleanE hCleanD hSlotClean hSlotNo
  let M : PureMacroBundle (HOps0 C ℓ encT idOf) (AtOps ℓ Pt C encT) (HybI I₀') K.I₀ :=
    { baseTy := hybBaseTy
      toDen := hybToDen
      opMacro := hybOpMacro C ℓ encT idOf
      sampMacro := sMac
      queryMacro := qMac }
  have hL5 : ∀ {Γ t} (c : Comp (HOps0 C ℓ encT idOf) (HybI I₀') Γ t), cleanC c = true →
      (K.liftC (compilePureComp M c)).cost ≤ 5 * compCostBound hybOpCU sC qC c := fun c hc => by
    rw [cost_inlR, liftC_reSampC_cost (I := K.I₀) (fsSampFn ℓ Pt w hw0) K.Emb K.tbl]
    exact liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ K.pe hℓ) hS_cost hQ_cost hc
  have hCleanP : cleanC (hybHandlePreC (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I₀ := I₀')
      maxForwardJumps (fsQ q) jPos mSlot la sampId sEnc sDec) = true := by
    have hEnc : ∀ {Δ}, cleanC (encIdxBody (I := HybI I₀') (LAe ℓ Pt C encT idOf) (LPrg C) 1 1
        mSlot sampId sEnc (Γ := Δ)) = true := fun {Δ} => by
      cases sEnc
      all_goals dsimp only [encIdxBody, cleanC, cleanE]
      · rw [hCleanS _ rfl]
        rfl
      · rw [hCleanS _ rfl, hCleanE _ rfl]
        rfl
    have hDec : ∀ {Δ}, cleanC (decIdxBody (I := HybI I₀') (LAe ℓ Pt C encT idOf) (LPrg C) 1 1
        mSlot sDec (Γ := Δ)) = true := fun {Δ} => by
      cases sDec
      · rfl
      · dsimp only [decIdxBody, cleanC, cleanE]
        rw [hCleanD _ rfl]
        rfl
    dsimp only [hybHandlePreC, transmitBody, challengeBody, deliverBody, injectBody, receiveBody, callC]
    simp only [cleanC, cleanE, hEnc, hDec]
    rfl
  have hZRet : ∀ {Γ' t'} (e0 : Expr (HOps0 C ℓ encT idOf) Γ' t'), noOpE e0 = true →
      (K.liftC (compilePureComp M (.ret e0))).queries (fun _ => 1) (fun _ => 0) = 0 := fun e0 hno => by
    dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure M K.tbl hno)]
    rfl
  refine ⟨⟨(hL5 _ (by
      have hsc' : cleanE (Γ := [(HybI I₀').smp.sTy (.inr .bool), rInH]) slotE = true := hSlotClean
      simpa only [HybCfg.cInit, initHSE, mkHS, Expr.v0, cleanC, cleanE, Bool.and_true, Bool.true_and] using hsc')
      ).trans (Nat.mul_le_mul_left 5 (by
      have hsb := hS_unif.1
      have hsc : exprCostBound (Γ := [(HybI I₀').smp.sTy (.inr .bool), rInH]) hybOpCU slotE ≤ fsQ q + 50 := hSlotCost
      dsimp only [HybCfg.cInit, initHSE, mkHS, Expr.v0, compCostBound, exprCostBound]
      rw [show bits 0 = 1 from rfl]
      omega)),
    (hL5 _ hCleanP).trans (Nat.mul_le_mul_left 5 (hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
      (sC := sC) (qC := qC) (hS_unif.2 false) (hS_unif.2 true) hj hm la sampId sEnc sDec hCostS
      (by
        cases sEnc
        all_goals exact hCostE)
      (by
        cases sDec
        all_goals exact hCostD))),
    (hL5 _ rfl).trans (by
      dsimp only [hybChDoneC, compCostBound, exprCostBound]
      omega),
    (hL5 _ rfl).trans (Nat.mul_le_mul_left 5
      (hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := sC) (qC := qC) (hS_unif.2 true) (fsQ q) la)),
    (hL5 _ rfl).trans (by
      dsimp only [hybHandlePostC, Expr.v0, compCostBound, exprCostBound]
      omega),
    (hL5 _ (by
      cases isAuth
      all_goals rfl)).trans (by
      cases isAuth
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [hybFinishC, hybFinishAuthC, hsLf, hsB, hsWin, orE, beqBoolE,
          Expr.v0, Expr.v1, compCostBound, exprCostBound]
        omega)⟩,
    ⟨by
        dsimp only [KitRL, liftRestRed2, HybCfg.compile, HybCfg.coreRed, HybCfg.MB, compilePureTwoStageRed,
          reSampR2, HybCfg.cInit, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC, Comp.inlR, Comp.queries]
        rw [liftE_of_qFree _ _ _ _ _ rfl]
        change 0 + (K.liftC (compWkTop1 (sMac (.inr .bool)))).queries (fun _ => 1) (fun _ => 0) + _ = 0
        rw [K.liftC_compWkTop1, queries_renameM_eq, hSBool, Nat.zero_add]
        exact hZRet (.pair .unit (.pair (initHSE .v0) slotE) :
            Expr (HOps0 C ℓ encT idOf) [(HybI I₀').smp.sTy (.inr .bool), rInH] _) (by
          have hsn' : noOpE (Γ := [(HybI I₀').smp.sTy (.inr .bool), rInH]) slotE = true := hSlotNo
          simpa only [initHSE, mkHS, Expr.v0, noOpE, Bool.and_true, Bool.true_and] using hsn'),
      hZRet _ rfl, hZRet _ rfl, by
        cases isAuth
        · cases la
          all_goals exact hZRet _ rfl
        · exact hZRet _ rfl⟩⟩

omit [Zero Pt] in
private theorem ts2_lift_cost_le {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T') (tbl : OpQTbl (AtOps ℓ Pt C encT) T')
    {Γ t} (c : Comp (AtOps ℓ Pt C encT) I Γ t) {b ov : ℕ}
    (hov : ovC tbl c ≤ ov) (hc : c.cost + ov + 2 ≤ b) :
    (liftC I E tbl (noStbl I) c).cost + 2 ≤ b :=
  (Nat.add_le_add_right ((liftC_cost_le_add (I := I) (E := E) (tbl := tbl) (stbl := noStbl I) c).trans
    (Nat.add_le_add_left hov _)) 2).trans hc

omit [Zero Pt] in
private theorem ts2_sampIdeal_lift_cost_le [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T') (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ} (b : AtomicBaseUnif), Comp (AtOps ℓ Pt C encT) I Γ (.base b.sort))
    (hovU : ∀ {Γ} (b : AtomicBaseUnif), ovC (fsTbl ℓ Pt emb C encT) (sampU (Γ := Γ) b) = 0)
    (hc : (sampleIdealComp ℓ Pt C encT sampU).cost + 2 ≤ 2190000) :
    (liftC I E (fsTbl ℓ Pt emb C encT) (noStbl I) (sampleIdealComp ℓ Pt C encT sampU)).cost + 2 ≤ 5 * 2190000 := by
  refine ts2_lift_cost_le _ _ _ (ov := 2500) ?_ (by omega)
  dsimp only [sampleIdealComp, sampleU64Comp, ovC]
  rw [hovU]
  simp only [ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', Nat.zero_add]
  exact ovE_sampleIdeal_ret_le_2500 C encT emb

private theorem ts2_dyn_wrap_comb [DecidableEq Pt] {qF : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : Ts2Red (dynExtOps (AtOps ℓ Pt C encT)) K.I₀ rIn)
    (R_st : Ts2Red (AtOps ℓ Pt C encT) K.I₀ rIn)
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext = R_st)
    (hNo : All6 (fun c => noLIdsC c = true) R_ext)
    (hSt : PhaseCost6 qF 0 (KitRL K R_st) ∧ PhaseQ0 (KitRL K R_st)) :
    let RL := KitRL K (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext)
    PhaseCost6 qF 50 RL ∧ PhaseQ0 RL ∧ (∀ wG, PhaseQG wG (KitRL K R_st) → PhaseQG wG RL) := by
  subst hInst
  obtain ⟨hC, hZ⟩ := hSt
  have hW := fs2Kit_elimDynRed2_wrappers K R_ext
  have fC := fun {Γ Δ t a b} {ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v}
      {c : Comp (dynExtOps (AtOps ℓ Pt C encT)) K.I₀ Γ t}
      (hw : a ≤ (K.liftC (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))).cost + 50)
      (hc : noLIdsC c = true)
      (hb : (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey c)).cost ≤ b) =>
    hw.trans (Nat.add_le_add_right ((fs2Kit_cost_elimDyn_le K defaultIdKey defaultIdKey ren c hc).trans hb) 50)
  have fQ := fun wTag {Γ Δ t a} {ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v}
      {c : Comp (dynExtOps (AtOps ℓ Pt C encT)) K.I₀ Γ t}
      (hw : a = (K.liftC (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))).queries wTag (fun _ => 0)) =>
    hw.trans (fs2Kit_queries_elimDyn_eq K defaultIdKey defaultIdKey wTag ren c)
  have hW1 := hW.2 (fun _ => 1)
  exact ⟨⟨fC hW.1.1 hNo.1 hC.1, fC hW.1.2.1 hNo.2.1 hC.2.1, fC hW.1.2.2.1 hNo.2.2.1 hC.2.2.1,
      fC hW.1.2.2.2.1 hNo.2.2.2.1 hC.2.2.2.1, fC hW.1.2.2.2.2.1 hNo.2.2.2.2.1 hC.2.2.2.2.1,
      fC hW.1.2.2.2.2.2 hNo.2.2.2.2.2 hC.2.2.2.2.2⟩,
    ⟨(fQ _ hW1.1).trans hZ.1, (fQ _ hW1.2.2.1).trans hZ.2.1,
     (fQ _ hW1.2.2.2.2.1).trans hZ.2.2.1, (fQ _ hW1.2.2.2.2.2).trans hZ.2.2.2⟩,
    fun wG hG => let hWg := hW.2 wG
      ⟨(fQ wG hWg.1).trans hG.1, (fQ wG hWg.2.1).trans_le hG.2.1, (fQ wG hWg.2.2.1).trans hG.2.2.1,
       (fQ wG hWg.2.2.2.1).trans hG.2.2.2.1, (fQ wG hWg.2.2.2.2.1).trans hG.2.2.2.2.1,
       (fQ wG hWg.2.2.2.2.2).trans hG.2.2.2.2.2⟩⟩

private theorem ts2_q_and_delta_budgets {cI cP cC cR cO cF qP qR xI xP xR : ℕ}
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (hc : Cost6Le (fsQ q) 50 cI cP cC cR cO cF)
    (hqP : qP ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hqR : qR ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q)
    (hxR : xR ≤ fsOtherXMax ℓ 0 q) :
    let qF := fsQ q
    let c_map := fsRatchetCostBudgetN qF (qep + 1)
    let Δ := fsRatchetDelta ℓ n_red q
    (qF * qP + (if qF = 0 then 0 else qR) ≤ c_map) ∧
    (qF * (xP / 1024) + (if qF = 0 then 0 else xR / 1024) ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1)) ∧
    (xI ≤ fsOtherXMax ℓ n_red q ∧ xP ≤ fsOtherXMax ℓ n_red q ∧ xR ≤ fsOtherXMax ℓ n_red q) ∧
    ((fsRatchetCCI ℓ Pt rIn hrIn w hw0).tD + (35 * cI + xI) ≤ Δ ∧
     (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + (35 * cP + xP) + 2 ≤ Δ ∧
     (fsRatchetCCC ℓ Pt w hw0).tD + (35 * cC + 0) ≤ Δ ∧
     (fsRatchetCCR ℓ Pt w hw0 q).tD + (35 * cR + xR) ≤ Δ ∧
     (fsRatchetCCO ℓ Pt w hw0 n_red q).tD + (35 * cO + 0) ≤ Δ ∧
     (fsRatchetCCF ℓ Pt w hw0).tD + (35 * cF + 0) ≤ Δ) := by
  intro qF c_map Δ
  obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ := hc
  have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := Nat.succ_pos _
  have hΔ : ∀ {td c x k : ℕ}, td ≤ fsOtherTD ℓ n_red → c ≤ 2 ^ 29 * (qF + 1) →
      x ≤ fsOtherXMax ℓ n_red q → k ≤ 2 → td + (35 * c + x) + k ≤ Δ := fun htd hc' hx hk => by
    dsimp only [Δ, fsRatchetDelta, qF]
    have := Nat.mul_le_mul_left 35 hc'
    omega
  have ⟨h20, hx0M, hxPM⟩ : 2 ^ 20 ≤ fsOtherTD ℓ n_red ∧
      fsOtherXMax ℓ 0 q ≤ fsOtherXMax ℓ n_red q ∧ coinXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := by
    dsimp only [fsOtherTD, coinXP_tight, fsOtherXMax, sessQueryMaxPub]
    clear * -
    exact ⟨by omega, by omega, by omega⟩
  have hC6 : cI ≤ 2 ^ 29 * (qF + 1) ∧ cP ≤ 2 ^ 29 * (qF + 1) ∧ cC ≤ 2 ^ 29 * (qF + 1) ∧
      cR ≤ 2 ^ 29 * (qF + 1) ∧ cO ≤ 2 ^ 29 * (qF + 1) ∧ cF ≤ 2 ^ 29 * (qF + 1) := by
    dsimp only [qF] at *
    clear * - hcI hcP hcC hcR hcO hcF
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hQ : (qF * qP + (if qF = 0 then 0 else qR) ≤ c_map) ∧
      (qF * (xP / 1024) + (if qF = 0 then 0 else xR / 1024) ≤ 64 * c_map + 4 * (qF + 1) * (n_red + 1)) := by
    rcases Nat.eq_zero_or_pos qF with h0 | hPos
    · simp [h0]
    · simp only [Nat.ne_of_gt hPos, ↓reduceIte]
      have hCMap : 16384 * (qF + 1) ^ 2 + 360000050 * qF + 100050 ≤ c_map := by
        dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF] at *
        rw [show maxForwardJumps = 25000 from rfl]
        clear * - hlog hPos
        generalize fsQ q = qF0 at *
        generalize Nat.log 2 (qep + 1) + 1 = lg at *
        refine le_min ?_ ?_
        · have := Nat.mul_le_mul_left (2 ^ 12 * (qF0 + 1) ^ 2) (by omega : 25001 ≤ 25000 + lg)
          nlinarith
        · have := Nat.mul_le_mul_left (2 ^ 15 * (qF0 + 1)) (by omega : 25001 ≤ 25000 + lg)
          nlinarith
      have ⟨hxPd, hxRd⟩ : xP / 1024 ≤ qF * 2 ^ 20 + 2 * n_red + 1350000000 ∧
          xR / 1024 ≤ 2 ^ 27 * (qF + 1) + 2100000000 := by
        have h1 := Nat.div_le_div_right (c := 1024) hxP
        have h2 := Nat.div_le_div_right (c := 1024) hxR
        dsimp only [coinXP_tight, fsOtherXMax, sessQueryMaxPub, qF] at h1 h2 ⊢
        clear * - hℓ h1 h2
        exact ⟨by omega, by omega⟩
      have hmulP := Nat.mul_le_mul_left qF hxPd
      generalize xP / 1024 = uP at hxPd hmulP ⊢
      generalize xR / 1024 = uR at hxRd ⊢
      generalize c_map = cm at hCMap ⊢
      dsimp only [qF] at *
      generalize fsQ q = qF0 at *
      clear * - hPos hqP hqR hxPd hxRd hmulP hCMap
      exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hQ.1, hQ.2, ⟨hxI.trans hx0M, hxP.trans hxPM, hxR.trans hx0M⟩,
    hΔ h20 hC6.1 (hxI.trans hx0M) (Nat.zero_le _), hΔ le_rfl hC6.2.1 (hxP.trans hxPM) le_rfl,
    hΔ h20 hC6.2.2.1 (Nat.zero_le _) (Nat.zero_le _), hΔ h20 hC6.2.2.2.1 (hxR.trans hx0M) (Nat.zero_le _),
    hΔ le_rfl hC6.2.2.2.2.1 (Nat.zero_le _) (Nat.zero_le _), hΔ h20 hC6.2.2.2.2.2 (Nat.zero_le _) (Nat.zero_le _)⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem ts2_fuel_tot_base {tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR xP_max : ℕ}
    (ht : Fuel6Le ℓ n_red q tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR)
    (hc : Cost6Le (fsQ q) 50 cI cP cC cR cO cF) (hxP : xP ≤ xP_max) :
    (tI + tR + tC + tF ≤ 4 * 2 ^ 20 + 35 * (5 * (500 + fsQ q) + 50 +
      (5 * (20000 + 12000000 * fsQ q) + 50) + 650) + xI + xR + 3 * 2 ^ 16 + fsOtherTS ℓ q + 256) ∧
    (tP ≤ fsOtherTD ℓ n_red + 35 * (5 * (60000000 + 2000 * fsQ q) + 50) + xP_max + fsOtherTS ℓ q + 64) ∧
    (tO ≤ fsOtherTD ℓ n_red + 35 * 150 + fsOtherTS ℓ q + 64) ∧ fsQ q ≤ q + 2 := by
  dsimp only [Fuel6Le, Cost6Le] at ht hc
  exact ⟨by omega, by omega, by omega, Nat.min_le_right _ _⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem ts2_fuel_tot_prg2 {tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR : ℕ}
    (ht : Fuel6Le ℓ n_red q tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR)
    (hc : Cost6Le (fsQ q) 50 cI cP cC cR cO cF)
    (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q) (hxR : xR ≤ fsOtherXMax ℓ 0 q) :
    tI + fsQ q * tP + tR + fsQ q * tO + tC + tF ≤
      sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red := by
  obtain ⟨hS, htP, htO, hfsQ⟩ := ts2_fuel_tot_base ht hc hxP
  have hqP := Nat.mul_le_mul_left (fsQ q) htP
  have hqO := Nat.mul_le_mul_left (fsQ q) htO
  dsimp only [coinXP_tight, fsOtherTD, fsOtherTS, fsOtherXMax, sessQueryMaxPub,
    sessPhaseTimePrg2] at hxI hxR hqP hqO hS ⊢
  generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm
  generalize fsQ q = qF0 at hfsQ hxI hxR hqP hqO hS ⊢
  have hq2 : qF0 ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hql : qF0 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ hfsQ
  have h2l : 2 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  clear * - hfsQ hxI hxR hq2 hql h2l hqP hqO hS
  nlinarith

omit [BitCodec Pt] [Zero Pt] in
private theorem ts2_fuel_tot_multi {tI tP tC tR tO tF cI cP cC cR cO cF : ℕ}
    (ht : Fuel6Le ℓ n_red q tI tP tC tR tO tF cI cP cC cR cO cF (2 ^ 20)
      (advXP_tight ℓ n_red q) (advXR_tight q))
    (hc : Cost6Le (fsQ q) 50 cI cP cC cR cO cF) :
    tI + fsQ q * max tP tO + tR + tC + tF ≤
      sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red := by
  obtain ⟨hS, htP, htO, hfsQ⟩ := ts2_fuel_tot_base ht hc le_rfl
  have hqPO := Nat.mul_le_mul_left (fsQ q) (max_le htP (htO.trans (by
    dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]
    omega)))
  dsimp only [advXR_tight, advXP_tight, advCapPair, sessQueryMaxFs, fsOtherTD, fsOtherTS,
    sessPhaseTimeMulti] at hfsQ hqPO hS ⊢
  generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm
  generalize fsQ q = qF0 at hfsQ hqPO hS ⊢
  clear * - hfsQ hqPO hS
  nlinarith

end Sec1

/-! ## §2. Tight `cap`-Parameterized `hybCompOK` & Unified 6-Arm `handlePre` `exactXSum` -/

private abbrev DecArgTy {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.prod (.opt (Ty.base FSort.msg)) (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy

private abbrev RecvArgTy {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.prod (.opt (Ty.base FSort.msg)) (HDlQ (ℓ := ℓ) (Pt := Pt))) stTy

private def ReceiveInP0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (cap maxSkip qR u : ℕ) {Γ : List (Ty (HSig0 Pt ℓ))} : Env (HybCtx ℓ Pt (RecvArgTy :: Γ)) → Prop :=
  fun ρ => (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ cap ∧
    WireSaltCtBound cap (envHd ρ).1.2.2.2 ∧
    HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2

private theorem adv2_cap_le {ℓ n_red : ℕ} : advCapPair ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by
  dsimp only [advCapPair, sessQueryMaxFs, sessQueryMaxSlot]
  omega

section Adv2Cap

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {idA idB : IdentityKey} {hw0 : 0 < w}

local notation "A2Id" => idsOf idA idB
local notation "A2K" => slotLiftKit ℓ Pt C encT w hw0 n_red
local notation "A2SL" => slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
local notation "A2QM" => slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
local notation "A2MB" => mkHybMacroBundle C encT A2Id A2K _ A2SL A2QM
local notation "A2XS" => exactXSum (Fs2LiftKit.A A2K) (T2E ℓ w Pt C encT) (Fs2LiftKit.EC A2K)
local notation "A2E" => Expr (HOps0 C ℓ encT A2Id)
local notation "A2C" => Comp (HOps0 C ℓ encT A2Id) (A2IOt ℓ Pt C encT)
local notation "A2OK" => hybCompOK A2Id A2K A2SL A2QM
local notation "A2W" => withOpQ (Fs2LiftKit.I₀R A2K) (Fs2LiftKit.Emb A2K) (Fs2LiftKit.tbl A2K)
  (noStbl (Fs2LiftKit.I₀R A2K))
local notation "A2XSu" => exactXSum (fun g x y => Fs2LiftKit.A A2K (Sum.inl g) x y) (T2E ℓ w Pt C encT)
  (unpadEC _ (Fs2LiftKit.Rt A2K) (Fs2LiftKit.EC A2K))

private abbrev Adv2DecP0 {Γ : List (Ty (HSig0 Pt ℓ))} (n_red : ℕ)
    (ρ : Env (HybCtx ℓ Pt (DecArgTy :: Γ))) : Prop :=
  (envHd ρ).1.2.1 < 2 ^ 60 ∧
  (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ advCapPair ℓ n_red ∧
  WireSaltCtBound (advCapPair ℓ n_red) (envHd ρ).1.2.2.2

private abbrev Adv2DlP0 {Γ_dl : List (Ty (HSig0 Pt ℓ))} (q n_red k : ℕ)
    (ρ : Env (HybCtx ℓ Pt (.prod (HDlQ (ℓ := ℓ) (Pt := Pt)) stTy :: Γ_dl))) : Prop :=
  (envHd ρ).1.2.1 < 2 ^ 60 ∧
  (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ advCapPair ℓ n_red ∧
  WireSaltCtBound (advCapPair ℓ n_red) (envHd ρ).1.2.2 ∧
  HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2

private theorem adv2_recMatches_qFree {Ξ : List (Ty (HSig0 Pt ℓ))} :
    qFree (A2K).tbl (compilePureExpr A2MB (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
      (AD := PubAd Pt) (M := Plain ℓ) (C := LCt) (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (Γ := Ξ))) = false := by
  have hGen : ∀ (K' : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_h : Iface (HSig0 Pt ℓ) K'.T} sL qM,
      qFree K'.tbl (compilePureExpr (mkHybMacroBundle C encT A2Id K' I₀_h sL qM)
        (recMatchesE (CK := BitVec 256) (MK := BitVec 256) (AD := PubAd Pt) (M := Plain ℓ) (C := LCt)
          (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (Γ := Ξ))) = false := fun K' _ _ _ => by
    dsimp only [recMatchesE, eqAdE, eqCE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, recAd, recCt,
      Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
    rw [qFree_renameM]
    rfl
  exact hGen _ _ _

private theorem adv2_noE {Δ u P Q} {e : A2E Δ u} (hno : noOpE e = true)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB e) ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureExpr A2MB e).eval ρ)) :
    (A2K).ok P ((A2K).liftE (compilePureExpr A2MB e)) Q 0 :=
  liftE_noOpE_hyb_ok (I₀_hyb := A2IOt0 ℓ Pt C encT) A2Id A2K A2SL A2QM hno hf hq

private theorem adv2_ret0 {Δ u P} {e : A2E Δ u}
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB e) ρ := by
      intro _ _ _
      repeat'
        first
        | exact trivial
        | refine ⟨?_, ?_⟩)
    (hno : noOpE e = true := by rfl) : A2OK P (.ret e) (fun _ _ => True) 0 :=
  liftC_ret_noOpE_hyb_ok (I₀_hyb := A2IOt0 ℓ Pt C encT) A2Id A2K A2SL A2QM hno hf (fun _ _ _ => trivial)

private theorem adv2_ite0 {Δ u P Bt Bf} {b : A2E Δ .bool} {c1 c2 : A2C Δ u}
    (h1 : A2OK P c1 (fun _ _ => True) Bt) (h2 : A2OK P c2 (fun _ _ => True) Bf)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB b) ρ := by
      intro _ _ _
      repeat'
        first
        | exact trivial
        | refine ⟨?_, ?_⟩)
    (hno : noOpE b = true := by rfl) : A2OK P (.ite b c1 c2) (fun _ _ => True) (max Bt Bf) :=
  (liftC_ite_hyb_ok A2Id A2K A2SL A2QM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
    (adv2_noE hno hf (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
    (h1.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
    (h2.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).weaken_B (by omega)

private theorem adv2_opt0 {Δ a u P Bn Bs} {e : A2E Δ (.opt a)} {cn : A2C Δ u} {cs : A2C (a :: Δ) u}
    (hn : A2OK P cn (fun _ _ => True) Bn)
    (hs : A2OK (fun ρ : Env (HybCtx ℓ Pt (a :: Δ)) => P (envTl ρ)) cs (fun _ _ => True) Bs)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB e) ρ := by
      intro _ _ _
      repeat'
        first
        | exact trivial
        | refine ⟨?_, ?_⟩)
    (hno : noOpE e = true := by rfl) : A2OK P (.caseOpt e cn cs) (fun _ _ => True) (max Bn Bs) :=
  (liftC_caseOpt_hyb_ok A2Id A2K A2SL A2QM (Pn := fun _ => True) (Ps := fun _ _ => True)
    (adv2_noE hno hf (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
    (hn.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).weaken_B (by omega)

private theorem adv2_bind0 {Δ u v P B1 B2} {c1 : A2C Δ u} {c2 : A2C (u :: Δ) v}
    (h1 : A2OK P c1 (fun _ _ => True) B1)
    (h2 : A2OK (fun ρ : Env (HybCtx ℓ Pt (u :: Δ)) => P (envTl ρ)) c2 (fun _ _ => True) B2) :
    A2OK P (.bind c1 c2) (fun _ _ => True) (B1 + B2) :=
  liftC_bind_hyb_ok A2Id A2K A2SL A2QM (Qa := fun _ _ => True) h1
    (h2.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)

private theorem adv2_decIdxBody_cap_ok (ctx : Ts2Ctx ℓ w n_red qep q Pt)
    (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60) {Γ : List (Ty (HSig0 Pt ℓ))} :
    let cap := advCapPair ℓ n_red
    A2OK (Adv2DecP0 (ℓ := ℓ) (Pt := Pt) (Γ := Γ) n_red)
      (decIdxBody (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ) mSlot (advSDec A2Id))
      (fun _ _ => True) (360 * cap + 4000 * ℓ + 2 ^ 28) := by
  intro cap
  dsimp only [decIdxBody]
  refine hybCompOK.weaken_B
    (adv2_opt0
      (adv2_ite0 adv2_ret0
        (adv2_ite0 (Bt := 200 * cap + 1000 * ℓ + 2 ^ 24) (Bf := 350 * cap + 2000 * ℓ + 2 ^ 27) ?_ ?_
          (fun _ _ _ => ⟨⟨trivial, ctx.hFit (n := mSlot) (by omega), ctx.hFit, ctx.hFit (n := mSlot + 1) (by omega)⟩,
            exprFitsW_isCompromisedE_local A2Id A2K A2SL A2QM trivial trivial⟩))
        (fun _ _ _ => ⟨⟨trivial, ctx.hFit⟩, exprFitsW_isCompromisedE_local A2Id A2K A2SL A2QM trivial trivial⟩))
      adv2_ret0) (by omega)
  · let iae : A2E (DecArgTy :: Γ) (.prod (.prod .nat (.base FSort.ad)) (.base FSort.ct)) :=
      .pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0))))) (.snd (.snd (.snd (.fst .v0))))
    dsimp only [advSDec, otSpecialDecC, hybCompOK, compilePureComp, mkHybMacroBundle, slotQueryM]
    change (A2K).ok (Adv2DecP0 n_red) (.bind ((A2K).liftE (compilePureExpr A2MB iae))
      ((A2K).liftC (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))) _ _
    rw [(A2K).liftC_compWkTop1]
    exact (slotLiftKit_queryDec_ok (n := n_red) (Lad := cap) (Lser := cap / 9) ctx.win ctx.hℓ ctx.hW C encT hw0
      (adv2_noE (e := iae) rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (fun
        | .cons x _ => fun hp0 _ => by
          dsimp only [Adv2DecP0, iae, Expr.v0, envHd, compilePureExpr, Expr.eval, mapPureVar] at hp0 ⊢
          rw [env_get_zero]
          have hct : 9 * x.1.2.2.2.1.1.length + 1 ≤ cap := hp0.2.2
          exact ⟨lt_trans hp0.1 (by decide : 2 ^ 60 < 2 ^ 64), hp0.2.1,
            (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by omega)⟩))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by
        have := Nat.mul_div_le cap 9
        omega)
  · exact hybCompOK.weaken_B (liftC_ret_hyb_ok A2Id A2K A2SL A2QM
      (liftE_caseOpt_hyb_ok A2Id A2K A2SL A2QM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (by
          dsimp only [HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, hsKeysT, compilePureExpr,
            mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
          rw [qFree_renameM]
          rfl)
        (adv2_noE rfl (fun _ _ _ => ⟨trivial, trivial, ctx.hFit⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (adv2_noE rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (liftE_compileOp_ok (Pa := fun x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) A2Id A2K A2SL A2QM
          (.inr .dec) _ (adv2_noE rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun
            | .cons _ (.cons x _) => fun hp1 _ => by
              have hp0 := hp1.1
              dsimp only [Adv2DecP0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp0 ⊢
              exact ⟨fig8PubAdBound_of_enc_len _ hp0.2.1, hp0.2.2⟩))
          (op_aeadDec_ok A2Id A2K ctx.win ctx.ptF ctx.hℓ ctx.hW cap adv2_cap_le)))) (by omega)

section IrredHybCapOK
attribute [local irreducible] hybCompOK

private theorem adv2_receiveBody_cap_ok (ctx : Ts2Ctx ℓ w n_red qep q Pt)
    (u mSlot : ℕ) (la : Bool) (hu : u < fsQ q) (hmSlot : mSlot < 2 ^ 60) {Γ : List (Ty (HSig0 Pt ℓ))} :
    let cap := advCapPair ℓ n_red
    A2OK (ReceiveInP0 cap maxForwardJumps (fsQ q) u (Γ := Γ))
      (receiveBody (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (I₀ := _) (Γ := Γ)
        maxForwardJumps mSlot mSlot la (advSDec A2Id))
      (fun _ _ => True) (360 * cap + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) := by
  intro cap
  have ⟨hBu, hNu⟩ : (maxForwardJumps + 1) * u < 2 ^ 60 ∧
      (maxForwardJumps + 1) * u + (maxForwardJumps + 1) < 2 ^ 60 := by
    have := ctx.hqR32
    rw [show maxForwardJumps = 25000 from rfl]
    exact ⟨by nlinarith, by nlinarith⟩
  have hDecCall {Δ} {P' : Env (HybCtx ℓ Pt Δ) → Prop} (argE : A2E Δ DecArgTy)
      (hArg : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        Adv2DecP0 (ℓ := ℓ) (Pt := Pt) n_red (.cons ((compilePureExpr A2MB argE).eval ρ) ρ))
      (hno : noOpE argE = true := by rfl)
      (hf : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB argE) ρ := by
        intro _ _ _
        repeat'
          first
          | exact trivial
          | refine ⟨?_, ?_⟩) :=
    liftC_callC_noOpE_ok A2Id A2K A2SL A2QM (arg := argE) (P := P')
      (Qa := fun ρ arg => Adv2DecP0 (ℓ := ℓ) (Pt := Pt) n_red (.cons arg ρ)) (Q := fun _ _ => True) hno
      (fun ρ hp hρ => ⟨hf ρ hp hρ, hArg ρ hp hρ⟩)
      ((adv2_decIdxBody_cap_ok (C := C) (encT := encT) (idA := idA) (idB := idB) (hw0 := hw0)
          ctx mSlot hmSlot (Γ := Δ)).conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
  dsimp only [receiveBody]
  refine hybCompOK.weaken_B
    (adv2_ite0
      (adv2_bind0
        (hDecCall _ (fun
          | .cons _ _ => fun hp _ => ⟨hp.1, hp.2.1, hp.2.2.1⟩))
        (adv2_opt0 adv2_ret0 adv2_ret0))
      (adv2_ite0 adv2_ret0
        (adv2_ite0 adv2_ret0
          (liftC_bind_hyb_ok A2Id A2K A2SL A2QM
            (Qa := fun (ρ : Env (HybCtx ℓ Pt (RecvArgTy :: Γ))) (s' : (HybStT ℓ Pt).denote) =>
              s'.1.2.2.2 = (envHd ρ).2.1.2.2.2)
            ((genUpToC_ok A2Id A2K A2SL A2QM ctx.win ctx.hℓ ctx.hW maxForwardJumps mSlot le_rfl hmSlot
              (N := (maxForwardJumps + 1) * u) hNu (.fst (.snd (.snd (.fst .v0)))) rfl (.snd .v0) rfl
              (fun
                | .cons _ _ => fun hp _ => ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.2.2.2.1, hp.2.2.2.2⟩)).conseq
              (fun _ h => h) (fun
                | .cons _ _ => fun _ _ hs' => hs'.2.2.1) le_rfl)
            (adv2_bind0
              (hDecCall _ (fun
                | .cons _ (.cons _ _) => fun hp1 _ => ⟨hp1.1.1, hp1.1.2.1, hp1.1.2.2.1⟩))
              (adv2_opt0 adv2_ret0
                (adv2_bind0
                  (liftC_callC_noOpE_ok A2Id A2K A2SL A2QM rfl
                    (Qa := fun _ (arg : ℕ × ℕ × (ℕ → Bool)) => arg.1 ≤ (maxForwardJumps + 1) * u ∧
                      ∀ idx, arg.2.2 idx = true → idx ≤ (maxForwardJumps + 1) * u + (maxForwardJumps + 1))
                    (fun
                      | .cons _ (.cons _ (.cons s' (.cons _ _))) => fun hp3 _ => by
                        simp only [ReceiveInP0, envHd_cons, envTl_cons] at hp3
                        have hst0 := hp3.1.2.2.2.1
                        refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hst0.2.2.1, fun idx hidx => ?_⟩
                        change s'.1.2.2.2.2 idx = true at hidx
                        rw [hp3.2] at hidx
                        exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.le_add_right _ _))
                    ((prependNewSkippedBody_ok A2Id A2K A2SL A2QM ctx.win maxForwardJumps
                      ((maxForwardJumps + 1) * u) le_rfl hBu).conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
                  adv2_ret0))))
          (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩,
            exprFitsW_isCompromisedE_local A2Id A2K A2SL A2QM trivial trivial⟩))
        (fun
          | .cons x _ => fun hp _ => by
            dsimp only [ReceiveInP0, envHd] at hp
            have hr1 : x.2.1.1.1.2.2 + 1 < 2 ^ 64 :=
              lt_of_le_of_lt (Nat.add_le_add_right hp.2.2.2.1.2.2.1 1)
                (lt_trans (Nat.add_lt_add_right hBu 1) (by decide : 2 ^ 60 + 1 < 2 ^ 64))
            refine ⟨⟨trivial, ⟨trivial, ctx.hFit, ctx.hFit hr1⟩⟩, ?_⟩
            split_ifs
            · exact trivial
            · exact ⟨ctx.hFit (by decide), ⟨⟨trivial, trivial⟩, ctx.hFit⟩⟩)))
    (by
      rw [show maxForwardJumps = 25000 from rfl]
      clear * -
      omega)

end IrredHybCapOK

omit [DecidableEq Pt] in
private theorem adv2_xs_ren {Δ₁ Δ₂ u B} (ξ : ∀ ⦃v⦄, Var Δ₁ v → Var Δ₂ v)
    (c : Comp (AtOps ℓ Pt C encT) A2W Δ₁ u) {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hξ : ∀ ⦃v⦄ (i : Var Δ₁ v), ρ₂.get (ξ i) = ρ₁.get i)
    (h : A2XS (Comp.inlR _ (A2K).Rt c) ρ₁ ≤ B) : A2XSu (c.renameM ξ) ρ₂ ≤ B :=
  (exactXSum_renameM_eq _ _ _ ξ c hξ).trans_le ((exactXSum_inlR_eq _ (A2K).Rt (A2K).A _ (A2K).EC c ρ₁).symm.trans_le h)

private theorem adv2_qFree_false_bind_le {Δ a u} (e : A2E Δ a)
    (c2 : Comp (AtOps ℓ Pt C encT) A2W (HybTy ℓ Pt a :: HybCtx ℓ Pt Δ) (HybTy ℓ Pt u))
    (ρ : Env (HybCtx ℓ Pt Δ)) {Be Bbr : ℕ}
    (hE : A2XS ((A2K).liftE (compilePureExpr A2MB e)) ρ ≤ Be)
    (hB : ∀ v ∈ gsupp (A2K).padI (A2K).A (wireEval ((A2K).liftE (compilePureExpr A2MB e)) ρ),
      A2XSu c2 (.cons v ρ) ≤ Bbr) :
    A2XSu (.bind (liftE (A2K).I₀R (A2K).Emb (A2K).tbl (noStbl (A2K).I₀R) (compilePureExpr A2MB e)) c2)
      ρ ≤ Be + Bbr := by
  refine Nat.add_le_add ((exactXSum_inlR_eq A2W (A2K).Rt (A2K).A _ (A2K).EC _ ρ).symm.trans_le hE)
    (nat_sSup_le (M := Bbr) ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact hB v ((gsupp_inlR_eq A2W (A2K).Rt (A2K).A _ ρ).symm ▸ hv)

private theorem adv2_ite_le {Δ u} (e : A2E Δ .bool) (cT cF : A2C Δ u)
    (ρ : Env (HybCtx ℓ Pt Δ)) {Be Bbr : ℕ}
    (hE : A2XS ((A2K).liftC (compilePureComp A2MB (.ret e))) ρ ≤ Be)
    (hT : A2XS ((A2K).liftC (compilePureComp A2MB cT)) ρ ≤ Bbr)
    (hF : A2XS ((A2K).liftC (compilePureComp A2MB cF)) ρ ≤ Bbr) :
    A2XS ((A2K).liftC (compilePureComp A2MB (.ite e cT cF))) ρ ≤ Be + Bbr := by
  have hIR := fun {v} (c : Comp _ A2W _ v) => exactXSum_inlR_eq A2W (A2K).Rt (A2K).A (T2E ℓ w Pt C encT) (A2K).EC c ρ
  refine (hIR _).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · have hE' := (hIR _).symm.trans_le hE
    dsimp only [compilePureComp, reSampC, liftC] at hE'
    rw [liftE_of_qFree _ _ _ _ _ hqf] at hE'
    refine Nat.add_le_add hE' ?_
    split_ifs
    · exact (hIR _).symm.trans_le hT
    · exact (hIR _).symm.trans_le hF
  · refine adv2_qFree_false_bind_le e _ ρ hE fun bv _ => ?_
    dsimp only [exactXSum, exprExtra]
    rw [Nat.zero_add]
    cases bv
    · simp only [Expr.eval, env_get_zero, Bool.false_eq_true, ↓reduceIte, Comp.wk1]
      exact adv2_xs_ren (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) hF
    · simp only [Expr.eval, env_get_zero, ↓reduceIte, Comp.wk1]
      exact adv2_xs_ren (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) hT

private theorem adv2_caseOpt_qFree_false_le {Δ a u} (e : A2E Δ (.opt a))
    (cn : A2C Δ u) (cs : A2C (a :: Δ) u) (ρ : Env (HybCtx ℓ Pt Δ)) {Be Bbr : ℕ}
    (hqf : qFree (A2K).tbl (compilePureExpr A2MB e) = false) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hFit : compFitsW w (aEnc ℓ Pt) (A2K).A ((A2K).liftE (compilePureExpr A2MB e)) ρ)
    (hE : A2XS ((A2K).liftE (compilePureExpr A2MB e)) ρ ≤ Be)
    (hN : A2XS ((A2K).liftC (compilePureComp A2MB cn)) ρ ≤ Bbr)
    (hS : ∀ x, ValFitsW w (aEnc ℓ Pt) (HybTy ℓ Pt a) x →
      A2XS ((A2K).liftC (compilePureComp A2MB cs)) (.cons x ρ) ≤ Bbr) :
    A2XS ((A2K).liftC (compilePureComp A2MB (.caseOpt e cn cs))) ρ ≤ Be + Bbr := by
  refine (exactXSum_inlR_eq A2W (A2K).Rt (A2K).A _ (A2K).EC _ ρ).trans_le ?_
  simp only [compilePureComp, reSampC, liftC, hqf, Bool.false_eq_true, ↓reduceIte]
  refine adv2_qFree_false_bind_le e _ ρ hE fun ov hov => ?_
  dsimp only [exactXSum, exprExtra]
  rw [Nat.zero_add]
  rcases ov with _ | x
  · simp only [Expr.eval, env_get_zero, Option.elim, Comp.wk1]
    exact adv2_xs_ren (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) hN
  · simp only [Expr.eval, env_get_zero, Option.elim]
    exact adv2_xs_ren (liftRen fun ⦃_⦄ v => v.succ) _ (fun _ v => by
      cases v
      all_goals rfl) (hS x (compFitsW_val w (aEnc ℓ Pt) (A2K).A _ ρ hρ hFit (some x) hov))

private theorem adv2_ret0_xs {Δ u} (e : A2E Δ u) (he : noOpE e = true) (ρ : Env (HybCtx ℓ Pt Δ)) :
    A2XS ((A2K).liftC (compilePureComp A2MB (.ret e))) ρ = 0 := by
  refine (exactXSum_inlR_eq _ (A2K).Rt (A2K).A _ (A2K).EC _ ρ).trans ?_
  dsimp only [compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure A2MB (A2K).tbl he)]
  exact exprExtra_of_noOpE (T2E ℓ w Pt C encT) ρ (noOpE_compilePureExpr A2MB he)

private theorem adv2_dl_recv (ctx : Ts2Ctx ℓ w n_red qep q Pt) (la : Bool) {k : ℕ} (hk : k < fsQ q)
    {Δ outTy Bc} (argE : A2E Δ RecvArgTy)
    (eN : A2E (.prod (.opt (.prod .nat (.base FSort.msg))) stTy :: Δ) outTy)
    (eS : A2E (.prod .nat (.base FSort.msg) :: .prod (.opt (.prod .nat (.base FSort.msg))) stTy :: Δ) outTy)
    (ρ : Env (HybCtx ℓ Pt Δ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hArgF : exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB argE) ρ)
    (hRP0 : ReceiveInP0 (advCapPair ℓ n_red) maxForwardJumps (fsQ q) (fsQ q - (k + 1))
      (.cons ((compilePureExpr A2MB argE).eval ρ) ρ)) (hBc : Bc ≤ 200 * ℓ + 2 ^ 16)
    (hS : qFree (A2K).tbl (compilePureExpr A2MB eS) = true ∧
      ∀ res im, exprExtra (T2E ℓ w Pt C encT) (compilePureExpr A2MB eS) (.cons im (.cons res ρ)) ≤ Bc)
    (hArgNo : noOpE argE = true := by rfl) (heN : noOpE eN = true := by rfl) :
    A2XS ((A2K).liftC (compilePureComp A2MB (.bind
      (callC argE (receiveBody (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (I₀ := _) (Γ := Δ)
        maxForwardJumps (adv2MSlot q la) (adv2MSlot q la) la (advSDec A2Id)))
      (.caseOpt (.fst .v0) (.ret eN) (.ret eS))))) ρ ≤ 360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36 := by
  let E := T2E ℓ w Pt C encT
  have hStep (K' : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_h : Iface (HSig0 Pt ℓ) K'.T}
      (sL : HybSL (C := C) (encT := encT) K'.I₀ I₀_h) (qM : HybQM (C := C) (encT := encT) K'.I₀ I₀_h)
      (bd : Comp (HOps0 C ℓ encT A2Id) (HybI I₀_h) (RecvArgTy :: Δ)
        (.prod (.opt (.prod .nat (.base FSort.msg))) stTy)) {Br : ℕ} :
      let MB := mkHybMacroBundle C encT A2Id K' I₀_h sL qM
      exactXSum K'.A E K'.EC (K'.liftC (compilePureComp MB bd))
        (.cons ((compilePureExpr MB argE).eval ρ) ρ) ≤ Br →
      (qFree K'.tbl (compilePureExpr MB eS) = true ∧
        ∀ res im, exprExtra E (compilePureExpr MB eS) (.cons im (.cons res ρ)) ≤ Bc) →
      exactXSum K'.A E K'.EC (K'.liftC (compilePureComp MB
        (.bind (callC argE bd) (.caseOpt (.fst .v0) (.ret eN) (.ret eS))))) ρ ≤ Br + Bc := by
    intro MB hBd' hS'
    let I_wq := withOpQ K'.I₀R K'.Emb K'.tbl (noStbl K'.I₀R)
    have hEx0 := fun {Δ' u'} (e : A2E Δ' u') (he : noOpE e = true) ρ' =>
      exprExtra_of_noOpE E ρ' (noOpE_compilePureExpr MB he)
    refine (exactXSum_inlR_eq I_wq K'.Rt K'.A _ K'.EC _ ρ).trans_le ?_
    dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
    rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K'.tbl hArgNo)]
    dsimp only [exactXSum]
    rw [gsupp_ret_eq (fun g x y => K'.A (.inl g) x y) (compilePureExpr MB argE) ρ,
      Set.image_singleton, csSup_singleton, hEx0 argE hArgNo ρ, Nat.zero_add]
    refine Nat.add_le_add ((exactXSum_inlR_eq I_wq K'.Rt K'.A _ K'.EC _ _).symm.trans_le hBd')
      (nat_sSup_le (M := Bc) ?_)
    rintro _ ⟨res, _, rfl⟩
    rw [ite_pos_local (qFree_of_noOpE_pure MB K'.tbl rfl)]
    dsimp only [exactXSum]
    rw [hEx0 _ rfl, Nat.zero_add]
    change Option.elim res.1 _ _ ≤ Bc
    rcases res.1 with _ | im
    all_goals dsimp only [Option.elim]
    · rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K'.tbl heN)]
      exact (hEx0 eN heN (.cons res ρ)).le.trans (Nat.zero_le _)
    · rw [liftE_of_qFree _ _ _ _ _ hS'.1]
      exact hS'.2 res im
  exact (hStep A2K A2SL A2QM _ (fs2Kit_hyb_hOK_le A2Id ctx.win A2K A2SL A2QM (slotSampOps hw0) (slotQueryOps hw0) _
    (adv2_receiveBody_cap_ok ctx (fsQ q - (k + 1)) _ la (by omega) (ctx.hmSlot60 la) (Γ := Δ))
    (.cons ((compilePureExpr A2MB argE).eval ρ) ρ) hRP0 ⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hArgF, hρ⟩) hS).trans (by
    clear * - hBc
    omega)

section IrredAdv2XS
attribute [local irreducible] exactXSum

local notation "A2DlT" => Ty.prod (HDlQ (ℓ := ℓ) (Pt := Pt)) stTy
local notation "A2DlB" => fsQ q * 2 ^ 30 + (360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36)

private theorem adv2_dl_argIn {q k : ℕ} {Γ_dl : List (Ty (HSig0 Pt ℓ))}
    (ρ : Env (HybCtx ℓ Pt (A2DlT :: Γ_dl)))
    (hp : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) (Γ_dl := Γ_dl) q n_red k ρ) (_ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB (.fst (.snd (.var .zero)))) ρ ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB (.fst (.var .zero))) ρ ∧
    (∀ r ∈ ((compilePureExpr A2MB (.fst (.snd (.var .zero)))).eval ρ).2.1.1, HybRecOK ℓ (fsQ q) r) ∧
    Fig8PubAdBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr A2MB (.fst (.var .zero))).eval ρ).1 ∧
    WireSaltCtBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr A2MB (.fst (.var .zero))).eval ρ).2.2 := by
  cases ρ with
  | cons _ _ =>
    exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1,
      fig8PubAdBound_mono adv2_cap_le (fig8PubAdBound_of_enc_len _ hp.2.1),
      wireSaltCtBound_mono adv2_cap_le hp.2.2.1⟩

private theorem adv2_deliver_exactXSum_le (ctx : Ts2Ctx ℓ w n_red qep q Pt) (la : Bool) {k : ℕ}
    (hk : k < fsQ q) {Γ_dl : List (Ty (HSig0 Pt ℓ))} (ρ0 : Env (HybCtx ℓ Pt (A2DlT :: Γ_dl)))
    (hp0 : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) q n_red k ρ0) (hρ0 : EnvFitsW w (aEnc ℓ Pt) ρ0) :
    A2XS ((A2K).liftC (compilePureComp A2MB (deliverBody (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (I₀ := _) (Γ := Γ_dl)
      maxForwardJumps (fsQ q) (adv2MSlot q la) (adv2MSlot q la) la (advSDec A2Id)))) ρ0 ≤ A2DlB := by
  let E := T2E ℓ w Pt C encT
  dsimp only [deliverBody]
  refine (adv2_ite_le (Be := 0) (Bbr := A2DlB) _ _ _ ρ0
    (adv2_ret0_xs (hsEnded (.fst (.snd (.var .zero)))) rfl ρ0).le
    ((adv2_ret0_xs _ rfl ρ0).le.trans (Nat.zero_le _)) ?_).trans (Nat.zero_add _).le
  have hFindOK := findInTransitE_ok (qep := qep) (q := q) (n := n_red) A2Id A2K A2SL A2QM
    ctx.win ctx.ptF ctx.hℓ ctx.hW (fsQ q) (lt_trans ctx.hqR32 (by decide))
    (Γ := A2DlT :: Γ_dl) (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
    (P := Adv2DlP0 q n_red k) adv2_dl_argIn
  let findE : A2E (A2DlT :: Γ_dl) _ :=
    findInTransitE (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero))
  have hqFind : qFree (A2K).tbl (compilePureExpr A2MB findE) = false := by
    dsimp only [findE, findInTransitE, callE, findInTransitBody, hsInTransit,
      Expr.v0, Expr.v1, compilePureExpr, qFree]
    rw [adv2_recMatches_qFree]
    rfl
  refine adv2_caseOpt_qFree_false_le (Be := fsQ q * 2 ^ 30)
    (Bbr := 360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) findE _ _ ρ0 hqFind hρ0
    (hFindOK.fits ρ0 hp0 hρ0)
    (fs2Kit_hyb_hOK_le A2Id ctx.win A2K A2SL A2QM (slotSampOps hw0) (slotQueryOps hw0) (.ret findE)
      hFindOK ρ0 hp0 hρ0)
    ((adv2_ret0_xs _ rfl ρ0).le.trans (Nat.zero_le _)) fun rRec hoptFit => ?_
  let ρ1 : Env (HybCtx ℓ Pt (recTy :: A2DlT :: Γ_dl)) := .cons rRec ρ0
  refine adv2_dl_recv ctx la hk (.pair (.pair (.some (recMsg .v0)) (.fst .v1)) (.snd .v1)) _ _
    ρ1 ⟨hoptFit, hρ0⟩ ⟨⟨trivial, trivial⟩, trivial⟩ (by
      cases ρ0 with
      | cons _ _ => exact hp0) le_rfl ?_
  let EX : ∀ {Ξ u}, A2E Ξ u → Prop := fun e =>
    qFree (A2K).tbl (compilePureExpr A2MB e) = true ∧
    ∀ ρ', exprExtra E (compilePureExpr A2MB e) ρ' ≤ 200 * ℓ + 2 ^ 16
  have hQ0 := fun {Δ' u'} (e : A2E Δ' u') (he : noOpE e = true) => qFree_of_noOpE_pure A2MB (A2K).tbl he
  have hX0 := fun {Δ' u'} (e : A2E Δ' u') (he : noOpE e = true) ρ' =>
    exprExtra_of_noOpE E ρ' (noOpE_compilePureExpr A2MB he)
  have hEqM : ∀ {Ξ} (e : A2E Ξ (.prod (.base .msg) (.base .msg))),
      noOpE e = true → EX (eqME (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 e) := fun e he =>
    ⟨by
      dsimp only [eqME, compilePureExpr, qFree, mkHybMacroBundle, hybOpMacro, eqPlainExpr, opPure,
        Expr.wkTop1, Expr.renameM]
      exact (congrArg (· && true) (hQ0 e he)).trans rfl,
     fun ρ' => by
      change exprExtra E (compilePureExpr A2MB e) ρ' +
        (0 + E.opX (.inl .plainEq) ((compilePureExpr A2MB e).eval ρ')) ≤ _
      rw [hX0 e he ρ', Nat.zero_add, Nat.zero_add,
        show E = fsEMF0 ℓ Pt C encT w from fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
      rcases (compilePureExpr A2MB e).eval ρ' with ⟨m1, m2⟩
      exact (fsEMF0_opX_le_fsSiteOpX ctx.win.1 C encT (.inl .plainEq) (m1, m2)).trans
        (plainEq_op_ok ctx.win ctx.hℓ ctx.hW C encT m1 m2).2⟩
  have hPl {Ξ a b} {x : A2E Ξ a} {y : A2E Ξ b} (hx : EX x) (hy : noOpE y = true := by rfl) : EX (.pair x y) :=
    ⟨by simp only [compilePureExpr, qFree, hx.1, hQ0 _ hy, Bool.and_true],
     fun ρ' => by simpa only [compilePureExpr, exprExtra, hX0 _ hy, Nat.add_zero] using hx.2 ρ'⟩
  have hPr {Ξ a b} {x : A2E Ξ a} {y : A2E Ξ b} (hy : EX y) (hx : noOpE x = true := by rfl) : EX (.pair x y) :=
    ⟨by simp only [compilePureExpr, qFree, hy.1, hQ0 _ hx, Bool.true_and],
     fun ρ' => by simpa only [compilePureExpr, exprExtra, hX0 _ hx, Nat.zero_add] using hy.2 ρ'⟩
  have hLet {Ξ a b} {x : A2E Ξ a} {y : A2E (a :: Ξ) b} (hx : EX x) (hy : noOpE y = true := by rfl) :
      EX (.letE x y) :=
    ⟨by simp only [compilePureExpr, qFree, hx.1, hQ0 _ hy, Bool.and_true],
     fun ρ' => by simpa only [compilePureExpr, exprExtra, hX0 _ hy, Nat.add_zero] using hx.2 ρ'⟩
  have hIteQ {Ξ a} {c : A2E Ξ .bool} {x y : A2E Ξ a} (hy : EX y) (hc : noOpE c = true := by rfl)
      (hx : noOpE x = true := by rfl) : EX (.ite c x y) :=
    ⟨by simp only [compilePureExpr, qFree, hy.1, hQ0 _ hc, hQ0 _ hx, Bool.true_and], fun ρ' => by
      simpa only [compilePureExpr, exprExtra, hX0 _ hc, hX0 _ hx, Nat.zero_add, Nat.zero_max] using hy.2 ρ'⟩
  have hAnd {Ξ} {x y : A2E Ξ .bool} (hy : EX y) (hx : noOpE x = true := by rfl) : EX (.and x y) :=
    ⟨by simp only [compilePureExpr, qFree, hy.1, hQ0 _ hx, Bool.true_and],
     fun ρ' => by simpa only [compilePureExpr, exprExtra, hX0 _ hx, Nat.zero_add] using hy.2 ρ'⟩
  suffices hRem : EX _ from ⟨hRem.1, fun res im => hRem.2 (.cons im (.cons res ρ1))⟩
  dsimp only [removeFromTransitE, callE, mkHS, orE]
  exact hPr (hPl (hLet (hPl (hPl (hPr (hPr (hPl (hIteQ (hAnd (hIteQ (hEqM _ rfl)))))))))))

private theorem adv2_inject_exactXSum_le (ctx : Ts2Ctx ℓ w n_red qep q Pt) (la : Bool) {k : ℕ}
    (hk : k < fsQ q) {Γ_dl : List (Ty (HSig0 Pt ℓ))} (ρ0 : Env (HybCtx ℓ Pt (A2DlT :: Γ_dl)))
    (hp0 : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) q n_red k ρ0) (hρ0 : EnvFitsW w (aEnc ℓ Pt) ρ0) :
    A2XS ((A2K).liftC (compilePureComp A2MB (injectBody (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (I₀ := _) (Γ := Γ_dl)
      maxForwardJumps (fsQ q) (adv2MSlot q la) (adv2MSlot q la) la (advSDec A2Id)))) ρ0 ≤ A2DlB := by
  dsimp only [injectBody]
  have hAnyOK := anyInTransitE_ok (qep := qep) (q := q) (n := n_red) A2Id A2K A2SL A2QM
    ctx.win ctx.ptF ctx.hℓ ctx.hW (fsQ q) (lt_trans ctx.hqR32 (by decide))
    (Γ := A2DlT :: Γ_dl) (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
    (P := Adv2DlP0 q n_red k) adv2_dl_argIn
  let guardE : A2E (A2DlT :: Γ_dl) .bool :=
    orE (hsEnded (.fst (.snd (.var .zero))))
      (anyInTransitE (LAe ℓ Pt C encT A2Id) (LPrg C) 1 1 (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero)))
  have hqGuard : qFree (A2K).tbl (compilePureExpr A2MB guardE) = false := by
    dsimp only [guardE, orE, hsEnded, anyInTransitE, callE, anyInTransitBody, hsInTransit,
      Expr.v0, Expr.v1, compilePureExpr, qFree]
    rw [adv2_recMatches_qFree]
    rfl
  have hGuardOK := liftE_ite_hyb_ok A2Id A2K A2SL A2QM (Pt_t := fun _ => True) (Pt_f := fun _ => True) hqGuard
    (adv2_noE rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
    (adv2_noE rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (hAnyOK.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
  exact adv2_ite_le (Be := fsQ q * 2 ^ 30) (Bbr := 360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36)
    guardE _ _ ρ0 ((fs2Kit_hyb_hOK_le A2Id ctx.win A2K A2SL A2QM (slotSampOps hw0) (slotQueryOps hw0)
      (.ret guardE) hGuardOK ρ0 hp0 hρ0).trans (by simp))
    ((adv2_ret0_xs _ rfl ρ0).le.trans (Nat.zero_le _))
    (adv2_dl_recv ctx la hk (.pair (.pair .none (.fst .v0)) (.snd .v0)) _ _
      ρ0 hρ0 ⟨⟨trivial, trivial⟩, trivial⟩ (by
        cases ρ0 with
        | cons _ _ => exact hp0) (Nat.zero_le _)
      ((fun hNoS => ⟨qFree_of_noOpE_pure A2MB (A2K).tbl hNoS,
        fun _ _ => (exprExtra_of_noOpE (T2E ℓ w Pt C encT) _ (noOpE_compilePureExpr A2MB hNoS)).le⟩) rfl))

end IrredAdv2XS

end Adv2Cap

section Ts2Hyb
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]

private structure Ts2HybKit (ctx : Ts2Ctx ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (K : Fs2LiftKit ℓ Pt C encT w ctx.hw0 n_red)
    (I₀_hyb : Iface (HSig0 Pt ℓ) K.T) {rInH : Ty (HSig0 Pt ℓ)}
    (G : HybCfg (C := C) (encT := encT) idOf I₀_hyb K.I₀ rInH) where
  sL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb
  qM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb
  hSMac : ∀ s, G.sMac s = (mkHybMacroBundle C encT idOf K I₀_hyb sL qM).sampMacro s
  hQMac : ∀ g, G.qMac g = (mkHybMacroBundle C encT idOf K I₀_hyb sL qM).queryMacro g
  hSOps : ∀ s, CompOps (fsPreOpB C encT) (sL s)
  hQOps : ∀ g, CompOps (fsPreOpB C encT) (qM g)
  hSampSum : ∀ {Δ} (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (_hno : noOpE ia = true) (P : Env (HybCtx ℓ Pt Δ) → Prop),
    (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sL qM) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ) ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sL qM) ia).eval ρ)) →
    ∃ X : Env (HybCtx ℓ Pt Δ) → ℕ, hybCompXBSum idOf K sL qM (G.sampId ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30
  hEncSum : ∀ f, G.sEnc = some f → ∀ {Δ}
    (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (_hno : noOpE iam = true) (P : Env (HybCtx ℓ Pt Δ) → Prop),
    (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let eC := compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sL qM) iam
      exprFitsW w (aEnc ℓ Pt) eC ρ ∧ (eC.eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV (eC.eval ρ).1.2)).length ≤ sessSendMaxPub ℓ) →
    ∃ X : Env (HybCtx ℓ Pt Δ) → ℕ, hybCompXBSum idOf K sL qM (f iam) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32

private abbrev advHybKit (ctx : Ts2Ctx ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (la : Bool) :
    Ts2HybKit ctx C encT idOf (slotLiftKit ℓ Pt C encT w ctx.hw0 n_red) (A2IOt0 ℓ Pt C encT)
      (advHybCfg C encT idOf (fsQ q) la) where
  sL := slotSampL (n := n_red) ctx.hw0
  qM := slotQueryM (n := n_red) ctx.hw0
  hSMac := fun s => by
    rcases s with ⟨⟩ | (_ | _ | (_ | _))
    all_goals rfl
  hQMac := fun
    | .enc | .dec => rfl
  hSOps := slotSampOps ctx.hw0
  hQOps := slotQueryOps ctx.hw0
  hSampSum := slotSampleIdeal_sum idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW
  hEncSum := fun _ hf => Option.some.inj hf ▸ otSpecialEncC_sum idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW

variable {ctx : Ts2Ctx ℓ w n_red qep q Pt} {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {K : Fs2LiftKit ℓ Pt C encT w ctx.hw0 n_red} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T} {rInH : Ty (HSig0 Pt ℓ)}
  {G : HybCfg (C := C) (encT := encT) idOf I₀_hyb K.I₀ rInH}

local notation "HXS" => exactXSum K.A (T2E ℓ w Pt C encT) K.EC

private abbrev Ts2HybKit.MB (H : Ts2HybKit ctx C encT idOf K I₀_hyb G) :=
  mkHybMacroBundle C encT idOf K I₀_hyb H.sL H.qM

private abbrev DlIjProp (H : Ts2HybKit ctx C encT idOf K I₀_hyb G) (B_out : ℕ)
    (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote) (isIj : Bool) : Prop :=
  ∀ a c, t = (if isIj then .inr (a, c) else .inl (.inr (a, c))) →
    PubQIn Pt ℓ w n_red (if isIj then .inr (a, c) else .inl (.inr (a, c))) →
    let ρ0 : Env (HybCtx ℓ Pt (.prod HDlQ stTy :: DlIjΓ)) :=
      .cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlIjEnv isIj a c s)
    EnvFitsW w (aEnc ℓ Pt) ρ0 →
    HXS (K.liftC (compilePureComp H.MB (match isIj with
      | false => deliverBody (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I₀ := I₀_hyb)
          (Γ := DlIjΓ) maxForwardJumps (fsQ q) G.jPos G.mSlot G.la G.sDec
      | true => injectBody (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I₀ := I₀_hyb)
          (Γ := DlIjΓ) maxForwardJumps (fsQ q) G.jPos G.mSlot G.la G.sDec))) ρ0 ≤ B_out

attribute [local irreducible] exactXSum

/-- Unified 6-arm `hybHandlePreC` `exactXSum` bound shared by BOTH Coin (`prgRed*`) and Adv
(`multiRed*`). -/
private theorem hyb_static_handlePre_exactXSum_le (H : Ts2HybKit ctx C encT idOf K I₀_hyb G)
    (hjPos : G.jPos < 2 ^ 60) (B_out : ℕ) (hB_tr : fsQ q * 2 ^ 30 + 2 ^ 36 + 1220000 * ℓ ≤ B_out)
    (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (hk : k < fsQ q)
    (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s)
    (hDlIj : ∀ isIj, DlIjProp H B_out t s isIj) :
    HXS (K.liftC (compilePureComp H.MB (G.cPre (fsQ q))))
      (.cons s (.cons ((RCd ℓ Pt).qenc t) .nil)) ≤ B_out := by
  let E := T2E ℓ w Pt C encT
  have ht := sessPubQPred_to_pubQIn ctx.win htQ
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0 := valFitsW_qenc_of_pubQIn ctx.win ctx.hℓ ctx.hW ht
  have hSum {Δ a b u B} {l : Comp _ _ (a :: Δ) u} {r : Comp _ _ (b :: Δ) u} {ρ : Env (HybCtx ℓ Pt Δ)}
      (v : Var Δ (.sum a b))
      (h : Sum.elim (fun x => HXS (K.liftC (compilePureComp H.MB l)) (.cons x ρ) ≤ B)
        (fun y => HXS (K.liftC (compilePureComp H.MB r)) (.cons y ρ) ≤ B) (ρ.get (mapPureVar _ v))) :
      HXS (K.liftC (compilePureComp H.MB (.caseSum (.var v) l r))) ρ ≤ B :=
    (fs2Kit_hyb_caseStep_exactXSum_eq idOf K E H.sL H.qM (u := u) v l r ρ).trans_le (by
      generalize ρ.get (mapPureVar _ v) = s0 at h ⊢
      cases s0
      all_goals exact h)
  have hCP {Δ u v outT} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
      (body : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (u :: Δ) v)
      (retE : Expr (HOps0 C ℓ encT idOf) (v :: Δ) outT) ρ {B}
      (hB : HXS (K.liftC (compilePureComp H.MB body)) (.cons ((compilePureExpr H.MB arg).eval ρ) ρ) ≤ B)
      (hArgNo : noOpE arg = true := by rfl) (hRetNo : noOpE retE = true := by rfl) :=
    fs2Kit_hyb_callPair_exactXSum_le idOf K E H.sL H.qM arg body retE
      (qFree_of_noOpE_pure H.MB K.tbl hArgNo) (fun _ => exprExtra_of_noOpE E _ (noOpE_compilePureExpr H.MB hArgNo))
      (qFree_of_noOpE_pure H.MB K.tbl hRetNo) (fun _ => exprExtra_of_noOpE E _ (noOpE_compilePureExpr H.MB hRetNo))
      ρ (B_arm := B) hB
  dsimp only [HybCfg.cPre, hybHandlePreC, Expr.v0, Expr.v1]
  let ρBase : Env (HybCtx ℓ Pt [stTy, ratchetQ]) := .cons s (.cons ((RCd ℓ Pt).qenc t) .nil)
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · obtain ⟨_, hSumX, hLe⟩ := transmitBody_compXBSum idOf K H.sL H.qM ctx.win ctx.ptF ctx.hℓ ctx.hW
      H.hSOps H.hQOps maxForwardJumps (fsQ q) G.jPos G.mSlot le_rfl ctx.hqR32 hjPos
      G.sampId G.sEnc H.hSampSum H.hEncSum (Γ := [HTrQ, stTy, ratchetQ])
    let ρ0 : Env (HybCtx ℓ Pt [HTrQ, stTy, ratchetQ]) := .cons (fig8PubAdV a, m_pt) ρBase
    let ρ1 : Env (HybCtx ℓ Pt [.prod HTrQ stTy, HTrQ, stTy, ratchetQ]) := .cons ((fig8PubAdV a, m_pt), s) ρ0
    exact hSum (.succ .zero) ((hCP (.pair .v0 .v1) _ _ ρ0 ((exactXSum_le_of_compXBSum hSumX ρ1).trans
      (hLe ρ1 ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0, hs.1⟩, hq0, hs.1, hq0, trivial⟩))).trans (by
      clear * - hB_tr
      omega))
  · obtain ⟨_, hSumX, hLe⟩ := challengeBody_compXBSum idOf K H.sL H.qM ctx.win ctx.ptF ctx.hℓ ctx.hW
      H.hSOps H.hQOps maxForwardJumps (fsQ q) G.jPos G.mSlot le_rfl ctx.hqR32 hjPos
      G.sampId G.sEnc H.hSampSum H.hEncSum (Γ := [HChQ, HR1, stTy, ratchetQ])
    let ρ0 : Env (HybCtx ℓ Pt [HChQ, HR1, stTy, ratchetQ]) :=
      .cons (fig8PubAdV a, (m0, m1)) (.cons (.inl (fig8PubAdV a, (m0, m1))) ρBase)
    let ρ1 : Env (HybCtx ℓ Pt [.prod HChQ stTy, HChQ, HR1, stTy, ratchetQ]) := .cons ((fig8PubAdV a, (m0, m1)), s) ρ0
    exact hSum (.succ .zero) (hSum .zero ((hCP (.pair .v0 .v2) _ _ ρ0
      ((exactXSum_le_of_compXBSum hSumX ρ1).trans
        (hLe ρ1 ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0, hs.1⟩, hq0, hq0, hs.1, hq0, trivial⟩))).trans (by
      clear * - hB_tr
      omega)))
  · let ρ0 : Env (HybCtx ℓ Pt [.unit, HR2, HR1, stTy, ratchetQ]) :=
      .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) ρBase))
    exact hSum (.succ .zero) (hSum .zero (hSum .zero (hCP .v3 _ _ ρ0
      ((fs2Kit_hyb_hOK_le idOf ctx.win K H.sL H.qM H.hSOps H.hQOps _
        (corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K H.sL H.qM
          ctx.win ctx.hℓ ctx.hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) G.la (by omega) ctx.hqR32
          (Γ := [.unit, HR2, HR1, stTy, ratchetQ])) (.cons s ρ0)
        ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩).trans
        ((Nat.add_le_add (Nat.mul_le_mul_left (fsQ q) (by decide : 1300000 ≤ 2 ^ 30))
          (by decide : 2 ^ 20 ≤ 2 ^ 36)).trans (Nat.le_trans (Nat.le_add_right _ (1220000 * ℓ)) hB_tr))))))
  · refine hSum (.succ .zero) (hSum .zero (hSum .zero (hSum .zero ?_)))
    dsimp only [corruptReceiverDBody, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    exact (fs2Kit_hyb_hOK_le idOf ctx.win K H.sL H.qM H.hSOps H.hQOps _
      (fs2Kit_hyb_cr_hybCompOK idOf ctx.win K H.sL H.qM ctx.hq32)
      (.cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons (.inr (.inr (.inl ()))) ρBase))) :
        Env (HybCtx ℓ Pt [.unit, HR3, HR2, HR1, stTy, ratchetQ])) trivial
      ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩).trans (by
      clear * - hB_tr
      omega)
  · exact hSum (.succ .zero) (hSum .zero (hSum .zero (hSum .zero (hSum .zero (hCP (.pair .v0 .v5) _ _ _
      (hDlIj false a c rfl ht ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩))))))
  · exact hSum (.succ .zero) (hSum .zero (hSum .zero (hSum .zero (hSum .zero (hCP (.pair .v0 .v5) _ _ _
      (hDlIj true a c rfl ht ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩))))))

end Ts2Hyb

/-! ## §3. Adv `WireQDom` (`slotQDom2`) Combinators & `handlePre` Query-Domain Proof -/

private theorem wireQDom_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (Q : ∀ g : (Iface.addRest I Rt).Tag, ((Iface.addRest I Rt).dom g).denote → Prop)
    {Γ t} (cm : Comp O I Γ t) (ρ : Env Γ) :
    WireQDom (Iface.addRest I Rt) A Q (wireEval (Comp.inlR I Rt cm) ρ) ↔
      WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) (wireEval cm ρ) := by
  rw [wireEval_inlR]
  generalize wireEval cm ρ = oa
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQDom]
  | query_bind t mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    rcases t with u | ⟨g, x⟩
    all_goals simp only [WireQDom, inlWireImpl, liftM, monadLift, MonadLift.monadLift, query] at ih ⊢
    · exact forall_congr' ih
    · exact and_congr_right' (forall_congr' fun a => imp_congr_right fun _ => ih a)

section Adv2W

variable {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}

local notation "W2K" => slotLiftKit ℓ Pt C encT w hw0 n_red
local notation "W2QDom" => slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)

private theorem wireQDom_of_wTagGame_zero
    {Γ t} (cm : Comp (AtOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) Γ t) (ρ : Env Γ)
    (hq : cm.queries (wTagGame (hw0 := hw0)) (fun _ => 0) = 0) :
    WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) W2QDom (wireEval cm ρ) := by
  have h0 := hq ▸ wCost_wireEval_queries_tag (fsSlotPadA ℓ Pt C encT w hw0 n_red) (wTagGame (hw0 := hw0)) cm ρ
  generalize wireEval cm ρ = oa at h0 ⊢
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
    simp only [WCost, WireQDom, OracleComp.construct_query_bind] at h0 ⊢
    rcases t with u | ⟨(_ | ⟨_, hs⟩ | _) | _, x⟩
    · exact fun v => ih v (h0 v)
    · exact ⟨trivial, fun y hy => ih y (h0.2 y hy)⟩
    · exact nomatch hs
    all_goals
      exact absurd h0.1 (by
        dsimp [wTagGame] at h0
        omega)

local notation "W2W" =>
  withOpQ (Fs2LiftKit.I₀R W2K) (Fs2LiftKit.Emb W2K) (Fs2LiftKit.tbl W2K) (noStbl (Fs2LiftKit.I₀R W2K))

private theorem adv2_queries_inlR {Δ u} {w₂ : (W2W).Tag → ℕ} (c : Comp (AtOps ℓ Pt C encT) W2W Δ u)
    (hw : ∀ g : (W2W).Tag, wTagGame (hw0 := hw0) (.inl g) = w₂ g := by
      rintro (_ | ⟨_, hs⟩ | _)
      all_goals
        first
        | exact nomatch hs
        | rfl) :
    (Comp.inlR _ (W2K).Rt c).queries (wTagGame (hw0 := hw0)) (fun _ => 0) = c.queries w₂ (fun _ => 0) :=
  (queries_inlR_zero_samp _ (W2K).Rt wTagGame _).trans (queries_congr_wQ hw (fun _ => 0) c)

private theorem adv2_wRen {Δ₁ Δ₂ u} (ξ : ∀ ⦃v⦄, Var Δ₁ v → Var Δ₂ v) (c : Comp (AtOps ℓ Pt C encT) W2W Δ₁ u)
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂} (hξ : ∀ ⦃v⦄ (i : Var Δ₁ v), ρ₂.get (ξ i) = ρ₁.get i)
    (h : WireQDom (A2I ℓ Pt C encT w hw0) (W2K).A W2QDom (wireEval (Comp.inlR _ (W2K).Rt c) ρ₁)) :
    WireQDom (A2I ℓ Pt C encT w hw0) (W2K).A W2QDom (wireEval (Comp.inlR _ (W2K).Rt (c.renameM ξ)) ρ₂) := by
  rw [inlR_renameM_comm]
  exact (congrArg (WireQDom _ _ _) (wireEval_renameM_eq ξ _ hξ)).mpr h

private theorem adv2_wLiftE {Δ u} (e : Expr (AtOps ℓ Pt C encT) Δ u) (ρ : Env Δ) :
    WireQDom (A2I ℓ Pt C encT w hw0) (W2K).A W2QDom
      (wireEval (Comp.inlR _ (W2K).Rt (liftE (W2K).I₀R (W2K).Emb (W2K).tbl (noStbl (W2K).I₀R) e)) ρ) :=
  wireQDom_of_wTagGame_zero _ ρ
    ((adv2_queries_inlR _).trans (liftE_queries_game_zero (W2K).I₀R (W2K).Emb (W2K).tbl e))

variable [DecidableEq Pt] {idOf : Party → IdentityKey}

local notation "W2MB" => mkHybMacroBundle C encT idOf W2K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
local notation "W2C" => Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT)
local notation "W2E" => Expr (HOps0 C ℓ encT idOf)

private def Adv2WQC {Δ u} (c : W2C Δ u) (ρ : Env (HybCtx ℓ Pt Δ)) : Prop :=
  WireQDom (A2I ℓ Pt C encT w hw0) (W2K).A W2QDom (wireEval ((W2K).liftC (compilePureComp W2MB c)) ρ)

local notation "W2QC" => Adv2WQC (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) (C := C)
  (encT := encT) (hw0 := hw0) (idOf := idOf)

private theorem queries_wTagGame_liftC_compilePureComp {Γ t} (c : W2C Γ t) :
    ((W2K).liftC (compilePureComp W2MB c)).queries (wTagGame (hw0 := hw0)) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  refine (adv2_queries_inlR _).trans ((liftC_queries_game_eq (W2K).I₀R (W2K).Emb (W2K).tbl _).trans ?_)
  refine (queries_reSampC (f := fsSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) (compilePureComp W2MB c)).trans ?_
  induction c with
  | ret _ => rfl
  | sample s _ =>
    dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
    rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]
    rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _))
    all_goals rfl
  | query g₀ _ =>
    exact (congrArg (0 + ·) (queries_renameM_eq (fun _ => 1) (fun _ => 0) _ _)).trans (by
      cases g₀
      all_goals rfl)
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact congrArg₂ max ih1 ih2
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih => exact congrArg (n * ·) ih

private theorem adv2_wZero {Δ u} {c : W2C Δ u} {ρ : Env (HybCtx ℓ Pt Δ)}
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0 := by rfl) : W2QC c ρ :=
  wireQDom_of_wTagGame_zero _ ρ ((queries_wTagGame_liftC_compilePureComp c).trans hq)

private theorem adv2_wBind {Δ u v} {m : W2C Δ u} {f : W2C (u :: Δ) v} {ρ}
    (hm : W2QC m ρ) (hf : ∀ z, W2QC f (.cons z ρ)) : W2QC (.bind m f) ρ :=
  (wireQDom_bind_iff _ _ _).mpr ⟨hm, fun z _ => hf z⟩

private theorem adv2_wCall {Δ u v} {arg : W2E Δ u} {body : W2C (u :: Δ) v} {ρ}
    (hb : W2QC body (.cons ((compilePureExpr W2MB arg).eval ρ) ρ))
    (hqf : qFree (W2K).tbl (compilePureExpr W2MB arg) = true := by rfl) : W2QC (callC arg body) ρ := by
  dsimp only [callC, Adv2WQC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ hqf]
  simpa [Adv2WQC, Comp.inlR, wireEval] using hb

private theorem adv2_wBC0 {Δ u v w'} {arg : W2E Δ u} {bd : W2C (u :: Δ) v} {c2 : W2C (v :: Δ) w'} {ρ}
    (hb : W2QC bd (.cons ((compilePureExpr W2MB arg).eval ρ) ρ))
    (hqf : qFree (W2K).tbl (compilePureExpr W2MB arg) = true := by rfl)
    (hc2 : c2.queries (fun _ => 1) (fun _ => 0) = 0 := by rfl) : W2QC (.bind (callC arg bd) c2) ρ :=
  adv2_wBind (adv2_wCall hb hqf) fun _ => adv2_wZero hc2

private theorem adv2_wIte {Δ u} {b : W2E Δ .bool} {c1 c2 : W2C Δ u} {ρ}
    (h1 : W2QC c1 ρ) (h2 : W2QC c2 ρ) : W2QC (.ite b c1 c2) ρ := by
  dsimp only [Adv2WQC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  all_goals dsimp only [Comp.inlR, wireEval]
  · split_ifs
    · exact h1
    · exact h2
  · refine (wireQDom_bind_iff _ _ _).mpr ⟨adv2_wLiftE _ ρ, fun bv _ => ?_⟩
    cases bv
    · simp only [Expr.eval, env_get_zero, Bool.false_eq_true, ↓reduceIte, Comp.wk1]
      exact adv2_wRen (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) h2
    · simp only [Expr.eval, env_get_zero, ↓reduceIte, Comp.wk1]
      exact adv2_wRen (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) h1

private theorem adv2_wOpt {Δ a u} {e : W2E Δ (.opt a)} {cn : W2C Δ u} {cs : W2C (a :: Δ) u} {ρ}
    (hn : W2QC cn ρ) (hsA : ∀ x, W2QC cs (.cons x ρ)) : W2QC (.caseOpt e cn cs) ρ := by
  dsimp only [Adv2WQC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  all_goals dsimp only [Comp.inlR, wireEval]
  · cases (compilePureExpr W2MB e).eval ρ
    · exact hn
    · exact hsA _
  · refine (wireQDom_bind_iff _ _ _).mpr ⟨adv2_wLiftE _ ρ, fun ov _ => ?_⟩
    rcases ov with _ | x
    · simp only [Expr.eval, env_get_zero, Comp.wk1]
      exact adv2_wRen (fun ⦃_⦄ v => v.succ) _ (fun _ _ => rfl) hn
    · simp only [Expr.eval, env_get_zero]
      exact adv2_wRen (liftRen fun ⦃_⦄ v => v.succ) _ (fun _ v => by
        cases v
        all_goals rfl) (hsA x)

private theorem adv2_wSum {Δ a b u} (v : Var Δ (.sum a b)) {l : W2C (a :: Δ) u}
    {r : W2C (b :: Δ) u} {ρ}
    (h : Sum.elim (fun x => W2QC l (.cons x ρ)) (fun y => W2QC r (.cons y ρ)) (ρ.get (mapPureVar _ v))) :
    W2QC (.caseSum (.var v) l r) ρ := by
  dsimp only [Adv2WQC, Fs2LiftKit.liftC, compilePureComp, compilePureExpr, reSampC, liftC, qFree]
  simp only [↓reduceIte, Comp.inlR, wireEval, Expr.eval]
  generalize ρ.get (mapPureVar _ v) = s0 at h ⊢
  cases s0
  all_goals exact h

private theorem adv2_wQuery {Δ} {g : (A2IOt ℓ Pt C encT).Tag}
    {e : W2E Δ ((A2IOt ℓ Pt C encT).dom g)} {ρ : Env (HybCtx ℓ Pt Δ)}
    (hx : match g, (compilePureExpr W2MB e).eval ρ with
      | .enc, v => W2QDom (.inl (.inr (.inr .enc))) v
      | .dec, v => W2QDom (.inl (.inr (.inr .dec))) v)
    (hqf : qFree (W2K).tbl (compilePureExpr W2MB e) = true := by rfl) :
    W2QC (.query (I := A2IOt ℓ Pt C encT) g e) ρ := by
  have hQ : ∀ (tg : OTCCATag) (v : ((A2I ℓ Pt C encT w hw0).dom (.inl (.inr (.inr tg)))).denote),
      W2QDom (.inl (.inr (.inr tg))) v →
      WireQDom (A2I ℓ Pt C encT w hw0) (W2K).A W2QDom
        (query (spec := unifSpec + wireSpec (A2I ℓ Pt C encT w hw0)) (.inr ⟨.inl (.inr (.inr tg)), v⟩)) :=
    fun tg v hv => by
      have hq : (query (spec := unifSpec + wireSpec (A2I ℓ Pt C encT w hw0)) (.inr ⟨.inl (.inr (.inr tg)), v⟩) :
          OracleComp (unifSpec + wireSpec (A2I ℓ Pt C encT w hw0)) _) =
          (liftM ((unifSpec + wireSpec (A2I ℓ Pt C encT w hw0)).query _) >>= pure) := by simp
      rw [hq]
      simp only [WireQDom, OracleComp.construct_query_bind]
      exact ⟨hv, fun _ _ => trivial⟩
  cases g
  all_goals
    dsimp only [Adv2WQC, Fs2LiftKit.liftC, compilePureComp, mkHybMacroBundle, slotQueryM, compWkTop1,
      Comp.renameM, Expr.renameM, reSampC, liftC, qFree]
    rw [liftE_of_qFree _ _ _ _ _ hqf]
    simp only [↓reduceIte, Comp.inlR, wireEval, Expr.eval]
    refine (wireQDom_bind_iff _ _ _).mpr ⟨trivial, fun x hx' => ?_⟩
    rw [mem_gsupp_pure hx']
    dsimp only at hx
  · exact hQ .enc _ hx
  · exact hQ .dec _ hx

section IrredAdv2WQC
attribute [local irreducible] Adv2WQC

private theorem adv2_static_handlePre_wireQDom {q : ℕ} (hqR32 : fsQ q < 2 ^ 32) (la : Bool)
    (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    W2QC ((advHybCfg C encT idOf (fsQ q) la).cPre (fsQ q)) (.cons s (.cons ((RCd ℓ Pt).qenc t) .nil)) := by
  let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hls60 : s.1.1.1.1.2 + 1 < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hs.2.1.1.trans (Nat.sub_le _ _)) 1)
      (Nat.lt_trans (Nat.add_lt_add_right hqR32 1) (by omega))
  have hWTc {Δ} (a : PubAd Pt) (msg : Plain ℓ) (ha60 : a.1.1 < 2 ^ 60)
      (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ)
      (hsV : (HybTy ℓ Pt hsTy).denote) (ρt : Env (HybCtx ℓ Pt Δ)) :
      W2QC (encIdxBody (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Δ) mSlot
          (advSampId idOf) (advSEnc idOf))
        (.cons ((s.1.1.1.1.2 + 1, (fig8PubAdV a, msg)), hsV) ρt) := by
    dsimp only [encIdxBody, advSampId, advSEnc, otSpecialEncC]
    refine adv2_wIte adv2_wZero (adv2_wIte
      (adv2_wCall (adv2_wBind (adv2_wQuery (g := .enc) ?_) fun _ => adv2_wZero)) adv2_wZero)
    have hSend : (BitCodec.encode (.inl ((s.1.1.1.1.2 + 1, a), msg) : (SlotG Pt ℓ).Domain)).length ≤
        sessSendMaxSlot ℓ := by
      have := nat_encode_len_le_130 (lt_trans hls60 (by decide : 2 ^ 60 < 2 ^ 64))
      change (false :: ((BitCodec.encode (s.1.1.1.1.2 + 1) ++ BitCodec.encode a) ++ BitCodec.encode msg)).length ≤ _
      simp only [List.length_cons, List.length_append, encode_plain_length, sessSendMaxSlot]
      dsimp only [sessSendMaxPub] at haLen
      omega
    change sessSlotQPred ℓ n_red (.inl ((s.1.1.1.1.2 + 1, fig8PubAdOfV (fig8PubAdV a)), msg)) ∧
      (BitCodec.encode (.inl ((s.1.1.1.1.2 + 1, fig8PubAdOfV (fig8PubAdV a)), msg) : (SlotG Pt ℓ).Domain)).length ≤
        sessQueryMaxSlot ℓ n_red
    rw [fig8PubAdOfV_fig8PubAdV]
    exact ⟨⟨hSend, ⟨hls60, ha60⟩, trivial⟩, sessSlotQPred_encode_le ⟨hSend, ⟨hls60, ha60⟩, trivial⟩⟩
  have hWR {Δ u} {eArg : W2E Δ RecvArgTy} {c2 : W2C (.prod (.opt (.prod .nat (.base FSort.msg))) stTy :: Δ) u} {ρ'}
      om (a : PubAd Pt) (c : ℕ × LCt)
      (h : (a.1.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60) ∧ (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
        (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red)
      (hEv : (compilePureExpr W2MB eArg).eval ρ' = ((om, (fig8PubAdV a, (c.1, (lctV c).2))), s))
      (hqf : qFree (W2K).tbl (compilePureExpr W2MB eArg) = true := by rfl)
      (hc2 : c2.queries (fun _ => 1) (fun _ => 0) = 0 := by rfl) :
      W2QC (.bind (callC eArg (receiveBody (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I₀ := A2IOt0 ℓ Pt C encT)
        maxForwardJumps mSlot mSlot la (advSDec idOf))) c2) ρ' := by
    have hDec {Γ''} (hsV : (HybTy ℓ Pt hsTy).denote) (ρt' : Env (HybCtx ℓ Pt Γ'')) :
        W2QC (decIdxBody (LAe ℓ Pt C encT idOf) (LPrg C) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ'') mSlot (advSDec idOf))
          (.cons ((om, (c.1, (fig8PubAdV a, (lctV c).2))), hsV) ρt') := by
      dsimp only [decIdxBody, advSDec, otSpecialDecC]
      refine adv2_wOpt (adv2_wIte adv2_wZero (adv2_wIte (adv2_wQuery (g := .dec) ?_) adv2_wZero)) (fun _ => adv2_wZero)
      dsimp only [slotQDom2, slotOtccaWireBij, slotAdOfV, Expr.v0, compilePureExpr, Expr.eval, mapPureVar]
      simp only [env_get_zero]
      rw [fig8PubAdOfV_fig8PubAdV, show (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV c.2 from rfl,
        wireSaltCtOfV_wireSaltCtV]
      have hc1L := nat_encode_len_le_130 (lt_trans h.1.2 (by decide : 2 ^ 60 < 2 ^ 64))
      have hcL : (BitCodec.encode c.1).length + (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red :=
        List.length_append ▸ h.2.2
      have ⟨hPair1, hSlotL⟩ : (BitCodec.encode (c.1, a)).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 ∧
          (BitCodec.encode (.inr ((c.1, a), c.2) : (SlotG Pt ℓ).Domain)).length ≤ sessQueryMaxSlot ℓ n_red := by
        change (BitCodec.encode c.1 ++ BitCodec.encode a).length ≤ _ ∧
          (true :: ((BitCodec.encode c.1 ++ BitCodec.encode a) ++ BitCodec.encode c.2)).length ≤ _
        simp only [List.length_cons, List.length_append, sessQueryMaxSlot]
        have h21 := h.2.1
        dsimp only [sessQueryMaxFs] at h21 hcL ⊢
        omega
      exact ⟨⟨hSlotL, ⟨h.1.2, h.1.1⟩, hPair1, by omega⟩, hSlotL⟩
    refine adv2_wBC0 ?_ hqf hc2
    rw [hEv]
    dsimp only [receiveBody]
    exact adv2_wIte (adv2_wBC0 (hDec s.1 _))
      (adv2_wIte adv2_wZero (adv2_wIte adv2_wZero (adv2_wBind adv2_wZero fun (s' : (HybStT ℓ Pt).denote) =>
        adv2_wBC0 (hDec s'.1 _))))
  dsimp only [HybCfg.cPre, advHybCfg, hybHandlePreC, Expr.v0, Expr.v1]
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine adv2_wSum (.succ .zero) (adv2_wBC0 ?_)
    dsimp only [transmitBody]
    refine adv2_wIte adv2_wZero (adv2_wBind adv2_wZero fun (s' : (HybStT ℓ Pt).denote) =>
      adv2_wBC0 (hWTc a m_pt htQ.2.1 (by
        have hfit : (false :: false :: false :: false :: false :: (BitCodec.encode a ++ BitCodec.encode m_pt)).length ≤
            sessSendMaxPub ℓ := htQ.1
        simp only [List.length_cons, List.length_append, encode_plain_length] at hfit
        omega) s'.1 _))
  · refine adv2_wSum (.succ .zero) (adv2_wSum .zero (adv2_wBC0 ?_))
    dsimp only [challengeBody]
    refine adv2_wIte adv2_wZero (adv2_wBind adv2_wZero fun (s' : (HybStT ℓ Pt).denote) =>
      adv2_wBC0 (hWTc a (if s.1.1.1.1.1 then m1 else m0) htQ.2.1 (by
        have hfit : (false :: false :: false :: false :: true ::
            (BitCodec.encode a ++ (BitCodec.encode m0 ++ BitCodec.encode m1))).length ≤ sessSendMaxPub ℓ := htQ.1
        simp only [List.length_cons, List.length_append, encode_plain_length] at hfit
        omega) s'.1 _))
  · exact adv2_wSum (.succ .zero) (adv2_wSum .zero (adv2_wSum .zero adv2_wZero))
  · exact adv2_wSum (.succ .zero) (adv2_wSum .zero (adv2_wSum .zero (adv2_wSum .zero adv2_wZero)))
  · refine adv2_wSum (.succ .zero) (adv2_wSum .zero (adv2_wSum .zero (adv2_wSum .zero
      (adv2_wSum .zero (adv2_wBC0 ?_)))))
    dsimp only [deliverBody]
    exact adv2_wIte adv2_wZero (adv2_wOpt adv2_wZero fun rRec => hWR (some rRec.2.2.1) a c htQ.2 rfl)
  · refine adv2_wSum (.succ .zero) (adv2_wSum .zero (adv2_wSum .zero (adv2_wSum .zero
      (adv2_wSum .zero (adv2_wBC0 ?_)))))
    dsimp only [injectBody]
    exact adv2_wIte adv2_wZero (hWR none a c htQ.2 rfl)

end IrredAdv2WQC

end Adv2W

/-! ## §4. Unified 6-Phase Execution Engine, Core Bridge, & Exported Closers -/

section Sec4

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote) :=
  padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ q' : (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
        ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote),
      (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q') :=
  padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt]

private structure Ts2Ops6 {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (rIn σ : Ty (atomicSig ℓ Pt)) where
  cI : Comp O I [rIn] (.prod .unit σ)
  cP : Comp O I [σ, (RCd ℓ Pt).Q] (.sum (.prod (RCd ℓ Pt).R σ) (.prod .unit (.prod .unit σ)))
  cC : Comp O I [σ, .bool] .unit
  cR : Comp O I [σ, .unit, .unit] (.prod (RCd ℓ Pt).R σ)
  cO : Comp O I [σ, (RCd ℓ Pt).Q] (.prod (RCd ℓ Pt).R σ)
  cF : Comp O I [σ, .bool, .unit] .bool

private abbrev Ts2Ops6.toRed {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn σ : Ty (atomicSig ℓ Pt)} (P : Ts2Ops6 (O := O) I rIn σ) :
    Ts2Red O I rIn :=
  { σ := σ
    π := .unit
    init := P.cI
    handlePre := P.cP
    chDone := P.cC
    resume := P.cR
    handlePost := P.cO
    finish := P.cF }

private abbrev Ts2Phases {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (atomicSig ℓ Pt) T) (rIn0 : Ty (atomicSig ℓ Pt)) :=
  Ts2Ops6 (O := dynExtOps (AtOps ℓ Pt C encT)) I₀ rIn0 (HybStT ℓ Pt)

private structure Ts2InvPreds (rIn0 σ₀ : Ty (atomicSig ℓ Pt)) where
  R1 : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → σ₀.denote → Prop
  R2 : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → σ₀.denote → Prop
  RP : (IdentityKey × IdentityKey) × rIn0.denote → (FsPubG Pt ℓ).Domain → Unit → σ₀.denote → Prop
  RF : (IdentityKey × IdentityKey) × rIn0.denote → σ₀.denote → Prop
  hR1 : ∀ x k s, R1 x k s → RF x s
  hR2 : ∀ x k s, R2 x k s → RF x s

private def hybInvPreds (rIn0 : Ty (atomicSig ℓ Pt)) : Ts2InvPreds (ℓ := ℓ) (Pt := Pt) rIn0 (HybStT ℓ Pt) :=
  { R1 := fun _ k s => HybReach1 ℓ w maxForwardJumps (fsQ q) Pt k s
    R2 := fun _ k s => HybReach2 ℓ w Pt k s
    RP := fun _ t pv s => HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s
    RF := fun _ s => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s
    hR1 := fun _ _ _ h => h.1
    hR2 := fun _ _ _ h => h }

private def Ts2Step6Prop {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I_ext : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (EC : ExtCodeC (AtOps ℓ Pt C encT) I_ext) {rIn0 σ₀ : Ty (atomicSig ℓ Pt)}
    (L : Ts2Ops6 (O := AtOps ℓ Pt C encT) I_ext (dynInTy rIn0) (.prod σ₀ (IdsT ℓ Pt)))
    (xI_t xP_t xR_t : ℕ) (IP : Ts2InvPreds (ℓ := ℓ) (Pt := Pt) rIn0 σ₀)
    (idA idB : IdentityKey) (v0 : rIn0.denote) : Prop :=
  let x : (IdentityKey × IdentityKey) × rIn0.denote := ((idA, idB), v0)
  let St := fun {Δ u} (c : Comp (AtOps ℓ Pt C encT) I_ext Δ u) ρ xB =>
    compFitsW w (aEnc ℓ Pt) A c ρ ∧ exactXSum A (T2E ℓ w Pt C encT) EC c ρ ≤ xB ∧
    WireQDom I_ext A Q_dom (wireEval c ρ)
  (St L.cI (.cons x .nil) xI_t ∧
    ∀ z ∈ gsupp I_ext A (wireEval L.cI (.cons x .nil)), ∃ s', z.2 = (s', (idA, idB)) ∧ IP.R1 x (fsQ q) s') ∧
  (∀ fuel₁' s gq, fuel₁' < fsQ q → IP.R1 x (fuel₁' + 1) s → sessPubQPred ℓ n_red gq →
    let ρP := Env.cons (s, (idA, idB)) (.cons ((RCd ℓ Pt).qenc gq) .nil)
    St L.cP ρP xP_t ∧
    (∀ r sd', .inl (r, sd') ∈ gsupp I_ext A (wireEval L.cP ρP) →
      RatchetTagMatch gq r ∧ RatchetSizeOK ℓ (fsQ q) r ∧ ∃ s', sd' = (s', (idA, idB)) ∧ IP.R1 x fuel₁' s') ∧
    (∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval L.cP ρP) →
      ∃ s', sd' = (s', (idA, idB)) ∧ IP.RP x gq pv s')) ∧
  (∀ gq pv s', PubQIn Pt ℓ w n_red gq → fsQ q ≠ 0 → IP.RP x gq pv s' →
    let ρR := Env.cons (s', (idA, idB)) (.cons pv (.cons () .nil))
    St L.cR ρR xR_t ∧
    ∀ z ∈ gsupp I_ext A (wireEval L.cR ρR),
      RatchetTagMatch gq z.1 ∧ RatchetSizeOK ℓ (fsQ q) z.1 ∧
      ∃ s₁, z.2 = (s₁, (idA, idB)) ∧ IP.R2 x (fsQ q) s₁) ∧
  (∀ fuel₂' s gq, fuel₂' < fsQ q → IP.R2 x (fuel₂' + 1) s → sessPubQPred ℓ n_red gq →
    let ρO := Env.cons (s, (idA, idB)) (.cons ((RCd ℓ Pt).qenc gq) .nil)
    St L.cO ρO 0 ∧
    ∀ z ∈ gsupp I_ext A (wireEval L.cO ρO), z.1 = .inl none ∧ ∃ s', z.2 = (s', (idA, idB)) ∧ IP.R2 x fuel₂' s') ∧
  (∀ fuel₁ s b, fuel₁ ≤ fsQ q → IP.R1 x fuel₁ s → St L.cC (.cons (s, (idA, idB)) (.cons b .nil)) 0) ∧
  (∀ s b, IP.RF x s → St L.cF (.cons (s, (idA, idB)) (.cons b (.cons () .nil))) 0)

private structure Ts2WireCerts {C : Crypto} {encT : Pt → PublicKey}
    (ctx : Ts2Ctx ℓ w n_red qep q Pt) {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    (I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext))
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ) (A : AnsPred I_ext)
    (Uq : I_ext.Tag → Prop) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop) (sc : SampCode I_ext) (qc : QueryCode I_ext) : Prop where
  hX : ∀ {Γ t} (c : Comp (AtOps ℓ Pt C encT) I_ext Γ t),
    CompXBSum A (T2E ℓ w Pt C encT) (asmExtCodeC sc qc concreteCompMapCfmCode) c
      (exactXSum A (T2E ℓ w Pt C encT) (asmExtCodeC sc qc concreteCompMapCfmCode) c)
  hscOK : SampCodeOK (O := AtOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc
  hqcC : QueryCodeCanonOn (O := AtOps ℓ Pt C encT)
    (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35 Uq qc
  hNE : ShortAnsNonemptyAt W_ext bAns
  hPA : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y'
  hqcR : ∀ g, qc.rQ g ≤ 5

section WireCertOps
variable {C : Crypto} {encT : Pt → PublicKey} {ctx : Ts2Ctx ℓ w n_red qep q Pt}
  {ιE : Type} {W_ext : OracleSpec ιE}
  [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
  {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
  [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
  [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
  {e : WireIso (wireSpec I_ext) W_ext} {bAns : W_ext.Domain → ℕ} {A : AnsPred I_ext}
  {Uq : I_ext.Tag → Prop} {Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop}
  {qBufOK : ℕ → List Bool → Prop} {sc : SampCode I_ext} {qc : QueryCode I_ext}
  (W : Ts2WireCerts (C := C) (encT := encT) ctx W_ext I_ext e bAns A Uq Q_dom qBufOK sc qc)

private abbrev Ts2PubQ (gq : (FsPubG Pt ℓ).Domain) (P : Prop) : Prop :=
  sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red → P

private abbrev Ts2PO {r : ℕ} (p : RAMProgram r) (t qT : ℕ)
    (Post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool)
    (QB : RAMProgram r → ℕ → RAMSnapshot r → List Bool → Prop) : Prop :=
  RAMPhaseHaltsStepAt W_ext w p t qT (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap bs ∧
  RAMPhaseCanonQueriesWhere W_ext w qBufOK p t bAns snap bs ∧ QB p t snap bs

local notation "WEC" => asmExtCodeC sc qc concreteCompMapCfmCode
local notation "WPubQ" => Ts2PubQ (ℓ := ℓ) (n_red := n_red) (Pt := Pt)
local notation "WPO" => Ts2PO (W_ext := W_ext) (w := w) (bAns := bAns) (qBufOK := qBufOK)

private abbrev Ts2WireCerts.QB
    (_W : Ts2WireCerts (C := C) (encT := encT) ctx W_ext I_ext e bAns A Uq Q_dom qBufOK sc qc)
    {Γ t} (cm : Comp (AtOps ℓ Pt C encT) I_ext Γ t) (xB : ℕ)
    (QB : RAMProgram numRegs → ℕ → RAMSnapshot numRegs → List Bool → Prop) : Prop :=
  ∀ {β} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {ρ : Env Γ} {mO : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop},
    exactXSum A (T2E ℓ w Pt C encT) WEC cm ρ ≤ xB →
    PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel → QB p fuel snap bs

section WCostHelpers
variable {Γ t β} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
  {cm : Comp (AtOps ℓ Pt C encT) I_ext Γ t} {ρ : Env Γ} {mO : t.denote → β}
  {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
  (hU : QueriesIn Uq cm) (hOKG : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel)
include W hU hOKG

private theorem Ts2WireCerts.wCost_ram (wtOut : W_ext.Domain → ℕ) (wtIn : (wireSpec I_ext).Domain → ℕ)
    (hle : ∀ g x, wtOut (e.toQ ⟨g, x⟩) ≤ wtIn ⟨g, x⟩) {B0 : ℕ}
    (hW : WCost (fun qy y => A qy.1 qy.2 y) wtIn (wireEval cm ρ) B0) :
    WCost (ShortAnsAt W_ext bAns) wtOut (evalRAMPhase w RAMMacros.none p fuel snap bs) B0 :=
  wCost_evalRAMPhase_wireIso e bAns wtOut w p fuel snap bs wtIn hle B0
    (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => Uq g) p fuel snap bs
      cm ρ mO Rel hOKG _ W.hPA (compQFit_of_queriesIn (A := A) I_ext cm ρ hU) wtIn B0 hW)

private theorem Ts2WireCerts.wCost_tag (wtOut : W_ext.Domain → ℕ) (wT : I_ext.Tag → ℕ)
    (hle : ∀ g x, wtOut (e.toQ ⟨g, x⟩) ≤ wT g) {B0 : ℕ} (hQ : cm.queries wT (fun _ => 0) ≤ B0) :
    WCost (ShortAnsAt W_ext bAns) wtOut (evalRAMPhase w RAMMacros.none p fuel snap bs) B0 :=
  W.wCost_ram hU hOKG wtOut (fun qy => wT qy.1) hle (wCost_mono (wCost_wireEval_queries_tag A wT cm ρ) hQ)

private theorem Ts2WireCerts.wCost_zero (hZ : cm.queries (fun _ => 1) (fun _ => 0) = 0) (wtOut : W_ext.Domain → ℕ) :
    WCost (ShortAnsAt W_ext bAns) wtOut (evalRAMPhase w RAMMacros.none p fuel snap bs) 0 :=
  W.wCost_ram hU hOKG wtOut (fun qy => wtOut (e.toQ qy)) (fun _ _ => le_rfl)
    (wCost_zero_of_one_zero _ _ (hZ ▸ wCost_wireEval_queries_tag A (fun _ => 1) cm ρ))

private theorem Ts2WireCerts.wCost_extra (wtOut : W_ext.Domain → ℕ)
    (hMul : ∀ g, Uq g → ∀ x, 1024 * wtOut (e.toQ ⟨g, x⟩) ≤ qc.XQ g x)
    {xB : ℕ} (hLe : exactXSum A (T2E ℓ w Pt C encT) WEC cm ρ ≤ xB) :
    WCost (ShortAnsAt W_ext bAns) wtOut (evalRAMPhase w RAMMacros.none p fuel snap bs) (xB / 1024) :=
  W.wCost_ram hU hOKG wtOut (fun qy => wtOut (e.toQ qy)) (fun _ _ => le_rfl)
    (wCost_mono (wCost_of_compXBSum_div (I := I_ext) (A := A) (E := T2E ℓ w Pt C encT)
      (sc := sc) (qc := qc) (mc := concreteCompMapCfmCode) (Uq := Uq)
      (wt := fun qy => wtOut (e.toQ qy)) (by decide : 0 < 1024) hMul (W.hX cm) hU ρ) (Nat.div_le_div_right hLe))

end WCostHelpers

include W in
/-- Interface-parametric 6-phase execution engine shared by Coin dummy, Coin core,
and Adv core (`prgRedZero`, `prgRedAuth`, `multiRed`, `multiRedAuth`). -/
private theorem Ts2WireCerts.exec_6phases [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {rIn0 : Ty (atomicSig ℓ Pt)} [BitCodec rIn0.denote] (σ₀ : Ty (atomicSig ℓ Pt))
    (hFit0 : ∀ v0, ValFitsW w (aEnc ℓ Pt) rIn0 v0)
    (L : Ts2Ops6 (O := AtOps ℓ Pt C encT) I_ext (dynInTy rIn0) (.prod σ₀ (IdsT ℓ Pt)))
    (xI_t xP_t xR_t qP qR qTP qTR : ℕ)
    (QB0 QBP QBR : ∀ {r}, RAMProgram r → ℕ → RAMSnapshot r → List Bool → Prop)
    (IP : Ts2InvPreds (ℓ := ℓ) (Pt := Pt) rIn0 σ₀)
    (hU : RedQueriesIn2 Uq L.toRed) (hDynC : PhaseCost6 (fsQ q) 50 L.toRed)
    (hqP : qP ≤ 5 * (60000000 + 2000 * fsQ q) + 50) (hqR : qR ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hxI : xI_t ≤ fsOtherXMax ℓ 0 q) (hxP : xP_t ≤ coinXP_tight ℓ n_red q)
    (hxR : xR_t ≤ fsOtherXMax ℓ 0 q) (hZ1 : PhaseQ0 L.toRed)
    (hQP : L.cP.queries (fun _ => 1) (fun _ => 0) ≤ qTP)
    (hQR : fsQ q ≠ 0 → L.cR.queries (fun _ => 1) (fun _ => 0) ≤ qTR)
    (hLay : All6 (fun c => LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (compReq (T2E ℓ w Pt C encT) WEC c)) L.toRed)
    (hGen : RedGenOK2HTSum (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) 35 w RAMMacros.none
      (aEnc ℓ Pt) A (T2E ℓ w Pt C encT) WEC L.toRed)
    (hOps : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) L.toRed)
    (hMkQB0 : ∀ {Γ t β} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
      {bs : List Bool} {cm : Comp (AtOps ℓ Pt C encT) I_ext Γ t} {ρ : Env Γ} {mO : t.denote → β}
      {Rel : List Bool × RAMSnapshot numRegs → β → Prop},
      QueriesIn Uq cm → cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel → QB0 p fuel snap bs)
    (hMkQBP : W.QB L.cP xP_t (QBP (r := numRegs)))
    (hMkQBR : fsQ q ≠ 0 → W.QB L.cR xR_t (QBR (r := numRegs)))
    (hStep : ∀ (idA idB : IdentityKey) (v0 : rIn0.denote), ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) →
      Ts2Step6Prop (w := w) (n_red := n_red) (q := q) I_ext A Q_dom WEC L xI_t xP_t xR_t IP idA idB v0)
    (hInAdm : adm ℓ Pt (dynInTy rIn0) = true := by rfl) (hInFlat : tyFlat (dynInTy rIn0) = true := by rfl)
    (hInFc : flatDesConst (dynInTy rIn0) ≤ 1024 := by exact Nat.le_of_ble_eq_true rfl)
    (hInEncEq : ∀ idA idB (v0 : rIn0.denote), BitCodec.encode ((idA, idB), v0) =
      @BitCodec.encode (dynInTy rIn0).denote ((dynInTy rIn0).bitCodec (adm_noTbl _ hInAdm)) ((idA, idB), v0) := by
      exact fun _ _ _ => rfl)
    (R_target : TwoStageRAMTransducer)
    (hR_eq : let xM := fsOtherXMax ℓ n_red q
      R_target = Ts2CompiledAt (n_red := n_red) (q := q) ctx.hw0 hInAdm (T2E ℓ w Pt C encT) WEC
        L.toRed xM xM xM xM xM xM) :
    (6 ≤ R_target.r ∧ R_target.r ≤ 256) ∧
    (fsQ q * qP + (if fsQ q = 0 then 0 else qR) ≤ fsRatchetCostBudgetN (fsQ q) (qep + 1)) ∧
    (fsQ q * (xP_t / 1024) + (if fsQ q = 0 then 0 else xR_t / 1024) ≤
      64 * fsRatchetCostBudgetN (fsQ q) (qep + 1) + 4 * (fsQ q + 1) * (n_red + 1)) ∧
    ∃ (tI tP tR tO tC tF : ℕ)
      (InvPre InvPost : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → RAMSnapshot R_target.r → Prop)
      (InvFin : (IdentityKey × IdentityKey) × rIn0.denote → RAMSnapshot R_target.r → Prop),
      (tI ≤ R_target.tInit ∧
        (∀ gq, WPubQ gq (tP ≤ stepFuel w R_target.tPre R_target.tPreK (gameOf (FsPubG Pt ℓ)) gq)) ∧
        tR ≤ R_target.tRes ∧
        (∀ gq, WPubQ gq (tO ≤ stepFuel w R_target.tPost R_target.tPostK (gameOf (FsPubG Pt ℓ)) gq)) ∧
        tC ≤ R_target.tCD ∧ tF ≤ R_target.tFin) ∧
      Fuel6Le ℓ n_red q tI tP tC tR tO tF L.cI.cost L.cP.cost L.cC.cost L.cR.cost L.cO.cost L.cF.cost xI_t xP_t xR_t ∧
      ∀ (x : (IdentityKey × IdentityKey) × rIn0.denote), (BitCodec.encode x).length ≤ 4096 →
        WPO R_target.initP tI 0 (fun _ snap₀ => InvPre x (fsQ q) snap₀)
          (RAMSnapshot.empty R_target.r) (BitCodec.encode x) QB0 ∧
        (∀ fuel₁' snap, InvPre x (fuel₁' + 1) snap → ∀ gq, WPubQ gq
          (WPO R_target.handlePreP tP qTP
            (TwoStagePrePost (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq (InvPre x fuel₁') fun snap' =>
              WPO R_target.resumeP tR qTR
                (fun respBits snap₁ => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq respBits
                  (InvPost x (fsQ q) snap₁)) snap' [] QBR) snap (BitCodec.encode gq) QBP)) ∧
        (∀ fuel₂' snap, InvPost x (fuel₂' + 1) snap → ∀ gq, WPubQ gq
          (WPO R_target.handlePostP tO 0
            (fun outBits snap' => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq outBits
              (InvPost x fuel₂' snap')) snap (BitCodec.encode gq) QB0)) ∧
        (∀ fuel₁ snap, InvPre x fuel₁ snap → ∀ b : Bool,
          WPO R_target.chDoneP tC 0 (fun _ snap' => InvFin x snap') snap [b] QB0) ∧
        (∀ fuel₂ snap, InvPost x fuel₂ snap → InvFin x snap) ∧
        (∀ snap, InvFin x snap → ∀ b : Bool,
          WPO R_target.finishP tF 0 (fun _ _ => True) snap [b] QB0) := by
  let xM := fsOtherXMax ℓ n_red q
  let R_t := Ts2CompiledAt (n_red := n_red) (q := q) ctx.hw0 hInAdm (T2E ℓ w Pt C encT) WEC
    L.toRed xI_t xP_t 0 xR_t 0 0
  let E := T2E ℓ w Pt C encT
  let RL := L.toRed
  let qF := fsQ q
  let Δ := fsRatchetDelta ℓ n_red q
  let hrIn := adm_noTbl _ hInAdm
  let ccI := fsRatchetCCI ℓ Pt (dynInTy rIn0) hrIn w ctx.hw0
  let ccP := fsRatchetCCP ℓ Pt w ctx.hw0 n_red q
  let ccC := fsRatchetCCC ℓ Pt w ctx.hw0
  let ccR := fsRatchetCCR ℓ Pt w ctx.hw0 q
  let ccO := fsRatchetCCO ℓ Pt w ctx.hw0 n_red q
  let ccF := fsRatchetCCF ℓ Pt w ctx.hw0
  obtain ⟨hBudQ, hBudX, hxM, hΔ⟩ := ts2_q_and_delta_budgets (n_red := n_red) (qep := qep) (q := q)
    (xI := xI_t) (xP := xP_t) (xR := xR_t) ctx.hw0 ctx.hℓ (dynInTy rIn0) hrIn hDynC hqP hqR hxI hxP hxR
  have hRC := nativeRC2_compilePhase_and_fuel (w := w) E WEC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 xM xM xM xM xM xM
    hxM.1 hxM.2.1 (Nat.zero_le _) hxM.2.2 (Nat.zero_le _) (Nat.zero_le _)
  have hCan := fun {Γ' t'} (c : Comp (AtOps ℓ Pt C encT) I_ext Γ' t') hO hUc =>
    asmCompileComp_canonSum_on E sc qc (fun ex hex => (compileExpr_fsEMF97_okT (B := 35) ctx.win.1 (by decide)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 23 ctx.win.2) 30).trans (by decide)) ex hex).toGenOK)
      W.hscOK W.hqcC le_rfl (W.hX c) hO hUc
  have hAns := fun (pfx : List Bool) (gq : (FsPubG Pt ℓ).Domain) r hm hsz =>
    And.intro (fsRatchetRTSer_bits_len_le_sessPubAnsCap_local (q := q) ctx.hℓ w pfx gq r hm hsz)
      (fsRatchetRTSer_encode_sigma_eq_local w pfx gq r hm)
  let gAns gq := GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq
  let fInv k snap (s : σ₀.denote) (x1 : IdentityKey × IdentityKey) : Prop :=
    InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k snap (s, x1) ∧
    ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let InvPre (x : (IdentityKey × IdentityKey) × rIn0.denote) k snap : Prop :=
    k ≤ qF ∧ ∃ s, fInv (k + qF + 1) snap s x.1 ∧ IP.R1 x k s
  let InvPost (x : (IdentityKey × IdentityKey) × rIn0.denote) k snap : Prop :=
    k ≤ qF ∧ ∃ s, fInv k snap s x.1 ∧ IP.R2 x k s
  let InvFin (x : (IdentityKey × IdentityKey) × rIn0.denote) snap : Prop :=
    ∃ k s, k ≤ qF ∧ fInv k snap s x.1 ∧ IP.RF x s
  have hQok := ts2_hQok (Pt := Pt) ctx.win ctx.hℓ ctx.hW
  have hPO {P1 P2 Q : Prop} {α : Type → Type} {γ : ∀ β, α β → Type} {R : ∀ β (x : α β), γ β x → Prop}
      (h : P1 ∧ P2 ∧ ∃ β x y, R β x y) (hQ : ∀ {β x y}, R β x y → Q) : P1 ∧ P2 ∧ Q :=
    let ⟨h1, h2, _, _, _, h3⟩ := h
    ⟨h1, h2, hQ h3⟩
  rw [hR_eq, Ts2CompiledAt, compileRed2B_nativeRC2_eq_mk w E WEC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM xI_t xP_t 0 xR_t 0 0]
  refine ⟨⟨show 6 ≤ 16 by decide, show 16 ≤ 256 by decide⟩, hBudQ, hBudX,
    R_t.tInit, R_t.tPre, R_t.tRes, R_t.tPost, R_t.tCD, R_t.tFin, InvPre, InvPost, InvFin,
    ⟨hRC.2.1.1, fun gq _ _ => hRC.2.1.2.1 gq, hRC.2.1.2.2.1, fun gq _ _ => hRC.2.1.2.2.2.1 gq,
      hRC.2.1.2.2.2.2.1, hRC.2.1.2.2.2.2.2⟩, hRC.2.2, ?_⟩
  rintro ⟨⟨idA, idB⟩, v0⟩ hx_len
  let x0 : (IdentityKey × IdentityKey) × rIn0.denote := ((idA, idB), v0)
  change (BitCodec.encode x0).length ≤ 4096 at hx_len
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := by
    have hS : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤ (BitCodec.encode x0).length := by
      change _ ≤ ((BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode v0).length
      simp only [List.length_append]
      omega
    change Fits w (BitCodec.encode idA).length ∧ Fits w (BitCodec.encode idB).length
    exact ⟨ctx.hFit (by omega), ctx.hFit (by omega)⟩
  have htd_x : 66 * (BitCodec.encode x0).length + flatDesConst (dynInTy rIn0) + w + 16 ≤ 2 ^ 20 - 4 := by
    have := ctx.win.2
    omega
  have hin_x := inOK_fsHB_of_le ctx.win ctx.hℓ ctx.hW (Nat.le_trans hx_len (show 4096 ≤ sessQueryMaxPub ℓ n_red by
    dsimp only [sessQueryMaxPub]
    omega))
  obtain ⟨⟨⟨hFI, hXI, hWI⟩, hGI⟩, hStP, hStR, hStO, hStC, hStF⟩ := hStep idA idB v0 hvIds
  refine ⟨?_, ?_, ?_, ?_, fun k _ ⟨hk, s, hi, hr⟩ => ⟨k, s, hk, hi, IP.hR2 _ k s hr⟩, ?_⟩
  · exact hPO (ts2_phase_init ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
      hInAdm hInFlat RL xI_t xP_t xR_t 0 (BitCodec.encode x0) x0 (fun _ snap₀ => InvPre x0 qF snap₀)
      W.hNE Uq W.hPA hU.init hZ1.1.le hLay.1 hΔ.1 (hGen.init (W.hX L.cI)) (hCan L.cI hOps.1 hU.init)
      hin_x ((hInEncEq idA idB v0).trans ((sLayPt_layEnc_eq_sLay _ hrIn x0).trans (sLay_layEnc _ hrIn x0)).symm)
      ⟨hvIds, hFit0 v0⟩ htd_x hFI hXI hWI (fun _ snap₀ z hz hinv₀ htch₀ => by
        obtain ⟨s', hs', hr1⟩ := hGI z hz
        exact ⟨le_rfl, s', ⟨hs' ▸ hinv₀, htch₀⟩, hr1⟩)) (hMkQB0 hU.init hZ1.1)
  · rintro fuel₁' snap ⟨_, s, ⟨hinv, htch⟩, hR1⟩ gq htQ _
    obtain ⟨⟨hFP, hXP, hWP⟩, hGL, hGR⟩ := hStP fuel₁' s gq (by omega) hR1 htQ
    exact hPO (ts2_phase_pre ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
      hrIn RL xI_t xP_t xR_t qTP fuel₁' (by omega) snap (s, x0.1) gq htQ
      (TwoStagePrePost (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq (InvPre x0 fuel₁') fun snap' =>
        WPO R_t.resumeP R_t.tRes qTR (fun respBits snap₁ => gAns gq respBits (InvPost x0 qF snap₁)) snap' [] QBR)
      W.hNE Uq W.hPA hU.handlePre hQP hLay.2.1 hΔ.2.1 (hGen.handlePre (W.hX L.cP)) (hCan L.cP hOps.2.1 hU.handlePre)
      hQok hinv htch hFP hXP hWP (fun r sd' hz => fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hGL r sd' hz).2.1)
      (fun resp r sd' snap' hz hresp hinv' htch' => by
        obtain ⟨hm, hsz, s', rfl, hr1'⟩ := hGL r sd' hz
        have ha := hAns [true] gq r hm hsz
        exact ⟨hresp ▸ ha.1, hresp ▸ ha.2, by omega, s', ⟨hinv', htch'⟩, hr1'⟩)
      (fun _ c pv sd' snap' hz hinvR htchR => by
        obtain ⟨s', rfl, hRP⟩ := hGR c pv sd' hz
        have hqF_ne : qF ≠ 0 := by omega
        obtain ⟨⟨hFR, hXR, hWR⟩, hGzR⟩ := hStR gq pv s' (sessPubQPred_to_pubQIn ctx.win htQ) hqF_ne hRP
        exact hPO (ts2_phase_res ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
          hrIn RL xI_t xP_t xR_t qTR (Nat.pos_of_ne_zero hqF_ne) snap' pv (s', x0.1)
          (fun respBits snap₁ => gAns gq respBits (InvPost x0 qF snap₁)) W.hNE Uq W.hPA hU.resume (hQR hqF_ne)
          hLay.2.2.2.1 hΔ.2.2.2.1 (hGen.resume (W.hX L.cR)) (hCan L.cR hOps.2.2.2.1 hU.resume)
          hinvR htchR hFR hXR hWR (fun z hzR => fsRatchetRTSer_tS_ok (q := q) (hGzR z hzR).2.1)
          (fun respBits snap₁ z hzR hrb hinv₁ htch₁ => by
            obtain ⟨hm, hsz, s₁, hs₁, hr2⟩ := hGzR z hzR
            have ha := hAns [] gq z.1 hm hsz
            exact ⟨hrb ▸ ha.1, hrb ▸ ha.2, le_rfl, s₁, ⟨hs₁ ▸ hinv₁, htch₁⟩, hr2⟩))
          (hMkQBR hqF_ne hXR)))
      (hMkQBP hXP)
  · rintro fuel₂' snap ⟨_, s, ⟨hinv, htch⟩, hR2⟩ gq htQ _
    obtain ⟨⟨hFO, hXO, hWO⟩, hGO⟩ := hStO fuel₂' s gq (by omega) hR2 htQ
    exact hPO (ts2_phase_post ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
      hrIn RL xI_t xP_t xR_t 0 fuel₂' (by omega) snap (s, x0.1) gq htQ
      (fun outBits snap' => gAns gq outBits (InvPost x0 fuel₂' snap')) W.hNE Uq W.hPA hU.handlePost hZ1.2.2.1.le
      hLay.2.2.2.2.1 hΔ.2.2.2.2.1 (hGen.handlePost (W.hX L.cO)) (hCan L.cO hOps.2.2.2.2.1 hU.handlePost)
      hQok hinv htch hFO hXO hWO
      (fun z hz => (hGO z hz).1.symm ▸ fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
      (fun outBits snap' z hz hob hinv' htch' => by
        obtain ⟨hz1, s', hs', hr2'⟩ := hGO z hz
        rw [hob, hz1]
        have ha := hAns [] gq (.inl none) (Or.inl rfl) trivial
        exact ⟨ha.1, ha.2, by omega, s', ⟨hs' ▸ hinv', htch'⟩, hr2'⟩))
      (hMkQB0 hU.handlePost hZ1.2.2.1)
  · rintro fuel₁ snap ⟨hfuel1, s, ⟨hinv, htch⟩, hR1⟩ b
    obtain ⟨hFC, hXC, hWC⟩ := hStC fuel₁ s b hfuel1 hR1
    exact hPO (ts2_phase_cd ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
      hrIn RL xI_t xP_t xR_t 0 fuel₁ hfuel1 snap (s, x0.1) b (fun _ snap' => InvFin x0 snap')
      W.hNE Uq W.hPA hU.chDone hZ1.2.1.le hLay.2.2.1 hΔ.2.2.1 (hGen.chDone (W.hX L.cC))
      (hCan L.cC hOps.2.2.1 hU.chDone) hinv htch hFC hXC hWC
      (fun _ snap' hinv' htch' => ⟨qF, s, le_rfl, ⟨hinv', htch'⟩, IP.hR1 _ fuel₁ s hR1⟩))
      (hMkQB0 hU.chDone hZ1.2.1)
  · rintro snap ⟨k, s, hk, ⟨hinv, htch⟩, hRF⟩ b
    obtain ⟨hFF, hXF, hWF⟩ := hStF s b hRF
    exact hPO (ts2_phase_fin ctx.win ctx.hℓ ctx.hW ctx.ptF C encT W_ext e bAns A Q_dom qBufOK E WEC
      hrIn RL xI_t xP_t xR_t 0 k hk snap (s, x0.1) b W.hNE Uq W.hPA hU.finish hZ1.2.2.2.le
      hLay.2.2.2.2.2 hΔ.2.2.2.2.2 (hGen.finish (W.hX L.cF)) (hCan L.cF hOps.2.2.2.2.2 hU.finish)
      hinv htch hFF hXF hWF) (hMkQB0 hU.finish hZ1.2.2.2)

end WireCertOps

variable [Zero Pt]

private abbrev Ts2CoreStepsProp {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (Q_dom : ∀ g : K.padI.Tag, (K.padI.dom g).denote → Prop)
    {rIn0 : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (v0 : rIn0.denote)
    (xI_t xP_t xR_t : ℕ) (P : Ts2Phases (C := C) (encT := encT) K.I₀ rIn0) : Prop :=
  let RL := KitRL K (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) P.toRed)
  Ts2Step6Prop (w := w) (n_red := n_red) (q := q) K.padI K.A Q_dom K.EC
    ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
    xI_t xP_t xR_t (hybInvPreds (w := w) (q := q) rIn0) idA idB v0

section
attribute [local irreducible] exactXSum wireEval gsupp

/-- Unified `Fs2LiftKit` transfer from static `K.ok` + `exactXSum` + `WireQDom` witnesses
to all 6 wrapped `elimDynRed2` runtime step obligations (shared by Coin core and Adv core). -/
private theorem ts2_core_steps_of_bridge [DecidableEq Pt]
    (ctx : Ts2Ctx ℓ w n_red qep q Pt) {C : Crypto} {encT : Pt → PublicKey}
    {K : Fs2LiftKit ℓ Pt C encT w ctx.hw0 n_red} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (Q_dom : ∀ g : K.padI.Tag, (K.padI.dom g).denote → Prop)
    {rInH : Ty (HSig0 Pt ℓ)} (idA idB : IdentityKey) (isAuth : Bool)
    {G : HybCfg (C := C) (encT := encT) (idsOf idA idB) I₀_hyb K.I₀ rInH}
    (H : Ts2HybKit ctx C encT (idsOf idA idB) K I₀_hyb G) (hjPos : G.jPos < 2 ^ 60)
    (v0 : (HybTy ℓ Pt rInH).denote) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hv0 : ValFitsW w (aEnc ℓ Pt) (HybTy ℓ Pt rInH) v0)
    (xP_t xR_t : ℕ) (hB_tr : fsQ q * 2 ^ 30 + 2 ^ 36 + 1220000 * ℓ ≤ xP_t)
    (hxR_lo : 33000000000 * fsQ q + 2 ^ 20 ≤ xR_t)
    (P : Ts2Phases (C := C) (encT := encT) K.I₀ (HybTy ℓ Pt rInH))
    (hNo : All6 (fun c => noLIdsC c = true) P.toRed) (hSlotNo : noOpE G.slotE = true)
    (hSlotFit : ∀ ρ : Env (HybCtx ℓ Pt [.bool, rInH]), exprFitsW w (aEnc ℓ Pt) (compilePureExpr H.MB G.slotE) ρ)
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB P.toRed = G.compile (fsQ q) isAuth)
    (hInitOK : hybCompOK (Γ := [rInH]) (idsOf idA idB) K H.sL H.qM (fun ρ => ρ = .cons v0 .nil) G.cInit
      (fun _ y => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ n_red q))
    (hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      hybCompOK (Γ := [stTy, ratchetQ]) (idsOf idA idB) K H.sL H.qM
        (fun ρ => ρ = .cons s (.cons ((RCd ℓ Pt).qenc t) .nil)) (G.cPre (fsQ q))
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)))
    (hDlIj : ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s → ∀ isIj, DlIjProp H xP_t t s isIj)
    (hWire :
      let RL := KitRL K (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) P.toRed)
      let WQ := fun {Δ u} (c : Comp _ K.padI Δ u) ρ => WireQDom K.padI K.A Q_dom (wireEval c ρ)
      (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP) =
        K.liftC (compilePureComp H.MB (G.cPre (fsQ q)))) →
      WQ RL.init (.cons ((idA, idB), v0) .nil) ∧
      (∀ k gq s, sessPubQPred ℓ n_red gq → k < fsQ q →
        HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        WQ RL.handlePre (.cons (s, (idA, idB)) (.cons ((RCd ℓ Pt).qenc gq) .nil))) ∧
      (∀ s' pv, WQ RL.resume (.cons (s', (idA, idB)) (.cons pv (.cons () .nil)))) ∧
      (∀ s gq, WQ RL.handlePost (.cons (s, (idA, idB)) (.cons ((RCd ℓ Pt).qenc gq) .nil))) ∧
      (∀ s b, WQ RL.chDone (.cons (s, (idA, idB)) (.cons b .nil))) ∧
      (∀ s b, WQ RL.finish (.cons (s, (idA, idB)) (.cons b (.cons () .nil))))) :
    Ts2CoreStepsProp (q := q) ctx.hw0 K Q_dom idA idB v0 (2 ^ 20) xP_t xR_t P := by
  let idOf := idsOf idA idB
  let E := T2E ℓ w Pt C encT
  let Rc := G.coreRed (fsQ q) isAuth
  let ids : (IdsT ℓ Pt).denote := (idA, idB)
  have hL := fs2Kit_lift_twoStage_phases idOf K H.sL H.qM G.sMac G.qMac H.hSMac H.hQMac
    Rc.init Rc.handlePre Rc.chDone Rc.resume Rc.handlePost Rc.finish
  obtain ⟨hI0, hP0, hC0, hR0, hO0, hF0⟩ := twoStageRed_mk_eq_phases hInst
  have hS2 := (congrArg K.liftC hP0).trans hL.2.1
  have hRetOK := fun {Δ u P Q} {e : Expr (HOps0 C ℓ encT idOf) Δ u} (hno : noOpE e = true) hf hq =>
    liftC_ret_noOpE_hyb_ok idOf K H.sL H.qM (P := P) (Q := Q) hno hf hq
  have hCDOK : hybCompOK (Γ := [stTy, .bool]) idOf K H.sL H.qM (fun _ => True) Rc.chDone (fun _ _ => True) 0 :=
    hRetOK rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hPostOK : ∀ s t, hybCompOK (Γ := [stTy, ratchetQ]) idOf K H.sL H.qM
      (fun ρ => ρ = .cons s (.cons ((RCd ℓ Pt).qenc t) .nil)) Rc.handlePost (fun _ v => v.1 = .inl none) 0 :=
    fun _ _ => hRetOK rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  have hFinOK : hybCompOK (Γ := [stTy, .bool, .unit]) idOf K H.sL H.qM
      (fun _ => True) Rc.finish (fun _ _ => True) 0 := by
    dsimp only [Rc, HybCfg.coreRed]
    cases isAuth
    · exact hRetOK rfl (fun _ _ _ => by
        dsimp only [orE, beqBoolE, hsLf, hsB, hsWin, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW]
        repeat'
          first
          | exact trivial
          | refine ⟨?_, ?_⟩
          | split) (fun _ _ _ => trivial)
    · exact hRetOK rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hResOK := fun t pv s y (_ : PubQIn Pt ℓ w n_red t) hp =>
    hybResumeC_ok (n := n_red) (qep := qep) (q := q) idOf K H.sL H.qM ctx.win ctx.hℓ ctx.hq32 ctx.hW G.la t pv y s hp
  have hOKx := fun {Δ' u' P' Q' B'} c (hok : hybCompOK idOf K H.sL H.qM P' c Q' B') ρ hP hρ =>
    fs2Kit_hyb_hOK_le idOf ctx.win K H.sL H.qM H.hSOps H.hQOps (Δ := Δ') (u := u') c hok ρ hP hρ
  have hInitX : hybCompOK (Γ := [rInH]) idOf K H.sL H.qM (fun ρ => ρ = .cons v0 .nil) G.cInit
      (fun _ _ => True) (2 ^ 20) := by
    dsimp only [HybCfg.cInit]
    refine (liftC_bind_hyb_ok (Γ := [rInH]) idOf K H.sL H.qM (P := fun ρ => ρ = .cons v0 .nil)
      (Qa := fun _ _ => True) (liftC_sampleBool_hyb_ok idOf K H.sL H.qM _) (Bk := 0) ?_).weaken_B (by decide)
    exact hRetOK (by
        dsimp only [initHSE, mkHS, Expr.v0, noOpE, Bool.and_true, Bool.true_and]
        exact hSlotNo)
      (fun ρ _ _ => ⟨trivial,
        ⟨⟨⟨⟨trivial, ctx.hFit⟩, ⟨trivial, ctx.hFit⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
         ⟨⟨trivial, trivial⟩, ⟨⟨ctx.hFit, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, hSlotFit ρ⟩)
      (fun _ _ _ => trivial)
  have hXR := fun gq pv s (hRP : HybReachP ℓ w maxForwardJumps (fsQ q) Pt gq pv s) =>
    (hOKx _ (corruptReceiverResumeBody_ok (qep := qep) (q := q) idOf K H.sL H.qM
      ctx.win ctx.hℓ ctx.hW maxForwardJumps (fsQ q) G.la le_rfl ctx.hqR32 (Γ := [.unit, .unit]))
      (.cons s (.cons pv (.cons () .nil))) ⟨hRP.2.2.1, hRP.2.2.2⟩ ⟨hRP.2.1, trivial, trivial, trivial⟩).trans (by
        rw [show maxForwardJumps = 25000 from rfl]
        clear * - hxR_lo
        omega : _ ≤ xR_t)
  have hTrOf {Γ' Δ' t'} (ren : ∀ ⦃v⦄, Var (Γ' ++ [IdsT ℓ Pt]) v → Var Δ' v)
      (c : Comp (dynExtOps (AtOps ℓ Pt C encT)) K.I₀ Γ' t') (hc : noLIdsC c = true) {cSt}
      (hSt_c : K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) = cSt) (ρ₁ : Env Γ') (ρ₂ : Env Δ')
      (hRen : ∀ ⦃v⦄ (i : Var (Γ' ++ [IdsT ℓ Pt]) v), ρ₂.get (ren i) = (appendEnv ρ₁ (.cons ids .nil)).get i) :
      let cd := K.liftC (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))
      (compFitsW w (aEnc ℓ Pt) K.A cSt ρ₁ → compFitsW w (aEnc ℓ Pt) K.A cd ρ₂) ∧
      gsupp K.padI K.A (wireEval cd ρ₂) = gsupp K.padI K.A (wireEval cSt ρ₁) ∧
      exactXSum K.A E K.EC cd ρ₂ ≤ exactXSum K.A E K.EC cSt ρ₁ := by
    subst hSt_c
    exact fs2Kit_elimDyn_transfer K E ctx.win idA idB ren c hc ρ₁ ρ₂ hRen
  have hTr3 := fun {b u} (c : Comp _ K.I₀ [HybStT ℓ Pt, b] u) hc {cSt}
      (hSt_c : K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) = cSt) (s : (HybStT ℓ Pt).denote)
      (y : b.denote) =>
    hTrOf (ren3 (Γ := [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), b])) c hc hSt_c
      (.cons s (.cons y .nil)) (.cons s (.cons y (.cons ids (.cons (s, ids) (.cons y .nil))))) (ren3_env_eq _)
  have hTr4 := fun {b u} (c : Comp _ K.I₀ [HybStT ℓ Pt, b, .unit] u) hc {cSt}
      (hSt_c : K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) = cSt) (s : (HybStT ℓ Pt).denote)
      (y : b.denote) =>
    hTrOf (ren4 (Γ := [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), b, .unit])) c hc hSt_c
      (.cons s (.cons y (.cons (t := .unit) () .nil)))
      (.cons s (.cons y (.cons (t := .unit) () (.cons ids (.cons (s, ids) (.cons y (.cons (t := .unit) () .nil)))))))
      (fun
        | _, .zero | _, .succ .zero | _, .succ (.succ .zero) | _, .succ (.succ (.succ .zero)) => rfl
        | _, .succ (.succ (.succ (.succ i))) => nomatch i)
  have hSt := fun {Δ u} {c1 c2 : Comp _ K.padI Δ u} {ρ B x1 x2} (hW : c1 = c2)
      (hF : compFitsW w (aEnc ℓ Pt) K.A c2 ρ) (hX1 : exactXSum K.A E K.EC c2 ρ = x1) (hX2 : x1 ≤ x2) (hX3 : x2 ≤ B)
      (hQ : WireQDom K.padI K.A Q_dom (wireEval c1 ρ)) =>
    And.intro (hW ▸ hF) (And.intro ((hW ▸ hX1).trans_le (hX2.trans hX3)) hQ)
  obtain ⟨hW1, hW2, hW3, hW4, hW5, hW6⟩ := fs2Kit_elimDynRed2_phase_eqs K P.toRed
  obtain ⟨hN1, hN2, hN3, hN4, hN5, hN6⟩ := hNo
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6⟩ := hWire hS2
  dsimp only [liftRestRed2] at hW1 hW2 hW3 hW4 hW5 hW6 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6
  let lC := fun {Δ u} (c : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ u) => K.liftC (compilePureComp H.MB c)
  have hReach := hyb_reachOK2QYT (qep := qep) (q := q) K ctx.win ctx.hℓ ctx.hW hv0
    (lC Rc.init) (lC Rc.handlePre) (lC Rc.chDone) (lC Rc.resume) (lC Rc.handlePost) (lC Rc.finish) _
    hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t)
  dsimp only [Ts2CoreStepsProp, Ts2Step6Prop, hybInvPreds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hTr := hTrOf (ren2 (Γ := [dynInTy (HybTy ℓ Pt rInH)])) P.cI hN1 ((congrArg K.liftC hI0).trans hL.1)
      (.cons v0 .nil) (.cons v0 (.cons ids (.cons (ids, v0) .nil))) (ren2_env_eq _)
    have hWr := wrap2_init (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB v0 hvIds hv0
      (hTr.1 (hInitOK.fits _ rfl ⟨hv0, trivial⟩))
    exact ⟨hSt hW1 hWr.1 hWr.2.1 hTr.2.2 (hOKx _ hInitX (.cons v0 .nil) rfl ⟨hv0, trivial⟩) hQ1, fun z hz => by
      obtain ⟨v, hv, rfl⟩ := hWr.2.2 z (hW1 ▸ hz)
      exact ⟨v.2, rfl, hReach.rInit v (hTr.2.1 ▸ hv)⟩⟩
  · intro fuel₁' s gq hk_lt hR1 htQ
    have htP := sessPubQPred_to_pubQIn ctx.win htQ
    have hqv := valFitsW_qenc_of_pubQIn ctx.win ctx.hℓ ctx.hW htP
    have hPreAt := hPreOK fuel₁' gq s htP hk_lt hR1
    have hTr := hTr3 P.cP hN2 hS2 s ((RCd ℓ Pt).qenc gq)
    have hWr := wrap2_handlePre (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s ((RCd ℓ Pt).qenc gq) hvIds
      hR1.1 hqv (hTr.1 (hPreAt.fits _ rfl ⟨hR1.1, hqv, trivial⟩))
    exact ⟨hSt hW2 hWr.1 hWr.2.1 hTr.2.2
        (hyb_static_handlePre_exactXSum_le H hjPos xP_t hB_tr fuel₁' gq s htQ hk_lt hR1
          (hDlIj fuel₁' gq s htQ hk_lt hR1)) (hQ2 fuel₁' gq s htQ hk_lt hR1),
      fun r sd' hz => by
        obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' (hW2 ▸ hz)
        have hp := hPreAt.post _ rfl ⟨hR1.1, hqv, trivial⟩ (.inl (r, s')) (hTr.2.1 ▸ hv)
        exact ⟨hp.1.1, hp.1.2, s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) (hTr.2.1 ▸ hv)⟩,
      fun c pv sd' hz => by
        obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' (hW2 ▸ hz)
        exact ⟨s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) (hTr.2.1 ▸ hv)⟩⟩
  · intro gq pv s' htP _ hRP
    have hResAt := hResOK gq pv s' () htP hRP
    have hTr := hTr4 P.cR hN4 ((congrArg K.liftC hR0).trans hL.2.2.2.1) s' pv
    have hWr := wrap2_resume (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s' pv hvIds
      hRP.2.1 (hTr.1 (hResAt.fits _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩))
    exact ⟨hSt hW4 hWr.1 hWr.2.1 hTr.2.2 (hXR gq pv s' hRP) (hQ3 s' pv), fun z hz => by
      obtain ⟨v, hv, rfl⟩ := hWr.2.2 z (hW4 ▸ hz)
      have hp := hResAt.post _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩ v (hTr.2.1 ▸ hv)
      exact ⟨hp.1, hp.2, v.2, rfl, hReach.rRes gq pv s' htP hRP () trivial v (hTr.2.1 ▸ hv)⟩⟩
  · intro fuel₂' s gq hk_lt hR2 htQ
    have htP := sessPubQPred_to_pubQIn ctx.win htQ
    have hqv := valFitsW_qenc_of_pubQIn ctx.win ctx.hℓ ctx.hW htP
    have hTr := hTr3 P.cO hN5 ((congrArg K.liftC hO0).trans hL.2.2.2.2.1) s ((RCd ℓ Pt).qenc gq)
    have hWr := wrap2_handlePost (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s ((RCd ℓ Pt).qenc gq) hvIds
      hR2 hqv (hTr.1 ((hPostOK s gq).fits _ rfl ⟨hR2, hqv, trivial⟩))
    exact ⟨hSt hW5 hWr.1 hWr.2.1 hTr.2.2 (hOKx _ (hPostOK s gq) _ rfl ⟨hR2, hqv, trivial⟩) (hQ4 s gq), fun z hz => by
      obtain ⟨v, hv, rfl⟩ := hWr.2.2 z (hW5 ▸ hz)
      exact ⟨(hPostOK s gq).post _ rfl ⟨hR2, hqv, trivial⟩ v (hTr.2.1 ▸ hv), v.2, rfl,
        hReach.rPost fuel₂' s hk_lt hR2 gq htP v (hTr.2.1 ▸ hv)⟩⟩
  · intro _ s b _ hR1
    have hTr := hTr3 P.cC hN3 ((congrArg K.liftC hC0).trans hL.2.2.1) s b
    have hWr := wrap2_chDone (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s b hvIds hR1.1
      (hTr.1 (hCDOK.fits _ trivial ⟨hR1.1, trivial, trivial⟩))
    exact hSt hW3 hWr.1 hWr.2 hTr.2.2 (hOKx _ hCDOK _ trivial ⟨hR1.1, trivial, trivial⟩) (hQ5 s b)
  · intro s b hs_fit
    have hTr := hTr4 P.cF hN6 ((congrArg K.liftC hF0).trans hL.2.2.2.2.2) s b
    have hWr := wrap2_finish (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s b hvIds hs_fit
      (hTr.1 (hFinOK.fits _ trivial ⟨hs_fit, trivial, trivial, trivial⟩))
    exact hSt hW6 hWr.1 hWr.2 hTr.2.2 (hOKx _ hFinOK _ trivial ⟨hs_fit, trivial, trivial, trivial⟩) (hQ6 s b)

end

private abbrev Coin2QBound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (qs : CoinPhaseQSpec)
    {r : ℕ} (p : RAMProgram r) (fuel : ℕ) :=
  CoinPhaseQBound (sessPrimSpec ℓ Pt) w (fun pq => sessAllPrimCap ℓ pq.1) p fuel qs

private abbrev Coin2SpecAt (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (R : TwoStageRAMTransducer) :=
  SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
    ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
    w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
    R (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1)

private theorem coin2_closed_of_phases [Inhabited Pt] [DecidableEq Pt]
    (ctx : Ts2Ctx ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) (σ₀ : Ty (atomicSig ℓ Pt))
    (P : Ts2Ops6 (O := dynExtOps (AtOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256) σ₀)
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = P.toRed)
    (xI xP xR : ℕ) (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q)
    (hxR : xR ≤ fsOtherXMax ℓ 0 q) (hDynC : PhaseCost6 (fsQ q) 50 (C2RL C encT ctx.hw0 P.toRed))
    (hZ1 : PhaseQ0 (C2RL C encT ctx.hw0 P.toRed))
    (IP : Ts2InvPreds (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256) σ₀)
    (hStep :
      let RL := C2RL C encT ctx.hw0 P.toRed
      ∀ (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256),
        ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) → ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc →
        Ts2Step6Prop (w := w) (n_red := n_red) (q := q) (fsCoinPadIfaceR ℓ Pt C encT w ctx.hw0)
          (fsCoinPadA ℓ Pt C encT w ctx.hw0 n_red) (fun _ _ => True)
          (coinLiftKit ℓ Pt C encT w ctx.hw0 n_red).EC
          ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩ xI xP xR IP idA idB rc) :
    Coin2SpecAt ℓ w n_red qep q Pt
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedZero m) := by
  let K := coinLiftKit ℓ Pt C encT w ctx.hw0 n_red
  let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w ctx.hw0)
  let bAns : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  have hPt2 := (ptBitsOf_spec ctx.ptF).2
  have hCapP := fits_fsPrimAnsCap ctx.win ctx.hℓ ctx.hW
  have W : Ts2WireCerts (C := C) (encT := encT) ctx (sessPrimSpec ℓ Pt) (fsCoinPadIfaceR ℓ Pt C encT w ctx.hw0) e bAns
      K.A (fun g => g.isLeft = true) (fun _ _ => True) (coinQBufOK ℓ Pt)
      (fsCoinSampCode ℓ Pt C encT w ctx.hw0) (fsCoinQC ℓ Pt C encT w ctx.hw0 n_red) :=
    { hX := fun c => compXBSum_exactXSum K.hfin _ _ c
      hscOK := fsCoinSampCode_ok35 ℓ Pt C encT (qc := coinDomCodecR _ _ _ _ _ _)
        (ac := coinPairCodecR _ _ _ _ _ _) (M := RAMMacros.none) ctx.win.1 _
      hqcC := fsCoinQC_canonOn (n := n_red) C encT ctx.hw0 ctx.win.2 ctx.law hPt2 hCapP _
      hNE := let ⟨_, hk, h⟩ := ctx.ptF
        shortAnsNonemptyAt_sessPrim_of_ge_1024 (fun p => (h p).le.trans hk) (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)
      hPA := by
        have hArm := fun sOp (q0 a0 : List Bool) (h1 : (q0 ++ a0).length ≤ q0.length + sessAllPrimCap ℓ sOp)
            (hc : fsCov sOp = true) => (Nat.add_le_add_iff_left.mp (List.length_append ▸ h1)).trans
          ((sessAllPrimCap_eq_local ℓ sOp).symm.trans_le (sessAllPrimCap_le_fsPrimAnsCap (n := n_red) hc))
        rintro ((⟨_ | (⟨⟩ | symOp), ho⟩ | ⟨_, hs⟩ | g₀) | r) x y hU hS
        · exact nomatch ho
        · exact hArm .ptEnc _ _ hS rfl
        · cases symOp
          all_goals exact hArm (.sym _) _ _ hS rfl
        · exact nomatch hs
        · exact nomatch g₀
        · exact Bool.noConfusion hU
      hqcR := fun
        | .inl (.inr (.inl ⟨_, hs⟩)) => nomatch hs
        | .inl (.inr (.inr g₀)) => nomatch g₀
        | .inl (.inl _) | .inr _ => show 1 ≤ 5 by decide }
  let RL := C2RL C encT ctx.hw0 P.toRed
  let L : Ts2Ops6 _ _ _ := ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
  let qF := fsQ q
  let R_tgt := if isAuth then (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedAuth m
    else (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedZero m
  have hStat := dynFsCompiledReds_static C encT w ctx.hw0 n_red qep q ctx.win ctx.hℓ ctx.hW (ptBitsOf_spec ctx.ptF).1
  have ⟨hGen, hOps, hStR, hR_eq⟩ :
      RedGenOK2HTSum (ShortAnsAt (wireSpec _) (bAns ∘ e.toQ)) 35 w RAMMacros.none
        (aEnc ℓ Pt) K.A (T2E ℓ w Pt C encT) K.EC RL ∧
      Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL ∧
      SessStaticOK2 R_tgt ∧
      (let xM := fsOtherXMax ℓ n_red q
       R_tgt = Ts2CompiledAt (n_red := n_red) (q := q) ctx.hw0 (rIn := dynInTy (.prod BV256 BV256)) rfl
         (T2E ℓ w Pt C encT) K.EC RL xM xM xM xM xM xM) := by
    have hPA0 := fun o x' y' h => W.hPA (.inl (.inl o)) x' y' rfl h
    dsimp only [R_tgt]
    rw [show RL = C2RL C encT ctx.hw0 _ from congrArg (C2RL C encT ctx.hw0) hEqExt.symm]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨dynPrgRedZero_genHTSum (q := q) C encT ctx.hw0 ctx.win.1 ctx.win.2 ctx.law hPt2 hCapP m _ hPA0,
        dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT ctx.hw0 qF m, hStat.2.1 m hm, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨dynPrgRedAuth_genHTSum (q := q) C encT ctx.hw0 ctx.win.1 ctx.win.2 ctx.law hPt2 hCapP m _ hPA0,
        dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT ctx.hw0 qF m, hStat.2.2.2.2.2.2.2.1 m hm, rfl⟩
  have hU : RedQueriesIn2 (fun g : K.padI.Tag => g.isLeft = true) RL := redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _
  let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
  let Q_pre : CoinPhaseQSpec := ⟨RL.handlePre.queries (fun _ => 1) (fun _ => 0), 512, xP / 1024⟩
  let Q_res : CoinPhaseQSpec :=
    ⟨if qF = 0 then 0 else RL.resume.queries (fun _ => 1) (fun _ => 0), 512, if qF = 0 then 0 else xR / 1024⟩
  have hResEq : ∀ hne : qF ≠ 0,
      (⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, xR / 1024⟩ : CoinPhaseQSpec) = Q_res := fun hne => by
    simp only [Q_res, hne, ↓reduceIte]
  have hMkC := fun {qP wE : ℕ} {p : RAMProgram numRegs} {f} {sn : RAMSnapshot numRegs} {bs} h1 h2 =>
    show Coin2QBound ℓ w Pt ⟨qP, 512, wE⟩ p f sn bs from
      (primQWithin_restrictAnsAt_iff_wCost2 w bAns 512 (evalRAMPhase w RAMMacros.none p f sn bs) qP wE).mpr ⟨h1, h2⟩
  have hMkQ {Γ t} (cm : Comp (AtOps ℓ Pt C encT) _ Γ t) xB (hUc : QueriesIn _ cm) :
      W.QB cm xB (Coin2QBound ℓ w Pt ⟨cm.queries (fun _ => 1) (fun _ => 0), 512, xB / 1024⟩) :=
    fun hLe hOK => hMkC (W.wCost_tag hUc hOK (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl) le_rfl)
      (W.wCost_extra hUc hOK (fun pq => primCallWords w bAns pq - 512)
        (mul_1024_wtExtra_le_fsCoinQC_XQ C encT ctx.hw0 ctx.win.1 (bPrim := bAns) ctx.hbCap) hLe)
  obtain ⟨⟨hr_lo, hr_hi⟩, hQSum, hXSum, tI, tP, tR, tO, tC, tF, InvPre, InvPost, InvFin,
      ⟨htI, htP, htR, htO, htC, htF⟩, hFuelB, hEx⟩ :=
    W.exec_6phases (rIn0 := .prod BV256 BV256) σ₀
      (fun rc => ⟨valFitsW_bv256 ctx.win rc.1, valFitsW_bv256 ctx.win rc.2⟩) L
      xI xP xR Q_pre.qPrim (RL.resume.queries (fun _ => 1) (fun _ => 0)) Q_pre.qPrim Q_res.qPrim
      (Coin2QBound ℓ w Pt Q_zero) (Coin2QBound ℓ w Pt Q_pre) (Coin2QBound ℓ w Pt Q_res) IP hU hDynC
      ((comp_queries_one_le_cost RL.handlePre).trans hDynC.2.1)
      ((comp_queries_one_le_cost RL.resume).trans hDynC.2.2.2.1) hxI hxP hxR hZ1 le_rfl
      (fun hne => (congrArg CoinPhaseQSpec.qPrim (hResEq hne)).le)
      (layoutOK_of_extTs2Structural ctx.win.1 K _ _ (fun _ => show 1 ≤ 5 by decide) W.hqcR P.toRed
        (hEqExt ▸ extCoin2Structural_prgRed C encT qF m isAuth))
      hGen hOps
      (fun hUc hZ hOK => hMkC (W.wCost_zero hUc hOK hZ _) (W.wCost_zero hUc hOK hZ _))
      (hMkQ L.cP xP hU.handlePre) (fun hne => hResEq hne ▸ hMkQ L.cR xR hU.resume)
      (fun idA idB rc hvIds => hStep idA idB rc hvIds ⟨valFitsW_bv256 ctx.win rc.1, valFitsW_bv256 ctx.win rc.2⟩)
      (R_target := R_tgt) (hR_eq := hR_eq)
  exact
    { hr_lo := hr_lo
      hr_hi := hr_hi
      hProgBits := hStR.1
      hProgLen := hStR.2
      hPhases := ⟨tI, tP, tR, tO, tC, tF, Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero, InvPre, InvPost, InvFin,
        htI, htP, htR, htO, htC, htF, ts2_fuel_tot_prg2 (qep := qep) (q := q) hFuelB hDynC hxI hxP hxR,
        by simpa only [Q_zero, Q_pre, Q_res, qF, Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hQSum,
        le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        by simpa only [Q_zero, Q_pre, Q_res, qF, Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hXSum, hEx⟩ }

private theorem coin2_closed_unified [Inhabited Pt] [DecidableEq Pt]
    (ctx : Ts2Ctx ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Coin2SpecAt ℓ w n_red qep q Pt
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).prgRedZero m) := by
  let qF := fsQ q
  let K := coinLiftKit ℓ Pt C encT w ctx.hw0 n_red
  let E := T2E ℓ w Pt C encT
  have hWTr := fun {Γ' t'} (cm : Comp (AtOps ℓ Pt C encT) K.padI Γ' t') (ρ : Env Γ') =>
    wireQDom_of_compQFit (A := K.A) _ cm ρ (compQFit_of_queriesIn _ cm ρ (queriesIn_true cm))
  by_cases hm_le : m ≤ 2 * (qF + maxForwardJumps + 1)
  · obtain ⟨P, hEqExt⟩ : ∃ P : Ts2Phases (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256),
        (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qF m
         else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qF m) = P.toRed := by
      cases isAuth
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, dynFsPrgRedZeroExt, dynFsPrgRedAuthExt, guardTwoStageRed]
        rw [ite_pos_local ⟨ctx.hℓ, hm_le⟩]
        exact ⟨⟨_, _, _, _, _, _⟩, rfl⟩
    have hStr : ExtTs2Structural P.toRed := hEqExt ▸ extCoin2Structural_prgRed C encT qF m isAuth
    have ⟨hmJ, hm60, hBnd, hB_tr, hxR_lo, hxI0⟩ : m / 2 ≤ qF + 25002 ∧ m / 2 < 2 ^ 60 ∧
        qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 36) ≤ coinXP_tight ℓ n_red q ∧
        qF * 2 ^ 30 + 2 ^ 36 + 1220000 * ℓ ≤ coinXP_tight ℓ n_red q ∧
        33000000000 * qF + 2 ^ 20 ≤ fsOtherXMax ℓ 0 q ∧ 2 ^ 20 ≤ fsOtherXMax ℓ 0 q := by
      have ⟨hℓ, hq32⟩ := And.intro ctx.hℓ ctx.hqR32
      change m ≤ 2 * (fsQ q + 25000 + 1) at hm_le
      dsimp only [qF, coinXP_tight, fsOtherXMax, sessQueryMaxPub]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    let G0 := coinHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId m
    have hSt := by
      have hS : ∀ s, (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) (G0.sMac s)).cost + 2 ≤ 5 * prgSC s := fun s => by
        have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT dId ctx.hℓ s
        rcases s with (e | ⟨⟨⟩⟩) | (_ | _ | (_ | _))
        · exact nomatch e
        · exact ts2_sampIdeal_lift_cost_le C encT K.Emb (primEmbR (sessPrimSpec ℓ Pt))
            (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit) (fun _ => rfl) hc
        all_goals exact ts2_lift_cost_le _ _ _ (ov := 0) le_rfl (by
          dsimp only [G0, coinHybCfg, prgZeroMacroBundle, prgSC] at hc ⊢
          omega)
      have hbJ : bits (m / 2) ≤ qF + 15 := by
        rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
        · exact h0 ▸ Nat.le_add_left 1 _
        · have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hmJ (show qF + 25002 < 2 ^ (qF + 15) by
            have : qF < 2 ^ qF := Nat.lt_two_pow_self
            rw [Nat.pow_add]
            omega))
          change Nat.log 2 (m / 2) + 1 ≤ _
          omega
      exact hyb_static_phase_costs_of (q := q) K ctx.hℓ G0 (qC := Empty.elim) hS (fun (e : Empty) => nomatch e)
        isAuth hmJ (Nat.zero_le _) (by
          dsimp only [G0, coinHybCfg, Expr.v1, exprCostBound]
          omega) trivial trivial trivial trivial
    have hWrap := ts2_dyn_wrap_comb (qF := qF) K P.toRed _
      ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey) hEqExt.symm).trans
        (ts2_inst_ext_coin C encT defaultIdKey defaultIdKey isAuth ctx.hℓ hm_le))
      hStr.1 hSt
    refine coin2_closed_of_phases ctx C encT isAuth hm (HybStT ℓ Pt) P hEqExt
      (2 ^ 20) (coinXP_tight ℓ n_red q) (fsOtherXMax ℓ 0 q) hxI0 le_rfl le_rfl
      hWrap.1 hWrap.2.1 (hybInvPreds (w := w) (q := q) (.prod BV256 BV256)) (fun idA idB rc hvIds hrc => ?_)
    let idOf := idsOf idA idB
    let H : Ts2HybKit ctx C encT idOf K (C2I0 ℓ Pt C encT) (coinHybCfg C encT idOf m) :=
      { sL := prgSampL (n := n_red) ctx.hw0
        qM := prgQueryM (n := n_red) ctx.hw0
        hSMac := fun s => by
          rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
          · exact nomatch e
          all_goals rfl
        hQMac := fun g => nomatch g
        hSOps := prgSampOps ctx.hw0
        hQOps := prgQueryOps ctx.hw0
        hSampSum := fun ia hno P hia => coinSampleIdeal_sum idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW ia hno P hia
        hEncSum := fun _ h => by cases h }
    have hDlIj : ∀ k t s, sessPubQPred ℓ n_red t → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
        ∀ isIj, DlIjProp H (coinXP_tight ℓ n_red q) t s isIj := fun k _ s _ hk hs isIj a c _ ht hEnv => by
      have ⟨h1, hLen⟩ : c.1 < 2 ^ 60 ∧
          (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length +
            9 * (lctV (ℓ := ℓ) (Pt := Pt) c).2.1.1.length + 1 ≤ sessQueryMaxPub ℓ n_red := by
        cases isIj
        · exact ⟨(pubQIn_deliver ht).1, (pubQIn_deliver ht).2.2.1⟩
        · exact ⟨(pubQIn_inject ht).1, (pubQIn_inject ht).2.2.1⟩
      let ρ0 : Env (HybCtx ℓ Pt (.prod HDlQ stTy :: DlIjΓ)) :=
        .cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlIjEnv isIj a c s)
      have hP0 : (envHd ρ0).1.2.1 < 2 ^ 60 ∧
          (BitCodec.encode (fig8PubAdOfV (envHd ρ0).1.1)).length ≤ sessQueryMaxPub ℓ n_red ∧
          WireSaltCtBound (sessQueryMaxPub ℓ n_red) (envHd ρ0).1.2.2 ∧
          HybHsOK ℓ maxForwardJumps qF (qF - (k + 1)) (envHd ρ0).2.1 ∧ HybSlotOK (envHd ρ0).2.2 := by
        dsimp only [ρ0, WireSaltCtBound]
        simp only [envHd_cons]
        exact ⟨h1, by omega, by omega, hs.2.1, hs.2.2⟩
      cases isIj
      · exact (fs2Kit_hyb_hOK_le idOf ctx.win K H.sL H.qM H.hSOps H.hQOps _
          (deliverBody_ok (qep := qep) (q := q) idOf K H.sL H.qM ctx.win ctx.ptF ctx.hℓ ctx.hW
            maxForwardJumps qF (qF - (k + 1)) (m / 2) 0 (isLookaheadHop m) le_rfl (by omega) ctx.hqR32 hm60
            (by decide) none (fun _ h => by cases h) (Γ := DlIjΓ)) _ hP0 hEnv).trans hBnd
      · exact (fs2Kit_hyb_hOK_le idOf ctx.win K H.sL H.qM H.hSOps H.hQOps _
          (injectBody_ok (qep := qep) (q := q) idOf K H.sL H.qM ctx.win ctx.ptF ctx.hℓ ctx.hW
            maxForwardJumps qF (qF - (k + 1)) (m / 2) 0 (isLookaheadHop m) le_rfl (by omega) ctx.hqR32 hm60
            (by decide) none (fun _ h => by cases h) (Γ := DlIjΓ)) _ hP0 hEnv).trans hBnd
    exact ts2_core_steps_of_bridge (rInH := .prod (.base FSort.ss) (.base FSort.rs))
      ctx (fun _ _ => True) idA idB isAuth H hm60 rc hvIds hrc (coinXP_tight ℓ n_red q) (fsOtherXMax ℓ 0 q)
      hB_tr hxR_lo P hStr.1 rfl (fun _ => by
        dsimp only [coinHybCfg, compilePureExpr, exprFitsW]
        exact ⟨ctx.hFit (by omega), trivial⟩)
      ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
        (ts2_inst_ext_coin C encT idA idB isAuth ctx.hℓ hm_le))
      (prgInit_ok (n := n_red) (q := q) idOf K H.sL H.qM ctx.win maxForwardJumps qF m hm60 rc)
      (fun k t s ht hk hs => hybHandlePreC_ok (qep := qep) (q := q) idOf K H.sL H.qM
        ctx.win ctx.ptF ctx.hℓ ctx.hW maxForwardJumps qF k (m / 2) 0 (isLookaheadHop m) le_rfl hk
        ctx.hqR32 hm60 (by decide) (coinSampId idOf) none none
        (fun ia hno _ hia => coinSampleIdeal_ok idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW ia hno hia)
        (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩)
      hDlIj
      (fun _ => ⟨hWTr _ _, fun _ _ _ _ _ _ => hWTr _ _, fun _ _ => hWTr _ _,
        fun _ _ => hWTr _ _, fun _ _ => hWTr _ _, fun _ _ => hWTr _ _⟩)
  · let P_d : Ts2Ops6 (O := dynExtOps (AtOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256) .unit :=
      ⟨.ret (.pair .unit .unit), .ret (.inl (.pair (.inl .none) .unit)), .ret .unit,
       .ret (.pair (.inl .none) .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
    have hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qF m
        else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qF m) = P_d.toRed := by
      cases isAuth
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, P_d]
        exact ite_neg_local (fun hc => hm_le hc.2) _ _
    have hDR : ∀ {Γ' t'} (ex : Expr (AtOps ℓ Pt C encT) Γ' t'),
        qFree (fsTblCoin ℓ Pt C encT) ex = true → K.liftC (.ret ex) = .ret ex := fun ex hq => by
      dsimp only [Fs2LiftKit.liftC, reSampC, liftC]
      rw [liftE_of_qFree _ _ _ _ _ hq]
      rfl
    have hWrapComb := ts2_dyn_wrap_comb (qF := qF) K P_d.toRed
      (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey P_d.toRed) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨by
        dsimp only [PhaseCost6, Cost6Le, liftRestRed2, reSampR2, instDynRed2, P_d, instDynComp, instDynExpr]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          change (K.liftC (.ret _)).cost ≤ _
          rw [hDR _ rfl]
          dsimp only [Comp.cost, Expr.cost]
          omega, by
        dsimp only [PhaseQ0, liftRestRed2, reSampR2, instDynRed2, P_d, instDynComp, instDynExpr]
        refine ⟨?_, ?_, ?_, ?_⟩
        all_goals
          change (K.liftC (.ret _)).queries _ _ = 0
          rw [hDR _ rfl]
          rfl⟩
    obtain ⟨hP1, hP2, hP3, _, hP5, hP6⟩ := fs2Kit_elimDynRed2_phase_eqs K P_d.toRed
    dsimp only [liftRestRed2] at hP1 hP2 hP3 hP5 hP6
    have hD {Γ' Δ' t'} (ren : ∀ ⦃v⦄, Var (Γ' ++ [IdsT ℓ Pt]) v → Var Δ' v)
        (c : Comp (dynExtOps (AtOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ' t') (ex : Expr _ Δ' t')
        (hc : Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = .ret ex := by rfl)
        (hq : qFree (fsTblCoin ℓ Pt C encT) ex = true := by rfl) := hc ▸ hDR ex hq
    have hqv := fun (gq : (FsPubG Pt ℓ).Domain) (htQ : sessPubQPred ℓ n_red gq) =>
      valFitsW_qenc_of_pubQIn ctx.win ctx.hℓ ctx.hW (sessPubQPred_to_pubQIn ctx.win htQ)
    exact coin2_closed_of_phases ctx C encT isAuth hm .unit P_d hEqExt
      0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hWrapComb.1 hWrapComb.2.1
      ⟨fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ _ => False, fun _ _ => True,
        fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
      (fun idA idB rc hvIds hrc => by
        dsimp only [Ts2Step6Prop]
        refine ⟨?_, ?_, fun _ _ _ _ _ h => False.elim h, ?_, ?_, ?_⟩
        · have hw := wrap2_init (w := w) (A := K.A) (E := E) (EC := K.EC) (inTy := .prod BV256 BV256)
            (stTy := .unit) (.ret (.pair .unit .unit)) idA idB rc hvIds hrc ⟨trivial, trivial⟩
          rw [hP1, hD ren2 P_d.cI (.pair .unit .unit)]
          exact ⟨⟨hw.1, hw.2.1.le, hWTr _ _⟩, fun z hz =>
            let ⟨v, _, hv⟩ := hw.2.2 z hz
            ⟨v.2, congrArg Prod.snd hv, trivial⟩⟩
        · intro _ _ gq _ _ htQ
          have hw := wrap2_handlePre (w := w) (A := K.A) (E := E) (EC := K.EC) (stTy := .unit)
            (.ret (.inl (.pair (.inl .none) .unit))) idA idB () _ hvIds trivial (hqv gq htQ) ⟨trivial, trivial⟩
          rw [hP2, hD ren3 P_d.cP (.inl (.pair (.inl .none) .unit))]
          exact ⟨⟨hw.1, hw.2.1.le, hWTr _ _⟩,
            fun r sd' hz => by
              obtain ⟨s', rfl, hv⟩ := hw.2.2.1 r sd' hz
              have hr : r = .inl none := congrArg Prod.fst (Sum.inl.inj (mem_gsupp_pure hv))
              exact ⟨Or.inl hr, hr ▸ trivial, s', rfl, trivial⟩,
            fun c pv sd' hz => nomatch mem_gsupp_pure (hw.2.2.2 c pv sd' hz).choose_spec.2⟩
        · intro _ _ gq _ _ htQ
          have hw := wrap2_handlePost (w := w) (A := K.A) (E := E) (EC := K.EC) (stTy := .unit)
            (.ret (.pair (.inl .none) .unit)) idA idB () _ hvIds trivial (hqv gq htQ) ⟨trivial, trivial⟩
          rw [hP5, hD ren3 P_d.cO (.pair (.inl .none) .unit)]
          exact ⟨⟨hw.1, hw.2.1.le, hWTr _ _⟩, fun z hz => by
            obtain ⟨v, hv, rfl⟩ := hw.2.2 z hz
            rw [mem_gsupp_pure hv]
            exact ⟨rfl, (), rfl, trivial⟩⟩
        · intro _ _ b _ _
          have hw := wrap2_chDone (w := w) (A := K.A) (E := E) (EC := K.EC) (stTy := .unit)
            (.ret .unit) idA idB () b hvIds trivial trivial
          rw [hP3, hD ren3 P_d.cC .unit]
          exact ⟨hw.1, hw.2.le, hWTr _ _⟩
        · intro _ b _
          have hw := wrap2_finish (w := w) (A := K.A) (E := E) (EC := K.EC) (stTy := .unit)
            (.ret (.bool false)) idA idB () b hvIds trivial trivial
          rw [hP6, hD ren4 P_d.cF (.bool false)]
          exact ⟨hw.1, hw.2.le, hWTr _ _⟩)

section Adv2Closed
variable [DecidableEq Pt] (ctx : Ts2Ctx ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey)

private abbrev Adv2QBound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (qs : PhaseQSpec)
    {r : ℕ} (p : RAMProgram r) (fuel : ℕ) :=
  StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w
    (fun pq => sessAllPrimCap ℓ pq.1) (sessSlotAnsCap ℓ) p fuel qs

local notation "A2K0" => slotLiftKit ℓ Pt C encT w ctx.hw0 n_red
local notation "A2QD" => slotQDom2 ℓ Pt C encT w ctx.hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
local notation "A2QBuf" => stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
local notation "A2WG" => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := ctx.hw0)

private theorem adv2_static_costs (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed)
    (hStr : ExtTs2Structural P.toRed) :
    let RL := A2RL C encT ctx.hw0 P.toRed
    PhaseCost6 (fsQ q) 50 RL ∧ PhaseQ0 RL ∧ PhaseQG A2WG RL := by
  let qF := fsQ q
  let K := A2K0
  let H0 := advHybKit ctx C encT dId la
  let G0 := advHybCfg (ℓ := ℓ) (Pt := Pt) C encT dId qF la
  have hSt := by
    have hN : G0.mSlot ≤ qF + 25002 := by
      cases la
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left (by decide) _
    have hS : ∀ s, (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) (G0.sMac s)).cost + 2 ≤ 5 * multiSC s := fun s => by
      have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT dId ctx.hℓ s
      rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _))
      · exact ts2_sampIdeal_lift_cost_le C encT K.Emb (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun _ => rfl) hc
      all_goals exact ts2_lift_cost_le _ _ _ (ov := 0) le_rfl (by
        dsimp only [G0, advHybCfg, multiMacroBundle, multiSC] at hc ⊢
        omega)
    have hQ : ∀ g, (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) (G0.qMac g)).cost + 2 ≤ 5 * multiQC g := fun g => by
      have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT dId ctx.hℓ g
      cases g
      all_goals exact ts2_lift_cost_le _ _ _ (ov := 0) le_rfl (by
        dsimp only [G0, advHybCfg, multiMacroBundle, multiQC] at hc ⊢
        omega)
    exact hyb_static_phase_costs_of (q := q) K ctx.hℓ G0 hS hQ isAuth hN hN (by
        dsimp only [G0, advHybCfg, exprCostBound]
        omega)
      (fun _ h => by
        dsimp only [G0, advHybCfg, advSEnc, otSpecialEncC, callC, cleanC]
        exact (congrArg (· && true) h).trans rfl)
      (fun _ h => h)
      (fun x => by
        dsimp only [G0, advHybCfg, A2IOt0, advSEnc, otSpecialEncC, callC, HybOps', MultiRedIface', Ops.sum, prgOps,
          otccaOps, otccaIface, Iface.withSamp, Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB, multiSC, multiQC]
        omega)
      (fun _ => Nat.add_le_add_left (by decide) _)
  have hWrap := ts2_dyn_wrap_comb (qF := qF) K P.toRed _
    ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey) hEqExt.symm).trans
      (ts2_inst_ext_adv C encT defaultIdKey defaultIdKey la isAuth ctx.hℓ))
    hStr.1 hSt
  have hQG_st : PhaseQG A2WG (KitRL K (G0.compile qF isAuth)) := by
    let Rc0 := G0.coreRed qF isAuth
    have hGof1 : ∀ {Γ' t'} (c : Comp (AtOps ℓ Pt C encT) K.padI Γ' t'),
        c.queries (fun _ => 1) (fun _ => 0) = 0 → c.queries A2WG (fun _ => 0) = 0 := fun c h =>
      Nat.eq_zero_of_le_zero ((comp_queries_mono_tags (w₁ := A2WG) (w₂ := fun _ => 1) (fun
        | .inl (.inl _) => Nat.zero_le 1
        | .inl (.inr (.inl ⟨_, hs⟩)) => nomatch hs
        | .inl (.inr (.inr _)) | .inr _ => le_rfl) c).trans h.le)
    have hP1 : Rc0.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
      dsimp only [Rc0, HybCfg.coreRed, HybCfg.cPre, G0, advHybCfg, hybHandlePreC, transmitBody, challengeBody,
        corruptSenderBody, corruptReceiverDBody, deliverBody, injectBody, receiveBody, encIdxBody, decIdxBody,
        otSpecialEncC, otSpecialDecC, genUpToC, genUpToBody, genStepKcBody, chainFromC,
        chainFromBody, prependNewSkippedBody, senderKeyBody, revealBody, callC, Comp.queries]
      clear * -
      simp
    have hR0 : Rc0.resume.queries (fun _ => 1) (fun _ => 0) = 0 := by
      dsimp only [Rc0, HybCfg.coreRed, hybResumeC, corruptReceiverResumeBody, corruptReceiverDBody,
        senderKeyBody, revealBody, genUpToC, genUpToBody, genStepKcBody, chainFromC, chainFromBody,
        callC, Comp.queries]
      clear * -
      simp
    have hPh := fs2Kit_lift_twoStage_phases _ K H0.sL H0.qM G0.sMac G0.qMac H0.hSMac H0.hQMac
      Rc0.init Rc0.handlePre Rc0.chDone Rc0.resume Rc0.handlePost Rc0.finish
    exact ⟨hGof1 _ hSt.2.1, (congrArg (Comp.queries A2WG (fun _ => 0)) hPh.2.1).trans_le
        ((queries_wTagGame_liftC_compilePureComp _).trans_le hP1),
      hGof1 _ hSt.2.2.1, (congrArg (Comp.queries A2WG (fun _ => 0)) hPh.2.2.2.1).trans
        ((queries_wTagGame_liftC_compilePureComp _).trans hR0),
      hGof1 _ hSt.2.2.2.1, hGof1 _ hSt.2.2.2.2⟩
  exact ⟨hWrap.1, hWrap.2.1, hWrap.2.2 A2WG hQG_st⟩

private theorem adv2_wireP (la : Bool) (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (idA idB : IdentityKey)
    (hStP : (A2K0).liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP) =
      (A2K0).liftC (compilePureComp (advHybKit ctx C encT (idsOf idA idB) la).MB
        ((advHybCfg C encT (idsOf idA idB) (fsQ q) la).cPre (fsQ q))))
    (k : ℕ) (gq : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red gq) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    WireQDom (A2K0).padI (A2K0).A A2QD
      (wireEval (A2RL C encT ctx.hw0 P.toRed).handlePre
        (.cons (s, (idA, idB)) (.cons ((RCd ℓ Pt).qenc gq) .nil))) := by
  let K := A2K0
  let qv := (RCd ℓ Pt).qenc gq
  let ρP : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (RCd ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
  let ρP_st : Env [HybStT ℓ Pt, (RCd ℓ Pt).Q] := .cons s (.cons qv .nil)
  let ρP_dyn : Env (HybStT ℓ Pt :: (RCd ℓ Pt).Q :: IdsT ℓ Pt ::
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (RCd ℓ Pt).Q]) := .cons s (.cons qv (.cons (idA, idB) ρP))
  have hStQD : WireQDom K.padI K.A A2QD
      (wireEval (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP)) ρP_st) :=
    hStP.symm ▸ adv2_static_handlePre_wireQDom (C := C) (encT := encT) (idOf := idsOf idA idB)
      (hw0 := ctx.hw0) ctx.hqR32 la k gq s htQ hs
  let coreP := K.liftC (Comp.renameM (ren3 (Γ := [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (RCd ℓ Pt).Q]))
    (elimDynComp (pureOpLiftFs ℓ Pt C encT) P.cP))
  have hDynQD : WireQDom K.padI K.A A2QD (wireEval coreP ρP_dyn) := by
    dsimp only [coreP, Fs2LiftKit.liftC] at hStQD ⊢
    refine (wireQDom_inlR_iff _ K.Rt K.A A2QD _ ρP_dyn).mpr ?_
    rw [reSampC_renameM, reSampC_elimDynComp, liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ren3 _,
      wireEval_renameM_eq ren3 _ (ρ₁ := appendEnv ρP_st (.cons (idA, idB) .nil)) (ren3_env_eq ρP),
      wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ _ _ _ (fun _ => rfl) idA idB, ← reSampC_instDynComp]
    exact (wireQDom_inlR_iff _ K.Rt K.A A2QD _ ρP_st).mp hStQD
  let epiP : Comp (AtOps ℓ Pt C encT) K.padI
      ((.sum (.prod (RCd ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ::
      HybStT ℓ Pt :: (RCd ℓ Pt).Q :: IdsT ℓ Pt :: [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (RCd ℓ Pt).Q]) _ :=
    .caseSum (.var .zero) (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))
  have hWrapP := (fs2Kit_elimDynRed2_phase_eqs K P.toRed).2.1
  dsimp only [A2RL] at hWrapP ⊢
  rw [hWrapP]
  change WireQDom K.padI K.A A2QD (pure (idA, idB) >>= fun x1 => pure qv >>= fun x2 => pure s >>= fun x3 =>
    wireEval coreP (.cons x3 (.cons x2 (.cons x1 ρP))) >>= fun z =>
      wireEval epiP (.cons z (.cons x3 (.cons x2 (.cons x1 ρP)))))
  simp only [pure_bind]
  exact (wireQDom_bind_iff _ _ _).mpr ⟨hDynQD, fun z _ => wireQDom_of_wTagGame_zero epiP (.cons z ρP_dyn) rfl⟩

section IrredAdv2Closed
attribute [local irreducible] exactXSum wireEval gsupp

private theorem adv2_active_steps (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed)
    (hStr : ExtTs2Structural P.toRed) (hQG : PhaseQG A2WG (A2RL C encT ctx.hw0 P.toRed))
    (idA idB : IdentityKey) (u : Unit) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) :
    Ts2CoreStepsProp (q := q) ctx.hw0 A2K0 A2QD idA idB u (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) P := by
  cases u
  let qF := fsQ q
  let K := A2K0
  let idOf := idsOf idA idB
  let H := advHybKit ctx C encT idOf la
  exact ts2_core_steps_of_bridge (rInH := .unit) ctx A2QD
    idA idB isAuth H (ctx.hmSlot60 la) () hvIds trivial (advXP_tight ℓ n_red q) (advXR_tight q) (by
      dsimp only [advXP_tight]
      omega)
    le_rfl P hStr.1 rfl (fun _ => trivial)
    ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
      (ts2_inst_ext_adv C encT idA idB la isAuth ctx.hℓ))
    (multiInit_ok (n := n_red) (q := q) idOf K H.sL H.qM ctx.win maxForwardJumps qF)
    (fun k t s ht hk hs => hybHandlePreC_ok (qep := qep) (q := q) idOf K H.sL H.qM
      ctx.win ctx.ptF ctx.hℓ ctx.hW maxForwardJumps qF k (adv2MSlot q la) (adv2MSlot q la) la le_rfl hk ctx.hqR32
      (ctx.hmSlot60 la) (ctx.hmSlot60 la) (advSampId idOf) (advSEnc idOf) (advSDec idOf)
      (fun ia hno _ hia => slotSampleIdeal_ok idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW ia hno hia)
      (fun _ hf => Option.some.inj hf ▸ fun iam hno _ hiam =>
        otSpecialEncC_ok idOf ctx.hw0 ctx.win ctx.ptF ctx.hℓ ctx.hW iam hno hiam)
      (fun _ hf => Option.some.inj hf ▸ fun iae hno _ hiae =>
        otSpecialDecC_ok idOf ctx.hw0 ctx.win ctx.hℓ ctx.hW iae hno hiae)
      t ht s ⟨hs.2.1, hs.2.2⟩)
    (fun k t s htQ hk hs isIj a c hEq _ hEnv => by
      have ⟨hc60, haL, hcL⟩ : c.1 < 2 ^ 60 ∧ (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
          (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red := by
        cases isIj
        all_goals
          subst hEq
          exact ⟨htQ.2.1.2, htQ.2.2.1, htQ.2.2.2⟩
      have hcL' : (BitCodec.encode c.1).length + (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red :=
        List.length_append ▸ hcL
      have hlen := encode_wireSaltCtOfV_len (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2)
      rw [wireSaltCtOfV_wireSaltCtV] at hlen
      have hP0 : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) q n_red k
          (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlIjEnv isIj a c s)) :=
        ⟨hc60, (fig8PubAdOfV_fig8PubAdV a).symm ▸ haL, by
          change WireSaltCtBound (advCapPair ℓ n_red) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2)
          dsimp only [WireSaltCtBound, advCapPair]
          omega, hs.2.1, hs.2.2⟩
      have hTr : fsQ q * 2 ^ 30 + (360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) ≤ advXP_tight ℓ n_red q := by
        dsimp only [advXP_tight]
        omega
      cases isIj
      · exact (adv2_deliver_exactXSum_le (C := C) (encT := encT) (idA := idA) (idB := idB) (hw0 := ctx.hw0)
          ctx la hk _ hP0 hEnv).trans hTr
      · exact (adv2_inject_exactXSum_le (C := C) (encT := encT) (idA := idA) (idB := idB) (hw0 := ctx.hw0)
          ctx la hk _ hP0 hEnv).trans hTr)
    (fun hStP => ⟨wireQDom_of_wTagGame_zero _ _ hQG.1,
      fun k gq s htQ _ hs => adv2_wireP ctx C encT la P idA idB hStP k gq s htQ hs,
      fun _ _ => wireQDom_of_wTagGame_zero _ _ hQG.2.2.2.1,
      fun _ _ => wireQDom_of_wTagGame_zero _ _ hQG.2.2.2.2.1,
      fun _ _ => wireQDom_of_wTagGame_zero _ _ hQG.2.2.1,
      fun _ _ => wireQDom_of_wTagGame_zero _ _ hQG.2.2.2.2.2⟩)

private theorem adv2_closed_unified [Inhabited Pt]
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (isAuth la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).multiRedAuth la
       else (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) := by
  let qF := fsQ q
  let K := A2K0
  obtain ⟨P, hEqExt⟩ : ∃ P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit,
      (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qF la : A2ExtRed ℓ Pt C encT)
        else dynFsMultiRedExt (Pt := Pt) ℓ C encT qF la) = P.toRed := by
    cases isAuth
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, dynFsMultiRedExt, dynFsMultiRedAuthExt, guardTwoStageRed]
      rw [ite_pos_local ctx.hℓ]
      exact ⟨⟨_, _, _, _, _, _⟩, rfl⟩
  let hI := slotOtccaWireSurjR ℓ Pt w ctx.hw0
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w ctx.hw0) hI)
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  let bAns := ansBudgetSum bPrim (sessSlotAnsCap (Pt := Pt) ℓ)
  have hPt2 := (ptBitsOf_spec ctx.ptF).2
  have hCapP := fits_fsPrimAnsCap ctx.win ctx.hℓ ctx.hW
  have hCapS := fits_fsSlotAnsCap ctx.win ctx.hℓ ctx.hW
  have W : Ts2WireCerts (C := C) (encT := encT) ctx (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (A2I ℓ Pt C encT w ctx.hw0) e bAns
      K.A (fun g => g.isLeft = true) A2QD A2QBuf
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w ctx.hw0) w ctx.hw0)
      (slotOtccaQC ℓ Pt C encT w ctx.hw0 n_red) :=
    { hX := fun c => compXBSum_exactXSum K.hfin _ _ c
      hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w ctx.hw0)
        (qc := padDomCodec _ _ _ _ _ _ hI) (ac := padPairCodec _ _ _ _ _ _ hI) (M := RAMMacros.none) ctx.win.1 _
      hqcC := slotOtccaQC_canonOn (n := n_red) C encT ctx.hw0 ctx.win.1 ctx.win.2 ctx.law hPt2 hCapP hCapS _
        A2QD A2QBuf
        (fun g x hU hQ => by
          have hLoc := stageQBufOKWhere_of_fsPad (SlotG Pt ℓ) hI (sessSlotQPred ℓ n_red) g x hU (by
            rcases g with ((_ | ⟨_, hs⟩ | _) | _)
            all_goals
              first
              | exact nomatch hs
              | exact hQ)
          generalize BitCodec.encode (⟨g, x⟩ : (wireSpec (A2I ℓ Pt C encT w ctx.hw0)).Domain) = bs at hLoc ⊢
          rcases bs with _ | ⟨_ | _, _⟩
          all_goals exact hLoc)
      hNE := let ⟨_, hk, h⟩ := ctx.ptF
        shortAnsNonemptyAt_sum_default (SlotG Pt ℓ) (shortAnsNonemptyAt_sessPrim_of_ge_1024
            (fun p => (h p).le.trans hk) (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)) slotG_sigma_split (fun
          | .inl _ | .inr _ => encode_option_none_len.le.trans (sessSlotAnsCap_pos ℓ _))
      hPA := shortAnsAt_to_fsSlotPadA (n := n_red) C encT ctx.hw0 (bPrim := bPrim) (ansG_out := sessSlotAnsCap ℓ)
        (fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm.le) (fun
          | .enc, _ | .dec, _ => le_rfl)
      hqcR := fun
        | .inl (.inr (.inl ⟨_, hs⟩)) => nomatch hs
        | .inl (.inl _) | .inl (.inr (.inr _)) | .inr _ => show 1 ≤ 5 by decide }
  let RL := A2RL C encT ctx.hw0 P.toRed
  let L : Ts2Ops6 _ _ _ := ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := ctx.hw0)
  let xP_t := advXP_tight ℓ n_red q
  let xR_t := advXR_tight q
  let R_tgt := if isAuth then (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).multiRedAuth la
    else (dynFsCompiledReds ℓ Pt C encT w ctx.hw0 n_red q).multiRed la
  have hStat := dynFsCompiledReds_static C encT w ctx.hw0 n_red qep q ctx.win ctx.hℓ ctx.hW (ptBitsOf_spec ctx.ptF).1
  have ⟨hGen, hOps, hStR, hR_eq⟩ :
      RedGenOK2HTSum (ShortAnsAt (wireSpec _) (bAns ∘ e.toQ)) 35 w RAMMacros.none
        (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w ctx.hw0 n_red) (T2E ℓ w Pt C encT) K.EC RL ∧
      Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL ∧
      SessStaticOK2 R_tgt ∧
      (let xM := fsOtherXMax ℓ n_red q
       R_tgt = Ts2CompiledAt (n_red := n_red) (q := q) ctx.hw0 (rIn := dynInTy .unit) rfl
         (T2E ℓ w Pt C encT) K.EC RL xM xM xM xM xM xM) := by
    have hPA0 := fun o x' y' h => W.hPA (.inl (.inl o)) x' y' rfl h
    have hPA1 := fun g₀ x' y' h => W.hPA (.inl (.inr (.inr g₀))) x' y' rfl h
    dsimp only [R_tgt]
    rw [show RL = A2RL C encT ctx.hw0 _ from congrArg (A2RL C encT ctx.hw0) hEqExt.symm]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨dynMultiRed_genHTSum (q := q) C encT ctx.hw0 ctx.win.1 ctx.win.2 ctx.law hPt2 hCapP hCapS la _ hPA0 hPA1,
        dynFsMultiRedR_ops (Pt := Pt) ℓ C encT ctx.hw0 qF la, hStat.2.2.1 la, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨dynMultiRedAuth_genHTSum (q := q) C encT ctx.hw0 ctx.win.1 ctx.win.2 ctx.law hPt2 hCapP hCapS la _ hPA0
          hPA1,
        dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT ctx.hw0 qF la, hStat.2.2.2.2.2.2.2.2 la, rfl⟩
  have hStr : ExtTs2Structural P.toRed := hEqExt ▸ extAdv2Structural_multiRed C encT qF la isAuth
  obtain ⟨hDynC, hZ1, hQG⟩ := adv2_static_costs ctx C encT isAuth la P hEqExt hStr
  have hWT : ∀ g, wP g ≤ 1 ∧ ∀ x, wtStagePrim (e.toQ ⟨g, x⟩) ≤ wP g ∧ wtStageGame (e.toQ ⟨g, x⟩) ≤ A2WG g := by
    rintro ((⟨_ | ⟨⟩ | symOp, ho⟩ | ⟨_, hs⟩ | _) | r)
    · exact nomatch ho
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, Nat.zero_le _⟩⟩
    · cases symOp
      all_goals exact ⟨le_rfl, fun _ => ⟨le_rfl, Nat.zero_le _⟩⟩
    · exact nomatch hs
    · exact ⟨Nat.zero_le 1, fun _ => ⟨Nat.zero_le _, le_rfl⟩⟩
    · refine ⟨le_rfl, fun x => ⟨?_, Nat.zero_le _⟩⟩
      rcases e.toQ ⟨.inr r, x⟩ with _ | _
      · exact le_rfl
      · exact Nat.zero_le _
  have hU : RedQueriesIn2 (fun g : K.padI.Tag => g.isLeft = true) RL := redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _
  let Q_zero : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_pre : PhaseQSpec := ⟨RL.handlePre.queries wP (fun _ => 0), 1, 512, xP_t / 1024⟩
  let Q_res : PhaseQSpec :=
    ⟨if qF = 0 then 0 else RL.resume.queries wP (fun _ => 0), 0, 512, if qF = 0 then 0 else xR_t / 1024⟩
  have hResEq : ∀ hne : qF ≠ 0,
      (⟨RL.resume.queries wP (fun _ => 0), 0, 512, xR_t / 1024⟩ : PhaseQSpec) = Q_res := fun hne => by
    simp only [Q_res, hne, ↓reduceIte]
  have hQTag := fun {Γ' t'} (cm : Comp (AtOps ℓ Pt C encT) K.padI Γ' t') =>
    comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := A2WG) (fun g => wTag_one_le_add g) cm
  have hMkC := fun {qP qG wE : ℕ} {p : RAMProgram numRegs} {f} {sn : RAMSnapshot numRegs} {bs} hP hE hG =>
    show Adv2QBound ℓ w Pt ⟨qP, qG, 512, wE⟩ p f sn bs from
      (splitQWithin_restrictAnsAt_iff_wCost3 w bPrim (sessSlotAnsCap ℓ) 512
        (evalRAMPhase w RAMMacros.none p f sn bs) qP wE qG).mpr ⟨hP, hE, hG⟩
  have hMkQ {Γ t} (cm : Comp (AtOps ℓ Pt C encT) _ Γ t) gB xB (hUc : QueriesIn _ cm)
      (hGq : cm.queries A2WG (fun _ => 0) ≤ gB) :
      W.QB cm xB (Adv2QBound ℓ w Pt ⟨cm.queries wP (fun _ => 0), gB, 512, xB / 1024⟩) :=
    fun hLe hOK => hMkC (W.wCost_tag hUc hOK wtStagePrim wP (fun g x => ((hWT g).2 x).1) le_rfl)
      (W.wCost_extra hUc hOK (wtStageExtra (G := SlotG Pt ℓ) w bPrim 512)
        (mul_1024_wtExtra_le_slotOtccaQC_XQ C encT ctx.hw0 ctx.win.1 (bPrim := bPrim) ctx.hbCap) hLe)
      (W.wCost_tag hUc hOK wtStageGame A2WG (fun g x => ((hWT g).2 x).2) hGq)
  have ⟨hxI, hxP, hxR⟩ : 2 ^ 20 ≤ fsOtherXMax ℓ 0 q ∧ xP_t ≤ coinXP_tight ℓ n_red q ∧ xR_t ≤ fsOtherXMax ℓ 0 q := by
    dsimp only [xP_t, xR_t, advXP_tight, advXR_tight, advCapPair, coinXP_tight, fsOtherXMax,
      sessQueryMaxFs, sessQueryMaxPub]
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨⟨hr_lo, hr_hi⟩, hQSum, hXSum, tI, tP, tR, tO, tC, tF, InvPre, InvPost, InvFin,
      ⟨htI, htP, htR, htO, htC, htF⟩, hFuelB, hExec⟩ :=
    W.exec_6phases (rIn0 := .unit) (HybStT ℓ Pt) (fun _ => trivial) L
      (2 ^ 20) xP_t xR_t Q_pre.qPrim (RL.resume.queries wP (fun _ => 0)) Q_pre.qTotal Q_res.qTotal
      (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_pre) (Adv2QBound ℓ w Pt Q_res)
      (hybInvPreds (w := w) (q := q) .unit) hU hDynC
      (((comp_queries_mono_tags (fun g => (hWT g).1) RL.handlePre).trans
        (comp_queries_one_le_cost RL.handlePre)).trans hDynC.2.1)
      (((comp_queries_mono_tags (fun g => (hWT g).1) RL.resume).trans
        (comp_queries_one_le_cost RL.resume)).trans hDynC.2.2.2.1)
      hxI hxP hxR hZ1 ((hQTag _).trans (Nat.add_le_add_left hQG.2.1 _))
      (fun hne => hResEq hne ▸ (hQTag _).trans (Nat.add_le_add_left hQG.2.2.2.1.le _))
      (layoutOK_of_extTs2Structural ctx.win.1 K _ _ (fun _ => show 1 ≤ 5 by decide) W.hqcR P.toRed hStr)
      hGen hOps
      (fun hUc hZ hOK =>
        hMkC (W.wCost_zero hUc hOK hZ _) (W.wCost_zero hUc hOK hZ _) (W.wCost_zero hUc hOK hZ _))
      (hMkQ L.cP 1 xP_t hU.handlePre hQG.2.1)
      (fun hne => hResEq hne ▸ hMkQ L.cR 0 xR_t hU.resume hQG.2.2.2.1.le)
      (adv2_active_steps ctx C encT isAuth la P hEqExt hStr hQG)
      (R_target := R_tgt) (hR_eq := hR_eq)
  exact
    { hr_lo := hr_lo
      hr_hi := hr_hi
      hProgBits := hStR.1
      hProgLen := hStR.2
      hQOutSem := sessAdv2Spec_hQOutSem_of_qGame_le
        (Q_init := Q_zero) (Q_pre := Q_pre) (Q_res := Q_res) (Q_post := Q_zero) (Q_cd := Q_zero) (Q_fin := Q_zero)
        htI htP htR htO htC htF (by simp [Q_zero, Q_pre, Q_res]) (fun x hx4 =>
          let ⟨hI, hPr, hPo, hCD, hPF, hFn⟩ := hExec x hx4
          let p13 {a b c : Prop} (h : a ∧ b ∧ c) : a ∧ c := ⟨h.1, h.2.2⟩
          ⟨p13 hI, fun f1 sn hinv gq hp hlen =>
            ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (fun
              | true :: _, _, hout => p13 hout
              | false :: _, _, hout | [], _, hout => hout) (hPr f1 sn hinv gq hp hlen).1,
             (hPr f1 sn hinv gq hp hlen).2.2⟩,
            fun f2 sn hinv gq hp hlen => p13 (hPo f2 sn hinv gq hp hlen),
            fun f1 sn hinv b => p13 (hCD f1 sn hinv b), hPF, fun sn hinv b => p13 (hFn sn hinv b)⟩)
      hPhases := ⟨tI, tP, tR, tO, tC, tF, Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero, InvPre, InvPost, InvFin,
        htI, htP, htR, htO, htC, htF, ts2_fuel_tot_multi (qep := qep) (q := q) hFuelB hDynC,
        by simpa only [Q_zero, Q_pre, Q_res, qF, Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hQSum,
        Nat.zero_le 4, Nat.le_succ 1, Nat.zero_le 2, Nat.zero_le 2, Nat.zero_le 4, Nat.zero_le 4,
        le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        by simpa only [Q_zero, Q_pre, Q_res, qF, Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hXSum, hExec⟩ }

end IrredAdv2Closed
end Adv2Closed

end Sec4

public section

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedZero m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedZero_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  coin2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hq32, hW⟩ C encT false hm

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedAuth m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  coin2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hq32, hW⟩ C encT true hm

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRed la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRed_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  adv2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hq32, hW⟩ C encT primImpl false la

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRedAuth la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  adv2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hq32, hW⟩ C encT primImpl true la

end

end Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage
