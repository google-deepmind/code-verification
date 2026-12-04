/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import hybBaseTy, hybOpMacro
public import Computational.Proofs.ReductionDsl.FsAtomicOps -- proof-setup: allow-public-import aeadKDecExpr, aeadKEncExpr, aeadRDecExpr, aeadREncExpr, chainGenExpr, eqFig8PubAdExpr, eqLpubExpr, eqPlainExpr, eqWireSaltCtExpr, eqWireSignalHdrExpr, exprWkTop1, idKeyLitExpr, lHeaderExpr, opPtEncPk, opPure, opSym, optBytesEqExpr, optPtEqExpr, pkLitExpr, saltOfSlotAdExpr, signalEncodeSerOnlyExpr
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import GenCanonC, WireQDom
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import ExprOps
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import GenOKC, ExtCodeC, compLen, compReq, compileComp
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn
public import Computational.Proofs.WordRAM.Compile.CompileCodec -- proof-setup: allow-public-import CodecCode
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import compilePhase, phaseProg
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, ValFitsW, gsupp, numRegs, wireEval, wireSpec
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InOK, InvN, LayoutOK
public import Computational.Proofs.WordRAM.Compile.Spec
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt -- proof-setup: allow-public-import GenOKCHT
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt
public import Computational.Proofs.WordRAM.Native.Layout -- proof-setup: allow-public-import layEnc
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc
public import Computational.Proofs.WordRAM.Native.SessLayPt -- proof-setup: allow-public-import ptBitsOf, sLayPt
public import Computational.Proofs.WordRAM.Native.SessQuerySer -- proof-setup: allow-public-import tyFlat
public import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core -- proof-setup: allow-public-import exactXSum
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import sessPubQPred
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.FsCodeDefs
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec -- proof-setup: allow-public-import fsRatchetQL, fsRatchetQLOfQ, fsRatchetRTSer
public import Computational.Proofs.WordRAM.Session.FsSim2Base
public import Computational.Proofs.WordRAM.Session.FsSim2Inst -- proof-setup: allow-public-import HSig0
public import Computational.Proofs.WordRAM.Session.FsSim2Ops -- proof-setup: allow-public-import Fs2LiftKit
public import Computational.Proofs.WordRAM.Session.FsSimBase
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase -- proof-setup: allow-public-import fsRatchetCCC, fsRatchetCCF, fsRatchetCCI, fsRatchetCCO, fsRatchetCCP, fsRatchetCCR
public import Computational.Proofs.WordRAM.Session.WireTransport -- proof-setup: allow-public-import WireIso
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Shared Slice `s2` Two-Stage Execution Engine & FsRatchet Helpers (`AutoSessBankedS2TwoStage`)

**Not trusted.** Deduplicates shared FsRatchet codec/op/layout helpers, the 6 `elimDyn` phase-wrapper
unwrappers (`wrap2_*`), and the 6 interface-agnostic banked-RAM two-stage phase execution closers
(`ts2_phase_{init,pre,res,post,cd,fin}`) across `BankedSessionSpecsS2TwoStage{Adv,Coin}Close`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size exprCostBoundUB exprWkTop1_size hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybOpMacro_size_le hybResumeC_cost_le lHeaderExpr_size multiQC multiQueryMacro_cost_le multiSC multiSampMacro_cost_le prgSC prgSampMacro_cost_le saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy hybOpMacro multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound compWkTop1 compilePureComp compilePureExpr compilePureTwoStageRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl TEmbed guardQ liftC liftC_cost_le_add liftE liftE_cost_le_add ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC WireQDom compQFit_of_queriesIn ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso wireQDom_bind_iff wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit desSerOKG_of_desSerOK phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW exprFitsW gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC exprOps_renameM tblPostOps_of_some)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK regC regSt regT regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le encode_vector_const_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_lct_layEnc sessCodIn sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer ptEncDomSer regQ_ge13 sEnc_eq_aEnc sessDomIn sessDomSer sessDomSer_bits_add sessDomTy sessDom_tyFlat sessOpFlat symOpDomSer tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (boolLeafSlack flatSer_bits_32_le sessDomSer_bits_32_le_pre)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (bind_caseSum_epi bind_ret_epi bind_ret_pro exactXSum)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q primCallWords_le_div primQWithin_restrictAnsAt_iff_wCost2 splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv2Spec SessCoin2Spec pubNatFit60 pubPairFit pubQueryFit sessAdv2Spec_hQOutSem_of_qGame_le sessAllPrimCap sessAllPrimCap_ge_1024 sessPhaseTimeMulti sessPhaseTimePrg2 sessPubAnsCap sessPubAnsCap_pos sessPubQPred sessPubQPred_encode_le sessQueryMaxFs sessQueryMaxPub sessQueryMaxSlot sessSendMaxPub sessSendMaxSlot sessSlotAnsCap sessSlotAnsCap_pos sessSlotQPred sessSlotQPred_encode_le shortAnsNonemptyAt_sessPrim_of_ge_1024 slotNatFit60 slotPairFit slotQueryFit)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage (s2TwoStage_bank_headroom)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynExpr_cost_le_of_noLIds elimDynRed2 instDynComp instDynComp_cost instDynExpr instDynExpr_cost instDynRed2 liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftFs qFree_elimDynExpr_eq ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedAuthR_ops dynFsMultiRedExt dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZero dynFsPrgRedZeroExt dynFsPrgRedZeroExt_inst_fs dynFsPrgRedZeroR_ops fsMultiRedAtomicExt fsMultiRedAuthAtomicExt fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt hybOpMacroExt multiMacroBundleExt prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp exactX_liftE_elimDynExpr_le exprExtra_elimDynExpr_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (bdd_fold_local compFitsW_inlR_iff compFitsW_renameM_iff cons_appendEnv cost_inlR env_get_succ env_get_zero exprExtra_renameM_eq gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp reSampC_renameM reSampR2_elimDynRed2 reSampR2_instDynRed2 unpadEC wireEval_consume_mk_append wireEval_consume_p_append wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_renameM_eq wireEval_wk1)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cost_liftC_elimDynComp_le emb_qFree_pure liftE_of_qFree maxLIdsC_eq_zero_of_noLIds maxLIdsE_eq_zero_of_noLIds pureOpEmbFs wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest2 fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap nativeRC2 prePCN resPCN slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC fsAdvSampCode fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsPreOpB fsPreOpB0 fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0 iterSum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5 liftC_renameM_cost liftE_renameM_cost loopFreeE noOpE ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsRatchetQLOfQ assocSumCode_length flatNSer fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none ofNSerI phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen singlePhaseCodecCode sumL6 sumR6 tserPrefixed tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R fsSampFn liftC_reSampC_cost slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch cBranches cDepth cDepth_compilePureComp_le_branches cDepth_inlR cDepth_liftC_le cDepth_reSampC cDepth_renameM compQFit_inlR_isLeft compReq_asm_le_cDepth compXB_le_dynX_of_fsOpB eBranches eBranches_pos eDepth eDepth_pos eDepth_renameM fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok fsRatchetRTSer_decR_eq fsRatchetRTSer_tS_ok fsTbl_postE_eDepth_le inOK_fsHB_of_le mem_gsupp_query_iff pubQueryFit_encode_le)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1 HybReach2 HybReachP HybSlotOK HybStT anyInTransitE_ok challengeBody_compXBSum coinSampleIdeal_ok coinSampleIdeal_sum corruptReceiverResumeBody_ok corruptSenderBody_ok deliverBody_ok findInTransitE_ok genUpToC_ok hybChDoneC_ok hybCompOK hybExprOK hybHandlePostC_ok hybHandlePreC_ok hybResumeC_ok hyb_reachOK2QYT injectBody_ok liftC_bind_hyb_ok liftC_callC_noOpE_ok liftC_caseOpt_hyb_ok liftC_ite_hyb_ok liftC_ret_hyb_ok liftC_ret_noOpE_hyb_ok liftE_caseOpt_hyb_ok liftE_compileOp_ok liftE_noOpE_hyb_ok mkHybMacroBundle multiInit_ok op_aeadDec_ok op_eqM_ok otSpecialDecC_ok otSpecialEncC_ok otSpecialEncC_sum prependNewSkippedBody_ok prgInit_ok prgQueryM prgQueryOps prgSampL prgSampOps slotQueryM slotQueryOps slotSampL slotSampOps slotSampleIdeal_ok slotSampleIdeal_sum transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit SlotAdBound WireSaltCtBound coinLiftKit fig8PubAdBound_mono fig8PubAdBound_of_enc_len liftC_noStbl_renameM pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit qFree_renameM slotLiftKit slotLiftKit_queryDec_ok slotLiftKit_queryEnc_ok valFitsW_bv256 wireSaltCtBound_mono)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR desSerOKG_cdN desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCoinPadA fsPubG_sigma_split fsSlotPadA padDomCodec padPairCodec redQueriesIn2_liftRestRed2_isLeft slotG_sigma_split slotOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV slotAdOfV_slotAdV slotOtccaWireBij wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (dynPrgRedAuth_genHTSum dynPrgRedZero_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (RedGenOK2HTSum dynMultiRedAuth_genHTSum dynMultiRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_flat)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchet2StageRC_eq fsRatchetCCC fsRatchetCCC_desOKT fsRatchetCCC_serNatOKPT fsRatchetCCF fsRatchetCCF_desOKT fsRatchetCCF_serNatOKPT fsRatchetCCI fsRatchetCCI_serNatOKPT fsRatchetCCO fsRatchetCCO_serNatOKPT fsRatchetCCP fsRatchetCCP_serNatOKPT fsRatchetCCR fsRatchetCCR_desOKT fsRatchetCCR_serNatOKPT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desSerOKG_handleN desSerOK_initN handlePCN initPCN)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assocSumVal inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE chainFromBody chainFromC challengeBody challsContainsBody challsContainsE corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody isCompromisedBody isCompromisedE isSomeE maxNatE mkHS multiRedAuthProg multiRedProg orE otSpecialDecC otSpecialEncC prependNewSkippedBody prgGenE prgRedAuthProg prgRedZeroProg recAd recCt recIdx recMatchesE recMsg receiveBody removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open CryptoGames.PRG.Costed (prgIface)
open CryptoGames.RFC7748 (x25519DecT x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase ramRunPhase restrictAnsAt stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicSymOp B BV256 Comp Env Expr GameCodec Iface OTCCATag Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag Var anyML atomicFsOps atomicSig bits coinOnlyBaseIface consumeFirstML fig8HdrT fig8PubAdOfV fig8PubAdT fig8PubAdV findML foldML fsaeadRatchetCodec get_liftRen iterM lctOfV lctT lctV liftRen lpubT mapML one_le_bits slotAdOfV slotAdT slotAdV slotOtccaTargetIface unifSamplers wireSaltCtOfV wireSaltCtT wireSaltCtV wireSignalHdrT)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage

/-! ## §1. Shared FsRatchet Codec, Layout, Op, & `nativeRC2` Helpers -/

theorem bitvec_encode_len {k : ℕ} (v : BitVec k) :
    (BitCodec.encode v).length = k :=
  List.length_ofFn

theorem bytes_bv8_encode_len : ∀ x : List (BitVec 8),
    (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: l => by
    have ih := bytes_bv8_encode_len l
    have ha : (BitCodec.encode a).length = 8 := bitvec_encode_len a
    change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
    rw [List.length_cons, List.length_append, ha, ih, List.length_cons]; omega

theorem plain_encode_len (ℓ : ℕ) (m : Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ :=
  (encode_vector_const_length 8 bitvec_encode_len ℓ m).trans (Nat.mul_comm ℓ 8)

theorem nat_encode_len_le_130 {k : ℕ} (hk : k < 2 ^ 64) :
    (BitCodec.encode k).length ≤ 130 := by
  have h1 := encode_nat_length_le k
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have : ReductionDsl.bits 0 = 1 := rfl; omega
  · have hlog : Nat.log 2 k < 64 := Nat.log_lt_of_lt_pow (by omega) hk
    have hb : ReductionDsl.bits k = Nat.log 2 k + 1 := rfl
    omega

theorem sk_list_encode_len_le : ∀ sk : List (ℕ × BitVec 256),
    (∀ p ∈ sk, p.1 < 2 ^ 64) →
    (BitCodec.encode sk).length ≤ 387 * sk.length + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | (idx, kv) :: sk, hsk => by
    have ih := sk_list_encode_len_le sk (fun p hp => hsk p (List.mem_cons_of_mem _ hp))
    have hidx : (BitCodec.encode idx).length ≤ 130 :=
      nat_encode_len_le_130 (hsk (idx, kv) List.mem_cons_self)
    have hkv := bitvec_encode_len kv
    change (true :: ((BitCodec.encode idx ++ BitCodec.encode kv) ++ BitCodec.encode sk)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append, hkv, List.length_cons]
    omega

theorem fsRatchetRTSer_encode_sigma_eq_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (w : ℕ) (π : List Bool) (gq : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) (hm : RatchetTagMatch gq r) :
    let respBits := (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r
    BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
      BitCodec.encode gq ++ respBits := by
  intro respBits
  rw [fsRatchetRTSer_decR_eq w π gq r hm, fsPubG_sigma_split]
  refine congrArg (BitCodec.encode gq ++ ·) ?_
  dsimp only [respBits]
  rcases hm with rfl | hm
  · rw [fsRatchetRTSer_bits_inl_none]
    rcases gq with (((((_ | _) | _) | _) | _) | _) <;> rfl
  · rcases gq with (((((q0 | q1) | q2) | q3) | q4) | q5)
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm0]
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm0]
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm1]
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm2]
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm3]
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm3]

theorem fsRatchetRTSer_bits_len_le_sessPubAnsCap_local {ℓ q : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (w : ℕ) (π : List Bool) (gq : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote)
    (hm : RatchetTagMatch gq r) (hsz : RatchetSizeOK ℓ (fsQ q) r) :
    ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r).length ≤ sessPubAnsCap ℓ q gq := by
  rcases hm with rfl | hm
  · rw [fsRatchetRTSer_bits_inl_none]
    simpa using sessPubAnsCap_pos ℓ q gq
  · rcases gq with (((((q0 | q1) | q2) | q3) | q4) | q5)
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm0]
      dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hsz
        change (true :: BitCodec.encode (lctOfV (idx, ((ser, tag), salt)))).length ≤ _
        rw [List.length_cons, ← sLay_lct_layEnc (tyFlat_noTbl lctT rfl) (idx, ((ser, tag), salt)),
          sLay_layEnc]
        change ((BitCodec.encode idx ++
          ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length + 1 ≤ _
        rw [List.length_append, List.length_append, List.length_append,
          bytes_bv8_encode_len ser, bitvec_encode_len tag, bitvec_encode_len salt]
        have := nat_encode_len_le_130 hsz.1
        have := hsz.2
        omega
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm0]
      dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hsz
        change (true :: BitCodec.encode (lctOfV (idx, ((ser, tag), salt)))).length ≤ _
        rw [List.length_cons, ← sLay_lct_layEnc (tyFlat_noTbl lctT rfl) (idx, ((ser, tag), salt)),
          sLay_layEnc]
        change ((BitCodec.encode idx ++
          ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length + 1 ≤ _
        rw [List.length_append, List.length_append, List.length_append,
          bytes_bv8_encode_len ser, bitvec_encode_len tag, bitvec_encode_len salt]
        have := nat_encode_len_le_130 hsz.1
        have := hsz.2
        omega
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm1]
      dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨ck, sIdx⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hsz
        change (true :: (BitCodec.encode ck ++ BitCodec.encode sIdx)).length ≤ _
        rw [List.length_cons, List.length_append, bitvec_encode_len ck]
        have := nat_encode_len_le_130 hsz
        omega
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm2]
      dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨⟨sCk, sIdx⟩, ⟨rCk, ⟨rIdx, sk⟩⟩⟩
      · change ([false] : List Bool).length ≤ _
        dsimp only [List.length_cons, List.length_nil]; omega
      · dsimp only [RatchetSizeOK] at hsz
        obtain ⟨hsIdx, hrIdx, hskL, hskP⟩ := hsz
        change (true :: ((BitCodec.encode sCk ++ BitCodec.encode sIdx) ++
          (BitCodec.encode rCk ++ (BitCodec.encode rIdx ++ BitCodec.encode sk)))).length ≤ _
        rw [List.length_cons, List.length_append, List.length_append, List.length_append,
          List.length_append, bitvec_encode_len sCk, bitvec_encode_len rCk]
        have := nat_encode_len_le_130 hsIdx
        have := nat_encode_len_le_130 hrIdx
        have hskE := sk_list_encode_len_le sk hskP
        have hmul := Nat.mul_le_mul_left 387 hskL
        omega
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm3]
      dsimp only [sessPubAnsCap]
      rcases o with _ | (_ | ⟨idx, om⟩)
      · change ([false] : List Bool).length ≤ _
        dsimp only [List.length_cons, List.length_nil]; omega
      · change ([true, false] : List Bool).length ≤ _
        dsimp only [List.length_cons, List.length_nil]; omega
      · dsimp only [RatchetSizeOK] at hsz
        have := nat_encode_len_le_130 hsz
        rcases om with _ | m
        · change (true :: (true :: (BitCodec.encode idx ++ [false]))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append]; simp only [List.length_singleton]; omega
        · change (true :: (true :: (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append, List.length_cons, plain_encode_len ℓ m]
          omega
    · obtain ⟨o, rfl⟩ := hm
      rw [fsRatchetRTSer_bits_arm3]
      dsimp only [sessPubAnsCap]
      rcases o with _ | (_ | ⟨idx, om⟩)
      · change ([false] : List Bool).length ≤ _
        dsimp only [List.length_cons, List.length_nil]; omega
      · change ([true, false] : List Bool).length ≤ _
        dsimp only [List.length_cons, List.length_nil]; omega
      · dsimp only [RatchetSizeOK] at hsz
        have := nat_encode_len_le_130 hsz
        rcases om with _ | m
        · change (true :: (true :: (BitCodec.encode idx ++ [false]))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append]; simp only [List.length_singleton]; omega
        · change (true :: (true :: (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append, List.length_cons, plain_encode_len ℓ m]
          omega



alias fsRatchetRTSer_encode_sigma_eq := fsRatchetRTSer_encode_sigma_eq_local
alias fsRatchetRTSer_bits_len_le_sessPubAnsCap := fsRatchetRTSer_bits_len_le_sessPubAnsCap_local

theorem fsRatchetDelta_four_lt_bankSz {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q ≤
      bankSz w := by
  have hbank := s2TwoStage_bank_headroom hWin hW
  clear hWin hW
  generalize bankSz w = B_sz at hbank ⊢
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hrat : 2 ^ 12 * (q + 3) ^ 2 * 25001 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    clear hbank hℓ hfsQ
    unfold ratchetCostBudgetN
    have hmfj : maxForwardJumps = 25000 := rfl
    rw [hmfj, show q + 2 + 1 = q + 3 by omega]
    exact Nat.mul_le_mul_left _ (by omega)
  have hrt : 65536 * (2 ^ 12 * (q + 3) ^ 2 * 25001) + 1024 * ((q + 3) * (n_red + 1)) ≤
      sessionRAMTimeMax ℓ qep q n_red := by
    clear hbank hℓ hfsQ
    unfold sessionRAMTimeMax
    have hC : 2 ^ 12 * (q + 3) ^ 2 * 25001 ≤
        ratchetCostBudgetN (q + 2) (qep + 1) + ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
        fsRatchetCostBudgetN (q + 2) (qep + 1) + spkHopBudgetN q qep ℓ + spkLeakRedUBudgetN q := by
      generalize ratchetCostBudgetN (q + 2) (qep + 1) = C0 at hrat ⊢
      generalize (q + 3) ^ 2 = Q2 at hrat ⊢
      omega
    generalize ratchetCostBudgetN (q + 2) (qep + 1) + ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
      fsRatchetCostBudgetN (q + 2) (qep + 1) + spkHopBudgetN q qep ℓ + spkLeakRedUBudgetN q = C_tot
      at hC ⊢
    have hC65 := Nat.mul_le_mul_left 65536 hC
    clear hrat hC
    unfold ramTime ramTimeK ramQueryIOK ramTime0
    rw [show q + 2 + 1 = q + 3 by omega]
    generalize (q + 3) * (n_red + 1) = QN
    generalize (q + 3) ^ 2 = Q2 at hC65 ⊢
    omega
  generalize sessionRAMTimeMax ℓ qep q n_red = T_sess at hbank hrt
  clear hrat
  refine Nat.le_of_lt (lt_of_le_of_lt ?_ hbank)
  have hDelta : fsRatchetDelta ℓ n_red q ≤
      2328 * n_red + 2162688 * ℓ + 2 ^ 38 * (q + 3) + 2 ^ 33 := by
    clear hbank hrt
    dsimp only [fsRatchetDelta, fsOtherTD, fsOtherXMax]
    generalize fsQ q = qF0 at hfsQ ⊢
    omega
  have hMul : (fsQ q + fsQ q + 1 + 2) * fsRatchetDelta ℓ n_red q ≤
      3 * (q + 3) * (2328 * n_red + 2162688 * ℓ + 2 ^ 38 * (q + 3) + 2 ^ 33) :=
    Nat.mul_le_mul (by omega) hDelta
  have hExp : 3 * (q + 3) * (2328 * n_red + 2162688 * ℓ + 2 ^ 38 * (q + 3) + 2 ^ 33) =
      6984 * ((q + 3) * n_red) + 6488064 * ((q + 3) * ℓ) + 3 * 2 ^ 38 * (q + 3) ^ 2 +
        3 * 2 ^ 33 * (q + 3) := by ring
  rw [hExp] at hMul
  have hql : (q + 3) * ℓ ≤ (q + 3) * 1000000 := Nat.mul_le_mul_left (q + 3) hℓ.le
  have hqn : (q + 3) * (n_red + 1) = (q + 3) * n_red + (q + 3) := Nat.mul_add_one (q + 3) n_red
  have hn3 : 3 * n_red ≤ (q + 3) * n_red := Nat.mul_le_mul_right n_red (by omega)
  have hsq : q + 3 ≤ (q + 3) ^ 2 := by clear * -; nlinarith
  have h9 : 9 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (show 3 ≤ q + 3 by omega) 2
  dsimp only [Hmax, fsHB, fsFB, sessQueryMaxSlot,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot, fsOtherTS]
  rw [hqn] at hrt
  generalize (fsQ q + fsQ q + 1 + 2) * fsRatchetDelta ℓ n_red q = MD at hMul ⊢
  generalize fsQ q = qF_val at hfsQ ⊢
  generalize (q + 3) * n_red = QN0 at hrt hMul hn3 ⊢
  generalize (q + 3) * ℓ = QL0 at hMul hql ⊢
  generalize (q + 3) ^ 2 = Q2 at hrt hMul hsq h9 ⊢
  clear hDelta hExp hqn
  linarith

theorem fsFB_add_dst_lt {ℓ n Δ qFuel B : ℕ}
    (hB : Hmax (fsHB ℓ n) Δ qFuel ≤ B) : fsFB ℓ n + fsDst < B := by
  have h1 : fsFB ℓ n + fsDst < fsHB ℓ n := by unfold fsHB fsDst; omega
  have h2 : fsHB ℓ n ≤ Hmax (fsHB ℓ n) Δ qFuel := Nat.le_add_right _ _
  omega

theorem valFitsW_of_layEnc_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true →
      ∀ v : t.denote,
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        Ty.NatLeavesFit w t v →
        ValFitsW w (aEnc ℓ Pt) t v
  | .base _, _, _, _, hfit, _ => by simpa [sLayPt, layEnc, ValFitsW] using hfit
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, hnat => hnat
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, h, hf, some a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h hf a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .prod t u, h, hf, (a, b), hfit, hnat => by
    obtain ⟨hft, hfu⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨valFitsW_of_layEnc_flat t h.1 hft a
        (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.1,
      valFitsW_of_layEnc_flat u h.2 hfu b
        (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.2⟩
  | .sum t _, h, hf, .inl a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .sum _ u, h, hf, .inr b, hfit, hnat =>
    valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .list _, _, hf, _, _, _ | .tbl _, _, hf, _, _, _ => Bool.noConfusion hf

theorem natLeavesFit_fsRatchetQLOfQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (FsPubG Pt ℓ).Domain)
    (h : natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t) :
    Ty.NatLeavesFit w (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact h

theorem fsRatchetQL_flat {ℓ : ℕ} {Pt : Type} :
    tyFlat (fsRatchetQL ℓ Pt) = true := by
  dsimp only [fsRatchetQL, sumL6, fig8PubAdT, fig8HdrT, lpubT, lctT, wireSaltCtT, PlainT, B,
    BV256, U32, U64, PtT, tyFlat]
  rfl

theorem flatDesConst_fsRatchetQL_le {ℓ : ℕ} {Pt : Type} :
    flatDesConst (fsRatchetQL ℓ Pt) ≤ 4096 := by
  dsimp only [fsRatchetQL, sumL6, fig8PubAdT, fig8HdrT, lpubT, lctT, wireSaltCtT, PlainT, B,
    BV256, U32, U64, PtT, flatDesConst]
  omega

theorem sessPubQPred_to_pubQIn {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) {gq : (FsPubG Pt ℓ).Domain} (hP : sessPubQPred ℓ n_red gq) :
    PubQIn Pt ℓ w n_red gq := by
  have hw64 : 64 ≤ w := hWin.1
  have hpow : 2 ^ 60 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hOptBase : ∀ (v0 : ℕ) (b : (atomicSig ℓ Pt).Base) (o : Option ((atomicSig ℓ Pt).den b)),
      Ty.NatLeavesFit v0 (.opt (.base b)) o := by
    intro _ _ o; cases o <;> trivial
  have hAd : ∀ (v0 : ℕ) (a : _),
      a.1.1 < 2 ^ v0 →
      Ty.NatLeavesFit v0 (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a) :=
    fun v0 a ha => ⟨⟨ha, hOptBase v0 _ _⟩, trivial, trivial, trivial, hOptBase v0 _ _⟩
  have hCt : ∀ (v0 : ℕ) (c : _),
      c.1 < 2 ^ v0 →
      Ty.NatLeavesFit v0 (lctT (ℓ := ℓ) (Pt := Pt)) (lctV (ℓ := ℓ) (Pt := Pt) c) :=
    fun _ _ hc => ⟨hc, ⟨trivial, trivial⟩, trivial⟩
  have h60 := hP.2.1
  refine ⟨hP.1, ?_, ?_⟩
  · rcases gq with (((((⟨a, _⟩ | ⟨a, _, _⟩) | _) | _) | ⟨a, c⟩) | ⟨a, c⟩)
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd 60 a h60, trivial⟩
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd 60 a h60, trivial, trivial⟩
    · trivial
    · trivial
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd 60 a h60.1, hCt 60 c h60.2⟩
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd 60 a h60.1, hCt 60 c h60.2⟩
  · rcases gq with (((((⟨a, _⟩ | ⟨a, _, _⟩) | _) | _) | ⟨a, c⟩) | ⟨a, c⟩)
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd w a (lt_of_lt_of_le h60 hpow), trivial⟩
    · dsimp only [pubNatFit60] at h60; exact ⟨hAd w a (lt_of_lt_of_le h60 hpow), trivial, trivial⟩
    · trivial
    · trivial
    · dsimp only [pubNatFit60] at h60
      exact ⟨hAd w a (lt_of_lt_of_le h60.1 hpow), hCt w c (lt_of_lt_of_le h60.2 hpow)⟩
    · dsimp only [pubNatFit60] at h60
      exact ⟨hAd w a (lt_of_lt_of_le h60.1 hpow), hCt w c (lt_of_lt_of_le h60.2 hpow)⟩

theorem fsPreOpB0_imp_fsPreOpB_local {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _
  · cases o₁ <;> first | rfl | exact h
  · trivial

theorem exprOps_pkLit_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    pk.bytes.toList_length]

theorem exprOps_idKeyLit_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    ik.publicKey.bytes.toList_length]

theorem exprOps_optBytesEq_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} (hp : P (.inl (.bytesEq 32 32)))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps P x) (hy : ExprOps P y) :
    ExprOps P (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨hp, trivial, trivial⟩⟩⟩

theorem exprOps_optPtEq_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

theorem exprOps_eqLpub_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq_local C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

theorem exprOps_eqFig8PubAd_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ fig8PubAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_optPtEq_local C encT _ _ trivial trivial,
    exprOps_eqLpub_local C encT _ _ trivial trivial⟩

theorem exprOps_eqWireSaltCt_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

theorem exprOps_chainGen_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256)
    (hck : ExprOps (fsPreOpB0 C encT) ck) :
    ExprOps (fsPreOpB0 C encT) (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, opPure, opSym, ExprOps]
  refine ⟨hck, ?_⟩
  repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_lHeader_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (ha : ExprOps (fsPreOpB0 C encT) aE) :
    ExprOps (fsPreOpB0 C encT) (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first | exact exprOps_pkLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_eqWireSignalHdr_local {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq_local C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

theorem exprOps_aeadKEnc_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first
    | exact exprOps_pkLit_local C encT _
    | exact exprOps_idKeyLit_local C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

theorem exprOps_aeadKDec_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ (exprOps_idKeyLit_local C encT _)
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
        (exprOps_eqWireSignalHdr_local C encT _ _ trivial (exprOps_lHeader_local C encT _ trivial))
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

theorem exprOps_aeadREnc_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2
        (exprOps_aeadKEnc_local C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

theorem exprOps_aeadRDec_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2
        (exprOps_aeadKDec_local C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

theorem exprOps_hybOpMacro_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
      (exprOps_chainGen_local C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
      (exprOps_aeadREnc_local C encT idOf)
  · exact exprOps_aeadRDec_local C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
      (exprOps_eqFig8PubAd_local C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
      (exprOps_eqWireSaltCt_local C encT _ _ trivial trivial)
  · trivial


theorem exprFitsW_isCompromisedE_local {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Γ : List (Ty (HSig0 Pt ℓ))}
    {st : Expr (HOps0 C ℓ encT idOf) Γ hsTy} {i : Expr (HOps0 C ℓ encT idOf) Γ .nat}
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (hst : exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) st) ρ)
    (hi : exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) i) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM)
        (isCompromisedE st i)) ρ := by
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
  have heq : compilePureExpr MB (isCompromisedE st i) =
      .letE (.pair (compilePureExpr MB st) (compilePureExpr MB i))
        (.caseOpt (.fst (.snd (.fst (.fst (.fst (.var .zero))))))
          (.bool false) (.lt (.var .zero) (.snd (.var (.succ .zero))))) := rfl
  rw [heq]
  dsimp only [exprFitsW]
  refine ⟨⟨hst, hi⟩, trivial, ?_⟩
  generalize ((Expr.fst (Expr.snd (Expr.fst (Expr.fst (Expr.fst (.var .zero)))))).eval _) = o
  cases o
  · exact trivial
  · exact ⟨trivial, trivial⟩

theorem exprFitsW_anyUncompInTransitE {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64)
    {Γ : List (Ty (HSig0 Pt ℓ))}
    {st : Expr (HOps0 C ℓ encT idOf) Γ hsTy}
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (hst : exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) st) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM)
        (anyUncompInTransitE qR st)) ρ := by
  refine ⟨hst, fits_of_lt_2pow64 hWin hqR, trivial, fun _ _ => ?_⟩
  exact exprFitsW_isCompromisedE_local idOf K sampL queryM
    (st := .var (.succ .zero)) (i := recIdx (.var .zero)) trivial trivial


theorem fsRatchetCCI_desOKT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (rIn : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt rIn = true) (hfl : tyFlat rIn = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → rIn.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) rIn v ∧
      66 * bs.length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4)
    (hc : BlockAt p o ((fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).des rIn o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).desLen rIn) hb
      (fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).tD rIn In := by
  have hc' : BlockAt p o (phaseDesCode w hw rIn (adm_noTbl rIn ha) o) := hc
  obtain ⟨hpro, hrest⟩ := blockAt_app hc' (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN := sLayPt_desFOKNT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt rIn ha hfl M p
    (o + 4) hb (· = regSt) (fun i hi => keep_fp_st_ok i (Or.inr hi))
    (fun _ => 2 ^ 20 - 4) In hIn hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  have hOut := desOKT_of_desFOKT (spec := spec) (T := 2 ^ 20) hpro hF0 rfl (by decide)
    (fun _ _ _ => by decide)
  simpa [fsRatchetCCI, singlePhaseCodecCode, phaseDesLen,
    show 3 + (1 + sLayPtDesLen w hw rIn (adm_noTbl rIn ha)) =
      4 + sLayPtDesLen w hw rIn (adm_noTbl rIn ha) by omega] using hOut

theorem fsRatchetCCP_desOKT_flat {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (fsaeadRatchetCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ t : (FsPubG Pt ℓ).Domain,
      vR = (fsaeadRatchetCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧
      ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
      66 * bs.length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤ fsOtherTD ℓ n - 108)
    (hc : BlockAt p o ((fsRatchetCCP ℓ Pt w hw n q).des (fsaeadRatchetCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsRatchetCCP ℓ Pt w hw n q).desLen (fsaeadRatchetCodec ℓ Pt).Q) hb
      (fsRatchetCCP ℓ Pt w hw n q).tD (fsaeadRatchetCodec ℓ Pt).Q In := by
  let tL := fsRatchetQL ℓ Pt
  let ha := fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt)
  let hnt := adm_noTbl tL ha
  let lD := sLayPtDesLen w hw tL hnt
  have hc' : BlockAt p o (phaseDesAssoc6Code w hw _ _ _ _ _ _ hnt o) := hc
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc' (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw tL hnt (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  let In0 : List Bool → tL.denote → Prop := fun bs vL =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tL hnt) vL ∧
    ValFitsW w (aEnc ℓ Pt) tL vL ∧
    66 * bs.length + flatDesConst tL + w + 16 ≤ fsOtherTD ℓ n - 108
  have hN := sLayPt_desFOKNT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt tL ha
    (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) M p (o + 4) hb (· = regSt)
    (fun i hi => keep_fp_st_ok i (Or.inr hi)) (fun _ => fsOtherTD ℓ n - 108) In0
    (fun _ _ h => h) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1)
    (by simp only [desPrologue, List.length_cons, List.length_nil]; omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2)
    (by simp only [desPrologue, List.length_cons, List.length_nil]; omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := In3)
    (by simp only [desPrologue, List.length_cons, List.length_nil]; omega) rfl hF2 ha3
    (fun _ _ h => h)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by simp only [desPrologue, List.length_cons, List.length_nil]; omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨t, rfl, hbs, hvf, hbd⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal (fsRatchetQLOfQ t))),
        ⟨assocSumVal (assocSumVal (fsRatchetQLOfQ t)),
          ⟨assocSumVal (fsRatchetQLOfQ t),
            ⟨fsRatchetQLOfQ t, ⟨hbs.trans (fsRatchetQL_layEnc t).symm, hvf, hbd⟩, rfl⟩, rfl⟩, rfl⟩,
        ?_⟩
      rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl)
  have hTge : 108 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hOut := desOKT_of_desFOKT (spec := spec) (T := fsOtherTD ℓ n) hpro hF4 rfl (by omega)
    (fun _ _ _ => by omega)
  have heqL : 3 + (1 + lD + 104) =
      (fsRatchetCCP ℓ Pt w hw n q).desLen (fsaeadRatchetCodec ℓ Pt).Q := by
    dsimp only [fsRatchetCCP, singlePhaseCodecCode, phaseDesAssoc6Len, phaseDesLen, lD, tL,
      fsRatchetQL]
    omega
  rwa [heqL] at hOut


theorem ite_pos_local {α : Sort _} {P : Prop} [h : Decidable P] (hp : P) (a b : α) :
    (if P then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

theorem ite_neg_local {α : Sort _} {P : Prop} [h : Decidable P] (hnp : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

/-- Bundle of `noLIdsC = true` and instantiated `cDepth ≤ 450` across all 6 phases of `R_ext`. -/

theorem nativeRC2_compilePhase_and_fuel {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁ xI₂ xP₂ xC₂ xR₂ xO₂ xF₂ : ℕ)
    (hxI : xI₁ ≤ xI₂) (hxP : xP₁ ≤ xP₂) (hxC : xC₁ ≤ xC₂)
    (hxR : xR₁ ≤ xR₂) (hxO : xO₁ ≤ xO₂) (hxF : xF₁ ≤ xF₂) :
    let rc₁ := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁
    let rc₂ := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₂ xP₂ xC₂ xR₂ xO₂ xF₂
    let R₁ := compileRed2B 35 w E EC RL rc₁
    let R₂ := compileRed2B 35 w E EC RL rc₂
    (compilePhase w E EC rc₁.init RL.init =
      phaseProg (initPCN ccI FB HB dst (compReq E EC RL.init) xI₁ (compLen E EC RL.init) rIn .unit)
        (compileComp w E EC RL.init [1] dst (1 + ccI.desLen rIn + 5)) ∧
     compilePhase w E EC rc₁.pre RL.handlePre =
      phaseProg (prePCN ccP FB dst (compReq E EC RL.handlePre) xP₁ (compLen E EC RL.handlePre)
          (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R .unit)
        (compileComp w E EC RL.handlePre [0, 1] dst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) ∧
     compilePhase w E EC rc₁.cd RL.chDone =
      phaseProg (cdPCN ccC FB dst (compReq E EC RL.chDone) xC₁ (compLen E EC RL.chDone) .bool .unit)
        (compileComp w E EC RL.chDone [0, 1] dst (ccC.desLen .bool + 5)) ∧
     compilePhase w E EC rc₁.res RL.resume =
      phaseProg (resPCN ccR FB dst (compReq E EC RL.resume) xR₁ (compLen E EC RL.resume)
          .unit (fsaeadRatchetCodec ℓ Pt).R)
        (compileComp w E EC RL.resume [0, 1, 2] dst (ccR.desLen .unit + 11)) ∧
     compilePhase w E EC rc₁.post RL.handlePost =
      phaseProg (handlePCN ccO FB dst (compReq E EC RL.handlePost) xO₁ (compLen E EC RL.handlePost)
          (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R)
        (compileComp w E EC RL.handlePost [0, 1] dst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) ∧
     compilePhase w E EC rc₁.fin RL.finish =
      phaseProg (fin2PCN ccF FB dst (compReq E EC RL.finish) xF₁ (compLen E EC RL.finish)
          .bool .unit .bool)
        (compileComp w E EC RL.finish [0, 1, 2] dst (ccF.desLen (.prod .bool .unit) + 11))) ∧
    (R₁.tInit ≤ R₂.tInit ∧
     (∀ gq : (FsPubG Pt ℓ).Domain, R₁.tPre ≤ stepFuel w R₂.tPre R₂.tPreK (gameOf (FsPubG Pt ℓ)) gq) ∧
     R₁.tRes ≤ R₂.tRes ∧
     (∀ gq : (FsPubG Pt ℓ).Domain, R₁.tPost ≤ stepFuel w R₂.tPost R₂.tPostK (gameOf (FsPubG Pt ℓ)) gq) ∧
     R₁.tCD ≤ R₂.tCD ∧
     R₁.tFin ≤ R₂.tFin) ∧
    (R₁.tInit ≤ ccI.tD + 35 * RL.init.cost + xI₁ + ccI.tS + 64 ∧
     R₁.tPre ≤ ccP.tD + 35 * RL.handlePre.cost + xP₁ + ccP.tS + 64 ∧
     R₁.tCD ≤ ccC.tD + 35 * RL.chDone.cost + xC₁ + ccC.tS + 64 ∧
     R₁.tRes ≤ ccR.tD + 35 * RL.resume.cost + xR₁ + ccR.tS + 64 ∧
     R₁.tPost ≤ ccO.tD + 35 * RL.handlePost.cost + xO₁ + ccO.tS + 64 ∧
     R₁.tFin ≤ ccF.tD + 35 * RL.finish.cost + xF₁ + ccF.tS + 64) := by
  intro rc₁ rc₂ R₁ R₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [compilePhase, rc₁, nativeRC2, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.init [1] dst) ?_)
    simp [ccI.des_length, stStoreCode]; omega
  · dsimp only [compilePhase, rc₁, nativeRC2, prePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePre [0, 1] dst) ?_)
    simp [ccP.des_length, stStoreCode]
  · dsimp only [compilePhase, rc₁, nativeRC2, cdPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.chDone [0, 1] dst) ?_)
    simp [ccC.des_length, stStoreCode]
  · dsimp only [compilePhase, rc₁, nativeRC2, resPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.resume [0, 1, 2] dst) ?_)
    simp [ccR.des_length]; rfl
  · dsimp only [compilePhase, rc₁, nativeRC2, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePost [0, 1] dst) ?_)
    simp [ccO.des_length, stStoreCode]
  · dsimp only [compilePhase, rc₁, nativeRC2, fin2PCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.finish [0, 1, 2] dst) ?_)
    simp [ccF.des_length]; rfl
  · dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, initPCN]
    omega
  · intro gq
    dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, prePCN, stepFuel]
    omega
  · dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, resPCN]
    omega
  · intro gq
    dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, handlePCN, stepFuel]
    omega
  · dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, cdPCN]
    omega
  · dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, fin2PCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, initPCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, prePCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, cdPCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, resPCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, handlePCN]
    omega
  · dsimp only [R₁, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
      Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, nativeRC2, fin2PCN]
    omega

theorem nativeRC2_compilePhase_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init RL.init =
      phaseProg (initPCN ccI FB HB dst (compReq E EC RL.init) xI (compLen E EC RL.init) rIn .unit)
        (compileComp w E EC RL.init [1] dst (1 + ccI.desLen rIn + 5)) := by
  dsimp only [compilePhase, nativeRC2, initPCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.init [1] dst) ?_)
  simp [ccI.des_length, stStoreCode]; omega

theorem nativeRC2_compilePhase_pre {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre RL.handlePre =
      phaseProg (prePCN ccP FB dst (compReq E EC RL.handlePre) xP (compLen E EC RL.handlePre)
          (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R .unit)
        (compileComp w E EC RL.handlePre [0, 1] dst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) := by
  dsimp only [compilePhase, nativeRC2, prePCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePre [0, 1] dst) ?_)
  simp [ccP.des_length, stStoreCode]

theorem nativeRC2_compilePhase_cd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd RL.chDone =
      phaseProg (cdPCN ccC FB dst (compReq E EC RL.chDone) xC (compLen E EC RL.chDone) .bool .unit)
        (compileComp w E EC RL.chDone [0, 1] dst (ccC.desLen .bool + 5)) := by
  dsimp only [compilePhase, nativeRC2, cdPCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.chDone [0, 1] dst) ?_)
  simp [ccC.des_length, stStoreCode]

theorem nativeRC2_compilePhase_res {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res RL.resume =
      phaseProg (resPCN ccR FB dst (compReq E EC RL.resume) xR (compLen E EC RL.resume)
          .unit (fsaeadRatchetCodec ℓ Pt).R)
        (compileComp w E EC RL.resume [0, 1, 2] dst (ccR.desLen .unit + 11)) := by
  dsimp only [compilePhase, nativeRC2, resPCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.resume [0, 1, 2] dst) ?_)
  simp [ccR.des_length]; rfl

theorem nativeRC2_compilePhase_post {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post RL.handlePost =
      phaseProg (handlePCN ccO FB dst (compReq E EC RL.handlePost) xO (compLen E EC RL.handlePost)
          (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R)
        (compileComp w E EC RL.handlePost [0, 1] dst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) := by
  dsimp only [compilePhase, nativeRC2, handlePCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePost [0, 1] dst) ?_)
  simp [ccO.des_length, stStoreCode]

theorem nativeRC2_compilePhase_fin {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin RL.finish =
      phaseProg (fin2PCN ccF FB dst (compReq E EC RL.finish) xF (compLen E EC RL.finish)
          .bool .unit .bool)
        (compileComp w E EC RL.finish [0, 1, 2] dst (ccF.desLen (.prod .bool .unit) + 11)) := by
  dsimp only [compilePhase, nativeRC2, fin2PCN]
  refine congrArg (phaseProg _) (congrArg (compileComp w E EC RL.finish [0, 1, 2] dst) ?_)
  simp [ccF.des_length]; rfl

theorem guardQ_queries_zero {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀}
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T')
    (wQ : I'.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : c.queries wQ (fun _ => 0) = 0) :
    (guardQ tbl e c).queries wQ (fun _ => 0) = 0 := by
  dsimp only [guardQ]
  split_ifs
  · rfl
  · exact hc


theorem adv2_hmax_bounds {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    let qF := fsQ q
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    B_rc2 ≤ bankSz w ∧
    Fits w B_rc2 ∧
    Fits w (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16) ∧
    Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by
  intro qF Δ B_rc2
  have hBank : B_rc2 ≤ bankSz w := fsRatchetDelta_four_lt_bankSz hWin hℓ hW
  have hWH : Fits w B_rc2 :=
    fits_mono (fits_hmax_fsRatchetDelta hWin hℓ hW (le_rfl : fsOtherTS ℓ q ≤ fsOtherTS ℓ q))
      (Nat.add_le_add_right
        (Nat.add_le_add_left
          (Nat.mul_le_mul_right Δ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_succ (qF + qF + 1)))))
          (fsHB ℓ n_red))
        (fsOtherTS ℓ q))
  have hB_16 : Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by
    dsimp only [B_rc2, fsOtherTS]; omega
  exact ⟨hBank, hWH, fits_mono hWH hB_16, hB_16⟩


theorem compileRed2B_nativeRC2_eq_mk {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (w : ℕ)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (RL : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode S)
    (FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁ xI₂ xP₂ xC₂ xR₂ xO₂ xF₂ : ℕ) :
    let R₁ := compileRed2B 35 w E EC RL
      (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁)
    let R₂ := compileRed2B 35 w E EC RL
      (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₂ xP₂ xC₂ xR₂ xO₂ xF₂)
    R₁ =
      { r := numRegs,
        initP := R₂.initP,
        handlePreP := R₂.handlePreP,
        chDoneP := R₂.chDoneP,
        resumeP := R₂.resumeP,
        handlePostP := R₂.handlePostP,
        finishP := R₂.finishP,
        tInit := R₁.tInit, tPre := R₁.tPre, tCD := R₁.tCD,
        tRes := R₁.tRes, tPost := R₁.tPost, tFin := R₁.tFin,
        tPreK := R₁.tPreK, tPostK := R₁.tPostK } :=
  rfl


/-- Universal `1024`-divisor bound on `wtStageExtra w bPrim 512` against `slotOtccaQC.XQ`. -/
theorem mul_1024_wtExtra_le_slotOtccaQC_XQ {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    ∀ (g : I_slot.Tag), g.isLeft = true → ∀ (x : (I_slot.dom g).denote),
      1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ g x) ≤
        (slotOtccaQC ℓ Pt C encT w hw0 n_red).XQ g x := by
  intro hI I_slot B g hU x
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT o).isSome = true } :=
        ⟨.inr (.inl .ptEncPk), ho⟩
      let gTag : I_slot.Tag := .inl (.inl o')
      let pq : (sessPrimSpec ℓ Pt).Domain := ⟨.ptEnc, x⟩
      have htoQ : B.toQ gTag x = .inl pq := rfl
      change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ gTag x) ≤ _
      rw [htoQ]
      dsimp only [wtStageExtra]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x =
            BitCodec.encode (B.toQ gTag x) :=
          sessDomSer_bits_add (SlotG Pt ℓ) w regQ_ge13 .ptEnc rfl x
        have hlen_gt : (BitCodec.encode pq).length ≤ (BitCodec.encode (B.toQ gTag x)).length := by
          rw [htoQ]; exact Nat.le_succ _
        have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [false] .ptEnc rfl x
        rw [hbits] at hser
        have hbP : bPrim pq ≤ fsPrimAnsCap ℓ n_red .ptEnc := hbCap .ptEnc x rfl
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        dsimp only [slotOtccaQC, fsCovPrimCode]
        rw [hbits]
        omega
    · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT o).isSome = true } :=
        ⟨.inr (.inr symOp), ho⟩
      let gTag : I_slot.Tag := .inl (.inl o')
      let x₀ := sessDomIn ℓ Pt (.sym symOp) x
      let pq : (sessPrimSpec ℓ Pt).Domain := ⟨.sym symOp, x₀⟩
      have htoQ : B.toQ gTag x = .inl pq := by cases symOp <;> rfl
      change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ gTag x) ≤ _
      rw [htoQ]
      dsimp only [wtStageExtra]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).bits x =
            BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain) :=
          sessDomSer_bits_add (SlotG Pt ℓ) w regQ_ge13 (.sym symOp) rfl x
        have hlen_gt : (BitCodec.encode pq).length ≤
            (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain)).length :=
          Nat.le_succ _
        have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [false] (.sym symOp) rfl x
        rw [hbits] at hser
        have hbP : bPrim pq ≤ fsPrimAnsCap ℓ n_red (.sym symOp) := hbCap (.sym symOp) x₀ rfl
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        dsimp only [slotOtccaQC, fsCovPrimCode]
        rw [hbits]
        omega
  · exact nomatch hs
  · change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (.inr _) ≤ _
    dsimp only [wtStageExtra]
    exact Nat.zero_le _
  · exact Bool.noConfusion hU

/-- Universal `1024`-divisor bound on `primCallWords w bPrim pq - 512` against `fsCoinQC.XQ`. -/
theorem mul_1024_wtExtra_le_fsCoinQC_XQ {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    ∀ (g : I_coin.Tag), g.isLeft = true → ∀ (x : (I_coin.dom g).denote),
      1024 * (primCallWords w bPrim (B.toQ g x) - 512) ≤
        (fsCoinQC ℓ Pt C encT w hw0 n_red).XQ g x := by
  intro I_coin B g hU x
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
        ⟨.inr (.inl .ptEncPk), ho⟩
      let gTag : I_coin.Tag := .inl (.inl o')
      let pq := B.toQ gTag x
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · change 1024 * (primCallWords w bPrim pq - 512) ≤ _
        rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .ptEnc rfl).bits x =
            BitCodec.encode pq :=
          Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x
        have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [] .ptEnc rfl x
        rw [hbits] at hser
        have hbP : bPrim pq ≤ fsPrimAnsCap ℓ n_red .ptEnc := hbCap .ptEnc x rfl
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        dsimp only [fsCoinQC, fsCovPrimCode]
        rw [hbits]
        change 1024 * (primCallWords w bPrim pq - 512) ≤ _
        omega
    · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
        ⟨.inr (.inr symOp), ho⟩
      let gTag : I_coin.Tag := .inl (.inl o')
      let pq := B.toQ gTag x
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · change 1024 * (primCallWords w bPrim pq - 512) ≤ _
        rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] (.sym symOp) rfl).bits x =
            BitCodec.encode pq :=
          Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x
        have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [] (.sym symOp) rfl x
        rw [hbits] at hser
        have hbP : bPrim pq ≤ fsPrimAnsCap ℓ n_red (.sym symOp) := hbCap (.sym symOp) _ rfl
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        dsimp only [fsCoinQC, fsCovPrimCode]
        rw [hbits]
        change 1024 * (primCallWords w bPrim pq - 512) ≤ _
        omega
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU


/-! ## §2. Generic `elimDyn` Phase-Wrapper Unwrappers (`wrap2_*`) -/

/-- Unwrap `init`-style `elimDyn` wrapper (`2` prologues + `1` epilogue):
`.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))`. -/
theorem wrap2_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {inTy stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (inTy :: IdsT ℓ Pt :: [dynInTy (ℓ := ℓ) (Pt := Pt) inTy])
      (.prod .unit stTy))
    (idA idB : IdentityKey) (vIn : inTy.denote)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvIn : ValFitsW w (aEnc ℓ Pt) inTy vIn)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons vIn (.cons (idA, idB) (.cons ((idA, idB), vIn) .nil)))) :
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) inTy
    let ρ₀ : Env [rIn] := .cons ((idA, idB), vIn) .nil
    let ρd : Env (inTy :: IdsT ℓ Pt :: [rIn]) := Env.cons vIn (.cons (idA, idB) ρ₀)
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [rIn] (.prod .unit (.prod stTy (IdsT ℓ Pt))) :=
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd ∧
    ∀ z ∈ gsupp I A (wireEval wrapped ρ₀),
      ∃ v ∈ gsupp I A (wireEval core ρd), z = (v.1, (v.2, (idA, idB))) := by
  intro rIn ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvIds, hvIn⟩, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) ρd := ⟨hvIn, hEnv1⟩
  let k2 := Comp.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))
  let k1 := Comp.bind (.ret (.snd .v1)) k2
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    core (.pair (.fst .v0) (.pair (.snd .v0) .v2)) ρd hEnv2 hCoreFits
    (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v1) k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v0) k1 ρ₀ hEnv0 trivial rfl
  refine ⟨hPro1.1 (hPro2.1 hEpi.1),
    hPro1.2.2.trans (hPro2.2.2.trans hEpi.2.2), fun z hz => ?_⟩
  rw [hPro1.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret (.snd .v1)) k2) (.cons (idA, idB) ρ₀)) at hz
  rw [hPro2.2.1] at hz
  change z ∈ gsupp I A (wireEval k2 ρd) at hz
  exact hEpi.2.1 z hz

/-- Unwrap `handlePre`-style `elimDyn` wrapper (`3` prologues + `caseSum` epilogue). -/
theorem wrap2_handlePre {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I
      (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q])
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R stTy) (.prod .unit (.prod .unit stTy))))
    (idA idB : IdentityKey) (s : stTy.denote) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hvQ : ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q qv)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons s (.cons qv (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons qv .nil)))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    let ρd : Env (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [σ, (fsaeadRatchetCodec ℓ Pt).Q]) :=
      Env.cons s (.cons qv (.cons (idA, idB) ρ₀))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, (fsaeadRatchetCodec ℓ Pt).Q]
        (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R σ) (.prod .unit (.prod .unit σ))) :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind core (.caseSum (.var .zero)
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd ∧
    (∀ r sd', .inl (r, sd') ∈ gsupp I A (wireEval wrapped ρ₀) →
      ∃ s', sd' = (s', (idA, idB)) ∧ .inl (r, s') ∈ gsupp I A (wireEval core ρd)) ∧
    (∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I A (wireEval wrapped ρ₀) →
      ∃ s', sd' = (s', (idA, idB)) ∧ .inr (c, pv, s') ∈ gsupp I A (wireEval core ρd)) := by
  intro σ ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvS, hvIds⟩, hvQ, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := (fsaeadRatchetCodec ℓ Pt).Q) qv (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) := ⟨hvQ, hEnv1⟩
  have hEnv3 : EnvFitsW w (aEnc ℓ Pt) ρd := ⟨hvS, hEnv2⟩
  let k3 := Comp.bind core (.caseSum (.var .zero)
    (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
    (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))
  let k2 := Comp.bind (.ret (.fst .v2)) k3
  let k1 := Comp.bind (.ret .v2) k2
  have hEpi := bind_caseSum_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    core (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4)))
    (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))
    ρd hEnv3 hCoreFits
    (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => ⟨trivial, trivial, trivial, trivial⟩)
    (fun _ => rfl) (fun _ => rfl)
  have hPro3 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v2) k3 (.cons (t := (fsaeadRatchetCodec ℓ Pt).Q) qv (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) hEnv2 trivial rfl
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v2 k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v0) k1 ρ₀ hEnv0 trivial rfl
  refine ⟨hPro1.1 (hPro2.1 (hPro3.1 hEpi.1)),
    hPro1.2.2.trans (hPro2.2.2.trans (hPro3.2.2.trans hEpi.2.2)), ?_, ?_⟩
  · intro r sd' hz
    rw [hPro1.2.1] at hz
    change .inl (r, sd') ∈ gsupp I A (wireEval (Comp.bind (.ret .v2) k2) (.cons (idA, idB) ρ₀)) at hz
    rw [hPro2.2.1] at hz
    change .inl (r, sd') ∈ gsupp I A (wireEval (Comp.bind (.ret (.fst .v2)) k3) (.cons qv (.cons (idA, idB) ρ₀))) at hz
    rw [hPro3.2.1] at hz
    change .inl (r, sd') ∈ gsupp I A (wireEval k3 ρd) at hz
    rcases hEpi.2.1 _ hz with ⟨⟨r0, s'⟩, hv, heq⟩ | ⟨_, _, heq⟩
    · dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v4, ρd] at heq
      have hp := Sum.inl.inj heq
      have hr : r = r0 := congrArg Prod.fst hp
      have hsd : sd' = (s', (idA, idB)) := congrArg Prod.snd hp
      subst hr hsd; exact ⟨s', rfl, hv⟩
    · exact nomatch heq
  · intro c pv sd' hz
    rw [hPro1.2.1] at hz
    change .inr (c, pv, sd') ∈ gsupp I A (wireEval (Comp.bind (.ret .v2) k2) (.cons (idA, idB) ρ₀)) at hz
    rw [hPro2.2.1] at hz
    change .inr (c, pv, sd') ∈ gsupp I A (wireEval (Comp.bind (.ret (.fst .v2)) k3) (.cons qv (.cons (idA, idB) ρ₀))) at hz
    rw [hPro3.2.1] at hz
    change .inr (c, pv, sd') ∈ gsupp I A (wireEval k3 ρd) at hz
    rcases hEpi.2.1 _ hz with ⟨_, _, heq⟩ | ⟨⟨c0, pv0, s'⟩, hv, heq⟩
    · exact nomatch heq
    · dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v4, ρd] at heq
      have hp := Sum.inr.inj heq
      have hc : c = c0 := congrArg Prod.fst hp
      have hr := congrArg Prod.snd hp
      have hpv : pv = pv0 := congrArg Prod.fst hr
      have hsd : sd' = (s', (idA, idB)) := congrArg Prod.snd hr
      subst hc hpv hsd; exact ⟨s', rfl, hv⟩

/-- Unwrap `resume`-style `elimDyn` wrapper (`4` prologues + `1` epilogue). -/
theorem wrap2_resume {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I
      (stTy :: .unit :: .unit :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .unit, .unit])
      (.prod (fsaeadRatchetCodec ℓ Pt).R stTy))
    (idA idB : IdentityKey) (s : stTy.denote) (pv : Unit)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons s (.cons pv (.cons () (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons pv (.cons () .nil)))))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, .unit, .unit] := .cons (s, (idA, idB)) (.cons pv (.cons () .nil))
    let ρd : Env (stTy :: .unit :: .unit :: IdsT ℓ Pt :: [σ, .unit, .unit]) :=
      Env.cons s (.cons pv (.cons () (.cons (idA, idB) ρ₀)))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R σ) :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))))))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd ∧
    ∀ z ∈ gsupp I A (wireEval wrapped ρ₀),
      ∃ v ∈ gsupp I A (wireEval core ρd), z = (v.1, (v.2, (idA, idB))) := by
  intro σ ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvS, hvIds⟩, trivial, trivial, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) := ⟨trivial, hEnv1⟩
  have hEnv3 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .unit) pv (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀))) := ⟨trivial, hEnv2⟩
  have hEnv4 : EnvFitsW w (aEnc ℓ Pt) ρd := ⟨hvS, hEnv3⟩
  let k4 := Comp.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))
  let k3 := Comp.bind (.ret (.fst .v3)) k4
  let k2 := Comp.bind (.ret .v3) k3
  let k1 := Comp.bind (.ret .v3) k2
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    core (.pair (.fst .v0) (.pair (.snd .v0) .v4)) ρd hEnv4 hCoreFits
    (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hPro4 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v3) k4 (.cons (t := .unit) pv (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀))) hEnv3 trivial rfl
  have hPro3 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v3 k3 (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) hEnv2 trivial rfl
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v3 k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v0) k1 ρ₀ hEnv0 trivial rfl
  refine ⟨hPro1.1 (hPro2.1 (hPro3.1 (hPro4.1 hEpi.1))),
    hPro1.2.2.trans (hPro2.2.2.trans (hPro3.2.2.trans (hPro4.2.2.trans hEpi.2.2))), fun z hz => ?_⟩
  rw [hPro1.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret .v3) k2) (.cons (idA, idB) ρ₀)) at hz
  rw [hPro2.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret .v3) k3) (.cons () (.cons (idA, idB) ρ₀))) at hz
  rw [hPro3.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret (.fst .v3)) k4) (.cons pv (.cons () (.cons (idA, idB) ρ₀)))) at hz
  rw [hPro4.2.1] at hz
  change z ∈ gsupp I A (wireEval k4 ρd) at hz
  exact hEpi.2.1 z hz

/-- Unwrap `handlePost`-style `elimDyn` wrapper (`3` prologues + `1` epilogue). -/
theorem wrap2_handlePost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I
      (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q])
      (.prod (fsaeadRatchetCodec ℓ Pt).R stTy))
    (idA idB : IdentityKey) (s : stTy.denote) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hvQ : ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q qv)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons s (.cons qv (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons qv .nil)))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    let ρd : Env (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [σ, (fsaeadRatchetCodec ℓ Pt).Q]) :=
      Env.cons s (.cons qv (.cons (idA, idB) ρ₀))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, (fsaeadRatchetCodec ℓ Pt).Q]
        (.prod (fsaeadRatchetCodec ℓ Pt).R σ) :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd ∧
    ∀ z ∈ gsupp I A (wireEval wrapped ρ₀),
      ∃ v ∈ gsupp I A (wireEval core ρd), z = (v.1, (v.2, (idA, idB))) := by
  intro σ ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvS, hvIds⟩, hvQ, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := (fsaeadRatchetCodec ℓ Pt).Q) qv (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) := ⟨hvQ, hEnv1⟩
  have hEnv3 : EnvFitsW w (aEnc ℓ Pt) ρd := ⟨hvS, hEnv2⟩
  let k3 := Comp.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))
  let k2 := Comp.bind (.ret (.fst .v2)) k3
  let k1 := Comp.bind (.ret .v2) k2
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    core (.pair (.fst .v0) (.pair (.snd .v0) .v3)) ρd hEnv3 hCoreFits
    (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hPro3 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v2) k3 (.cons (t := (fsaeadRatchetCodec ℓ Pt).Q) qv (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) hEnv2 trivial rfl
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v2 k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v0) k1 ρ₀ hEnv0 trivial rfl
  refine ⟨hPro1.1 (hPro2.1 (hPro3.1 hEpi.1)),
    hPro1.2.2.trans (hPro2.2.2.trans (hPro3.2.2.trans hEpi.2.2)), fun z hz => ?_⟩
  rw [hPro1.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret .v2) k2) (.cons (idA, idB) ρ₀)) at hz
  rw [hPro2.2.1] at hz
  change z ∈ gsupp I A (wireEval (Comp.bind (.ret (.fst .v2)) k3) (.cons qv (.cons (idA, idB) ρ₀))) at hz
  rw [hPro3.2.1] at hz
  change z ∈ gsupp I A (wireEval k3 ρd) at hz
  exact hEpi.2.1 z hz

/-- Unwrap `chDone`-style `elimDyn` wrapper (`3` prologues, no epilogue). -/
theorem wrap2_chDone {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I
      (stTy :: .bool :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .bool]) .unit)
    (idA idB : IdentityKey) (s : stTy.denote) (b : Bool)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons s (.cons b (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons b .nil)))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
    let ρd : Env (stTy :: .bool :: IdsT ℓ Pt :: [σ, .bool]) := Env.cons s (.cons b (.cons (idA, idB) ρ₀))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, .bool] .unit :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) core))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd := by
  intro σ ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvS, hvIds⟩, trivial, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .bool) b (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) := ⟨trivial, hEnv1⟩
  let k2 := Comp.bind (.ret (.fst .v2)) core
  let k1 := Comp.bind (.ret .v2) k2
  have hPro3 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v2) core (.cons (t := .bool) b (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) hEnv2 trivial rfl
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v2 k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v0) k1 ρ₀ hEnv0 trivial rfl
  exact ⟨hPro1.1 (hPro2.1 (hPro3.1 hCoreFits)),
    hPro1.2.2.trans (hPro2.2.2.trans hPro3.2.2)⟩

/-- Unwrap `finish`-style `elimDyn` wrapper (`4` prologues, no epilogue). -/
theorem wrap2_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I}
    {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I
      (stTy :: .bool :: .unit :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .bool, .unit]) .bool)
    (idA idB : IdentityKey) (s : stTy.denote) (b : Bool)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
      (Env.cons s (.cons b (.cons () (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons b (.cons () .nil)))))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    let ρd : Env (stTy :: .bool :: .unit :: IdsT ℓ Pt :: [σ, .bool, .unit]) :=
      Env.cons s (.cons b (.cons () (.cons (idA, idB) ρ₀)))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, .bool, .unit] .bool :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) core)))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd := by
  intro σ ρ₀ ρd wrapped
  have hEnv0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvS, hvIds⟩, trivial, trivial, trivial⟩
  have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hEnv0⟩
  have hEnv2 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) := ⟨trivial, hEnv1⟩
  have hEnv3 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .bool) b (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀))) := ⟨trivial, hEnv2⟩
  let k3 := Comp.bind (.ret (.fst .v3)) core
  let k2 := Comp.bind (.ret .v3) k3
  let k1 := Comp.bind (.ret .v3) k2
  have hPro4 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.fst .v3) core (.cons (t := .bool) b (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀))) hEnv3 trivial rfl
  have hPro3 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v3 k3 (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀)) hEnv2 trivial rfl
  have hPro2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    .v3 k2 (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hEnv1 trivial rfl
  have hPro1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.snd .v0) k1 ρ₀ hEnv0 trivial rfl
  exact ⟨hPro1.1 (hPro2.1 (hPro3.1 (hPro4.1 hCoreFits))),
    hPro1.2.2.trans (hPro2.2.2.trans (hPro3.2.2.trans hPro4.2.2))⟩

/-! ## §3. Interface-Agnostic 6-Phase Banked-RAM Execution Combinators (`ts2_phase_*`) -/

/-- Generic `GenOKCHT → GenOKC` projection (interface-agnostic). -/
theorem ts2_toGenOKC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P_short : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : List ℕ → ℕ → ℕ → RAMProgram numRegs}
    {lB req : ℕ} {X : Env Γ → ℕ} {cm : Comp O I Γ t}
    (h : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      P_short w M enc A B g lB req X cm) :
    Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w M enc A B g lB req X cm := by
  rcases h with ⟨hl, tm, htm, hok⟩
  exact ⟨hl, tm, htm, fun p offs dst room o hr hb => (hok p offs dst room o hr hb).1⟩

/-- **Generic Phase 1 (`init`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_init {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hInAdm : adm ℓ Pt rIn = true) (hInFlat : tyFlat rIn = true)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot : ℕ)
    (xBits : List Bool) (xVal : rIn.denote)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_init : QueriesIn Uq RL.init)
    (hQ1 : RL.init.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLI : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init))
    (hΔI : (fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn hInAdm) w (pos_of_ramWordWindow hWin)).tD + (35 * RL.init.cost + xI_t) ≤ fsRatchetDelta ℓ n_red q)
    (hGenI : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.init) (compLen E EC RL.init) (compReq E EC RL.init)
      (exactXSum A E EC RL.init) RL.init)
    (hCanonI : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.init) (compLen E EC RL.init) (compReq E EC RL.init)
      (exactXSum A E EC RL.init) RL.init)
    (hInX : InOK w (fsHB ℓ n_red) xBits)
    (hLayX : xBits = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn hInAdm)) xVal)
    (hVfX : ValFitsW w (aEnc ℓ Pt) rIn xVal)
    (hTdX : 66 * xBits.length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4)
    (hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init (.cons xVal .nil))
    (hXILe : exactXSum A E EC RL.init (.cons xVal .nil) ≤ xI_t)
    (hWireI : WireQDom I_ext A Q_dom (wireEval RL.init (.cons xVal .nil)))
    (hPost : ∀ outBits snap₀ (z : (Ty.prod .unit RL.σ).denote),
      z ∈ gsupp I_ext A (wireEval RL.init (.cons xVal .nil)) →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
        (fsQ q + fsQ q + 1) snap₀ z.2 →
      (∀ a ∈ snap₀.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post outBits snap₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let hrIn := adm_noTbl rIn hInAdm
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.initP R_tight.tInit qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) Post (RAMSnapshot.empty numRegs) xBits ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.initP R_tight.tInit bAns
      (RAMSnapshot.empty numRegs) xBits ∧
    ∃ (β : Type) (mapOut : (Ty.prod .unit RL.σ).denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.initP R_tight.tInit
        (RAMSnapshot.empty numRegs) xBits RL.init (.cons xVal .nil) mapOut Rel := by
  intro hw0 hrIn ccI ccP ccC ccR ccO ccF rc_tight R_tight
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hPinit := nativeRC2_compilePhase_init (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  let In_I : List Bool → rIn.denote → Prop := fun bs' v' => bs' = xBits ∧ v' = xVal
  have hDesI := fsRatchetCCI_desOKT_flat (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq rIn hInAdm
    hInFlat RAMMacros.none _ 1 (fsHB ℓ n_red) In_I
    (fun _ _ ⟨hbs', hv'⟩ => by subst hbs' hv'; exact ⟨hLayX, hVfX, hTdX⟩)
    (blockAt_rc2_init_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
      fsDst xI_t xP_t 0 xR_t 0 0)
  have hlI := (ts2_toGenOKC hGenI).1 [1] fsDst (1 + ccI.desLen rIn + 5)
  have hblkSI := blockAt_rc2_init_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlI
  have hSerI0 := fsRatchetCCI_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 rIn hrIn
    RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSI
  have hSerIHB := fsRatchetCCI_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 rIn hrIn
    RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1))
    (Extra := fun _ => True) hblkSI
  have hDI := hDesI.1; have hSI := hSerIHB.toSerNatOKP
  rw [hPinit] at hDI hSI
  have hDSI0 := desSerOK_initN w hw0 RAMMacros.none (aEnc ℓ Pt) ccI (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst (compReq E EC RL.init) Δ (qF + qF + 1) xI_t (compLen E EC RL.init)
    (35 * RL.init.cost + xI_t) (σ := RL.σ)
    (compileComp w E EC RL.init [1] fsDst (1 + ccI.desLen rIn + 5)) hlI
    In_I (fun _ => ()) (fun bs' _ => bs' = [])
    hWH_16 hLI hΔI hDI hSI (fun _ _ _ => rfl) xBits xVal hInX ⟨rfl, rfl⟩
  rw [← hPinit] at hDSI0
  have hOKGI := phaseOKG_of_genOKC (ts2_toGenOKC hGenI) rc_tight.init le_rfl
    (RAMSnapshot.empty numRegs) xBits (.cons xVal .nil) hXILe _ _ (desSerOKG_of_desSerOK hDSI0) hFitsI
  have hRawI := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.initP R_tight.tInit qTot bAns (RAMSnapshot.empty numRegs)
    xBits RL.init (.cons xVal .nil) _ _
    (fun _ snap₀ => ∃ z ∈ gsupp I_ext A (wireEval RL.init (.cons xVal .nil)),
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (qF + qF + 1) snap₀ z.2)
    hOKGI (compQFit_of_queriesIn I_ext RL.init (.cons xVal .nil) hU_init) hPA_left hQ1
    (fun _ _ z _ hz hrel => ⟨z, hz, hrel.2⟩)
  have hTchI := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_init_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLI hΔI hDSI0 hInX
      ⟨rfl, rfl⟩ hDesI (fun _ _ => trivial) hSerI0 hXILe hGenI hFitsI R_tight.tInit hdstB
      (outBits := outBits) (c_end := c_end)
  have hCanI := ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.init RL.init hCanonI le_rfl (35 * RL.init.cost + xI_t) R_tight.tInit
    (RAMSnapshot.empty numRegs) xBits (.cons xVal .nil) (Nat.add_le_add_left hXILe _) _ _
    hFitsI hWireI hDSI0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext
      (fun outBits snap₀ ⟨⟨z, hz, hinv₀⟩, htch₀⟩ => hPost outBits snap₀ z hz hinv₀ htch₀)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawI hTchI),
    hCanI, ⟨_, _, _, hOKGI⟩⟩

/-- **Generic Phase 2 (`handlePre`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_pre {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₁' : ℕ) (hk_lt : fuel₁' < fsQ q)
    (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (gq : (FsPubG Pt ℓ).Domain)
    (htQ : sessPubQPred ℓ n_red gq)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_pre : QueriesIn Uq RL.handlePre)
    (hQ1 : RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLP : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre))
    (hΔP : (fsRatchetCCP ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * RL.handlePre.cost + xP_t) + 2 ≤ fsRatchetDelta ℓ n_red q)
    (hGenP : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.handlePre) (compLen E EC RL.handlePre) (compReq E EC RL.handlePre)
      (exactXSum A E EC RL.handlePre) RL.handlePre)
    (hCanonP : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.handlePre) (compLen E EC RL.handlePre) (compReq E EC RL.handlePre)
      (exactXSum A E EC RL.handlePre) RL.handlePre)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
      66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
        fsOtherTD ℓ n_red - 108)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      RL.σ ((fuel₁' + 1) + fsQ q + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))
    (hXPLe : exactXSum A E EC RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ xP_t)
    (hWireP : WireQDom I_ext A Q_dom (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))))
    (hPoutL : ∀ r sd', .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
      2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl r) + 5) ≤ fsOtherTS ℓ q)
    (hPostL : ∀ resp r sd' snap',
      .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
      resp = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
        (fuel₁' + fsQ q + 1) snap' sd' →
      (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post (false :: resp) snap')
    (hPostR : ∀ chBits c pv sd' snap',
      .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
        (.prod RL.π RL.σ) (fsQ q + 1) snap' (pv, sd') →
      (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post (true :: chBits) snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.handlePreP R_tight.tPre qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) Post snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.handlePreP R_tight.tPre bAns snap (BitCodec.encode gq) ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.handlePreP R_tight.tPre snap
        (BitCodec.encode gq) RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, hWH, _, _⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons st (.cons qv .nil)
  have hInP := (hQok gq htQ).1
  have hPpre := nativeRC2_compilePhase_pre (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  let In_Q : List Bool → (fsaeadRatchetCodec ℓ Pt).Q.denote → Prop :=
    fun bs' vR => ∃ t' : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t' ∧
      bs' = BitCodec.encode t' ∧ vR = (fsaeadRatchetCodec ℓ Pt).qenc t'
  have hDesP := fsRatchetCCP_desOKT_flat (spec := wireSpec I_ext) (n := n_red) (q := q)
    hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n_red) In_Q
    (fun _ _ ⟨t', ht', hbs', hvR⟩ => by
      obtain ⟨_, hvf', htD'⟩ := hQok t' ht'
      exact ⟨t', hvR, hbs', hvf', hbs' ▸ htD'⟩)
    (blockAt_rc2_pre_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
      fsDst xI_t xP_t 0 xR_t 0 0)
  have hlP := (ts2_toGenOKC hGenP).1 [0, 1] fsDst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)
  have hblkSP := blockAt_rc2_pre_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlP
  let P_outP : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote → Prop := fun v =>
    2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q
  have hPoutPL : ∀ r sd', .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) → P_outP (.inl r) :=
    fun r sd' hz => hPoutL r sd' hz
  have hPoutPR : ∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) → P_outP (.inr c) := by
    intro c _ _ _; cases c; exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inr ()) trivial
  have hSerP0 := fsRatchetCCP_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0
    RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outP) (Extra := fun _ => True)
    (fun _ hv => hv) hblkSP
  have hSerPHB := fsRatchetCCP_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0
    RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outP)
    (Extra := fun _ => True) (fun _ hv => hv) hblkSP
  have hDP := hDesP.1; have hSP := hSerPHB.toSerNatOKP
  rw [hPpre] at hDP hSP
  have hDSP0 := desSerOKG_preN w RAMMacros.none (aEnc ℓ Pt) A ccP (fsFB ℓ n_red) (fsHB ℓ n_red)
    fsDst (compReq E EC RL.handlePre) Δ (qF + qF + 1) xP_t (compLen E EC RL.handlePre)
    (35 * RL.handlePre.cost + xP_t) RL.handlePre
    (compileComp w E EC RL.handlePre [0, 1] fsDst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5))
    hlP In_Q (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits id (fun _ => ()) P_outP
    (fun bs' v => bs' = (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits v)
    hWH hLP hΔP hDP ((fuel₁' + 1) + qF + 1) (fuel₁' + qF + 1) (qF + 1)
    (by omega) (by omega) (by omega) snap st hinv (BitCodec.encode gq) qv
    hInP ⟨gq, htQ, rfl, rfl⟩ hPoutPL hPoutPR hSP
    (fun bs' r _ _ hbs' => ⟨_, hbs'.trans (fsRatchetPreBitTSer_bits_inl w r), rfl⟩)
    (fun bs' c _ _ _ hbs' => by cases c; exact ⟨[], hbs'.trans (fsRatchetPreBitTSer_bits_inr w), rfl⟩)
  rw [← hPpre] at hDSP0
  have hOKGP := phaseOKG_of_genOKC (ts2_toGenOKC hGenP) rc_tight.pre le_rfl snap (BitCodec.encode gq) ρ_P hXPLe _ _ hDSP0 hFitsP
  have hRawP := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.handlePreP R_tight.tPre qTot bAns snap (BitCodec.encode gq)
    RL.handlePre ρ_P _ _
    (fun outBits snap' =>
      (∃ resp r sd', outBits = false :: resp ∧
        .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) ∧
        resp = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁' + qF + 1) snap' sd') ∨
      (∃ chBits c pv sd', outBits = true :: chBits ∧
        .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) (.prod RL.π RL.σ) (qF + 1) snap' (pv, sd')))
    hOKGP (compQFit_of_queriesIn I_ext RL.handlePre ρ_P hU_pre) hPA_left hQ1
    (fun _ _ z _ hz hrel => by
      rcases z with ⟨r, sd'⟩ | ⟨c, pv, sd'⟩
      · obtain ⟨resp, hout, hresp_eq, hinv'⟩ := hrel
        dsimp only [id] at hresp_eq; exact Or.inl ⟨resp, r, sd', hout, hz, hresp_eq, hinv'⟩
      · obtain ⟨chBits, hout, _, hinv'⟩ := hrel
        exact Or.inr ⟨chBits, c, pv, sd', hout, hz, hinv'⟩)
  have hTchP := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_pre_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLP hΔP hk_lt ⟨hinv, htch⟩
      hDSP0 hInP ⟨gq, htQ, rfl, rfl⟩ hDesP hPoutPL hPoutPR hSerP0 hXPLe hGenP hFitsP
      R_tight.tPre (outBits := outBits) (c_end := c_end)
  have hCanP := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.pre RL.handlePre hCanonP le_rfl (35 * RL.handlePre.cost + xP_t)
    R_tight.tPre snap (BitCodec.encode gq) ρ_P (Nat.add_le_add_left hXPLe _) _ _ hFitsP hWireP hDSP0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext
      (fun outBits snap' ⟨hres, htch'⟩ => by
        rcases hres with ⟨resp, r, sd', rfl, hz, hresp, hinv'⟩ | ⟨chBits, c, pv, sd', rfl, hz, hinv'⟩
        · exact hPostL resp r sd' snap' hz hresp hinv' htch'
        · exact hPostR chBits c pv sd' snap' hz hinv' htch')
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawP hTchP),
    hCanP, ⟨_, _, _, hOKGP⟩⟩

/-- **Generic Phase 2b (`resume`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_res {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot : ℕ) (hqF_ne : 0 < fsQ q)
    (snap' : RAMSnapshot numRegs) (pv : RL.π.denote) (st : RL.σ.denote)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_res : QueriesIn Uq RL.resume)
    (hQ1 : RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLR : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume))
    (hΔR : (fsRatchetCCR ℓ Pt w (pos_of_ramWordWindow hWin) q).tD + (35 * RL.resume.cost + xR_t) ≤ fsRatchetDelta ℓ n_red q)
    (hGenR : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.resume) (compLen E EC RL.resume) (compReq E EC RL.resume)
      (exactXSum A E EC RL.resume) RL.resume)
    (hCanonR : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.resume) (compLen E EC RL.resume) (compReq E EC RL.resume)
      (exactXSum A E EC RL.resume) RL.resume)
    (hinvR : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      (.prod RL.π RL.σ) (fsQ q + 1) snap' (pv, st))
    (htchR : ∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsR : compFitsW w (aEnc ℓ Pt) A RL.resume (.cons st (.cons pv (.cons () .nil))))
    (hXRLe : exactXSum A E EC RL.resume (.cons st (.cons pv (.cons () .nil))) ≤ xR_t)
    (hWireR : WireQDom I_ext A Q_dom (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))))
    (hPoutR : ∀ z ∈ gsupp I_ext A (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))),
      2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time z.1 + 5) ≤ fsOtherTS ℓ q)
    (hPost : ∀ respBits snap₁ (z : (Ty.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ).denote),
      z ∈ gsupp I_ext A (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))) →
      respBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
        (fsQ q) snap₁ z.2 →
      (∀ a ∈ snap₁.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post respBits snap₁) :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.resumeP R_tight.tRes qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) Post snap' [] ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.resumeP R_tight.tRes bAns snap' [] ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.resumeP R_tight.tRes snap' []
        RL.resume (.cons st (.cons pv (.cons () .nil))) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, hWH, _, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hdst2 : 2 < fsDst := by decide
  have hIn0 : InOK w (fsHB ℓ n_red) [] :=
    inOK_of_len_le (n := 0) hw0 (by simp) (fits_of_lt_2pow64 hWin (by decide)) (by unfold fsHB fsFB; omega)
  let ρ_R : Env [RL.σ, RL.π, .unit] := .cons st (.cons pv (.cons () .nil))
  have hPres := nativeRC2_compilePhase_res (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesR := fsRatchetCCR_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) (q := q) hw0 hPtEq
    RAMMacros.none _ 0 (fsHB ℓ n_red) (fun bs' _ => bs' = [])
    (fun bs' _ hbs' => ⟨hbs', by subst hbs'; dsimp only [List.length_nil, sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_res_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
      fsDst xI_t xP_t 0 xR_t 0 0)
  have hlR := (ts2_toGenOKC hGenR).1 [0, 1, 2] fsDst (ccR.desLen .unit + 11)
  have hblkSR := blockAt_rc2_res_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlR
  let P_outR : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop := fun v =>
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q
  have hSerR0 := fsRatchetCCR_serNatOKPT (spec := wireSpec I_ext) (q := q) hw0 RAMMacros.none
    _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outR) (Extra := fun _ => True)
    (fun _ hv => hv) hblkSR
  have hSerRHB := fsRatchetCCR_serNatOKPT (spec := wireSpec I_ext) (q := q) hw0 RAMMacros.none
    _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outR)
    (Extra := fun _ => True) (fun _ hv => hv) hblkSR
  have hDR := hDesR.1; have hSR := hSerRHB.toSerNatOKP
  rw [hPres] at hDR hSR
  have hDSR0 := desSerOKG_resN w RAMMacros.none (aEnc ℓ Pt) A ccR (fsFB ℓ n_red) (fsHB ℓ n_red)
    fsDst (compReq E EC RL.resume) Δ (qF + qF + 1) xR_t (compLen E EC RL.resume)
    (35 * RL.resume.cost + xR_t) RL.resume
    (compileComp w E EC RL.resume [0, 1, 2] fsDst (ccR.desLen .unit + 11)) hlR
    (fun bs' _ => bs' = []) (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits id P_outR
    (fun bs' v => bs' = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v)
    hWH hLR hdst2 hΔR hDR (qF + 1) qF (by omega) (by omega) snap' pv st hinvR
    [] () hIn0 rfl hPoutR hSR (fun _ _ _ hbs' => hbs')
  rw [← hPres] at hDSR0
  have hOKGR := phaseOKG_of_genOKC (ts2_toGenOKC hGenR) rc_tight.res le_rfl snap' [] ρ_R hXRLe _ _ hDSR0 hFitsR
  have hRawR := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.resumeP R_tight.tRes qTot bAns snap' [] RL.resume ρ_R
    (fun v => ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1, v.2)) _
    (fun respBits snap₁ => ∃ z ∈ gsupp I_ext A (wireEval RL.resume ρ_R),
      respBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 ∧
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ qF snap₁ z.2)
    hOKGR (compQFit_of_queriesIn I_ext RL.resume ρ_R hU_res) hPA_left hQ1
    (fun _ _ z _ hz hrel => ⟨z, hz, hrel.1, hrel.2⟩)
  have hTchR := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_res_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLR hdst2 hΔR ⟨hinvR, htchR⟩
      hDSR0 hIn0 rfl hDesR hPoutR hSerR0 hXRLe hGenR hFitsR R_tight.tRes
      hdstB (outBits := outBits) (c_end := c_end)
  have hCanR := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.res RL.resume hCanonR le_rfl (35 * RL.resume.cost + xR_t) R_tight.tRes
    snap' [] ρ_R (Nat.add_le_add_left hXRLe _)
    (fun v => ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1, v.2)) _ hFitsR hWireR hDSR0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext
      (fun respBits snap₁ ⟨⟨z, hz, hrb, hinv₁⟩, htch₁⟩ => hPost respBits snap₁ z hz hrb hinv₁ htch₁)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawR hTchR),
    hCanR, ⟨_, _, _, hOKGR⟩⟩

/-- **Generic Phase 3 (`handlePost`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_post {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₂' : ℕ) (hk_lt : fuel₂' < fsQ q)
    (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (gq : (FsPubG Pt ℓ).Domain)
    (htQ : sessPubQPred ℓ n_red gq)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_post : QueriesIn Uq RL.handlePost)
    (hQ1 : RL.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLO : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost))
    (hΔO : (fsRatchetCCO ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * RL.handlePost.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenO : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.handlePost) (compLen E EC RL.handlePost) (compReq E EC RL.handlePost)
      (exactXSum A E EC RL.handlePost) RL.handlePost)
    (hCanonO : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.handlePost) (compLen E EC RL.handlePost) (compReq E EC RL.handlePost)
      (exactXSum A E EC RL.handlePost) RL.handlePost)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
      66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
        fsOtherTD ℓ n_red - 108)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      RL.σ (fuel₂' + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))
    (hXOLe : exactXSum A E EC RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ 0)
    (hWireO : WireQDom I_ext A Q_dom (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))))
    (hPoutO : ∀ z ∈ gsupp I_ext A (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))),
      2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time z.1 + 5) ≤ fsOtherTS ℓ q)
    (hPost : ∀ outBits snap' (z : (Ty.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ).denote),
      z ∈ gsupp I_ext A (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
      outBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
        fuel₂' snap' z.2 →
      (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post outBits snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.handlePostP R_tight.tPost qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) Post snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.handlePostP R_tight.tPost bAns snap (BitCodec.encode gq) ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.handlePostP R_tight.tPost snap
        (BitCodec.encode gq) RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, hWH, _, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons st (.cons qv .nil)
  have hInO := (hQok gq htQ).1
  have hPpost := nativeRC2_compilePhase_post (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  let In_Q : List Bool → (fsaeadRatchetCodec ℓ Pt).Q.denote → Prop :=
    fun bs' vR => ∃ t' : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t' ∧
      bs' = BitCodec.encode t' ∧ vR = (fsaeadRatchetCodec ℓ Pt).qenc t'
  have hDesO : DesOKT (spec := wireSpec I_ext) w RAMMacros.none (aEnc ℓ Pt) _ 0
      (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q) (fsHB ℓ n_red) ccO.tD
      (fsaeadRatchetCodec ℓ Pt).Q In_Q :=
    fsRatchetCCP_desOKT_flat (spec := wireSpec I_ext) (n := n_red) (q := q)
      hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n_red) In_Q
      (fun _ _ ⟨t', ht', hbs', hvR⟩ => by
        obtain ⟨_, hvf', htD'⟩ := hQok t' ht'
        exact ⟨t', hvR, hbs', hvf', hbs' ▸ htD'⟩)
      (blockAt_rc2_post_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
        fsDst xI_t xP_t 0 xR_t 0 0)
  have hlO := (ts2_toGenOKC hGenO).1 [0, 1] fsDst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)
  have hblkSO := blockAt_rc2_post_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlO
  let P_outO : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop := fun v =>
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q
  have hSerO0 := fsRatchetCCO_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0
    RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outO) (Extra := fun _ => True)
    (fun _ hv => hv) hblkSO
  have hSerOHB := fsRatchetCCO_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0
    RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outO)
    (Extra := fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n_red) (c.data.regs regHp) c.data.mem
      (fsaeadRatchetCodec ℓ Pt).Q qv (c.data.mem (fsFB ℓ n_red + 1)))
    (fun _ hv => hv) hblkSO
  have hDO := hDesO.1; have hSO := hSerOHB.toSerNatOKP
  rw [hPpost] at hDO hSO
  have hDSO0 := desSerOKG_handleN w RAMMacros.none (aEnc ℓ Pt) A ccO (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) Δ (qF + qF + 1) 0
    (compLen E EC RL.handlePost) (35 * RL.handlePost.cost + 0) RL.handlePost
    (compileComp w E EC RL.handlePost [0, 1] fsDst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5))
    hlO In_Q (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits id P_outO
    (fun bs' v => bs' = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v)
    hWH hLO hΔO hDO fuel₂' (by omega) snap st hinv (BitCodec.encode gq) qv
    hInO ⟨gq, htQ, rfl, rfl⟩ hPoutO hSO (fun _ _ _ hbs' => hbs')
  rw [← hPpost] at hDSO0
  have hOKGO := phaseOKG_of_genOKC (ts2_toGenOKC hGenO) rc_tight.post le_rfl snap (BitCodec.encode gq) ρ_O hXOLe _ _ hDSO0 hFitsO
  have hRawO := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.handlePostP R_tight.tPost qTot bAns snap (BitCodec.encode gq)
    RL.handlePost ρ_O id _
    (fun outBits snap' => ∃ z ∈ gsupp I_ext A (wireEval RL.handlePost ρ_O),
      outBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 ∧
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂' snap' z.2)
    hOKGO (compQFit_of_queriesIn I_ext RL.handlePost ρ_O hU_post) hPA_left hQ1
    (fun _ _ z _ hz hrel => ⟨z, hz, hrel.1, hrel.2⟩)
  have hTchO := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_post_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLO hΔO hk_lt ⟨hinv, htch⟩
      hDSO0 hInO ⟨gq, htQ, rfl, rfl⟩ hDesO (fun _ _ => trivial) (fun _ _ _ => trivial)
      hPoutO hSerO0 hXOLe hGenO hFitsO R_tight.tPost hdstB (outBits := outBits) (c_end := c_end)
  have hCanO := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.post RL.handlePost hCanonO le_rfl (35 * RL.handlePost.cost + 0)
    R_tight.tPost snap (BitCodec.encode gq) ρ_O (Nat.add_le_add_left hXOLe _)
    id _ hFitsO hWireO hDSO0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext
      (fun outBits snap' ⟨⟨z, hz, hob, hinv'⟩, htch'⟩ => hPost outBits snap' z hz hob hinv' htch')
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawO hTchO),
    hCanO, ⟨_, _, _, hOKGO⟩⟩

/-- **Generic Phase 4 (`chDone`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_cd {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₁ : ℕ) (hfuel1 : fuel₁ ≤ fsQ q)
    (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (b : Bool)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_cd : QueriesIn Uq RL.chDone)
    (hQ1 : RL.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLC : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone))
    (hΔC : (fsRatchetCCC ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * RL.chDone.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenC : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.chDone) (compLen E EC RL.chDone) (compReq E EC RL.chDone)
      (exactXSum A E EC RL.chDone) RL.chDone)
    (hCanonC : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.chDone) (compLen E EC RL.chDone) (compReq E EC RL.chDone)
      (exactXSum A E EC RL.chDone) RL.chDone)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      RL.σ (fuel₁ + fsQ q + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone (.cons st (.cons b .nil)))
    (hXCLe : exactXSum A E EC RL.chDone (.cons st (.cons b .nil)) ≤ 0)
    (hWireC : WireQDom I_ext A Q_dom (wireEval RL.chDone (.cons st (.cons b .nil))))
    (hPost : ∀ outBits snap',
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
        (fsQ q) snap' st →
      (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
      Post outBits snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.chDoneP R_tight.tCD qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) Post snap [b] ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.chDoneP R_tight.tCD bAns snap [b] ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.chDoneP R_tight.tCD snap [b]
        RL.chDone (.cons st (.cons b .nil)) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hb_enc : BitCodec.encode b = [b] := by cases b <;> rfl
  have hInC : InOK w (fsHB ℓ n_red) [b] :=
    inOK_of_len_le (n := 1) hw0 (by simp) (fits_of_lt_2pow64 hWin (by decide)) (by unfold fsHB fsFB; omega)
  let ρ_C : Env [RL.σ, .bool] := .cons st (.cons b .nil)
  have hPcd := nativeRC2_compilePhase_cd (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesC := fsRatchetCCC_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq RAMMacros.none
    _ 0 (fsHB ℓ n_red) (fun bs' b' => bs' = BitCodec.encode b')
    (fun bs' b' hb' => ⟨hb', by
      have hl : bs'.length = 1 := by rw [hb', encode_bool_length]
      rw [hl]; dsimp only [sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_cd_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
      fsDst xI_t xP_t 0 xR_t 0 0)
  have hlC := (ts2_toGenOKC hGenC).1 [0, 1] fsDst (ccC.desLen .bool + 5)
  have hblkSC := blockAt_rc2_cd_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlC
  have hSerC0 := fsRatchetCCC_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none
    _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSC
  have hSerCHB := fsRatchetCCC_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none
    _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSC
  have hDC := hDesC.1; have hSC := hSerCHB.toSerNatOKP
  rw [hPcd] at hDC hSC
  have hDSC0 := desSerOKG_cdN w RAMMacros.none (aEnc ℓ Pt) A ccC (fsFB ℓ n_red) (fsHB ℓ n_red)
    fsDst (compReq E EC RL.chDone) Δ (qF + qF + 1) 0 (compLen E EC RL.chDone)
    (35 * RL.chDone.cost + 0) RL.chDone
    (compileComp w E EC RL.chDone [0, 1] fsDst (ccC.desLen .bool + 5)) hlC
    (fun bs' b' => bs' = BitCodec.encode b') (fun _ => ()) (fun _ => True)
    (fun bs' _ => bs' = []) hWH_16 hLC hΔC hDC (fuel₁ + qF + 1) qF (by omega) (by omega)
    snap st hinv [b] b hInC hb_enc.symm (fun _ _ => trivial) hSC (fun _ _ _ _ => rfl)
  rw [← hPcd] at hDSC0
  have hOKGC := phaseOKG_of_genOKC (ts2_toGenOKC hGenC) rc_tight.cd le_rfl snap [b] ρ_C hXCLe _ _ hDSC0 hFitsC
  have hRawC := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.chDoneP R_tight.tCD qTot bAns snap [b] RL.chDone ρ_C _ _
    (fun _ snap' => InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ qF snap' st)
    hOKGC (compQFit_of_queriesIn I_ext RL.chDone ρ_C hU_cd) hPA_left hQ1 (fun _ _ _ _ _ h => h.2)
  have hTchC := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_cd_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLC hΔC hfuel1 ⟨hinv, htch⟩
      hDSC0 hInC hb_enc.symm hDesC (fun _ _ => trivial) hSerC0 hXCLe hGenC hFitsC R_tight.tCD
      hdstB (outBits := outBits) (c_end := c_end)
  have hCanC := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.cd RL.chDone hCanonC le_rfl (35 * RL.chDone.cost + 0) R_tight.tCD
    snap [b] ρ_C (Nat.add_le_add_left hXCLe _) _ _ hFitsC hWireC hDSC0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext
      (fun outBits snap' ⟨hinv', htch'⟩ => hPost outBits snap' hinv' htch')
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawC hTchC),
    hCanC, ⟨_, _, _, hOKGC⟩⟩

/-- **Generic Phase 6 (`finish`) execution closer** (interface-, state-, and input-agnostic). -/
theorem ts2_phase_fin {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot k : ℕ) (hk : k ≤ fsQ q)
    (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (b : Bool)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU_fin : QueriesIn Uq RL.finish)
    (hQ1 : RL.finish.queries (fun _ => 1) (fun _ => 0) ≤ qTot)
    (hLF : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish))
    (hΔF : (fsRatchetCCF ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * RL.finish.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenF : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.finish) (compLen E EC RL.finish) (compReq E EC RL.finish)
      (exactXSum A E EC RL.finish) RL.finish)
    (hCanonF : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
      (compileComp w E EC RL.finish) (compLen E EC RL.finish) (compReq E EC RL.finish)
      (exactXSum A E EC RL.finish) RL.finish)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      RL.σ k snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b (.cons () .nil))))
    (hXFLe : exactXSum A E EC RL.finish (.cons st (.cons b (.cons () .nil))) ≤ 0)
    (hWireF : WireQDom I_ext A Q_dom (wireEval RL.finish (.cons st (.cons b (.cons () .nil))))) :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.finishP R_tight.tFin qTot (bankSz w) bAns
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.finishP R_tight.tFin bAns snap [b] ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.finishP R_tight.tFin snap [b]
        RL.finish (.cons st (.cons b (.cons () .nil))) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hdst2 : 2 < fsDst := by decide
  have hb_enc : BitCodec.encode b = [b] := by cases b <;> rfl
  have hInF : InOK w (fsHB ℓ n_red) [b] :=
    inOK_of_len_le (n := 1) hw0 (by simp) (fits_of_lt_2pow64 hWin (by decide)) (by unfold fsHB fsFB; omega)
  let ρ_F : Env [RL.σ, .bool, .unit] := .cons st (.cons b (.cons () .nil))
  have hPfin := nativeRC2_compilePhase_fin (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesF := fsRatchetCCF_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq RAMMacros.none
    _ 0 (fsHB ℓ n_red) (fun bs' bu => bs' = BitCodec.encode bu.1)
    (fun bs' ⟨b', _⟩ hb' => ⟨hb', by
      have hl : bs'.length = 1 := by rw [hb', encode_bool_length]
      rw [hl]; dsimp only [sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_fin_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
      fsDst xI_t xP_t 0 xR_t 0 0)
  have hlF := (ts2_toGenOKC hGenF).1 [0, 1, 2] fsDst (ccF.desLen (.prod .bool .unit) + 11)
  have hblkSF := blockAt_rc2_fin_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlF
  have hSerF0 := fsRatchetCCF_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none
    _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSF
  have hSerFHB := fsRatchetCCF_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none
    _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSF
  have hDF := hDesF.1; have hSF := hSerFHB.toSerNatOKP
  rw [hPfin] at hDF hSF
  have hDSF0 := desSerOKG_fin2N w RAMMacros.none (aEnc ℓ Pt) A ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) Δ (qF + qF + 1) 0 (compLen E EC RL.finish)
    (35 * RL.finish.cost + 0) RL.finish
    (compileComp w E EC RL.finish [0, 1, 2] fsDst (ccF.desLen (.prod .bool .unit) + 11)) hlF
    (fun bs' bu => bs' = BitCodec.encode bu.1) (nativeWire false).decodeOut
    (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) hWH_16 hLF hdst2 hΔF hDF k
    (by omega) snap st hinv [b] b () hInF hb_enc.symm (fun _ _ => trivial) hSF
    (fun bs' v _ hbs' => hbs' ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  rw [← hPfin] at hDSF0
  have hOKGF := phaseOKG_of_genOKC (ts2_toGenOKC hGenF) rc_tight.fin le_rfl snap [b] ρ_F hXFLe _ _ hDSF0 hFitsF
  have hRawF := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) R_tight.finishP R_tight.tFin qTot bAns snap [b] RL.finish ρ_F _ _
    (fun _ _ => True) hOKGF (compQFit_of_queriesIn I_ext RL.finish ρ_F hU_fin) hPA_left hQ1
    (fun _ _ _ _ _ _ => trivial)
  have hTchF := fun {outBits : List Bool} {c_end : RAMCfg numRegs} =>
    nativeRC2_fin_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
      (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLF hdst2 hΔF hk
      ⟨hinv, htch⟩ hDSF0 hInF hb_enc.symm hDesF (fun _ _ => trivial) hSerF0 hXFLe hGenF
      hFitsF R_tight.tFin hdstB (outBits := outBits) (c_end := c_end)
  have hCanF := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A
    Q_dom qBufOK rc_tight.fin RL.finish hCanonF le_rfl (35 * RL.finish.cost + 0) R_tight.tFin
    snap [b] ρ_F (Nat.add_le_add_left hXFLe _) _ _ hFitsF hWireF hDSF0
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext (fun _ _ _ => trivial)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRawF hTchF),
    hCanF, ⟨_, _, _, hOKGF⟩⟩



end Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
