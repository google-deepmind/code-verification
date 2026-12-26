/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds and wrapFsRAMReds appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynFsMapsAt appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsWF_pub and fsWF_slot appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessRestCongr
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCongrDsl
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.LiftCompileSess2
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Dynamic FS Congruence & Agreement (`Session/DynSpkRegimeFsCongr`)

Consolidated dynamic-ID forward-secrecy (`#30–#38`) simulation, congruence, and
agreement proof for `dynFsCompiledReds`:
- `§1` Shared 1-stage & 2-stage dynamic RAM simulation, regime-parameterized
  2-stage congruence (`dynRam2CongrOK_core`), and `prependConstIds*` bridges.
- `§2` Concrete 1-stage dynamic FS proofs (`pubRed`, `slotSaltRed`, `lSaltRed`,
  `slotWireRed`, `lWireRed`).
- `§3` Concrete 2-stage coin & adv dynamic FS proofs (`prgRedZero`, `prgRedAuth`,
  `multiRed`, `multiRedAuth`) and public `dynFs_congr_and_agree`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  fsLWireRedAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (castHandle compWkTop1 compilePureComp
  compilePureExpr compilePureRed compilePureTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed_pos)
open Computational.Proofs.ReductionDsl.OpQuery (AnsOK Iface.addRest OpQTbl RestQ TEmbed
  inlRed2 inlRed2_eval1 inlRed2_eval2 liftC liftRed2 simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb coinWireBij fsCov padRestC padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC GenOKC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB_covers compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseOK_of_genOKC phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 compQFit
  compileRedB phaseOKG_coup phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (TargetAnswersInSInvQ compileRed2B)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp
  numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK stStoreCode)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  totalCost_reSampR totalCost_reSampR2 totalQueries_reSampR totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS capQ_eq_self run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm
  wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (noLIdsC_liftStaticC)
open Computational.Proofs.WordRAM.Session.AutoSessRestCongr (allGameQueries_and
  answersInSInvQ_fsCapChalS answersInSInvQ_fsCapChal_coin evalRAMPhase_transport_bridge)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps
  dynInTy elimDynRed elimDynRed2 instDynComp instDynRed instDynRed2 noLIdsC prependIdsRed
  pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLSaltRedR_ops dynFsLWireRed dynFsLWireRedExt
  dynFsLWireRedExt_inst_fs dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt_inst_fs
  dynFsMultiRedAuthR_ops dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsPrgRedAuth
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZero dynFsPrgRedZeroExt_inst_fs
  dynFsPrgRedZeroR_ops dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs
  dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs dynFsSlotWireRedR_ops
  fsLSaltRedAtomicExt fsLWireRedAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt
  lWireMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds dynFsPubCC dynFsSlotCC dynLWireRed_gen_session dynPubRed_gen_session
  dynSlotSaltRed_gen_session wrap_dynFsCompiledReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynFsMapsAt
  wrapFsRAMReds_toMaps_eq_record)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer
  (compReq_elimDynPhases_fs_le_gen costedRed_eval_of_phase_map dUnitE
  desInit_dynOneStage elimDynFinish1_transfer elimDynFinish2_transfer elimDynHandlePre_transfer
  elimDynHandle_transfer elimDynInit_transfer elimDynRed_handle elimDynResume_transfer
  fsTblAdv_pure_false fsTblCoin_pure_false hybMultiExt_noLIds hybPrgZeroExt_noLIds
  lWire_handle_cDepth liftC_advCls_reSampC_queryBound liftC_advCls_zero_queryBound
  liftC_coinCls_reSampC_queryBound liftC_coinCls_zero_queryBound liftPadC liftPadC_elimDyn1_eval
  liftPadC_elimDyn2_eval noLIdsE_swOpMacroExt_of_noIdsOf phase_step_adv_support
  phase_step_coin_support serInit_dynOneStage slotAndLSalt_noLIds
  slotSalt_encDecArm_nodes swNoIdsOf targetAnswersInSInvQ_fsAdv2 toUnitInRed
  twoStageRed_run_of_phase_map twoStage_run_tGuard_eq tyDflt)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM
  compReq_asm_le_cDepth eDepth reSampC_elimDynComp reSampC_instDynComp reSampC_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (cDepth_liftC_elimDynComp_le
  maxLIdsC maxLIdsC_eq_zero_of_noLIds maxLIdsE maxLIdsE_eq_zero_of_noLIds pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsCovAdv fsCovCoin
  fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCompileCodeInst fsDst fsFB fsHB
  fsOtherTD fsOtherTS fsOtherXMax fsPubAnsCap fsPubCC fsPubTD fsPubTS fsPubXMax fsRatchet2StageRC
  fsWF_pub fsWF_slot fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (lSaltRed_dslRedWFit lWireRed_dslRedWFit
  multiRedAuth_dsl2StepWF multiRed_dsl2StepWF prgRedAuth_dsl2CoinStepWF prgRedZero_dsl2CoinStepWF
  pubRed_dslRedWFit slotSaltRed_dslRedWFit slotWireRed_dslRedWFit)
open Computational.Proofs.WordRAM.Session.FsCongrInst (Dsl2CoinStepWF Dsl2StepWF fsWF_pub_default
  fsWF_slot_default ramAdv1CongrOK_advEqW ramAdv2CongrOK_advEqW ramCoin2CongrOK_prgEq
  sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R
  fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR
  fsEMF0_opTableOKSize fsOpB multiRedAuthR_ops multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum RedGenOK1Sum RedGenOKSum
  sumInl_gen2_of_asmOn_ops_sum sumInl_gen_of_asmOn_ops_sum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI fsPubQL_adm fsPubRTSer
  phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length
  phaseDesLen slotQ_adm slotRTSer)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false
  fsTblAdv_one_le_cost fsTblCoin_one_le_cost liftRed2_advCls_queryBound
  liftRed2_coinCls_queryBound liftRed_advCls_queryBound)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR
  evalTwoStage1_reSampR2 evalTwoStage1_reSampR2_coin fsCoinPadIfaceR fsLiftCoin2R fsSampFn
  fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desFin_oneStage
  desStep_pub fsClass_unpack fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta gsuppFiniteAll_of_padA
  hmax_fs_fits pubHandle_nodes serFin_oneStage slotClass_unpack)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  allGameQueries_pubQIn allTargetQueries_fsLiftCoin2R_isLeft allTargetQueries_fsLiftRest2_isLeft
  compQFit_inlR_isLeft compXB_le_dynX_of_fsOpB fsCoinPadA_coinDflt fsCoinPadA_simCoin fsQ_lt_pow31
  fsSiteD fsSlotPadA_advDflt fsSlotPadA_chal fsSlotPadA_simAdv gsuppFiniteAll_fsSlotPadA
  liftE_of_qFree multiRedAuth_phase_costs multiRedAuth_phase_req multiRed_phase_costs
  multiRed_phase_req prgRedAuth_phase_costs prgRedAuth_phase_req prgRedZero_phase_costs
  prgRedZero_phase_req redHoles2NYBT_fsRatchet_dyn)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1
  HybReach2 HybReachP HybSlotOK HybStT adv2_phases_ok coin2_lift_phases coinSampleIdeal_ok
  coinSampleIdeal_sum hybChDoneC_ok hybCompOK hybFinishAuthC_ok hybFinishC_ok hybGsupp
  hybHandlePostC_ok hybHandlePreC_compXBSum hybHandlePreC_ok hybResumeC_ok hyb_reachOK2QYT
  prgInit_ok prgQueryM prgQueryOps prgSampL prgSampOps slotQueryM slotSampL
  valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (coinLiftKit slotLiftKit valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR flatDesConst
  fsCoinPadA fsCoinQC_ok fsCovPrimAns fsEMF0_extOKOn_false fsEMF_extOKOn_false fsPubPadA
  fsPure_extOK35 fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec padPairCodec
  redQueriesIn2_liftRestRed2_isLeft redQueriesIn_liftRestRed_isLeft saltPrfQC_ok slotOtccaQC_ok
  wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (LSaltReach lSalt_finish_nodes
  lSalt_finish_ok lSalt_hChal lSalt_handle_nodes lSalt_hdflt lSalt_init_nodes lSalt_init_ok
  lSalt_phase_costs lSalt_step_ok saltEC_extRC7 saltPadA_gsuppFinite)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (encode_ids_len lWireQ lWireReach
  lWire_finish_cost lWire_finish_nodes lWire_handle_cost lWire_init_cost lWire_init_nodes
  serStep_slot_inl serStep_slot_inr wireGameFit_dec_len wireGameFit_enc_len)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_finish_ok lWire_hdflt
  lWire_init_ok lWire_step_ok)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pub_fitsStep pub_serStep)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq pubHandle_cost
  pub_xStep)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK desStep_slot
  exactX_le_dynX_slot fsEMF_extR7 layoutOK_of_compReq_le serStep_slot_of_respOK slotE slotEC
  slotEC_extRC7 slotPadA_gsuppFinite slotSiteD slotToHybridHopIndex_le valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (slotPadA_hChal slotPadA_hdflt
  slotSaltNInit slotSaltRL0 slotSaltReach slotSalt_arith_side slotSalt_finish_cost
  slotSalt_finish_nodes slotSalt_hFinEq slotSalt_hHandleEq slotSalt_hInitEq slotSalt_handle_cost
  slotSalt_init_cost slotSalt_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (SlotSaltReach SlotWireReach
  saltSlotOK_mono sessOK_of_eq slotLiftC_caseSum_qFree slotLiftC_slotSaltInitC_ok
  slotSaltRed_dynX_le_fsOtherXMax slotSaltRed_handle_sessOK)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (sessOKSum_of_cm_eq
  slotQIn slotWireHandlePre slotWireRL0 slotWireReach
  slotWireRed_handle_okSum_at slotWire_arith_side slotWire_decArm_nodes slotWire_encArm_nodes
  slotWire_finish_cost slotWire_finish_nodes slotWire_hFinEq slotWire_hHandleEq slotWire_hInitEq
  slotWire_handle_cost slotWire_init_cost slotWire_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT RedHoles2NYBT RedHolesRBG
  compileRedB_eval_eqR_stateful_q_gen encAnsPred multiRedAuthR_handlePost_zero
  multiRedR_handlePost_zero prgRedAuthR_handlePost_zero prgRedZeroR_handlePost_zero)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU
  fsaeadPubTargetIface_fwdU fsaeadPubWireBij saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU
  wireOtccaSurj wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire liftRestRed2
  liftRestRed_eval)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv ansOK_fsTbl_simCoin
  coin_bridgeCompat padWireSurj pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LiftCompileSess2 (simulateQ_liftRestRed2_run)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxPub
  sessQueryMaxSlot sessSendMaxSlot sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes FsAgreeW FsCongrW
  ImplWFit PrgEq WFits advCoin advEqW_true_iff wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length
  evalRAMPhase_data_congr evalRAMPhase_prependBitsPrelude_data_eq prependBitsPrelude
  prependConstIds prependConstIds2 prependMaxXWords shiftPC)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB desSerOKG_finishN
  desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN nativeRC)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (allGameQueries_true)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort)
open _root_.CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (multiRedAuthProg multiRedProg prgRedAuthProg
  prgRedZeroProg stTy)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalHeader maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open _root_.CryptoGames.PRG.Costed (prgIface)
open _root_.CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lWire)
open _root_.CryptoGames.Ratchet.LibsignalInst.Costed (eqHdrE eqSaltE fitPlainE hdrOfE idsOfE
  lWireDecC lWireEncC lWireRedProg orE queryWireDecC queryWireEncC saltOfE wireSlotE)
open _root_.CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetFsAdapterBudgetN
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SessPrimArgs SlotG
  WireG advCls advDflt advWire advWire2 coinCls coinDflt coinWire2 fsQ gameOf runAdv runAdv2
  runCoin2 sessionRAMTimeMax sessionWireMin)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1 fsSlotCount)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TwoStageWireSpec capDec capQ evalRAMPhase stepFuel
  unifBridge wordsFor)
open OracleComp (IsQueryBoundP)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B BV256 Comp CostedReduction Env Expr GameCodec
  Iface OTCCATag Ops Sig TwoStageCostedReduction Ty UniformSamplerTag Var atomicFsOps
  atomicPureOps atomicSig coinOnlyBaseIface fitBytesN fsaeadPubCodec fsaeadRatchetCodec
  slotOtccaCodec slotOtccaTargetIface unifSamplers wireSaltCtOfV wireSignalHdrOfV)
open _root_.SessionPrim (sessPrimSpec)

/-! ## §0. Compact Local Abbreviations & Small Helper Lemmas -/

private abbrev dId : IdentityKey × IdentityKey := (defaultIdKey, defaultIdKey)

private abbrev SlotCd (ℓ : ℕ) (Pt : Type) := slotOtccaCodec ℓ Pt

private abbrev RatchCd (ℓ : ℕ) (Pt : Type) := fsaeadRatchetCodec ℓ Pt

private abbrev cPSC := clampedProtoSignalCodec

private abbrev FsOps (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  atomicFsOps ℓ Pt C encT

section SharedAbbrevs

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
  {ι ι' ιW κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ}
  {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}

private abbrev FsRed1 (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) T) (G : OracleSpec κ)
    (Cd : GameCodec (atomicSig ℓ Pt) G) (rIn : Ty (atomicSig ℓ Pt)) :=
  CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd rIn .unit .bool .bool

private abbrev FsRed2 (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) T)
    (rIn : Ty (atomicSig ℓ Pt)) :=
  TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I (FsPubG Pt ℓ) (RatchCd ℓ Pt)
    rIn .unit .bool .unit .unit .bool

private abbrev FsExtRed2 (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) T)
    (rIn : Ty (atomicSig ℓ Pt)) :=
  TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT)) I (FsPubG Pt ℓ) (RatchCd ℓ Pt)
    rIn .unit .bool .unit .unit .bool

private abbrev AdvPadI [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (f : SampFn I) :=
  fsPadIface ℓ Pt P.C P.encT W (reSampI I f)

private abbrev AdvLift1 [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    (R : FsRed1 P I G Cd rIn) : FsRed1 P (AdvPadI P W I f) G Cd rIn :=
  fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f R)

private abbrev CoinLift2 {w : ℕ} [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (hw : 0 < w)
    (R : FsRed2 P (coinOnlyBaseIface ℓ Pt) rIn) :
    FsRed2 P (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) rIn :=
  fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)

private abbrev LiftPadI (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl (FsOps ℓ Pt C encT) T') (Rt : RestQ (atomicSig ℓ Pt) T') :=
  Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt

private abbrev LiftPadR2 (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl (FsOps ℓ Pt C encT) T') (Rt : RestQ (atomicSig ℓ Pt) T')
    (R : TwoStageCostedReduction (FsOps ℓ Pt C encT) I G Cd rIn .unit .bool .unit .unit .bool) :=
  liftRestRed2 (reSampI I f) Emb tbl (noStbl (reSampI I f)) Rt (reSampR2 f R)

private abbrev Fs2NoLIds {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  noLIdsC R.init = true ∧ noLIdsC R.handlePre = true ∧ noLIdsC R.chDone = true ∧
  noLIdsC R.resume = true ∧ noLIdsC R.handlePost = true ∧ noLIdsC R.finish = true

private abbrev Fs2Req0 {S : Sig} {O : Ops S} {I : Iface S T} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  compReq E EC R.init ≤ 2 ^ 14 ∧ compReq E EC R.handlePre ≤ 2 ^ 14 ∧
  compReq E EC R.chDone ≤ 2 ^ 14 ∧ compReq E EC R.resume ≤ 2 ^ 14 ∧
  compReq E EC R.handlePost ≤ 2 ^ 14 ∧ compReq E EC R.finish ≤ 2 ^ 14

private abbrev Fs2Cost0 {S : Sig} {O : Ops S} {I : Iface S T} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (q : ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  R.init.cost ≤ 5 * (500 + fsQ q) ∧ R.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
  R.chDone.cost ≤ 50 ∧ R.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
  R.handlePost.cost ≤ 100 ∧ R.finish.cost ≤ 500

private abbrev mapPreOut {α β γ₁ γ₂ δ₁ δ₂ : Type} (h : γ₁ = γ₂) (proj : δ₁ → δ₂) :
    (α × δ₁) ⊕ (β × γ₁ × δ₁) → (α × δ₂) ⊕ (β × γ₂ × δ₂)
  | .inl (r, s') => .inl (r, proj s')
  | .inr (c, pv, s') => .inr (c, h ▸ pv, proj s')

private abbrev PrependSnap {r : ℕ} {σ : Type} (L : ℕ → RAMSnapshot r → σ → Prop) :
    ℕ → RAMSnapshot r → σ → Prop :=
  fun fuel snap bs => ∃ snap₀ : RAMSnapshot r, snap.data = snap₀.data ∧ L fuel snap₀ bs

private theorem of_eq_image {α β : Type} {f : α → β} {S : Set β} {T : Set α} {P : β → Prop}
    (h : S = f '' T) (hT : ∀ x ∈ T, P (f x)) {y : β} (hy : y ∈ S) : P y := by
  rcases h ▸ hy with ⟨x, hx, rfl⟩
  exact hT x hx

private theorem maxLIds_triple_zero {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {aIn aOut out : Ty (atomicSig ℓ Pt)} {R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    (h : noLIdsC R.init = true ∧ noLIdsC R.handle = true ∧ noLIdsC R.finish = true) :
    maxLIdsC R.init = 0 ∧ maxLIdsC R.handle = 0 ∧ maxLIdsC R.finish = 0 :=
  ⟨maxLIdsC_eq_zero_of_noLIds _ h.1, maxLIdsC_eq_zero_of_noLIds _ h.2.1,
    maxLIdsC_eq_zero_of_noLIds _ h.2.2⟩

end SharedAbbrevs

/-! ## §1. Shared Dynamic Simulation, Congruence, & `prependConstIds` Bridges -/

section SharedDynamicBridges

private theorem twoStage_init_pre_res_cost_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (RS : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {qF cc : ℕ}
    (hcc : RS.totalCost qF ≤ cc) :
    RS.init.cost + (qF * RS.handlePre.cost + RS.resume.cost) ≤ cc := by
  have h1 := Nat.mul_le_mul_left qF (((le_max_left _ _).trans (Nat.le_add_right _ _)).trans
    (le_max_right I.uCost (max RS.handlePre.cost RS.handlePost.cost + Cd.codecCost)))
  have h2 := le_max_right RS.chDone.cost RS.resume.cost
  dsimp only [TwoStageCostedReduction.totalCost] at hcc
  omega

private theorem implWFit_advCoin_inv {ιW σ : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) (u : unifSpec.Domain) {s : σ} (hs : Inv s)
    {q : unifSpec.Range u × σ} (hq : q ∈ support ((simulateQ impl (advCoin W u)).run s)) :
    Inv q.2 := by
  change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) at hq
  rw [simulateQ_spec_query] at hq
  exact hFit.coin_inv u s hs q hq

private theorem support_evalRAMPhase_of_map_data {ι : Type} {sp : OracleSpec ι} {σ : Type}
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r : ℕ}
    {m₁ m₂ : OracleComp (unifSpec + sp) (List Bool × RAMSnapshot r)}
    (hmap : ((fun res => (res.1, res.2.data)) <$> m₁) = ((fun res => (res.1, res.2.data)) <$> m₂))
    {s : σ} {p : (List Bool × RAMSnapshot r) × σ} (hp : p ∈ support ((simulateQ chal m₁).run s)) :
    ∃ p₀ ∈ support ((simulateQ chal m₂).run s),
      p₀.1.1 = p.1.1 ∧ p₀.1.2.data = p.1.2.data ∧ p₀.2 = p.2 := by
  have hm : ((p.1.1, p.1.2.data), p.2) ∈
      support ((simulateQ chal ((fun res => (res.1, res.2.data)) <$> m₁)).run s) := by
    rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image]
    exact ⟨p, hp, rfl⟩
  rw [hmap, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hm
  obtain ⟨p₀, hp₀, heq⟩ := hm
  simp only [Prod.mk.injEq] at heq
  exact ⟨p₀, hp₀, heq.1.1, heq.1.2, heq.2⟩

private theorem prependBits_init_transfer {ι : Type} {sp : OracleSpec ι} {σ α : Type}
    [BitCodec α] [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w)
    (idA idB : IdentityKey) (x : α) (hxLen : (BitCodec.encode x).length ≤ 512)
    (initP : RAMProgram r) (tInit : ℕ) {L : RAMSnapshot r → σ → Prop} {s : σ}
    (hInit : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        initP tInit (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), x)))).run s), L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : let pre := prependBitsPrelude hr w (BitCodec.encode (idA, idB)) prependMaxXWords
      p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        (pre ++ shiftPC pre.length initP) (pre.length + tInit)
        (RAMSnapshot.empty r) (BitCodec.encode x))).run s)) :
    ∃ snap₀ : RAMSnapshot r, p.1.2.data = snap₀.data ∧ L snap₀ p.2 := by
  have hIdL : (BitCodec.encode (idA, idB)).length = 512 := encode_idKeyPair_length (idA, idB)
  have hPow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hDiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
  obtain ⟨p₀, hp₀, _, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (evalRAMPhase_prependBitsPrelude_data_eq (spec := sp) hr hw RAMMacros.none
      (BitCodec.encode (idA, idB)) (BitCodec.encode x) prependMaxXWords initP tInit
      (by
        simp only [wordsFor, Nat.ne_of_gt (by omega : 0 < w), ↓reduceIte, prependMaxXWords]
        exact Nat.div_le_of_le_mul (by omega))
      (by
        simp only [Fits, hIdL]
        omega)
      (by
        simp only [Fits, prependMaxXWords, hIdL]
        omega)) hp
  exact ⟨p₀.1.2, hd₀.symm, hbs₀ ▸ hInit p₀ hp₀⟩

private theorem prependBits_step_transfer {ι ιG : Type} {sp : OracleSpec ι} {G : OracleSpec ιG}
    {σ : Type} [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w : ℕ} {g : GameWireCodec G}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {L : RAMSnapshot r → σ → Prop}
    (prog : RAMProgram r) (fuel : ℕ) (t : G.Domain) {snap snap₀ : RAMSnapshot r} {s : σ}
    (hd : snap.data = snap₀.data)
    (hStep : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        prog fuel snap₀ (g.encQ t))).run s), WF_in t (g.decR t p₀.1.1) ∧ L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        prog fuel snap (g.encQ t))).run s)) :
    WF_in t (g.decR t p.1.1) ∧ ∃ snap₁, p.1.2.data = snap₁.data ∧ L snap₁ p.2 := by
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (evalRAMPhase_data_congr (spec := sp) w RAMMacros.none prog fuel hd (g.encQ t)) hp
  obtain ⟨hwf, hL'⟩ := hStep p₀ hp₀
  exact ⟨hout ▸ hwf, p₀.1.2, hd₀.symm, hbs₀ ▸ hL'⟩

end SharedDynamicBridges

/-! ## §2. Concrete 1-Stage Dynamic FS Simulations (`#30–#34`) -/

section ConcreteDynFs

private abbrev SlotLenOKB {Pt : Type} [BitCodec Pt] (ℓ k : ℕ)
    (t : (SlotG Pt ℓ).Domain) (r : (SlotCd ℓ Pt).R.denote) : Prop :=
  match t with
  | .inl _ => match r with
    | .inl o => ∀ ct, o = some ct →
        (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ k
    | .inr _ => False
  | .inr _ => match r with
    | .inl _ => False
    | .inr _ => True

private abbrev SlotLenOK {Pt : Type} [BitCodec Pt] (ℓ : ℕ) :=
  SlotLenOKB (Pt := Pt) ℓ (48 * ℓ + 2 ^ 24)

private theorem slotLenOK_of_le {Pt : Type} [BitCodec Pt] {ℓ k : ℕ} (hk : k ≤ 48 * ℓ + 2 ^ 24)
    {t : (SlotG Pt ℓ).Domain} {r : (SlotCd ℓ Pt).R.denote} (hp : SlotLenOKB ℓ k t r) :
    SlotLenOK ℓ t r := by
  rcases t with _ | _
  all_goals rcases r with o | _
  · exact fun ct hct => (hp ct hct).trans hk
  all_goals exact hp

private theorem fsOther_delta_of_cost_le {ℓ n q c : ℕ} (hc : c ≤ 2 ^ 14 * fsQ q + 2 ^ 28) :
    fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta
  omega

private def srcMaxOpE {S : Sig} {O : Ops S} (w : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcMaxOpE w a
  | _, _, .op o a => srcMaxOpE w a + w o
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => srcMaxOpE w a + srcMaxOpE w b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      srcMaxOpE w c + max (srcMaxOpE w a) (srcMaxOpE w b)
  | _, _, .tset c a b => srcMaxOpE w c + srcMaxOpE w a + srcMaxOpE w b
  | _, _, .findB k l p | _, _, .anyB k l p | _, _, .mapB k l p => srcMaxOpE w l + k * srcMaxOpE w p
  | _, _, .foldrB k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpE w f

private def srcMaxOpC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcMaxOpE w e
  | _, _, .bind c k => srcMaxOpC w c + srcMaxOpC w k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      srcMaxOpE w b + max (srcMaxOpC w c) (srcMaxOpC w d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body
  | _, _, .mapM n e body => srcMaxOpE w e + n * srcMaxOpC w body
  | _, _, .consumeFirstM k l p mk => srcMaxOpE w l + k * (srcMaxOpC w p + srcMaxOpE w mk)
  | _, _, .foldM k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpC w f

private theorem maxLIdsC_fsLWire_handle_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) :
    maxLIdsC (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR).handle ≤ 2 := by
  have hRenE : ∀ {O : Ops (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t} (e : Expr (dynExtOps O) Γ t), maxLIdsE (e.renameM ξ) = maxLIdsE e := by
    intro O Γ Δ ξ t e
    induction e generalizing Δ with
    | op o _ ih =>
      rcases o with o | (_ | _)
      all_goals simp [Expr.renameM, maxLIdsE, ih]
    | _ => simp [Expr.renameM, maxLIdsE, *]
  have hRenC : ∀ {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
      {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (c.renameM ξ) = maxLIdsC c := by
    intro O ι T I Γ Δ ξ t c
    induction c generalizing Δ with
    | _ => simp [Comp.renameM, maxLIdsC, *]
  let M := lWireMacroBundleExt (Pt := Pt) ℓ C encT
  let w := fun o => if swNoIdsOf o then 0 else 1
  have hOp : ∀ o, maxLIdsE (M.opMacro o) ≤ w o := fun o => by
    by_cases h : swNoIdsOf o = true
    · simp only [w, h, ↓reduceIte]
      exact (maxLIdsE_eq_zero_of_noLIds _ (noLIdsE_swOpMacroExt_of_noIdsOf (ℓ := ℓ) (Pt := Pt) C encT o h)).le
    · rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
      all_goals
        first
        | exact absurd rfl h
        | exact le_rfl
  have hE : ∀ {Γ t} (e : Expr _ Γ t), maxLIdsE (compilePureExpr M e) ≤ srcMaxOpE w e := by
    intro _ _ e
    induction e with
    | op o _ ih =>
      dsimp only [compilePureExpr, Expr.wkTop1, maxLIdsE, srcMaxOpE]
      rw [hRenE]
      exact Nat.add_le_add ih (hOp o)
    | _ =>
      dsimp only [compilePureExpr, maxLIdsE, srcMaxOpE]
      gcongr
  have hs : ∀ s, maxLIdsC (M.sampMacro s) = 0 := fun _ => maxLIdsC_eq_zero_of_noLIds _ (noLIdsC_liftStaticC _)
  have hq : ∀ g, maxLIdsC (M.queryMacro g) = 0 := fun _ => maxLIdsC_eq_zero_of_noLIds _ (noLIdsC_liftStaticC _)
  have hC : ∀ {Γ t} (c : Comp _ _ Γ t), maxLIdsC (compilePureComp M c) ≤ srcMaxOpC w c := by
    intro _ _ c
    induction c with
    | ret e => exact hE e
    | sample _ e | query _ e =>
      dsimp only [compilePureComp, compWkTop1, maxLIdsC, srcMaxOpC]
      first
      | rw [hRenC, hs, Nat.add_zero]
      | rw [hRenC, hq, Nat.add_zero]
      exact hE e
    | _ =>
      dsimp only [compilePureComp, maxLIdsC, srcMaxOpC]
      gcongr
      all_goals exact hE _
  dsimp only [fsLWireRedAtomicExt, compilePureRed, castHandle]
  refine (hC _).trans ?_
  dsimp only [lWireRedProg, lWireEncC, lWireDecC, wireSlotE, queryWireEncC, queryWireDecC,
    saltOfE, eqSaltE, idsOfE, hdrOfE, eqHdrE, fitPlainE, orE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, srcMaxOpC, srcMaxOpE, w, swNoIdsOf]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
  omega

private theorem lay_of_elim_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S} {ℓ n k : ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (hExtR : ExtR 7 E) (hExtRC : ExtRC 7 EC)
    {cDyn : Comp O I Γ₁ t₁} {cStat : Comp O I Γ₂ t₂}
    (hReq : compReq E EC cDyn ≤ compReq E EC cStat + 32) (hNd : compNodes cStat ≤ k)
    (hk : 7 * k + 32 ≤ 32764) :
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC cDyn) :=
  layoutOK_of_compReq_le <| (hReq.trans (Nat.add_le_add_right
    ((compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC cStat).trans
      (Nat.mul_le_mul_left 7 hNd)) 32)).trans hk

private theorem mkAdvExtRC7 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (fsPadIface ℓ Pt C encT W I_R))
    (hqc : ∀ g, qc.rQ g + 2 ≤ 7 := by
      rintro ((_ | ⟨_, hs⟩ | _) | _)
      all_goals
        first
        | exact nomatch hs
        | exact (by decide : 1 + 2 ≤ 7))
    (hJ : I_R.smp = (fsaeadPubTargetIfaceR ℓ Pt w hw0).smp := by rfl) :
    ExtRC 7 (asmExtCodeC (O := FsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT W w hw0 hJ) qc
      concreteCompMapCfmCode) :=
  asmExtRC _ _ _ (by decide) (fsAdvSampCode_R ℓ Pt C encT W hw0 (by decide) hJ) ⟨hqc⟩
    (concreteCompMapCfmCode_R le_rfl)

/-- Shared parameter context bundled across all concrete 1-stage and 2-stage dynamic FS proofs. -/
private structure FsCtx (Pt : Type) [BitCodec Pt] (ℓ w n : ℕ) where
  hWin : RAMWordWindow w
  hPtL : LawfulBitCodec Pt
  hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k
  P : SessPrimArgs ℓ Pt
  idA : IdentityKey
  idB : IdentityKey
  qep : ℕ
  q : ℕ
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n

section FsCtxSection

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ} (ctx : FsCtx Pt ℓ w n)

local notation "hwPos" => pos_of_ramWordWindow ctx.hWin
local notation "pC" => ctx.P.C
local notation "pEnc" => ctx.P.encT
local notation "pOps" => FsOps ℓ Pt pC pEnc
local notation "fSmp" => fsSampFn ℓ Pt w hwPos
local notation "pLift" => pureOpLiftFs ℓ Pt pC pEnc
local notation "pEmb" => pureOpEmbFs ℓ Pt pC pEnc
local notation "qR" => fsQ ctx.q
local notation "qBud" => ratchetFsAdapterBudgetN qR (ctx.qep + 1)
local notation "rBud" => fsRatchetCostBudgetN qR (ctx.qep + 1)
local notation "idPair" => idsOf ctx.idA ctx.idB
local notation "otherXMax" => fsOtherXMax ℓ n ctx.q
local notation "pE" => fsEMF ℓ Pt pC pEnc w (atomicSignalMsgParseTbl ℓ Pt w)
local notation "pOpB" => fsOpB (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc)
local notation "advEmb" W => TEmbed.mid (sessPrimSpec ℓ Pt) W
local notation "advTbl" W => fsTblAdv ℓ Pt pC pEnc W
local notation "advRt" W => padRestL ℓ Pt W fsCov
local notation "slotI" => slotOtccaTargetIface ℓ Pt
local notation "slotIR" => slotOtccaTargetIfaceR ℓ Pt w hwPos
local notation "slotSurj" => slotOtccaWireSurjR ℓ Pt w hwPos
local notation "slotPadA" => fsSlotPadA ℓ Pt pC pEnc w hwPos n
local notation "slotE0" => slotE ℓ Pt pC pEnc w
local notation "slotEC0" => slotEC ℓ Pt pC pEnc w hwPos n
local notation "coinI" => coinOnlyBaseIface ℓ Pt
local notation "coinIR" => coinOnlyBaseIfaceR ℓ Pt w hwPos
local notation "SlotRed" I => FsRed1 ctx.P I (SlotG Pt ℓ) (SlotCd ℓ Pt) Ty.unit
local notation "SlotExtRed" I =>
  CostedReduction (dynExtOps pOps) I (SlotG Pt ℓ) (SlotCd ℓ Pt) Ty.unit Ty.unit Ty.bool Ty.bool
local notation "SlotDynRed" I => FsRed1 ctx.P I (SlotG Pt ℓ) (SlotCd ℓ Pt) (dynInTy Ty.unit)
local notation "slotClass" => Classes.slot (sessionClassesAbs Pt ℓ w n ctx.q)
local notation "slotQ" => slotQIn (Pt := Pt) ℓ w n
local notation "pubClass" => Classes.pub (sessionClassesAbs Pt ℓ w n ctx.q)
local notation "pubQ" => PubQIn Pt ℓ w n
local notation "R0Inst" => fsCostedRedsInst (Pt := Pt) pC protoSignalCodec ℓ pEnc idPair qR
local notation "cdInst" => dynFsCompileCodeInst ℓ Pt pC pEnc w hwPos n ctx.q
local notation "fsBounds" => fsCostedRedsInst_bounds (Pt := Pt) pC protoSignalCodec ℓ pEnc idPair qR (ctx.qep + 1)

include ctx in
omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hwB35 : 23 * w + 30 ≤ 128 * 35 := by
  have := ctx.hWin.2
  omega

include ctx in
omit [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem slotEnvFits {σ : Ty (atomicSig ℓ Pt)} {s : σ.denote} {t : (SlotG Pt ℓ).Domain}
    (hs : ValFitsW w (aEnc ℓ Pt) σ s) (hQt : slotQ t) :
    EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) :=
  ⟨hs, valFitsW_slotQenc ctx.hWin ctx.hℓ ctx.hW t hQt.1 hQt.2, trivial⟩

section OneStage

attribute [local irreducible] gsupp wireEval

include ctx in
omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem lIdsRhsExtra_fsEMF0_le :
    lIdsRhsExtra pLift (fsEMF0 ℓ Pt pC pEnc w) ctx.idA ctx.idB ≤ 2 ^ 18 := by
  have hw64 := ctx.hWin.1
  have hOK := fsEMF0_opTableOKSize ℓ Pt pC pEnc w hw64
  have hLen : ∀ k : IdentityKey, k.serialize.length = 33 := fun k => by
    simp [IdentityKey.serialize, PublicKey.serialize, k.publicKey.bytes.toList_length]
  have hSer : ∀ k : IdentityKey, (fsEMF0 ℓ Pt pC pEnc w).opX (.inl .idKeySerialize) k ≤ 52326 :=
    fun k => (hOK (.inl .idKeySerialize) (compMFOpB_covers ℓ Pt w hw64 .idKeySerialize rfl) k).trans (by
      have : 274 / w ≤ 5 := Nat.div_le_of_le_mul (by omega)
      dsimp only [atomicFsOps, Ops.sum, Sum.elim_inl, compSz, atomicPureOps, AtomicPureOp.cost,
        Ops.ioW, Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.eval]
      simp only [hLen k]
      omega)
  have hCat : ∀ k1 k2 : IdentityKey,
      (fsEMF0 ℓ Pt pC pEnc w).opX (.inl (.bytesCat 33 33)) (k1.serialize, k2.serialize) ≤ 110160 :=
    fun k1 k2 => (hOK (.inl (.bytesCat 33 33)) (compMFOpB_covers ℓ Pt w hw64 (.bytesCat 33 33) rfl)
        (k1.serialize, k2.serialize)).trans (by
      have hcat_len : (k1.serialize ++ k2.serialize).length = 66 := by
        rw [List.length_append, hLen, hLen]
      rw [show (atomicFsOps ℓ Pt pC pEnc).cost (.inl (.bytesCat 33 33)) = 66 from rfl]
      dsimp only [compSz, Ops.ioW, Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.eval]
      simp only [hLen k1, hLen k2, hcat_len]
      omega)
  dsimp only [lIdsRhsExtra, pureOpLiftFs, exprExtra, Expr.eval, Env.get]
  have hPair := fun a b =>
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (hSer a) 0)
      (Nat.add_le_add_left (hSer b) 0)) (hCat a b)) (by decide : 0 + 52326 + (0 + 52326) + 110160 ≤ 2 ^ 18)
  exact max_le (hPair ctx.idA ctx.idB) (hPair ctx.idB ctx.idA)

private theorem slot1_costs_le {cI cH cF mI mH mF kI kH kF bI bH bF q : ℕ}
    (hI : cI ≤ kI) (hH : cH ≤ kH) (hF : cF ≤ kF) (hmI : mI ≤ bI) (hmH : mH ≤ bH) (hmF : mF ≤ bF)
    (hb : kI + 12 * bI + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      kH + 12 * bH + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      kF + 12 * bF + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28) :
    cI + 12 * mI + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
    cH + 12 * mH + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
    cF + 12 * mF + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 := by
  exact ⟨by omega, by omega, by omega⟩

section Adv1Shared

variable {ιW κ : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}

private structure DynAdv1SimAndCongr (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (WF_in : ∀ t : G.Domain, G.Range t → Prop) {I_R I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : GameWireCodec G) (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (cd : FsAdv1Code ℓ Pt pC pEnc W I_R)
    (RD_R : FsRed1 ctx.P I_R G Cd (dynInTy .unit)) (RS : FsRed1 ctx.P I_src G Cd .unit) : Prop where
  advEqW : ∀ X, K_in X →
    AdvEqW WFit
      (runAdv ctx.P W g (dId, ()) () w qR qR qBud
        (cd.compile ℓ Pt pC pEnc w RD_R) (fun _ => X) ((ctx.idA, ctx.idB), ()))
      (RS.eval (fun _ => X) ())
  congr : ∀ {X X' : OracleComp (unifSpec + G) Bool}, K_in X' → AdvEqW WF_in X X' →
      let prog := prependConstIds w (BitCodec.encode (ctx.idA, ctx.idB)) (cd.compile ℓ Pt pC pEnc w RD_R)
      AdvEqW WFit (runAdv ctx.P W g () () w qR qR qBud prog (fun _ => X) ())
        (runAdv ctx.P W g () () w qR qR qBud prog (fun _ => X') ())

private theorem dynAdv1_of_simW [∀ t, Inhabited (G.Range t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I} (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {Q_dsl : G.Domain → Prop} {g : GameWireCodec G} {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {cd : FsAdv1Code ℓ Pt pC pEnc W (reSampI I f)} (hB35 : cd.B = 35)
    {RD : FsRed1 ctx.P I G Cd (dynInTy .unit)} {RS : FsRed1 ctx.P I G Cd .unit} (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : (AdvLift1 ctx.P f RD).init.eval (.cons ((ctx.idA, ctx.idB), ()) .nil) =
      (fun p => (p.1, proj p.2)) <$> (AdvLift1 ctx.P f RS).init.eval (.cons () .nil))
    (hHandleEv : ∀ s qv, (AdvLift1 ctx.P f RD).handle.eval (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$> (AdvLift1 ctx.P f RS).handle.eval (.cons s (.cons qv .nil)))
    (hFinEv : ∀ s b, (AdvLift1 ctx.P f RD).finish.eval (.cons (proj s) (.cons b .nil)) =
      (AdvLift1 ctx.P f RS).finish.eval (.cons s (.cons b .nil)))
    {A : AnsPred (AdvPadI ctx.P W I f)} {Q_in : G.Domain → Prop}
    {Q : ∀ g' : (AdvPadI ctx.P W I f).Tag, ((AdvPadI ctx.P W I f).dom g').denote → Prop}
    {Reach : ℕ → RD.σ.denote → Prop}
    (hh : @RedHolesRBG _ _ _ _ (AdvPadI ctx.P W I f) _ G Cd (dynInTy .unit) .unit .bool .bool
      (fsPadSurj ℓ Pt pC pEnc W (reSampI I f) hI).domCodec
      (fsPadSurj ℓ Pt pC pEnc W (reSampI I f) hI).pairCodec
      cd.B w RAMMacros.none (aEnc ℓ Pt) A Q_in cd.E cd.EC (AdvLift1 ctx.P f RD) cd.rc
      ((advWire ℓ Pt W g (dId, ()) ()).withBridge (wireBridgeT (AdvPadI ctx.P W I f)))
      (fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n ctx.q) qR (AdvLift1 ctx.P f RD).σ m snap s)
      Reach ((ctx.idA, ctx.idB), ()) qR)
    (hQi : compQFit A Q (AdvLift1 ctx.P f RD).init (.cons ((ctx.idA, ctx.idB), ()) .nil))
    (hQs : ∀ m t s, m < qR → Q_in t → Reach (m + 1) s →
      compQFit A Q (AdvLift1 ctx.P f RD).handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQf : ∀ m s b, m ≤ qR → Reach m s → compQFit A Q (AdvLift1 ctx.P f RD).finish (.cons s (.cons b .nil)))
    (hdflt : ∀ g' x', Q g' x' → A g' x' ((AdvPadI ctx.P W I f).dec g' x'
      (advDflt ℓ Pt W ((AdvPadI ctx.P W I f).enc g' x'))))
    (hPrim : ∀ o x' v, fsCovPrimAns ℓ Pt n o v → A (.inl (.inl o)) x' v)
    (hQ_r : ∀ r x', Q (.inr r) x' → False)
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' → ∀ y : W.Range (hI.toQ g₀ x'),
      WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    (hK : ∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qR ∧ AllGameQueries Q_in X)
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X) (hFitR : DslRedWFit WFit WF_in Q_dsl qR RS)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qR ≤ qR)
    (hcc : RS.totalCost qR ≤ qBud) (hDef : ∀ t, WF_in t default) :
    DynAdv1SimAndCongr ctx WFit WF_in g K_in cd (reSampR f RD) RS := by
  let J := AdvPadI ctx.P W I f
  let pS := padWireSurj ℓ Pt W (fsCovAdv ℓ Pt pC pEnc W) (reSampI I f) hI
  let _ := pS.domCodec
  let _ := pS.pairCodec
  let RD_lift := AdvLift1 ctx.P f RD
  have hB : 28 ≤ cd.B := hB35 ▸ by decide
  have hwB : 23 * w + 30 ≤ 128 * cd.B := hB35 ▸ hwB35 ctx
  have hEvalEq := fun Adv =>
    costedRed_eval_of_phase_map RD_lift (AdvLift1 ctx.P f RS) proj ((ctx.idA, ctx.idB), ()) ()
      hInitEv hHandleEv hFinEv Adv
  have hPrimInl : ∀ o x', Q (.inl (.inl o)) x' → ∀ u ∈ support (ctx.P.simAdv W (J.enc (.inl (.inl o)) x')),
      A (.inl (.inl o)) x' (J.dec (.inl (.inl o)) x' u) := fun o x' _ u hu =>
    hPrim o x' _ (fsCovPrimAns_simAdv ctx.hℓ ctx.P W o x' u hu)
  have hPrimRest : ∀ r x', Q (.inr r) x' → ∀ u ∈ support (ctx.P.simAdv W (J.enc (.inr r) x')),
      A (.inr r) x' (J.dec (.inr r) x' u) := fun r x' h _ _ => (hQ_r r x' h).elim
  refine ⟨fun X hX => ?_, fun {X X'} hX' hXX' => ?_⟩
  · obtain ⟨hQ, hG⟩ := hK X hX
    have hY := liftRed_advCls_queryBound (I := reSampI I f) _ (fsTblAdv_one_le_cost pC pEnc W)
      (fsTblAdv_advCls0_false pC pEnc W) hIU (reSampR f RS) (totalQueries_reSampR f RS _ _ _ ▸ hqOut)
      (totalCost_reSampR f RS _ ▸ hcc) (fun _ => X) () (fun _ => hQ)
    have hXwire := compileJ_eval_wire (J := J) (B := cd.B) (w := w) (M := RAMMacros.none)
      (E := cd.E) (EC := cd.EC) RD_lift cd.rc (WireIso.ofSurj pS)
      (advWire ℓ Pt W g (dId, ()) ()) (pad_bridgeCompat hI hIU) (fun _ => X) ((ctx.idA, ctx.idB), ()) qR
    have hRS_ev := liftRestRed_eval (I := reSampI I f) (Emb := advEmb W) (tbl := advTbl W)
      (stbl := noStbl (reSampI I f)) (Rt := advRt W) (reSampR f RS) (fun _ => X) ()
    have hcap_dsl := capQ_eq_self (advCls ℓ Pt ιW) ![qR, qBud] (advDflt ℓ Pt W)
      (RD_lift.eval (fun _ => X) ((ctx.idA, ctx.idB), ())) fun j => (hEvalEq _ ▸ hRS_ev ▸ hY j)
    have hsim_dsl : simulateQ (ctx.P.simAdv W) (RD_lift.eval (fun _ => X) ((ctx.idA, ctx.idB), ())) =
        (reSampR f RS).eval (fun _ => X) () :=
      (congrArg (simulateQ (ctx.P.simAdv W)) ((hEvalEq _).trans hRS_ev)).trans
        (simulateQ_liftRed_eval (ansOK_fsTbl_simAdv ctx.P W (reSampI I f)) (reSampR f RS) _ ())
    have hqz : ∀ {Γ t} (c : Comp pOps J Γ t), c.queries (fun _ => 0) (fun _ => 0) = 0 := fun c => by
      induction c with
      | _ => simp [Comp.queries, *]
    intro σ impl Inv hc hFit s₀ hs₀
    have hCore := compileRedB_eval_eqR_stateful_q_gen RD_lift cd.rc _ _ Reach ((ctx.idA, ctx.idB), ()) qR 0 Q
      (fun _ => 0) (fun _ => 0) hh hB hwB (wireBridgeT_toQueryImpl J) hQi hQs hQf
      (by
        dsimp only [RD_lift, CostedReduction.totalQueries]
        rw [hqz, hqz, hqz]
        omega)
      (fun _ => X) (fun _ => hQ) (fun _ => hG)
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ ctx.P.simAdv W)) (fun _ bs => Inv bs.2)
      (answersInSInvQ_fsCapChalS ctx.P hI hIU hdflt hPrimInl hPrimRest hChal hFit) (![qR, qBud], s₀) hs₀
    have hRunEq : (simulateQ impl (runAdv ctx.P W g (dId, ()) () w qR qR qBud
          (cd.compile ℓ Pt pC pEnc w (reSampR f RD)) (fun _ => X) ((ctx.idA, ctx.idB), ()))).run s₀ =
        (simulateQ impl ((reSampR f RS).eval (fun _ => X) ())).run s₀ := by
      unfold runAdv FsAdv1Code.compile
      rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, hXwire]
      exact (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans (by
        rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl])
    rw [hRunEq]
    exact AdvEq.toAdvEqW (by
      unfold AdvEq
      rw [← (QueryImpl.ext hIU : (QueryImpl.mk fun n => I.fwdU n) = advCoin W)]
      exact eval_reSampR f hf RS _ ()) σ impl Inv hc hFit s₀ hs₀
  · refine ramAdv1CongrOK_advEqW (Q_in := fun t => Q_in t ∧ Q_dsl t) ?_ hDef
      (allGameQueries_and (hK X' hX').2 (hKDsl X' hX')) hXX'
    intro σ impl Inv hcW hFit
    obtain ⟨InvR, hInvRCoin, hInvRInit, hInvRStep⟩ := hFitR.step_fit hFit
    let R_ram := compileRedB cd.B w cd.E cd.EC RD_lift cd.rc
    have hr : 6 ≤ R_ram.r := Nat.le_of_ble_eq_true rfl
    let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ ctx.P.simAdv W)
    have hPhaseEq := fun {r : ℕ} p fuel snap bs_in => evalRAMPhase_transport_bridge (J := J)
      (WireIso.ofSurj pS) (pad_bridgeCompat (c := fsCovAdv ℓ Pt pC pEnc W) hI hIU) chal₀
      (w := w) (r := r) p fuel snap bs_in
    have hAnsChal := answersInSInvQ_fsCapChalS ctx.P hI hIU hdflt hPrimInl hPrimRest hChal hFit
    let h0 := RS.handle.queries (fun _ => 1) (fun _ => 0)
    let h1 := RS.handle.cost
    let i0 := RS.init.queries (fun _ => 1) (fun _ => 0)
    let i1 := RS.init.cost
    have hiqOut : i0 + qR * h0 ≤ qR := Nat.le_of_add_right_le hqOut
    have hicc : i1 + qR * h1 ≤ qBud := by
      have hm := Nat.mul_le_mul_left qR ((le_max_right I.uCost (h1 + Cd.codecCost)).trans' (Nat.le_add_right h1 _))
      dsimp only [CostedReduction.totalCost, i1, h1] at hcc hm ⊢
      omega
    obtain ⟨XI, gI, bXI⟩ := hh.gInit hB hwB
    obtain ⟨XS, gS, bXS⟩ := hh.gStep hB hwB
    let LInv : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop := fun fuel snap bs =>
      Inv bs.2 ∧ fuel * h0 ≤ bs.1 0 ∧ fuel * h1 ≤ bs.1 1 ∧
        ∃ sR : RS.σ.denote, InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n ctx.q) qR RD_lift.σ fuel snap (proj sR) ∧
          Reach fuel (proj sR) ∧ InvR fuel sR bs.2
    have hQB := fun {Γ t} (c : Comp _ _ Γ t) ρ => liftC_advCls_reSampC_queryBound f
      (advTbl W) (fsTblAdv_one_le_cost pC pEnc W) (fsTblAdv_advCls0_false pC pEnc W) hIU c ρ
    let chal := chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    dsimp only [FsAdv1Code.compile, RD_lift, R_ram] at hr ⊢
    simp only [prependConstIds, hr, ↓reduceDIte]
    refine ⟨PrependSnap LInv,
      fun fuel _ _ s u q ⟨s₀, hd, hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ hq =>
        ⟨s₀, hd, implWFit_advCoin_inv hFit u hInvS hq, hb0, hb1, sR, hInvN, hRch,
          hInvRCoin fuel u sR s q hInvR hInvS hq⟩,
      fun s₀ hs₀ _ hp => prependBits_init_transfer chal hr ctx.hWin.1 ctx.idA ctx.idB ()
        (by simp [encode_unit_length]) R_ram.initP R_ram.tInit (fun p hp0 => ?_) hp,
      fun fuel' hlt t ht _ bs ⟨_, hd, hL⟩ _ hp =>
        prependBits_step_transfer chal R_ram.handleP _ t hd (fun p hp0 => ?_) hp⟩
    · rw [hPhaseEq] at hp0
      obtain ⟨q₀, hgs, hSimI, hRem, _, hInvN0⟩ := phase_step_adv_support (P := ctx.P) hf (funext hIU) hcW A Q hAnsChal
        RD_lift.init _ RS.init _ (fun q => (q.1, proj q.2)) hInitEv id
        (phaseOK_coup w RAMMacros.none (aEnc ℓ Pt) A _ _ _ _ _ _ _ _
          (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit)
          (implA _ A) (answersIn_implA A))
        hQi ![i0, i1] (hQB RS.init _)
        (Fin.forall_fin_two.mpr ⟨Nat.le_of_add_right_le hiqOut, Nat.le_of_add_right_le hicc⟩) hs₀ hp0
      rw [id_map] at hgs
      obtain ⟨hInvR0, hInvS0⟩ := hInvRInit s₀ hs₀ (q₀, p.2.2) hSimI
      exact ⟨hInvS0, (Nat.le_sub_of_add_le' hiqOut).trans (hRem 0), (Nat.le_sub_of_add_le' hicc).trans (hRem 1),
        q₀.2, hInvN0, hh.reachInit _ hgs, hInvR0⟩
    · obtain ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ := hL
      erw [hPhaseEq] at hp0
      rw [Nat.succ_mul] at hb0 hb1
      obtain ⟨⟨ans, sR'⟩, hgs, hSimH, hRemH, hDecEq, hInvN'⟩ := phase_step_adv_support (P := ctx.P) hf (funext hIU) hcW
        A Q hAnsChal RD_lift.handle _ RS.handle _ (fun q => (q.1, proj q.2)) (hHandleEv sR (Cd.qenc t)) id
        (phaseOKG_coup w RAMMacros.none (aEnc ℓ Pt) A _ _ _ _ _ _ _ _
          (phaseOKG_of_genOKC gS cd.rc.step hh.reqStep _ _ _ (bXS fuel' t _ (proj sR) hlt ht.1 hInvN hRch) _ _
            (hh.dsStep fuel' t _ (proj sR) hlt ht.1 hInvN hRch)
            (hh.fitsStep fuel' t _ (proj sR) hlt ht.1 hInvN hRch))
          (implA _ A) (answersIn_implA A))
        (hQs fuel' t (proj sR) hlt ht.1 hRch) ![h0, h1] (hQB RS.handle _)
        (Fin.forall_fin_two.mpr ⟨Nat.le_of_add_left_le hb0, Nat.le_of_add_left_le hb1⟩) hInvS hp0
      rw [id_map] at hgs
      have hImplSupp : ((Cd.rdec t ans, sR'), p.2.2) ∈
          support ((simulateQ impl ((RS.impl (.inr t)).run sR)).run bs.2) := by
        change _ ∈ support ((simulateQ impl (RS.handle.eval _ >>= fun q => pure (Cd.rdec t q.1, q.2))).run bs.2)
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
        exact ⟨((ans, sR'), p.2.2), hSimH, by simp⟩
      obtain ⟨hWF_ans, hInvR', hInvS'⟩ := hInvRStep fuel' hlt t ht.2 sR bs.2 hInvR hInvS _ hImplSupp
      exact ⟨(show g.decR t p.1.1 = Cd.rdec t ans from hDecEq) ▸ hWF_ans, hInvS',
        (Nat.le_sub_of_add_le hb0).trans (hRemH 0), (Nat.le_sub_of_add_le hb1).trans (hRemH 1),
        sR', hInvN', hh.reachStep fuel' (proj sR) hlt hRch t ht.1 _ hgs, hInvR'⟩

end Adv1Shared

private theorem dynPubRed_rbg :
    let hI := fsaeadPubWireSurjR ℓ Pt w hwPos
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hwPos
    let I_pad := fsPadIface ℓ Pt pC pEnc (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt pC pEnc (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt pC pEnc (FsPubG Pt ℓ) I_R hI
    let EC_pub := asmExtCodeC (O := pOps) (fsAdvSampCode ℓ Pt pC pEnc (FsPubG Pt ℓ) w hwPos)
      (fsaeadPubQC ℓ Pt pC pEnc w hwPos n ctx.q) concreteCompMapCfmCode
    let RL_dyn : FsRed1 ctx.P I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) :=
      AdvLift1 ctx.P fSmp (dynFsPubRed ℓ pC pEnc)
    RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt pC pEnc w hwPos n ctx.q)
      (fun t => fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) pE EC_pub RL_dyn
      (nativeRC pE EC_pub RL_dyn (dynFsPubCC ℓ Pt w hwPos n ctx.q) (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsPubXMax ℓ n ctx.q) (fsPubXMax ℓ n ctx.q) (fsPubXMax ℓ n ctx.q))
      ((advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) (dId, ()) ()).withBridge (wireBridgeT I_pad))
      (fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n ctx.q) qR RL_dyn.σ m snap s)
      (fun _ _ => True) ((ctx.idA, ctx.idB), ()) qR := by
  intro hI I_R I_pad _ _ EC_pub RL_dyn
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec ctx.hPtF
  let A := fsPubPadA ℓ Pt pC pEnc w hwPos n ctx.q
  have hRD : dynFsPubRed (Pt := Pt) ℓ pC pEnc = prependIdsRed (fsPubRedAtomic (Pt := Pt) pC ℓ pEnc) := by
    simp only [dynFsPubRed, ctx.hℓ, ↓reduceIte]
  let RL0 := AdvLift1 ctx.P fSmp (fsPubRedAtomic (Pt := Pt) pC ℓ pEnc)
  let RD : FsRed1 ctx.P I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) :=
    ⟨.bool, .bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false))), RL0.handle, .ret (.var (.succ .zero))⟩
  have hEq : RL_dyn = RD := by
    dsimp only [RL_dyn, RD, RL0, AdvLift1]
    rw [hRD]
    rfl
  have hGen' : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A pE EC_pub RD :=
    hEq ▸ (dynPubRed_gen_session (qep := ctx.qep) ctx.hWin ctx.hPtL ctx.hPtF pC pEnc ctx.hℓ ctx.hq32 ctx.hW :
      RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A pE EC_pub RL_dyn)
  clear_value RL_dyn
  subst hEq
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA ctx.hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ ctx.q g₀, fun _ _ h => h.1⟩) (fun _ _ _ h => h)
  have hExtR : ExtR 7 pE := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) ctx.hWin.1 pC pEnc
  have hExtRC : ExtRC 7 EC_pub := mkAdvExtRC7 hwPos pC pEnc (FsPubG Pt ℓ) _
  have hQAdm := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hwPos _ _ _ _ _ _ hQAdm
  let qDesLen := phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hwPos _ _ _ _ _ _ hQAdm
  let hqD := phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hwPos _ _ _ _ _ _ hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (SlotCd ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] := .inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w [])
  let rU := toUnitInRed (dUnitE pC pEnc) RD
  have hTDTS : 2 ^ 17 ≤ fsPubTD ℓ n ∧ 2 ^ 10 ≤ fsPubTS ℓ n ctx.q := by
    unfold fsPubTD fsPubTS
    omega
  have hPubΔ : ∀ {c : ℕ}, c ≤ 40 * ℓ + 2 ^ 18 →
      fsPubTD ℓ n + (35 * c + fsPubXMax ℓ n ctx.q) ≤ fsDelta ℓ n ctx.q := fun hc => by
    unfold fsPubTD fsPubXMax fsDelta
    omega
  have mkLay := fun {Γ t} (c : Comp pOps I_pad Γ t) {k : ℕ} (hN : compNodes c ≤ k) (hk : 7 * k ≤ 32764) =>
    layoutOK_of_compReq_le (ℓ := ℓ) (n := n) <|
      ((compReq_le_nodes pE EC_pub (by decide : 4 ≤ 7) hExtR hExtRC c).trans (Nat.mul_le_mul_left 7 hN)).trans hk
  have hXI := compXB_exactX A pE EC_pub hFin RD.init
  have hXF := compXB_exactX A pE EC_pub hFin RD.finish
  let cd0 := fsCompileCodeInst ℓ Pt pC ctx.idA ctx.idB pEnc w hwPos n ctx.q
  have hStepCodeEq : compilePhase w pE EC_pub (nativeRC pE EC_pub RD (dynFsPubCC ℓ Pt w hwPos n ctx.q)
        (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n ctx.q) (fsPubXMax ℓ n ctx.q) (fsPubXMax ℓ n ctx.q)).step
        RD.handle =
      compilePhase w cd0.pubRed.E cd0.pubRed.EC (nativeRC cd0.pubRed.E cd0.pubRed.EC RL0
        (fsPubCC ℓ Pt w hwPos n ctx.q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n ctx.q) (fsPubXMax ℓ n ctx.q)
        (fsPubXMax ℓ n ctx.q)).step RL0.handle := rfl
  exact RedHolesRBG.ofRB (NatCodecHolesRB.toRB
    { hw0 := hwPos
      extOK := fsEMF_extOKOn_false ℓ Pt pC pEnc (atomicSignalMsgParseTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen'
      xInit := ⟨_, hXI, by
        dsimp only [RD, exactX, exprExtra]
        exact (Nat.zero_add _).le.trans (csSup_le' fun _ ⟨_, _, hv⟩ => hv ▸ Nat.zero_le _)⟩
      xStep := ⟨_, compXB_exactX A pE EC_pub hFin RD.handle, fun _ t _ ended _ ⟨hqf, hNat⟩ _ _ => by
        dsimp only [RD]
        exact pub_xStep hwPos ctx.hWin.2 pC ctx.idA ctx.idB pEnc ended t hqf ctx.hWin ctx.hℓ ctx.hW hNat⟩
      xFin := ⟨_, hXF, fun _ _ _ _ _ _ _ => Nat.zero_le _⟩
      layInit := mkLay RD.init (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes RD.init) 30 = true)) (by decide)
      layStep := by
        dsimp only [RD]
        exact mkLay RL0.handle (pubHandle_nodes (Pt := Pt) (ℓ := ℓ) hwPos pC pEnc) (by decide)
      layFin := mkLay RD.finish (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes RD.finish) 20 = true)) (by decide)
      width := hmax_fs_fits ctx.hWin ctx.hℓ ctx.hW (le_rfl : fsPubTS ℓ n ctx.q ≤ _)
      ΔInit := hPubΔ ((Nat.le_of_ble_eq_true (rfl : Nat.ble RD.init.cost 30 = true)).trans (by omega))
      ΔStep := by
        dsimp only [RD]
        exact hPubΔ ((pubHandle_cost hwPos pC pEnc).trans (by omega))
      ΔFin := hPubΔ ((Nat.le_of_ble_eq_true (rfl : Nat.ble RD.finish.cost 20 = true)).trans (by omega))
      desInit := desInit_dynOneStage hI (gameOf (FsG Pt ℓ)) ctx.hWin pE EC_pub RD qDes qDesLen hqD
        rSer (fsPubTD ℓ n) (fsPubTS ℓ n ctx.q) (fsPubXMax ℓ n ctx.q) hPtEq ctx.hℓ ctx.hW hTDTS.1 ctx.idA ctx.idB
      desStep := desStep_pub ctx.hWin hPtEq ctx.hℓ ctx.hW pE EC_pub rU
      desFin := desFin_oneStage hI (gameOf (FsG Pt ℓ)) ctx.hWin hPtEq ctx.hℓ ctx.hW pE EC_pub rU
        qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n ctx.q) (fsPubXMax ℓ n ctx.q)
        ((by decide : 2 ^ 16 ≤ 2 ^ 17).trans hTDTS.1)
      serInit := serInit_dynOneStage hI (gameOf (FsG Pt ℓ)) ctx.hWin pE EC_pub RD qDes qDesLen hqD
        rSer (fsPubTD ℓ n) (fsPubTS ℓ n ctx.q) (fsPubXMax ℓ n ctx.q) hTDTS.2 (hGen'.init hXI).1
      serStep := fun m t s hm hQ _ => by
        dsimp only [RD]
        obtain ⟨P_out, Out, hP, hSer0, hDec0⟩ := pub_serStep (qep := ctx.qep) (Δ := fsDelta ℓ n ctx.q) ctx.hWin
          ctx.hPtL ctx.hPtF pC ctx.idA ctx.idB pEnc ctx.hℓ ctx.hq32 ctx.hW m t s hm hQ trivial
        rw [hStepCodeEq]
        exact ⟨P_out, Out, hP, hSer0, hDec0⟩
      serFin := fun _ _ _ _ _ =>
        let ⟨P_out, Out, hP, hSer, hDec⟩ := serFin_oneStage hI (gameOf (FsG Pt ℓ)) ctx.hWin A pE EC_pub rU
          qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n ctx.q) (fsPubXMax ℓ n ctx.q) hTDTS.2 (hGen'.finish hXF).1
        ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
      fitsInit := ⟨trivial, fun _ h => by
        unfold wireEval at h
        cases mem_gsupp_pure h
        exact ⟨trivial, trivial, trivial⟩⟩
      fitsStep := fun m t snap s hm hQ hInv _ => by
        dsimp only [RD]
        exact pub_fitsStep (qep := ctx.qep) (Δ := fsDelta ℓ n ctx.q) ctx.hWin pC pEnc ctx.hℓ ctx.hW m t snap s hm hQ
          hInv trivial
      fitsFin := fun _ _ _ _ _ _ _ => trivial
      reachInit := fun _ _ => trivial
      reachStep := fun _ _ _ _ _ _ _ _ => trivial } (by decide) (hwB35 ctx))

private theorem dynPubRed_simAndCongr :
    DynAdv1SimAndCongr ctx (fsWF_pub Pt ℓ w ctx.q) (sharedWF_fs Pt ℓ w n ctx.q)
      (gameOf (FsG Pt ℓ)) (sessionClassesAbs Pt ℓ w n ctx.q).fs (cdInst).pubRed
      (reSampR fSmp (dynFsPubRed (Pt := Pt) ℓ pC pEnc)) (R0Inst).pubRed := by
  let hI := fsaeadPubWireSurjR ℓ Pt w hwPos
  let I_R := fsaeadPubTargetIfaceR ℓ Pt w hwPos
  let I_pad := fsPadIface ℓ Pt pC pEnc (FsPubG Pt ℓ) I_R
  let A := fsPubPadA ℓ Pt pC pEnc w hwPos n ctx.q
  let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
    fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
  have hRD : dynFsPubRed (Pt := Pt) ℓ pC pEnc = prependIdsRed (fsPubRedAtomic (Pt := Pt) pC ℓ pEnc) := by
    simp only [dynFsPubRed, ctx.hℓ, ↓reduceIte]
  have hR0 : (R0Inst).pubRed = fsPubRedAtomic (Pt := Pt) pC ℓ pEnc := by
    simp only [fsCostedRedsInst, ctx.hℓ, ↓reduceIte]
  have hAnsChal : ∀ g₀ x', True → ∀ y, fsWF_pub Pt ℓ w ctx.q (hI.toQ g₀ x') y →
      A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y) := fun g₀ x' _ y hWF => by
    have hcap := congrArg Sigma.fst ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x') ▸ hWF.2.1
    have hlay := fsaeadPub_ans_layEnc g₀ x' ((fsaeadPubWireBij ℓ Pt).ansBack g₀ x' y)
    rw [(fsaeadPubWireBij ℓ Pt).fwd_back g₀ x' y] at hlay
    exact ⟨hlay.symm ▸ hcap, hWF.2.2 g₀ x' rfl, hWF.1 g₀ x' rfl⟩
  have hAnsDflt : ∀ g' x', g'.isLeft = true →
      A g' x' (I_pad.dec g' x' (advDflt ℓ Pt (FsPubG Pt ℓ) (I_pad.enc g' x'))) := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) x' _
    · exact fsCovPrimAns_dflt o x'
    · exact nomatch hs
    · rw [advDflt_congr_heq ℓ Pt (FsPubG Pt ℓ) ((fsPadSurj ℓ Pt pC pEnc (FsPubG Pt ℓ) _ hI).enc_eq _ x')
        _ _ ((fsPadSurj ℓ Pt pC pEnc (FsPubG Pt ℓ) _ hI).dec_heq _ x')]
      exact hAnsChal g₀ x' trivial default (fsWF_pub_default ℓ w ctx.q _)
    · exact Bool.noConfusion ‹_›
  have hRBG := dynPubRed_rbg ctx
  dsimp only at hRBG
  have hQ_red := redQueriesIn_liftRestRed_isLeft (advEmb (FsPubG Pt ℓ)) (advTbl (FsPubG Pt ℓ))
    (noStbl I_R) (advRt (FsPubG Pt ℓ)) (reSampR fSmp (dynFsPubRed (Pt := Pt) ℓ pC pEnc))
  have hb := (fsBounds).1
  let RL0 := AdvLift1 ctx.P fSmp (fsPubRedAtomic (Pt := Pt) pC ℓ pEnc)
  let RD_l := AdvLift1 ctx.P fSmp (prependIdsRed (fsPubRedAtomic (Pt := Pt) pC ℓ pEnc))
  have hInitEv : RD_l.init.eval (.cons ((ctx.idA, ctx.idB), ()) .nil) = RL0.init.eval (.cons () .nil) := by
    change (pure () >>= fun _ => pure ((), false)) = _
    exact pure_bind () _
  have hFitPub := pubRed_dslRedWFit ctx.hWin ctx.hℓ ctx.hq32 ctx.hW pC ctx.idA ctx.idB pEnc qR
  dsimp only [dynFsCompileCodeInst]
  rw [hRD] at hRBG hQ_red ⊢
  rw [hR0] at hFitPub hb ⊢
  exact dynAdv1_of_simW ctx (atomicSampR_deq w hwPos) hI (fsaeadPubTargetIface_fwdU ℓ Pt) rfl id
    (hInitEv.trans (id_map _).symm) (fun _ _ => (id_map _).symm) (fun _ _ => rfl)
    (A := A) (Q_in := Q_in) (Q := fun g' _ => g'.isLeft = true) (Reach := fun _ _ => True)
    hRBG (compQFit_of_queriesIn _ _ hQ_red.init) (fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.handle)
    (fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.finish) hAnsDflt (fun _ _ _ h => h)
    (fun _ _ h => Bool.noConfusion h) (fun g₀ x' _ y hWF => hAnsChal g₀ x' trivial y hWF)
    (fun _ hX => fsClass_unpack hX) (fun _ hX => hX.2.1) hFitPub hb.2.2.1 hb.1 (sharedWF_fs_default ℓ w n ctx.q)

section Slot1Helpers

variable {ιW : Type} {W : OracleSpec ιW}
  {I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I_src}

local notation "I_R" => reSampI I_src f
local notation "padI" => AdvPadI ctx.P W I_src f
local notation "advTrI" =>
  elimDynInit_transfer pEmb ctx.hWin I_src f (advEmb W) (advTbl W) (fsTblAdv_pure_false W) (advRt W)
local notation "advTrH" =>
  elimDynHandle_transfer pEmb ctx.hWin I_src f (advEmb W) (advTbl W) (fsTblAdv_pure_false W) (advRt W)
local notation "advTrF" =>
  elimDynFinish1_transfer pEmb ctx.hWin I_src f (advEmb W) (advTbl W) (fsTblAdv_pure_false W) (advRt W)

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private abbrev SlotReachD {R_ext : SlotExtRed I_src} {R_stat : SlotRed I_src}
    (Reach0 : ℕ → R_stat.σ.denote → Prop) : ℕ → (R_ext.σ.prod (IdsT ℓ Pt)).denote → Prop :=
  fun rem ⟨s, ids⟩ => (ctx.idA, ctx.idB) = ids ∧ ∃ s0 : R_stat.σ.denote, HEq s s0 ∧ Reach0 rem s0

private abbrev slotNativeCode (E0 : ExtCode pOps) (EC0 : ExtCodeC pOps padI) (RL : SlotDynRed padI) :
    FsAdv1Code ℓ Pt pC pEnc W I_R :=
  { B := 35
    E := E0
    EC := EC0
    rc := nativeRC E0 EC0 RL (dynFsSlotCC ℓ Pt w hwPos n ctx.q) (fsFB ℓ n) (fsHB ℓ n) fsDst
      otherXMax otherXMax otherXMax }

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private abbrev fsExtCodeOf (withSigParse : Bool) : ExtCode pOps :=
  match withSigParse with
  | true => pE
  | false => fsEMF0 ℓ Pt pC pEnc w

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private structure Slot1FitsReach (A : AnsPred padI)
    (RL0 : CostedReduction pOps padI (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    (Reach0 : ℕ → RL0.σ.denote → Prop) : Prop where
  fitsInit : compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil)
  fitsStep : ∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
    compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
  fitsFin : ∀ rem s b, rem ≤ qR → Reach0 rem s →
    compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp padI A (wireEval RL0.init (.cons () .nil)), Reach0 qR v.2
  reachStep : ∀ rem s, rem < qR → Reach0 (rem + 1) s → ∀ t, slotQ t →
    ∀ v ∈ gsupp padI A (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), Reach0 rem v.2

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem slot_lay_of_phases (withSigParse : Bool) (sc : SampCode padI) (qc : QueryCode padI)
    (hExtR : ExtR 7 (fsExtCodeOf ctx withSigParse))
    (hExtRC : ExtRC 7 (asmExtCodeC (O := pOps) sc qc concreteCompMapCfmCode))
    {R_ext : SlotExtRed I_src} {R_stat : SlotRed I_src}
    (hInst : instDynRed pLift ctx.idA ctx.idB R_ext = R_stat)
    (hNoI : noLIdsC R_ext.init = true) (hNoF : noLIdsC R_ext.finish = true)
    {nI nF : ℕ} (hNI : compNodes (AdvLift1 ctx.P f R_stat).init ≤ nI)
    (hNF : compNodes (AdvLift1 ctx.P f R_stat).finish ≤ nF)
    (hBIF : 7 * nI + 32 ≤ 32764 ∧ 7 * nF + 32 ≤ 32764)
    (hHandle : let E := fsExtCodeOf ctx withSigParse
      let EC := asmExtCodeC (O := pOps) sc qc concreteCompMapCfmCode
      let RL0 := AdvLift1 ctx.P f R_stat
      (noLIdsC R_ext.handle = true ∧
        ((∃ nH, compNodes RL0.handle ≤ nH ∧ 7 * nH + 32 ≤ 32764) ∨
         (∃ encArm decArm nE nD, RL0.handle = .caseSum (.var (.succ .zero)) encArm decArm ∧
           compNodes encArm ≤ nE ∧ compNodes decArm ≤ nD ∧ 7 * nE + 3 ≤ 25000 ∧ 7 * nD + 3 ≤ 25000))) ∨
      (compReq E EC (AdvLift1 ctx.P f (elimDynRed pLift R_ext)).handle ≤
          7 * cDepth (AdvLift1 ctx.P f (elimDynRed pLift R_ext)).handle ∧
        ∃ dH, cDepth RL0.handle ≤ dH ∧ 7 * (4 * dH + 16) ≤ 32764)) :
    let E := fsExtCodeOf ctx withSigParse
    let EC := asmExtCodeC (O := pOps) sc qc concreteCompMapCfmCode
    let RL_dyn := AdvLift1 ctx.P f (elimDynRed pLift R_ext)
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC RL_dyn.init) ∧
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC RL_dyn.handle) ∧
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC RL_dyn.finish) := by
  subst hInst
  let E := fsExtCodeOf ctx withSigParse
  let EC := asmExtCodeC (O := pOps) sc qc concreteCompMapCfmCode
  have hReqPh := compReq_elimDynPhases_fs_le_gen ctx.hWin.1 pC pEnc withSigParse I_src f
    (advEmb W) (advTbl W) (fsTblAdv_pure_false W) (advRt W) sc qc ctx.idA ctx.idB
  refine ⟨lay_of_elim_nodes E EC hExtR hExtRC (hReqPh.1 R_ext.init hNoI) hNI hBIF.1, ?_,
    lay_of_elim_nodes E EC hExtR hExtRC (hReqPh.2.2.1 R_ext.finish hNoF) hNF hBIF.2⟩
  rcases hHandle with ⟨hNoH, ⟨nH, hNH, hBH⟩ | ⟨encArm, decArm, nE, nD, hCase, hNE, hND, hBE, hBD⟩⟩ |
      ⟨hReqD, dH, hdH, hBd⟩
  · exact lay_of_elim_nodes E EC hExtR hExtRC (hReqPh.2.1 R_ext.handle hNoH) hNH hBH
  · have h1E := (compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC encArm).trans (Nat.mul_le_mul_left 7 hNE)
    have h1D := (compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC decArm).trans (Nat.mul_le_mul_left 7 hND)
    have hHLe : compReq E EC (AdvLift1 ctx.P f (instDynRed pLift ctx.idA ctx.idB R_ext)).handle ≤ 25000 := by
      rw [hCase]
      change max 4 (max (1 + 1) (max (compReq E EC encArm + 3) (compReq E EC decArm + 3))) ≤ 25000
      clear * - h1E h1D hBE hBD
      omega
    exact layoutOK_of_compReq_le <|
      ((hReqPh.2.1 R_ext.handle hNoH).trans (Nat.add_le_add_right hHLe 32)).trans (by decide)
  · have hcd : cDepth (liftPadC I_src f (advEmb W) (advTbl W) (advRt W) (elimDynRed_handle pLift R_ext.handle)) ≤
        4 * cDepth (liftPadC I_src f (advEmb W) (advTbl W) (advRt W)
          (instDynComp pLift ctx.idA ctx.idB R_ext.handle)) + 16 := by
      dsimp only [elimDynRed_handle, liftPadC, reSampC, liftC]
      rw [cDepth_inlR, cDepth_inlR, liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl,
        liftE_of_qFree _ _ _ rfl, reSampC_renameM, reSampC_elimDynComp, liftC_renameM_eq]
      have h1 := cDepth_liftC_elimDynComp_le pEmb (reSampI I_src f) (advEmb W) (advTbl W) (noStbl (reSampI I_src f))
        (fsTblAdv_pure_false W) ctx.idA ctx.idB (reSampC f R_ext.handle)
      rw [← reSampC_instDynComp] at h1
      dsimp only [cDepth, Expr.v0, Expr.v2, Expr.v3, eDepth]
      rw [cDepth_renameM]
      omega
    exact layoutOK_of_compReq_le <| (hReqD.trans (Nat.mul_le_mul_left 7
      (hcd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hdH) 16)))).trans hBd

section Slot1Cod

variable [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]

omit [SampleableType Pt] in
private abbrev Slot1GenX (hI : WireSurj W I_R) (A : AnsPred padI) (E0 : ExtCode pOps)
    (EC0 : ExtCodeC pOps padI) (R_ext : SlotExtRed I_src)
    (ReachD : ℕ → (R_ext.σ.prod (IdsT ℓ Pt)).denote → Prop) : Prop :=
  let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
  let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
  let RL_dyn := AdvLift1 ctx.P f (elimDynRed pLift R_ext)
  (∃ XI, GenOKC w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E0 EC0 RL_dyn.init)
      (compLen E0 EC0 RL_dyn.init) (compReq E0 EC0 RL_dyn.init) XI RL_dyn.init ∧
    XI (.cons ((ctx.idA, ctx.idB), ()) .nil) ≤ otherXMax) ∧
  (∃ XS, GenOKC w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E0 EC0 RL_dyn.handle)
      (compLen E0 EC0 RL_dyn.handle) (compReq E0 EC0 RL_dyn.handle) XS RL_dyn.handle ∧
    ∀ rem t sd, rem < qR → slotQ t → ReachD (rem + 1) sd →
      XS (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤ otherXMax) ∧
  (∃ XF, GenOKC w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E0 EC0 RL_dyn.finish)
      (compLen E0 EC0 RL_dyn.finish) (compReq E0 EC0 RL_dyn.finish) XF RL_dyn.finish ∧
    ∀ rem sd b, rem ≤ qR → ReachD rem sd → XF (.cons sd (.cons b .nil)) ≤ otherXMax)

private theorem dynSlot1Stage_simAndCongr [∀ t, Inhabited (W t)] (WF : ∀ t : W.Domain, W.Range t → Prop)
    (hf : ∀ s x, f s x =ᵈ I_src.smp.samp s x) (hI : WireSurj W I_R)
    (hfwdU : ∀ u, I_src.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {A : AnsPred padI} (hFin : GsuppFiniteAll padI A) (Q : ∀ g' : (padI).Tag, ((padI).dom g').denote → Prop)
    {E0 : ExtCode pOps} {EC0 : ExtCodeC pOps padI}
    (hExtOK : ExtOKOn (fun _ : (pOps).Op => False) w RAMMacros.none (aEnc ℓ Pt) 35 E0)
    (R_ext : SlotExtRed I_src) {R_stat : SlotRed I_src}
    (hInst : instDynRed pLift ctx.idA ctx.idB R_ext = R_stat) (sDflt : R_ext.σ.denote)
    (Reach0 : ℕ → R_stat.σ.denote → Prop) (hReach0_fit : ∀ k s, Reach0 k s → ValFitsW w (aEnc ℓ Pt) R_stat.σ s)
    (hGenX : Slot1GenX ctx hI A E0 EC0 R_ext (SlotReachD ctx Reach0))
    (hLay : let RL_dyn := AdvLift1 ctx.P f (elimDynRed pLift R_ext)
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.init) ∧
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.handle) ∧
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.finish))
    (hCost : let RL0 := AdvLift1 ctx.P f R_stat
      RL0.init.cost + 12 * maxLIdsC R_ext.init + 32 ≤ 2 ^ 14 * qR + 2 ^ 28 ∧
      RL0.handle.cost + 12 * maxLIdsC R_ext.handle + 32 ≤ 2 ^ 14 * qR + 2 ^ 28 ∧
      RL0.finish.cost + 12 * maxLIdsC R_ext.finish + 32 ≤ 2 ^ 14 * qR + 2 ^ 28)
    (hFR : Slot1FitsReach ctx A (AdvLift1 ctx.P f R_stat) Reach0)
    (hResp : let RL0 := AdvLift1 ctx.P f R_stat
      (∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp padI A (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotRespOK ℓ t v.1) ∨
      (∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp padI A (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotLenOK ℓ t v.1))
    (hQFit : let RL0 := AdvLift1 ctx.P f R_stat
      (∀ g x, Q g x ↔ g.isLeft = true) ∨
      (compQFit A Q RL0.init (.cons () .nil) ∧
       (∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
         compQFit A Q RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))) ∧
       (∀ rem s b, rem ≤ qR → Reach0 rem s → compQFit A Q RL0.finish (.cons s (.cons b .nil)))))
    (hdflt : ∀ g x', Q g x' → A g x' ((padI).dec g x' (advDflt ℓ Pt W ((padI).enc g x'))))
    (hPrim : ∀ o x' v, fsCovPrimAns ℓ Pt n o v → A (.inl (.inl o)) x' v) (hQ_r : ∀ g x, Q (.inr g) x → False)
    (hChal : ∀ (g₀ : (I_R).Tag) x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y, WF (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {Q_dsl : (SlotG Pt ℓ).Domain → Prop} (hQIn : ∀ X, slotClass X → AllGameQueries Q_dsl X)
    (hFitDsl : DslRedWFit WF (fsWF_slot Pt ℓ w) Q_dsl qR R_stat)
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) qR ≤ qR) (hcc : R_stat.totalCost qR ≤ qBud) :
    DynAdv1SimAndCongr ctx WF (fsWF_slot Pt ℓ w) (gameOf (SlotG Pt ℓ)) slotClass
      (slotNativeCode ctx E0 EC0 (AdvLift1 ctx.P f (elimDynRed pLift R_ext)))
      (reSampR f (elimDynRed pLift R_ext)) R_stat := by
  subst hInst
  rcases R_ext with ⟨σ, cI, cH, cF⟩
  let RL_dyn := AdvLift1 ctx.P f (elimDynRed pLift ⟨σ, cI, cH, cF⟩)
  let RL0 := AdvLift1 ctx.P f (instDynRed pLift ctx.idA ctx.idB ⟨σ, cI, cH, cF⟩)
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec ctx.hPtF
  let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
  let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
  have hTrI := advTrI A Q hFin E0 EC0 ctx.idA ctx.idB cI ()
  have hTrS := fun s qv => advTrH A Q hFin E0 EC0 ctx.idA ctx.idB cH s qv
  have hTrF := fun s b => advTrF A Q hFin E0 EC0 ctx.idA ctx.idB cF s b
  have hEv1 := liftPadC_elimDyn1_eval pEmb I_src f (advEmb W) (advTbl W) (fsTblAdv_pure_false W) (advRt W)
    ctx.idA ctx.idB cI cH cF
  let ReachD : ℕ → RL_dyn.σ.denote → Prop := fun rem ⟨s, ids⟩ => (ctx.idA, ctx.idB) = ids ∧ Reach0 rem s
  obtain ⟨⟨XI, hGI, hXI_le⟩, ⟨XS, hGS, hXS_le⟩, ⟨XF, hGF, hXF_le⟩⟩ := hGenX
  have hQAdm := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesCode (ℓ := ℓ) (Pt := Pt) w hwPos (SlotCd ℓ Pt).Q hQAdm
  let qDesLen := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hwPos (SlotCd ℓ Pt).Q hQAdm
  let hqD := phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hwPos (SlotCd ℓ Pt).Q hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (SlotCd ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] := .inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w)
  let cc := dynFsSlotCC ℓ Pt w hwPos n ctx.q
  let rcS := nativeRC E0 EC0 RL_dyn cc (fsFB ℓ n) (fsHB ℓ n) fsDst otherXMax otherXMax otherXMax
  let wsS := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) (dId, ()) ()).withBridge (wireBridgeT padI)
  let rU := toUnitInRed (dUnitE pC pEnc) RL_dyn
  have hWidth := hmax_fs_fits (tS := fsOtherTS ℓ ctx.q) ctx.hWin ctx.hℓ ctx.hW
    (Nat.add_le_add_right (Nat.le_add_left _ (220 * n)) _)
  have hTDTS : 2 ^ 17 ≤ fsOtherTD ℓ n ∧ 2 ^ 10 ≤ fsOtherTS ℓ ctx.q := by
    unfold fsOtherTD fsOtherTS
    omega
  have hP : compilePhase w E0 EC0 rcS.init RL_dyn.init =
        phaseProg rcS.init (compileComp w E0 EC0 RL_dyn.init [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5)) ∧
      compilePhase w E0 EC0 rcS.step RL_dyn.handle =
        phaseProg rcS.step (compileComp w E0 EC0 RL_dyn.handle [0, 1] fsDst (cc.desLen (SlotCd ℓ Pt).Q + 5)) ∧
      compilePhase w E0 EC0 rcS.fin RL_dyn.finish =
        phaseProg rcS.fin (compileComp w E0 EC0 RL_dyn.finish [0, 1] fsDst (cc.desLen .bool + 5)) := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      dsimp only [compilePhase, rcS, nativeRC, initPCN, handlePCN, finishPCN]
      refine congrArg (phaseProg _) (congrArg (compileComp w E0 EC0 _ _ fsDst) ?_)
      simp -zeta [cc.des_length, stStoreCode]
    omega
  obtain ⟨hPinit, hPstep, hPfin⟩ := hP
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := desInit_dynOneStage hI (gameOf (SlotG Pt ℓ)) ctx.hWin E0 EC0 RL_dyn
    qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ ctx.q) otherXMax hPtEq ctx.hℓ ctx.hW hTDTS.1 ctx.idA ctx.idB
  obtain ⟨DS, hDS, hDSq⟩ := desStep_slot hI ctx.hWin hPtEq ctx.hℓ ctx.hW E0 EC0 rU
  obtain ⟨DF, hDF, hDFb⟩ := desFin_oneStage hI (gameOf (SlotG Pt ℓ)) ctx.hWin hPtEq ctx.hℓ ctx.hW E0 EC0 rU
    qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ ctx.q) otherXMax ((by decide : 2 ^ 16 ≤ 2 ^ 17).trans hTDTS.1)
  obtain ⟨OI, hOI, hOIo⟩ := serInit_dynOneStage (n := n) (q := ctx.q) hI (gameOf (SlotG Pt ℓ)) ctx.hWin E0 EC0
    RL_dyn qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ ctx.q) otherXMax hTDTS.2 hGI.1
  obtain ⟨PF, OF, hPF, hOF, hOFo⟩ := serFin_oneStage (n := n) (q := ctx.q) hI (gameOf (SlotG Pt ℓ)) ctx.hWin A
    E0 EC0 rU qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ ctx.q) otherXMax hTDTS.2 hGF.1
  have hRBG : RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) A slotQ E0 EC0 RL_dyn rcS wsS
      (fun step snap sd => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n ctx.q) qR RL_dyn.σ step snap sd)
      ReachD ((ctx.idA, ctx.idB), ()) qR :=
    { extOK := hExtOK
      gInit := fun _ _ => ⟨XI, hGI, hXI_le⟩
      gStep := fun _ _ => ⟨XS, hGS, fun r t _ ⟨s, _⟩ hr hq _ ⟨hIds, hR⟩ =>
        hIds ▸ hXS_le r t _ hr hq ⟨rfl, s, HEq.rfl, hR⟩⟩
      gFin := fun _ _ => ⟨XF, hGF, fun r _ ⟨s, _⟩ b hr _ ⟨hIds, hR⟩ =>
        hIds ▸ hXF_le r _ b hr ⟨rfl, s, HEq.rfl, hR⟩⟩
      reqInit := le_rfl
      reqStep := le_rfl
      reqFin := le_rfl
      dsInit := by
        dsimp only [rcS, cc]
        rw [hPinit]
        exact desSerOK_initN w hwPos RAMMacros.none (aEnc ℓ Pt) cc (fsFB ℓ n) (fsHB ℓ n) fsDst _
          (fsDelta ℓ n ctx.q) qR otherXMax _ _ (At := .unit) (σ := RL_dyn.σ) _ (hGI.1 [1] fsDst _)
          DI wsS.cAIn.decodeOut OI hWidth hLay.1
          (fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := ctx.q) (hTrI.cost.trans hCost.1))
          (hPinit ▸ hDI) (hPinit ▸ hOI) hOIo
          (wsS.cIn.encode ((ctx.idA, ctx.idB), ())) ((ctx.idA, ctx.idB), ()) hIIx hDIx
      dsStep := fun rem t snap ⟨s, ids⟩ hrem hQt hs ⟨hIds, hR⟩ => by
        subst hIds
        have hGSupp := (hTrS s ((SlotCd ℓ Pt).qenc t)).gsupp
        have hΔS := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := ctx.q)
          ((hTrS sDflt (tyDflt pEnc (SlotCd ℓ Pt).Q rfl)).cost.trans hCost.2.1)
        dsimp only [rcS, cc]
        rw [hPstep]
        have mkStep := fun {P_out OS} hPout hOS hOSo =>
          desSerOKG_handleN w RAMMacros.none (aEnc ℓ Pt) A cc (fsFB ℓ n) (fsHB ℓ n) fsDst _
            (fsDelta ℓ n ctx.q) qR otherXMax _ _ RL_dyn.handle _ (hGS.1 [0, 1] fsDst _)
            DS ((SlotCd ℓ Pt).rdec t) (wsS.game.decR t) P_out OS hWidth hLay.2.1 hΔS (hPstep ▸ hDS)
            rem hrem snap (s, (ctx.idA, ctx.idB)) hs _ _ (hDSq t hQt).2 (hDSq t hQt).1 hPout (hPstep ▸ hOS) hOSo
        rcases hResp with hRespOK | hLenOK
        · obtain ⟨_, _, hPout, hOS, hOSo⟩ := serStep_slot_of_respOK hI ctx.hWin ctx.hPtL A E0 EC0 rU hGS.1 t
            (s, (ctx.idA, ctx.idB)) fun _ => of_eq_image (P := fun v => SlotRespOK ℓ t v.1) hGSupp
              fun v hv => hRespOK rem t s hrem hQt hR v hv
          exact mkStep hPout hOS hOSo
        · have hpost : ∀ v ∈ gsupp padI A (wireEval RL_dyn.handle
              (.cons (s, (ctx.idA, ctx.idB)) (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotLenOK ℓ t v.1 := fun _ =>
            of_eq_image (P := fun v => SlotLenOK ℓ t v.1) hGSupp fun v hv => hLenOK rem t s hrem hQt hR v hv
          rcases t with ⟨a, m⟩ | ⟨a, c⟩
          · obtain ⟨hSer, hDec⟩ := serStep_slot_inl hI ctx.hWin ctx.hPtL E0 EC0 rU hGS.1 a m
              (Δ := fsDelta ℓ n ctx.q) (n := n) (q := ctx.q)
            exact mkStep hpost hSer fun bs v hv hO => hDec bs v.1 (hpost v hv) hO
          · obtain ⟨hSer, hDec⟩ := serStep_slot_inr hI ctx.hWin ctx.hPtL E0 EC0 rU hGS.1 a c
              (Δ := fsDelta ℓ n ctx.q) (n := n) (q := ctx.q)
            exact mkStep hpost hSer fun bs v hv hO => hDec bs v.1 (hpost v hv) hO
      dsFin := fun rem snap sd b hrem hs _ => by
        dsimp only [rcS, cc]
        rw [hPfin]
        exact desSerOKG_finishN w RAMMacros.none (aEnc ℓ Pt) A cc (fsFB ℓ n) (fsHB ℓ n) fsDst _
          (fsDelta ℓ n ctx.q) qR otherXMax _ _ RL_dyn.finish _ (hGF.1 [0, 1] fsDst _)
          DF wsS.cOut.decodeOut PF OF hWidth hLay.2.2
          (fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := ctx.q) ((hTrF sDflt false).cost.trans hCost.2.2))
          (hPfin ▸ hDF) rem hrem snap sd hs _ b (hDFb b).2 (hDFb b).1 (fun v _ => hPF v)
          (hPfin ▸ hOF) (fun bs v _ hO => hOFo bs v hO)
      fitsInit := hTrI.fits ⟨trivial, trivial⟩ hFR.fitsInit
      fitsStep := fun rem t _ ⟨s, _⟩ hrem hQt _ ⟨hIds, hR⟩ =>
        hIds ▸ (hTrS s ((SlotCd ℓ Pt).qenc t)).fits (slotEnvFits ctx (hReach0_fit _ _ hR) hQt)
          (hFR.fitsStep rem t s hrem hQt hR)
      fitsFin := fun rem _ ⟨s, _⟩ b hrem _ ⟨hIds, hR⟩ =>
        hIds ▸ (hTrF s b).fits ⟨hReach0_fit _ _ hR, trivial, trivial⟩ (hFR.fitsFin rem s b hrem hR)
      reachInit := fun _ => of_eq_image (P := fun v => ReachD qR v.2) hTrI.gsupp
        fun v hm0 => ⟨rfl, hFR.reachInit v hm0⟩
      reachStep := fun rem ⟨s, _⟩ hrem ⟨hIds, hR⟩ t hQt _ =>
        hIds ▸ of_eq_image (P := fun v => ReachD rem v.2) (hTrS s _).gsupp fun v hm0 =>
          ⟨rfl, hFR.reachStep rem s hrem hR t hQt v hm0⟩ }
  have ⟨hQI', hQS', hQF'⟩ : compQFit A Q RL_dyn.init (.cons ((ctx.idA, ctx.idB), ()) .nil) ∧
      (∀ rem t sd, rem < qR → slotQ t → ReachD (rem + 1) sd →
        compQFit A Q RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil))) ∧
      (∀ rem sd b, rem ≤ qR → ReachD rem sd → compQFit A Q RL_dyn.finish (.cons sd (.cons b .nil))) := by
    rcases hQFit with hIsoL | ⟨hI0, hS0, hF0⟩
    · have hQr := redQueriesIn_liftRestRed_isLeft (advEmb W) (advTbl W) (noStbl (reSampI I_src f)) (advRt W)
        (reSampR f (elimDynRed pLift ⟨σ, cI, cH, cF⟩))
      rw [show Q = fun g' _ => g'.isLeft = true from funext fun g' => funext fun x' => propext (hIsoL g' x')]
      exact ⟨compQFit_of_queriesIn _ _ hQr.init, fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.handle,
        fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.finish⟩
    · exact ⟨hTrI.qfit hI0,
        fun rem t ⟨s, _⟩ hrem hQt ⟨hIds, hR⟩ => hIds ▸ (hTrS s _).qfit (hS0 rem t s hrem hQt hR),
        fun rem ⟨s, _⟩ b hrem ⟨hIds, hR⟩ => hIds ▸ (hTrF s b).qfit (hF0 rem s b hrem hR)⟩
  exact dynAdv1_of_simW ctx hf hI hfwdU rfl (fun s : σ.denote => (s, (ctx.idA, ctx.idB)))
    (hEv1.1 ()) hEv1.2.1 hEv1.2.2 hRBG hQI' hQS' hQF' hdflt hPrim hQ_r hChal (fun _ hX => slotClass_unpack hX)
    hQIn hFitDsl hqOut hcc (fsWF_slot_default ℓ w)

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem slotGen_of_redGen1 {hI : WireSurj W I_R} {A : AnsPred padI} (hFin : GsuppFiniteAll padI A)
    {E0 : ExtCode pOps} {EC0 : ExtCodeC pOps padI}
    {R_ext : SlotExtRed I_src} {R_stat : SlotRed I_src}
    (hInst : instDynRed pLift ctx.idA ctx.idB R_ext = R_stat) {Reach0 : ℕ → R_stat.σ.denote → Prop}
    (hG : let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
      let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
      RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 (AdvLift1 ctx.P f (elimDynRed pLift R_ext)))
    (hXI : exactX A E0 EC0 (AdvLift1 ctx.P f R_stat).init (.cons () .nil) +
      lIdsRhsExtra pLift E0 ctx.idA ctx.idB * maxLIdsC R_ext.init ≤ otherXMax)
    (hXS : ∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
      exactX A E0 EC0 (AdvLift1 ctx.P f R_stat).handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) +
        lIdsRhsExtra pLift E0 ctx.idA ctx.idB * maxLIdsC R_ext.handle ≤ otherXMax)
    (hXF : ∀ rem s b, rem ≤ qR → Reach0 rem s →
      exactX A E0 EC0 (AdvLift1 ctx.P f R_stat).finish (.cons s (.cons b .nil)) +
        lIdsRhsExtra pLift E0 ctx.idA ctx.idB * maxLIdsC R_ext.finish ≤ otherXMax) :
    Slot1GenX ctx hI A E0 EC0 R_ext (SlotReachD ctx Reach0) := by
  subst hInst
  rcases R_ext with ⟨σ, cI, cH, cF⟩
  let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
  let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
  let Q : ∀ g' : (padI).Tag, ((padI).dom g').denote → Prop := fun _ _ => True
  exact ⟨⟨_, hG.init (compXB_exactX A E0 EC0 hFin _), (advTrI A Q hFin E0 EC0 ctx.idA ctx.idB cI ()).exactX.trans hXI⟩,
    ⟨_, hG.handle (compXB_exactX A E0 EC0 hFin _), fun rem t ⟨s, _⟩ hrem hQt ⟨hIds, _, hs0, hR⟩ => by
      subst hIds
      obtain rfl := eq_of_heq hs0
      exact (advTrH A Q hFin E0 EC0 ctx.idA ctx.idB cH s _).exactX.trans (hXS rem t s hrem hQt hR)⟩,
    ⟨_, hG.finish (compXB_exactX A E0 EC0 hFin _), fun rem ⟨s, _⟩ b hrem ⟨hIds, _, hs0, hR⟩ => by
      subst hIds
      obtain rfl := eq_of_heq hs0
      exact (advTrF A Q hFin E0 EC0 ctx.idA ctx.idB cF s b).exactX.trans (hXF rem s b hrem hR)⟩⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem slotGen_of_ops_sum {hI : WireSurj W I_R} {A : AnsPred padI} (hFin : GsuppFiniteAll padI A)
    {sc : SampCode padI}
    (hsc : let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
      let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
      SampCodeOK (O := pOps) w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    {qc : QueryCode padI}
    (hqc : let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
      let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
      QueryCodeOKOn (O := pOps) w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => g.isLeft = true) qc)
    {R_ext : SlotExtRed I_src} (R_at : IdentityKey → IdentityKey → SlotRed I_src)
    (hInstAll : ∀ iA iB, instDynRed pLift iA iB R_ext = R_at iA iB) (sDflt : R_ext.σ.denote)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (hOps : let RL_dyn := AdvLift1 ctx.P f (elimDynRed pLift R_ext)
      CompOps pOpB RL_dyn.init ∧ CompOps pOpB RL_dyn.handle ∧ CompOps pOpB RL_dyn.finish)
    {Reach0 : ℕ → (R_at ctx.idA ctx.idB).σ.denote → Prop}
    (hX : let EC0 := asmExtCodeC sc qc concreteCompMapCfmCode
      (∃ XI : IdentityKey → IdentityKey → Env [.unit] → ℕ,
        (∀ iA iB, CompXBSum A pE EC0 (AdvLift1 ctx.P f (R_at iA iB)).init (XI iA iB)) ∧
        XI ctx.idA ctx.idB (.cons () .nil) ≤ otherXMax) ∧
      (∃ XS : ∀ iA iB, Env [(R_at iA iB).σ, (SlotCd ℓ Pt).Q] → ℕ,
        (∀ iA iB, CompXBSum A pE EC0 (AdvLift1 ctx.P f (R_at iA iB)).handle (XS iA iB)) ∧
        ∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
          XS ctx.idA ctx.idB (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤ otherXMax) ∧
      (∃ XF : ∀ iA iB, Env [(R_at iA iB).σ, .bool] → ℕ,
        (∀ iA iB, CompXBSum A pE EC0 (AdvLift1 ctx.P f (R_at iA iB)).finish (XF iA iB)) ∧
        ∀ rem s b, rem ≤ qR → Reach0 rem s → XF ctx.idA ctx.idB (.cons s (.cons b .nil)) ≤ otherXMax)) :
    Slot1GenX ctx hI A pE (asmExtCodeC sc qc concreteCompMapCfmCode) R_ext (SlotReachD ctx Reach0) := by
  have hAtf : R_at = fun iA iB => instDynRed pLift iA iB R_ext :=
    funext fun iA => funext fun iB => (hInstAll iA iB).symm
  clear hInstAll
  subst hAtf
  rcases R_ext with ⟨σ, cI, cH, cF⟩
  obtain ⟨hw64, hw128⟩ := ctx.hWin
  let _ := padDomCodec ℓ Pt pC pEnc W I_R hI
  let _ := padPairCodec ℓ Pt pC pEnc W I_R hI
  let EC0 := asmExtCodeC (O := pOps) sc qc concreteCompMapCfmCode
  let Q : ∀ g' : (padI).Tag, ((padI).dom g').denote → Prop := fun g' _ => g'.isLeft = true
  have hG : RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A pE EC0
      (AdvLift1 ctx.P f (elimDynRed pLift ⟨σ, cI, cH, cF⟩)) :=
    sumInl_gen_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hw64) hsc hqc (concreteCompMapCfmCode_ok (by omega)) hOps
      (redQueriesIn_liftRestRed_isLeft _ _ _ _ _) (by omega) (by omega)
  obtain ⟨⟨XI, hXISum, hXILe⟩, ⟨XS, hXSSum, hXSLe⟩, ⟨XF, hXFSum, hXFLe⟩⟩ := hX
  exact ⟨⟨_, hG.init ((advTrI A Q hFin pE EC0 ctx.idA ctx.idB cI ()).xbSum hNo.1 XI hXISum), hXILe⟩,
    ⟨_, hG.handle ((advTrH A Q hFin pE EC0 ctx.idA ctx.idB cH sDflt (tyDflt pEnc (SlotCd ℓ Pt).Q rfl)).xbSum
        hNo.2.1 XS hXSSum),
      fun rem t ⟨s, _⟩ hrem hQt ⟨hIds, _, hs0, hR⟩ => by
        subst hIds
        obtain rfl := eq_of_heq hs0
        exact hXSLe rem t s hrem hQt hR⟩,
    ⟨_, hG.finish ((advTrF A Q hFin pE EC0 ctx.idA ctx.idB cF sDflt false).xbSum hNo.2.2 XF hXFSum),
      fun rem ⟨s, _⟩ b hrem ⟨hIds, _, hs0, hR⟩ => by
        subst hIds
        obtain rfl := eq_of_heq hs0
        exact hXFLe rem s b hrem hR⟩⟩

end Slot1Cod

end Slot1Helpers

/-- Shared `SlotG` target wrapper for `slotSaltRed` and `slotWireRed` (unifies layout, codecs,
answer predicates, and `dynSlot1Stage_simAndCongr`). -/
private theorem slotTarget_simAndCongr {R_atom : SlotExtRed slotI} {R_stat : SlotRed slotI}
    (hInst : instDynRed pLift ctx.idA ctx.idB R_atom = R_stat) (sDflt : R_atom.σ.denote)
    (hNo : noLIdsC R_atom.init = true ∧ noLIdsC R_atom.handle = true ∧ noLIdsC R_atom.finish = true)
    (Reach0 : ℕ → R_stat.σ.denote → Prop) (hReach0_fit : ∀ k s, Reach0 k s → ValFitsW w (aEnc ℓ Pt) R_stat.σ s)
    (hGenX : Slot1GenX ctx slotSurj slotPadA slotE0 slotEC0 R_atom (SlotReachD ctx Reach0))
    {nI nE nD nF kI kH kF : ℕ} {encArm decArm}
    (hNI : compNodes (AdvLift1 ctx.P fSmp R_stat).init ≤ nI)
    (hCase : (AdvLift1 ctx.P fSmp R_stat).handle = .caseSum (.var (.succ .zero)) encArm decArm)
    (hNE : compNodes encArm ≤ nE) (hND : compNodes decArm ≤ nD)
    (hNF : compNodes (AdvLift1 ctx.P fSmp R_stat).finish ≤ nF)
    (hNodeB : 7 * nI + 32 ≤ 32764 ∧ 7 * nE + 3 ≤ 25000 ∧ 7 * nD + 3 ≤ 25000 ∧ 7 * nF + 32 ≤ 32764)
    (hcI : (AdvLift1 ctx.P fSmp R_stat).init.cost ≤ kI)
    (hcH : (AdvLift1 ctx.P fSmp R_stat).handle.cost ≤ kH)
    (hcF : (AdvLift1 ctx.P fSmp R_stat).finish.cost ≤ kF)
    (hCostB : kI + 32 ≤ 2 ^ 14 * qR + 2 ^ 28 ∧ kH + 32 ≤ 2 ^ 14 * qR + 2 ^ 28 ∧ kF + 32 ≤ 2 ^ 14 * qR + 2 ^ 28)
    (hFR : Slot1FitsReach ctx slotPadA (AdvLift1 ctx.P fSmp R_stat) Reach0)
    (hRespOK : ∀ rem t s, rem < qR → slotQ t → Reach0 (rem + 1) s →
      ∀ v ∈ gsupp _ slotPadA (wireEval (AdvLift1 ctx.P fSmp R_stat).handle
        (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotRespOK ℓ t v.1)
    (hFitDsl : DslRedWFit (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (fun _ => True) qR R_stat)
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) qR ≤ qR) (hcc : R_stat.totalCost qR ≤ qBud) :
    DynAdv1SimAndCongr ctx (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (gameOf (SlotG Pt ℓ)) slotClass
      (slotNativeCode ctx slotE0 slotEC0 (AdvLift1 ctx.P fSmp (elimDynRed pLift R_atom)))
      (reSampR fSmp (elimDynRed pLift R_atom)) R_stat := by
  let _ := padDomCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let _ := padPairCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  have hL0 := maxLIds_triple_zero (R := R_atom) hNo
  exact dynSlot1Stage_simAndCongr ctx (fsWF_slot Pt ℓ w) (atomicSampR_deq w hwPos) slotSurj
    (slotOtccaTargetIface_fwdU ℓ Pt)
    (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hwPos ctx.hPtL pC pEnc)
    (fun g' _ => g'.isLeft = true) (fsEMF_extOKOn_false ℓ Pt pC pEnc (atomicSignalMsgParseTbl ℓ Pt w) (by decide))
    R_atom hInst sDflt Reach0 hReach0_fit hGenX
    (slot_lay_of_phases ctx true (fsAdvSampCode ℓ Pt pC pEnc (SlotG Pt ℓ) w hwPos)
      (slotOtccaQC ℓ Pt pC pEnc w hwPos n) (fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) ctx.hWin.1 pC pEnc)
      (slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hwPos pC pEnc) hInst hNo.1 hNo.2.2 hNI hNF
      ⟨hNodeB.1, hNodeB.2.2.2⟩ (Or.inl ⟨hNo.2.1, Or.inr ⟨encArm, decArm, nE, nD, hCase, hNE, hND, hNodeB.2.1,
        hNodeB.2.2.1⟩⟩))
    (slot1_costs_le hcI hcH hcF hL0.1.le hL0.2.1.le hL0.2.2.le hCostB)
    hFR (Or.inl hRespOK) (Or.inl fun _ _ => Iff.rfl) (slotPadA_hdflt (ℓ := ℓ) (n := n) hwPos pC pEnc)
    (fun _ _ _ h => h) (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y hWF => slotPadA_hChal (ℓ := ℓ) (n := n) hwPos pC pEnc g₀ x' trivial y hWF)
    (fun _ _ => allGameQueries_true _) hFitDsl hqOut hcc

private theorem dynSlotSaltRed_simAndCongr (j : ℕ) (hj : j < fsSlotCount qR) :
    let m := slotToHybridHopIndex qR j
    DynAdv1SimAndCongr ctx (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (gameOf (SlotG Pt ℓ))
      slotClass ((cdInst).slotSaltRed m)
      (reSampR fSmp (dynFsSlotSaltRed (Pt := Pt) ℓ pC pEnc qR m)) ((R0Inst).slotSaltRed m) := by
  intro m
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec ctx.hPtF
  have hm_le : m ≤ 2 * (qR + maxForwardJumps + 1) := slotToHybridHopIndex_le qR j hj
  obtain ⟨hqR32, hk32, hN64, hxInitCap, _, _, _, _, _, _⟩ :=
    slotSalt_arith_side (ℓ := ℓ) (n := n) (q := ctx.q) (m := m) ctx.hq32 hm_le
  let R_ext := fsSlotSaltRedAtomicExt (Pt := Pt) ℓ pC pEnc qR m
  let RL0 := slotSaltRL0 ℓ w hwPos pC ctx.idA ctx.idB pEnc ctx.q m
  have hG : dynFsSlotSaltRedExt (Pt := Pt) ℓ pC pEnc qR m = R_ext := by
    simp only [dynFsSlotSaltRedExt, ctx.hℓ, hm_le, and_self, ↓reduceIte, R_ext]
  have hR0 : (R0Inst).slotSaltRed m = fsSlotSaltRedAtomic (Pt := Pt) pC ℓ pEnc idPair qR m := by
    simp only [fsCostedRedsInst, ctx.hℓ, hm_le, and_self, ↓reduceIte]
  have hInstId := (congrArg (instDynRed pLift ctx.idA ctx.idB) hG.symm).trans
    ((dynFsSlotSaltRedExt_inst_fs ℓ pC pEnc ctx.idA ctx.idB qR m).trans hR0)
  let _ := padDomCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let _ := padPairCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  have hGen0 := dynSlotSaltRed_gen_session (qep := ctx.qep) ctx.hWin ctx.hPtL ctx.hPtF pC pEnc ctx.hℓ ctx.hW m
  dsimp only [dynFsSlotSaltRed] at hGen0
  rw [hG] at hGen0
  have hFitSS := slotSaltRed_dslRedWFit ctx.hWin.1 ctx.hℓ pC ctx.idA ctx.idB pEnc qR m
  have hb := (fsBounds).2.2.2.1 j hj
  rw [hR0] at hFitSS hb
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) pC pEnc qR m).1
  have hL0 := maxLIds_triple_zero (R := R_ext) hNo
  have hInitOK : SessOK w (aEnc ℓ Pt) slotPadA (slotSiteD ℓ Pt pC pEnc w hwPos n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init
      (fun _ y => SlotSaltReach qR qR y.2) (6 + slotSaltNInit qR m * 6) :=
    sessOK_of_eq hwPos pC pEnc (slotSalt_hInitEq hwPos pC ctx.idA ctx.idB pEnc ctx.q m)
      (slotLiftC_slotSaltInitC_ok (Pt := Pt) (ℓ := ℓ) (n := n) ctx.hWin hwPos pC pEnc
        idPair (slotSaltNInit qR m) qR hN64 (Γ := [.unit]))
  have hStepOK := fun rem t (s : RL0.σ.denote) (hQt : slotQ t) (hR : slotSaltReach w qR (rem + 1) s) =>
    sessOK_of_eq hwPos pC pEnc (slotSalt_hHandleEq hwPos pC ctx.idA ctx.idB pEnc ctx.q m)
      (slotSaltRed_handle_sessOK ctx.hWin hwPos hPtLe hPtEq ctx.hℓ ctx.hW pC pEnc idPair
        (m / 2) qR rem hk32 hqR32 hR.1 t hQt.1 s hR.2.2)
  have hFinEq := slotSalt_hFinEq (Pt := Pt) (ℓ := ℓ) hwPos pC ctx.idA ctx.idB pEnc ctx.q m
  obtain ⟨hArmE, hArmD⟩ := slotSalt_encDecArm_nodes (Pt := Pt) (ℓ := ℓ) hwPos pC pEnc idPair qR (m / 2)
  dsimp only [dynFsCompileCodeInst, dynFsSlotSaltRed]
  rw [hG, hR0]
  have add0 : ∀ {a b c d : ℕ}, c = 0 → a ≤ d → a + b * c ≤ d := fun hc h => hc ▸ h
  exact slotTarget_simAndCongr ctx hInstId (tyDflt pEnc R_ext.σ rfl) hNo (slotSaltReach w qR) (fun _ _ h => h.2.1)
    (slotGen_of_redGen1 ctx (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hwPos ctx.hPtL pC pEnc) hInstId hGen0
      (add0 hL0.1 <| (exactX_le_dynX_slot (n := n) hwPos pC pEnc RL0.init _).trans
        ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans hxInitCap))
      (fun rem t s _ hQt hR => add0 hL0.2.1 <| (exactX_le_dynX_slot (n := n) hwPos pC pEnc RL0.handle _).trans
        (((hStepOK rem t s hQt hR).dyn _ rfl (slotEnvFits ctx hR.2.1 hQt)).trans
          (slotSaltRed_dynX_le_fsOtherXMax ℓ n ctx.q ctx.hℓ)))
      (fun _ s b _ _ => add0 hL0.2.2 <|
        ((congrArg (fun c => exactX slotPadA slotE0 slotEC0 c (.cons s (.cons b .nil))) hFinEq).trans rfl).le.trans
          (Nat.zero_le _)))
    (slotSalt_init_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR m)
    ((slotSalt_hHandleEq hwPos pC ctx.idA ctx.idB pEnc ctx.q m).trans
      (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hwPos pC pEnc (.var (.succ .zero)) _ _ rfl))
    hArmE hArmD (slotSalt_finish_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR m) (by decide)
    (slotSalt_init_cost hwPos ctx.hℓ pC pEnc idPair qR m)
    (slotSalt_handle_cost hwPos ctx.hℓ pC pEnc idPair qR m hm_le)
    (slotSalt_finish_cost (ℓ := ℓ) hwPos pC pEnc idPair qR m) (by omega)
    ⟨hInitOK.fits _ rfl ⟨trivial, trivial⟩,
     fun rem t s _ hQt hR => (hStepOK rem t s hQt hR).fits _ rfl (slotEnvFits ctx hR.2.1 hQt),
     fun _ s b _ _ => hFinEq ▸ trivial,
     fun v hv => ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2, hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩,
     fun rem s _ hR t hQt v hv =>
       ⟨Nat.le_of_succ_le hR.1, ((hStepOK rem t s hQt hR).valFitsW rfl (slotEnvFits ctx hR.2.1 hQt) hv).2,
        ((hStepOK rem t s hQt hR).post _ rfl (slotEnvFits ctx hR.2.1 hQt) v hv).1⟩⟩
    (fun rem t s _ hQt hR v hv => ((hStepOK rem t s hQt hR).post _ rfl (slotEnvFits ctx hR.2.1 hQt) v hv).2)
    hFitSS hb.2.2.1 hb.1

private theorem dynLSaltRed_simAndCongr :
    DynAdv1SimAndCongr ctx (fun _ _ => True) (fsWF_slot Pt ℓ w) (gameOf (SlotG Pt ℓ))
      slotClass (cdInst).lSaltRed (reSampR fSmp (dynFsLSaltRed (Pt := Pt) ℓ pC pEnc)) (R0Inst).lSaltRed := by
  let hI := saltPrfWireSurjR ℓ Pt w hwPos
  let _ := padDomCodec ℓ Pt pC pEnc SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hwPos) hI
  let _ := padPairCodec ℓ Pt pC pEnc SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hwPos) hI
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ pC pEnc
  have hG : dynFsLSaltRedExt (Pt := Pt) ℓ pC pEnc = R_ext := by
    simp only [dynFsLSaltRedExt, ctx.hℓ, ↓reduceIte, R_ext]
  have hR0 : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) pC protoSignalCodec ℓ pEnc (idsOf iA iB) qR).lSaltRed =
      fsLSaltRedAtomic (Pt := Pt) pC ℓ pEnc (idsOf iA iB) := fun _ _ => by
    simp only [fsCostedRedsInst, ctx.hℓ, ↓reduceIte]
  have hInstAll := fun iA iB => (congrArg (instDynRed pLift iA iB) hG.symm).trans
    ((dynFsLSaltRedExt_inst_fs ℓ pC pEnc iA iB qR).trans (hR0 iA iB))
  have hOps := by
    have h0 := dynFsLSaltRedR_ops ℓ pC pEnc hwPos
    dsimp only [dynFsLSaltRed] at h0
    rwa [hG] at h0
  have hFitLS := lSaltRed_dslRedWFit ctx.hWin.1 ctx.hℓ pC ctx.idA ctx.idB pEnc qR
  have hb := (fsBounds).2.2.2.2.1
  rw [hR0 ctx.idA ctx.idB] at hFitLS hb
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) pC pEnc qR 0).2.2
  have hL0 := maxLIds_triple_zero (R := R_ext) hNo
  have hFin : GsuppFiniteAll _ (fsSaltPadA ℓ Pt pC pEnc w hwPos n) :=
    saltPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hwPos ctx.hPtL pC pEnc
  have hInitAll := fun iA iB => lSalt_init_ok (ℓ := ℓ) (n := n) hwPos ctx.hPtL ctx.hWin pC pEnc (idsOf iA iB)
  have hStepAll := fun iA iB => lSalt_step_ok (ℓ := ℓ) (n := n) (qep := ctx.qep) (q := ctx.q)
    ctx.hWin hwPos ctx.hPtL ctx.hPtF ctx.hℓ ctx.hW pC pEnc (idsOf iA iB)
  have hFinAll := fun iA iB => lSalt_finish_ok (ℓ := ℓ) (n := n) hwPos ctx.hPtL ctx.hWin pC pEnc (idsOf iA iB)
  obtain ⟨hcInit0, hcStep0, hcFin0⟩ := lSalt_phase_costs hwPos ctx.hℓ pC pEnc idPair
  dsimp only [dynFsCompileCodeInst, dynFsLSaltRed]
  rw [hG, hR0 ctx.idA ctx.idB]
  exact dynSlot1Stage_simAndCongr ctx (fun _ _ => True) (atomicSampR_deq w hwPos) hI
    (saltPrfTargetIface_fwdU ℓ Pt) hFin (fun g' _ => g'.isLeft = true)
    (fsEMF_extOKOn_false ℓ Pt pC pEnc (atomicSignalMsgParseTbl ℓ Pt w) (by decide))
    R_ext (hInstAll ctx.idA ctx.idB) (tyDflt pEnc R_ext.σ rfl) (LSaltReach (Pt := Pt) ℓ w) (fun _ _ h => h.1)
    (slotGen_of_ops_sum ctx hFin
      (sEnc_eq_aEnc (ℓ := ℓ) (Pt := Pt) ▸ fsAdvSampCode_ok35 ℓ Pt pC pEnc SaltPrfG ctx.hWin.1 _ rfl)
      (saltPrfQC_ok pC pEnc hwPos ctx.hWin.1 ctx.hWin.2 ctx.hPtL (ptBitsOf_spec ctx.hPtF).2
        (fits_fsPrimAnsCap ctx.hWin ctx.hℓ ctx.hW))
      (fun iA iB => fsLSaltRedAtomic (Pt := Pt) pC ℓ pEnc (idsOf iA iB)) hInstAll (tyDflt pEnc R_ext.σ rfl) hNo hOps
      ⟨⟨fun iA iB => (hInitAll iA iB).1.choose, fun iA iB => (hInitAll iA iB).1.choose_spec.1,
        (hInitAll ctx.idA ctx.idB).1.choose_spec.2.trans (by
          change 6 ≤ otherXMax
          unfold fsOtherXMax
          omega)⟩,
       ⟨fun iA iB => (hStepAll iA iB).choose, fun iA iB => (hStepAll iA iB).choose_spec.1,
        fun _ t s _ hQt hR => (((hStepAll ctx.idA ctx.idB).choose_spec.2 t s hQt hR).2.1).trans (Nat.sub_le _ _)⟩,
       ⟨fun iA iB => (hFinAll iA iB).1.choose, fun iA iB => (hFinAll iA iB).1.choose_spec.1,
        fun _ _ _ _ _ => ((hFinAll ctx.idA ctx.idB).1.choose_spec.2 _).trans (Nat.zero_le _)⟩⟩)
    (slot_lay_of_phases ctx true (fsAdvSampCode ℓ Pt pC pEnc SaltPrfG w hwPos)
      (saltPrfQC ℓ Pt pC pEnc w hwPos n) (fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) ctx.hWin.1 pC pEnc)
      (saltEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hwPos pC pEnc) (hInstAll ctx.idA ctx.idB) hNo.1 hNo.2.2
      (lSalt_init_nodes (ℓ := ℓ) hwPos pC pEnc idPair) (lSalt_finish_nodes (ℓ := ℓ) hwPos pC pEnc idPair) (by decide)
      (Or.inl ⟨hNo.2.1, Or.inl ⟨_, lSalt_handle_nodes (ℓ := ℓ) hwPos pC pEnc idPair, by decide⟩⟩))
    (slot1_costs_le hcInit0 hcStep0 hcFin0 hL0.1.le hL0.2.1.le hL0.2.2.le (by omega))
    ⟨(hInitAll ctx.idA ctx.idB).2.1, fun _ t s _ hQt hR => ((hStepAll ctx.idA ctx.idB).choose_spec.2 t s hQt hR).1,
     fun _ s b _ hR => (hFinAll ctx.idA ctx.idB).2 s b hR.1,
     fun v hv => (hInitAll ctx.idA ctx.idB).2.2 qR v hv,
     fun _ s _ hR t hQt v hv => (((hStepAll ctx.idA ctx.idB).choose_spec.2 t s hQt hR).2.2 v hv).2⟩
    (Or.inr fun _ t s _ hQt hR v hv =>
      slotLenOK_of_le (by omega) (((hStepAll ctx.idA ctx.idB).choose_spec.2 t s hQt hR).2.2 v hv).1)
    (Or.inl fun _ _ => Iff.rfl) (lSalt_hdflt (ℓ := ℓ) (n := n) hwPos pC pEnc) (fun _ _ _ h => h)
    (fun _ _ h => Bool.noConfusion h) (fun g₀ x' _ y _ => lSalt_hChal (ℓ := ℓ) (n := n) hwPos pC pEnc g₀ x' y)
    (fun _ _ => allGameQueries_true _) hFitLS hb.2.2.1 hb.1

private theorem dynSlotWireRed_simAndCongr (j : ℕ) (hj : j < fsSlotCount qR) :
    let m := slotToHybridHopIndex qR j
    DynAdv1SimAndCongr ctx (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (gameOf (SlotG Pt ℓ))
      slotClass ((cdInst).slotWireRed m)
      (reSampR fSmp (dynFsSlotWireRed (Pt := Pt) ℓ pC pEnc qR m)) ((R0Inst).slotWireRed m) := by
  intro m
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec ctx.hPtF
  have hm_le : m ≤ 2 * (qR + maxForwardJumps + 1) := slotToHybridHopIndex_le qR j hj
  obtain ⟨hqR32, hqR1_32, hk32, _, _, _, _, _⟩ :=
    slotWire_arith_side (ℓ := ℓ) (n := n) (q := ctx.q) (m := m) ctx.hq32 hm_le
  let R_ext := fsSlotWireRedAtomicExt (Pt := Pt) ℓ pC pEnc qR m
  let RL0 := slotWireRL0 ℓ w hwPos pC ctx.idA ctx.idB pEnc ctx.q m
  have hG : dynFsSlotWireRedExt (Pt := Pt) ℓ pC pEnc qR m = R_ext := by
    simp only [dynFsSlotWireRedExt, ctx.hℓ, hm_le, and_self, ↓reduceIte, R_ext]
  have hR0 : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) pC protoSignalCodec ℓ pEnc (idsOf iA iB) qR).slotWireRed m =
      fsSlotWireRedAtomic (Pt := Pt) pC ℓ pEnc (idsOf iA iB) qR m := fun _ _ => by
    simp only [fsCostedRedsInst, ctx.hℓ, hm_le, and_self, ↓reduceIte]
  have hInstAll := fun iA iB => (congrArg (instDynRed pLift iA iB) hG.symm).trans
    ((dynFsSlotWireRedExt_inst_fs ℓ pC pEnc iA iB qR m).trans (hR0 iA iB))
  have hOps := by
    have h0 := dynFsSlotWireRedR_ops ℓ pC pEnc hwPos qR m
    dsimp only [dynFsSlotWireRed] at h0
    rwa [hG] at h0
  have hFitSW := slotWireRed_dslRedWFit ctx.hWin.1 ctx.hℓ pC ctx.idA ctx.idB pEnc qR m
  have hb := (fsBounds).2.2.2.2.2.1 j hj
  rw [hR0 ctx.idA ctx.idB] at hFitSW hb
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) pC pEnc qR m).2.1
  have hStepG := fun iA iB k hk => sessOKSum_of_cm_eq hwPos pC pEnc (slotWire_hHandleEq hwPos pC iA iB pEnc ctx.q m)
    (slotWireRed_handle_okSum_at ctx.hWin hwPos ctx.hPtL hPtLe hPtEq ctx.hℓ ctx.hW pC pEnc (idsOf iA iB)
      (m / 2) k hk32 hqR32 hk)
  have hStepAt := fun rem (hrem : rem < qR) => hStepG ctx.idA ctx.idB (qR - (rem + 1)) (by omega)
  have hInitOK : SessOK w (aEnc ℓ Pt) slotPadA (slotSiteD ℓ Pt pC pEnc w hwPos n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init (fun _ y => SlotWireReach qR qR y.2) 0 :=
    sessOK_of_eq hwPos pC pEnc (slotWire_hInitEq (Pt := Pt) (ℓ := ℓ) hwPos pC ctx.idA ctx.idB pEnc ctx.q m)
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩)
        (fun _ _ _ => ⟨fun _ => ⟨trivial, Nat.zero_le _⟩, fun _ => ⟨trivial, Nat.zero_le _⟩⟩) (fun _ _ _ => le_refl 0))
  have hFinOK : SessOK w (aEnc ℓ Pt) slotPadA (slotSiteD ℓ Pt pC pEnc w hwPos n)
      (fun _ : Env [RL0.σ, .bool] => True) RL0.finish (fun _ _ => True) 0 :=
    sessOK_of_eq hwPos pC pEnc (slotWire_hFinEq (Pt := Pt) (ℓ := ℓ) hwPos pC ctx.idA ctx.idB pEnc ctx.q m)
      (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
  have hFin : GsuppFiniteAll _ slotPadA := slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hwPos ctx.hPtL pC pEnc
  have mkPre := fun {rem t} {s : RL0.σ.denote} (hQt : slotQ t) (hR : slotWireReach w qR (rem + 1) s) =>
    (⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩ :
      slotWireHandlePre ℓ n (qR - (rem + 1)) (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)))
  dsimp only [dynFsCompileCodeInst, dynFsSlotWireRed]
  rw [hG, hR0 ctx.idA ctx.idB]
  exact slotTarget_simAndCongr ctx (hInstAll ctx.idA ctx.idB) (tyDflt pEnc R_ext.σ rfl) hNo
    (slotWireReach w qR) (fun _ _ h => h.2.1)
    (slotGen_of_ops_sum ctx hFin
      (sEnc_eq_aEnc (ℓ := ℓ) (Pt := Pt) ▸ fsAdvSampCode_ok35 ℓ Pt pC pEnc (SlotG Pt ℓ) ctx.hWin.1 _ rfl)
      (slotOtccaQC_ok pC pEnc hwPos ctx.hWin.1 ctx.hWin.2 ctx.hPtL hPtEq
        (fits_fsPrimAnsCap ctx.hWin ctx.hℓ ctx.hW) (fits_fsSlotAnsCap ctx.hWin ctx.hℓ ctx.hW))
      (fun iA iB => fsSlotWireRedAtomic (Pt := Pt) pC ℓ pEnc (idsOf iA iB) qR m) hInstAll
      (tyDflt pEnc R_ext.σ rfl) hNo hOps
      ⟨⟨fun iA iB => exactX slotPadA slotE0 slotEC0 (slotWireRL0 ℓ w hwPos pC iA iB pEnc ctx.q m).init,
        fun _ _ => CompXBSum.of_compXB (compXB_exactX slotPadA _ _ hFin _),
        (exactX_le_dynX_slot (n := n) hwPos pC pEnc RL0.init _).trans
          ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans (Nat.zero_le _))⟩,
       ⟨fun iA iB => (hStepG iA iB qR hqR1_32).xb.choose, fun iA iB => (hStepG iA iB qR hqR1_32).xb.choose_spec.1,
        fun _ t s _ hQt hR => ((hStepG ctx.idA ctx.idB qR hqR1_32).xb.choose_spec.2
          (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
          ⟨fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.1 i),
           fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.2 i), t, hQt.1, rfl⟩
          (slotEnvFits ctx hR.2.1 hQt)).trans (Nat.sub_le _ _)⟩,
       ⟨fun iA iB => exactX slotPadA slotE0 slotEC0 (slotWireRL0 ℓ w hwPos pC iA iB pEnc ctx.q m).finish,
        fun _ _ => CompXBSum.of_compXB (compXB_exactX slotPadA _ _ hFin _),
        fun _ s b _ hR => (exactX_le_dynX_slot (n := n) hwPos pC pEnc RL0.finish _).trans
          ((hFinOK.dyn (.cons s (.cons b .nil)) trivial ⟨hR.2.1, trivial, trivial⟩).trans (Nat.zero_le _))⟩⟩)
    (slotWire_init_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR m)
    ((slotWire_hHandleEq hwPos pC ctx.idA ctx.idB pEnc ctx.q m).trans
      (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hwPos pC pEnc (.var (.succ .zero)) _ _ rfl))
    (slotWire_encArm_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR (m / 2))
    (slotWire_decArm_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR (m / 2))
    (slotWire_finish_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR m) (by decide)
    (slotWire_init_cost (ℓ := ℓ) hwPos pC pEnc idPair qR m)
    (slotWire_handle_cost hwPos ctx.hℓ pC pEnc idPair qR m hm_le)
    (slotWire_finish_cost (ℓ := ℓ) hwPos pC pEnc idPair qR m) (by omega)
    ⟨hInitOK.fits _ rfl ⟨trivial, trivial⟩,
     fun rem t s hrem hQt hR => (hStepAt rem hrem).fits _ (mkPre hQt hR) (slotEnvFits ctx hR.2.1 hQt),
     fun _ s b _ hR => hFinOK.fits _ trivial ⟨hR.2.1, trivial, trivial⟩,
     fun v hv => ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2, hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩,
     fun rem s hrem hR t hQt v hv =>
       let hPost := (hStepAt rem hrem).post _ (mkPre hQt hR) (slotEnvFits ctx hR.2.1 hQt) v hv
       have hSubEq : qR - (rem + 1) + 1 = qR - rem := by omega
       ⟨Nat.le_of_succ_le hrem,
        ((hStepAt rem hrem).valFitsW hwPos pC pEnc (mkPre hQt hR) (slotEnvFits ctx hR.2.1 hQt) hv).2,
        ⟨fun i => hSubEq ▸ hPost.1 i, fun i => hSubEq ▸ hPost.2.1 i⟩⟩⟩
    (fun rem t s hrem hQt hR v hv =>
      ((hStepAt rem hrem).post _ (mkPre hQt hR) (slotEnvFits ctx hR.2.1 hQt) v hv).2.2 t hQt.1 rfl)
    hFitSW hb.2.2.1 hb.1

private theorem dynLWireRed_simAndCongr :
    DynAdv1SimAndCongr ctx (wireGameFit (lWire pC protoSignalCodec ℓ)) (fsWF_slot Pt ℓ w)
      (gameOf (SlotG Pt ℓ)) slotClass (cdInst).lWireRed
      (reSampR fSmp (dynFsLWireRed (Pt := Pt) ℓ pC pEnc qR)) (R0Inst).lWireRed := by
  let hI := wireOtccaSurjR ℓ Pt w hwPos
  let I_R := wireOtccaTargetIfaceR ℓ Pt w hwPos
  let I_pad := fsPadIface ℓ Pt pC pEnc (WireG ℓ) I_R
  let _ := padDomCodec ℓ Pt pC pEnc (WireG ℓ) I_R hI
  let _ := padPairCodec ℓ Pt pC pEnc (WireG ℓ) I_R hI
  let A := fsWirePadA ℓ Pt pC pEnc w hwPos n
  let E0 := fsEMF0 ℓ Pt pC pEnc w
  let EC0 : ExtCodeC pOps I_pad := asmExtCodeC
    (fsAdvSampCode ℓ Pt pC pEnc (WireG ℓ) w hwPos) (wireOtccaQC ℓ Pt pC pEnc w hwPos n) concreteCompMapCfmCode
  let R_ext := fsLWireRedAtomicExt (Pt := Pt) ℓ pC pEnc qR
  have hG : dynFsLWireRedExt (Pt := Pt) ℓ pC pEnc qR = R_ext := by
    simp only [dynFsLWireRedExt, ctx.hℓ, ↓reduceIte, R_ext]
  have hR0 : (R0Inst).lWireRed = fsLWireRedAtomic (Pt := Pt) pC ℓ pEnc idPair qR := by
    simp only [fsCostedRedsInst, ctx.hℓ, ↓reduceIte]
  have hInstId := (congrArg (instDynRed pLift ctx.idA ctx.idB) hG.symm).trans
    ((dynFsLWireRedExt_inst_fs ℓ pC pEnc ctx.idA ctx.idB qR).trans hR0)
  have hGen0 := dynLWireRed_gen_session (qep := ctx.qep) ctx.hWin ctx.hPtL ctx.hPtF pC pEnc ctx.hℓ ctx.hW
  dsimp only [dynFsLWireRed] at hGen0
  rw [hG] at hGen0
  have hFitLW := lWireRed_dslRedWFit (n := n) ctx.hWin.1 ctx.hℓ pC ctx.idA ctx.idB pEnc qR
  have hb := (fsBounds).2.2.2.2.2.2.1
  rw [hR0] at hFitLW hb
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA ctx.hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n g₀, fun _ _ h => h⟩) (fun _ _ _ h => h)
  have hMaxLIds_H := maxLIdsC_fsLWire_handle_le ℓ pC pEnc qR
  have hExtR0 : ExtR 7 E0 := fsEMF0_extR ℓ Pt pC pEnc w ctx.hWin.1
  have hExtRC0 : ExtRC 7 EC0 := mkAdvExtRC7 hwPos pC pEnc (WireG ℓ) _
  have hInit := lWire_init_ok (Pt := Pt) (ℓ := ℓ) (n := n) (q := ctx.q) ctx.hWin pC pEnc idPair
  have hStep := fun rem t st hQt hReach =>
    lWire_step_ok ctx.hWin ctx.hPtF ctx.hℓ ctx.hq32 ctx.hW pC ctx.idA ctx.idB pEnc rem t st hQt hReach
  have hFinOK := fun s b => lWire_finish_ok (ℓ := ℓ) (n := n) (q := ctx.q) ctx.hWin pC pEnc idPair s b
  let RL0 : SlotRed I_pad := AdvLift1 ctx.P fSmp (fsLWireRedAtomic (Pt := Pt) pC ℓ pEnc idPair qR)
  dsimp only [dynFsCompileCodeInst, dynFsLWireRed]
  rw [hG, hR0]
  have add0 : ∀ {a b c d : ℕ}, c = 0 → a ≤ d → a + b * c ≤ d := fun hc h => hc ▸ h
  exact dynSlot1Stage_simAndCongr ctx (wireGameFit (lWire pC protoSignalCodec ℓ)) (atomicSampR_deq w hwPos)
    hI (wireOtccaTargetIface_fwdU ℓ Pt) hFin (lWireQ (Pt := Pt) ℓ w n hwPos pC pEnc)
    (fsEMF0_extOKOn_false ℓ Pt pC pEnc (by decide)) R_ext hInstId (tyDflt pEnc R_ext.σ rfl)
    (fun k s => lWireReach ctx.q k s ∧ ValFitsW w (aEnc ℓ Pt) RL0.σ s) (fun _ _ h => h.2)
    (slotGen_of_redGen1 ctx hFin hInstId
      (Reach0 := fun k s => lWireReach ctx.q k s ∧ ValFitsW w (aEnc ℓ Pt) RL0.σ s) hGen0
      (add0 (rfl : maxLIdsC R_ext.init = 0) (hInit.1.trans (Nat.sub_le _ _)))
      (fun rem t s _ hQt hR =>
        (Nat.add_le_add (hStep rem t s hQt hR.1).1
          ((Nat.mul_le_mul (lIdsRhsExtra_fsEMF0_le ctx) hMaxLIds_H).trans (by decide))).trans
          (Nat.sub_add_cancel (by
            unfold fsOtherXMax
            omega)).le)
      (fun _ s b _ _ => add0 (rfl : maxLIdsC R_ext.finish = 0) ((hFinOK s b).1.trans (Nat.sub_le _ _))))
    (slot_lay_of_phases ctx false (fsAdvSampCode ℓ Pt pC pEnc (WireG ℓ) w hwPos)
      (wireOtccaQC ℓ Pt pC pEnc w hwPos n) hExtR0 hExtRC0 hInstId rfl rfl
      (lWire_init_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR) (lWire_finish_nodes (ℓ := ℓ) hwPos pC pEnc idPair qR)
      (by decide) (Or.inr ⟨compReq_asm_le_cDepth E0 hExtR0 (fsAdvSampCode ℓ Pt pC pEnc (WireG ℓ) w hwPos)
        (wireOtccaQC ℓ Pt pC pEnc w hwPos n)
        (fun s => Nat.le_of_add_le_add_right
          ((fsAdvSampCode_R ℓ Pt pC pEnc (WireG ℓ) (J := I_R) hwPos (by decide : 3 ≤ 7)).req_le s))
        (by
          rintro ((_ | ⟨_, hs⟩ | _) | _)
          all_goals
            first
            | exact nomatch hs
            | exact (by decide : 1 ≤ 5)) _,
        _, lWire_handle_cDepth (ℓ := ℓ) hwPos pC pEnc idPair qR, by decide⟩))
    (slot1_costs_le (lWire_init_cost (ℓ := ℓ) hwPos pC pEnc idPair qR)
      (lWire_handle_cost (ℓ := ℓ) hwPos ctx.hℓ pC pEnc idPair qR)
      (lWire_finish_cost (ℓ := ℓ) hwPos pC pEnc idPair qR)
      (bI := 0) (bH := 2) (bF := 0) le_rfl hMaxLIds_H le_rfl (by omega))
    ⟨hInit.2.1, fun rem t s _ hQt hR => (hStep rem t s hQt hR.1).2.1, fun _ s b _ _ => (hFinOK s b).2.1,
     fun v hv => ⟨hInit.2.2.2 v hv,
       (compFitsW_val w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ⟨trivial, trivial⟩ hInit.2.1 v hv).2⟩,
     fun rem s _ hR t hQt v hv => ⟨((hStep rem t s hQt hR.1).2.2.2 v hv).2,
       (compFitsW_val w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
         (slotEnvFits ctx hR.2 hQt) (hStep rem t s hQt hR.1).2.1 v hv).2⟩⟩
    (Or.inr fun rem t s _ hQt hR v hv => slotLenOK_of_le (by omega) ((hStep rem t s hQt hR.1).2.2.2 v hv).1)
    (Or.inr ⟨hInit.2.2.1, fun rem t s _ hQt hR => (hStep rem t s hQt hR.1).2.2.1,
      fun _ s b _ _ => (hFinOK s b).2.2⟩)
    (lWire_hdflt hwPos pC pEnc) (fun _ _ _ h => h) (fun _ _ h => h.elim)
    (fun (g₀ : OTCCATag) x' hQ' y hWF => by
      have hlay := wireOtcca_ans_layEnc g₀ x' ((wireOtccaSurj ℓ Pt).ansBack g₀ x' y)
      rw [(wireOtccaSurj ℓ Pt).fwd_back g₀ x' y] at hlay
      dsimp only [A, fsWirePadA] at hlay ⊢
      erw [hlay]
      cases g₀ with
      | enc =>
        rcases x' with ⟨ids, hdr, m⟩
        have hfit := wireGameFit_enc_len pC (fitBytesN 66 ids) (wireSignalHdrOfV hdr) m y hWF
        have := encode_ids_len (fitBytesN 66 ids)
        simp only [encode_prod_len] at hfit
        change (BitCodec.encode (wireSignalHdrOfV hdr)).length + (BitCodec.encode m).length ≤
          sessSendMaxSlot ℓ + 328 at hQ'
        change (BitCodec.encode (α := Option (List (BitVec 8) × BitVec 64)) y).length ≤ fsWireAnsCap ℓ n .enc
        dsimp only [sessSendMaxSlot, fsWireAnsCap] at hQ' ⊢
        omega
      | dec =>
        rcases x' with ⟨ids, ser, tag⟩
        have hfit := wireGameFit_dec_len pC (fitBytesN 66 ids) ser tag y hWF
        have := encode_ids_len (fitBytesN 66 ids)
        have := encode_bitVec_length tag
        simp only [encode_prod_len] at hfit
        change (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n at hQ'
        change (BitCodec.encode (α := Option (SignalHeader × List (BitVec 8))) y).length ≤ fsWireAnsCap ℓ n .dec
        dsimp only [fsWireAnsCap]
        omega) (fun _ hX => hX.2.1) hFitLW hb.2.2.1 hb.1

end OneStage

/-! ## §3. Concrete 2-Stage Dynamic FS Simulations (`#35–#38`) & Public Export -/

section TwoStage

attribute [local irreducible] hybGsupp gsupp wireEval

private structure DynCoin2SimAndCongr (cd : FsCoin2CodeR ℓ Pt pC pEnc w hwPos)
    (RD : FsRed2 ctx.P coinI (dynInTy (.prod BV256 BV256))) (RS : FsRed2 ctx.P coinI (.prod BV256 BV256)) : Prop where
  prgEq : ∀ X, pubClass X →
    PrgEq (fun rc => runCoin2 ctx.P (gameOf (FsPubG Pt ℓ)) (dId, rc) () w qR rBud
        (cd.compile ℓ Pt pC pEnc (reSampR2 fSmp RD)) (fun _ => X) ((ctx.idA, ctx.idB), rc))
      (fun rc => evalTwoStage1 RS qR false (fun _ => X) rc)
  congr : ∀ {X X' : OracleComp (unifSpec + FsPubG Pt ℓ) Bool}, pubClass X' →
      AdvEqW (fsWF_pub Pt ℓ w ctx.q) X X' →
      let prog := prependConstIds2 w (BitCodec.encode (ctx.idA, ctx.idB)) (cd.compile ℓ Pt pC pEnc (reSampR2 fSmp RD))
      PrgEq (fun rc : BitVec 256 × BitVec 256 => runCoin2 ctx.P (gameOf (FsPubG Pt ℓ)) rc () w qR rBud
          prog (fun _ => X) rc)
        (fun rc : BitVec 256 × BitVec 256 => runCoin2 ctx.P (gameOf (FsPubG Pt ℓ)) rc () w qR rBud
          prog (fun _ => X') rc)

private structure DynAdv2SimAndCongr (cd : FsAdv2Code ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR)
    (RD : FsRed2 ctx.P slotI (dynInTy .unit)) (RS : FsRed2 ctx.P slotI .unit) : Prop where
  advEqW : ∀ X, pubClass X →
    AdvEqW (fsWF_slot Pt ℓ w)
      (runAdv2 ctx.P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) () w qR qR rBud
        (cd.compile ℓ Pt pC pEnc w (reSampR2 fSmp RD)) (fun _ => X) ((ctx.idA, ctx.idB), ()))
      (evalTwoStage1 RS qR false (fun _ => X) ())
  congr : ∀ {X X' : OracleComp (unifSpec + FsPubG Pt ℓ) Bool}, pubClass X' →
      AdvEqW (fsWF_pub Pt ℓ w ctx.q) X X' →
      let prog := prependConstIds2 w (BitCodec.encode (ctx.idA, ctx.idB)) (cd.compile ℓ Pt pC pEnc w (reSampR2 fSmp RD))
      AdvEqW (fsWF_slot Pt ℓ w) (runAdv2 ctx.P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w qR qR rBud
          prog (fun _ => X) ())
        (runAdv2 ctx.P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) () () w qR qR rBud prog (fun _ => X') ())

local notation "coinE" => coinEmb (sessPrimSpec ℓ Pt)
local notation "coinT" => fsTblCoin ℓ Pt pC pEnc
local notation "coinRt" => padRestC ℓ Pt fsCov
local notation "coinPadI" => fsCoinPadIfaceR ℓ Pt pC pEnc w hwPos
local notation "slotE2" => advEmb (SlotG Pt ℓ)
local notation "slotT2" => advTbl (SlotG Pt ℓ)
local notation "slotRt2" => advRt (SlotG Pt ℓ)
local notation "slotPadI" => fsPadIface ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR
local notation "coinEC" => asmExtCodeC (fsCoinSampCode ℓ Pt pC pEnc w hwPos)
  (fsCoinQC ℓ Pt pC pEnc w hwPos n) concreteCompMapCfmCode
local notation "PrgI" =>
  Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ))
    (idealSamplers (S := HSig0 Pt ℓ) (Ty.prod Ty.nat (Ty.base FSort.ad))
      (Ty.base FSort.ct) (lIdeal pC cPSC ℓ pEnc) 1))
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
local notation "MultiI" =>
  Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (Ty.prod Ty.nat (Ty.base FSort.ad))
    (Ty.base FSort.msg) (Ty.base FSort.ct)
    (lIdeal pC cPSC ℓ pEnc) 1) (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev AdvLift2Slot {rIn : Ty (atomicSig ℓ Pt)} (R : FsRed2 ctx.P slotI rIn) :
    FsRed2 ctx.P slotPadI rIn :=
  fsLiftRest2 ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR (reSampR2 fSmp R)

private abbrev prgZeroP (m : ℕ) (iA iB : IdentityKey) :=
  prgRedZeroProg (lAeadR pC cPSC ℓ pEnc (idsOf iA iB)) (lChainPRG (pC).F) 1 1
    (lIdeal pC cPSC ℓ pEnc) 1 qR maxForwardJumps m

private abbrev multiBaseP (la : Bool) (iA iB : IdentityKey) :=
  multiRedProg (lAeadR pC cPSC ℓ pEnc (idsOf iA iB)) (lChainPRG (pC).F) 1 1
    (lIdeal pC cPSC ℓ pEnc) 1 qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la

private abbrev PrgRedStat (m : ℕ)
    (pFin : ∀ iA iB, Comp (HOps0 pC ℓ pEnc (idsOf iA iB)) PrgI [stTy, .bool, .unit] .bool)
    (iA iB : IdentityKey) :=
  compilePureTwoStageRed (RatchCd ℓ Pt) (prgZeroMacroBundle (Pt := Pt) pC ℓ pEnc (idsOf iA iB))
    { prgZeroP ctx m iA iB with finish := pFin iA iB }

private abbrev MultiRedStat (la : Bool)
    (pFin : ∀ iA iB, Comp (HOps0 pC ℓ pEnc (idsOf iA iB)) MultiI [stTy, .bool, .unit] .bool)
    (iA iB : IdentityKey) :=
  compilePureTwoStageRed (RatchCd ℓ Pt) (multiMacroBundle (Pt := Pt) pC ℓ pEnc (idsOf iA iB))
    { multiBaseP ctx la iA iB with finish := pFin iA iB }

local notation "HR1" => HybReach1 ℓ w maxForwardJumps qR Pt
local notation "HR2" => HybReach2 ℓ w Pt
local notation "HRP" => HybReachP ℓ w maxForwardJumps qR Pt

private abbrev inst2 {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R : FsExtRed2 ctx.P I rIn) :=
  instDynRed2 pLift ctx.idA ctx.idB R

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private structure Fs2WireProps {ι ι' : Type} {sp : OracleSpec ι} {T' : OracleSpec ι'}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec (dynInTy rIn).denote]
    (ws : TwoStageWireSpec (FsPubG Pt ℓ) sp sp T' (dynInTy rIn).denote Unit Unit Unit Bool Bool)
    (xIn : rIn.denote) : Prop where
  in1 : ws.cIn₁.encode ((ctx.idA, ctx.idB), xIn) =
    BitCodec.encode (((ctx.idA, ctx.idB), xIn) : (dynInTy rIn).denote) := by rfl
  aIn : ∀ bs, bs = [] → ws.cAIn.decodeOut bs = () := by exact fun _ _ => rfl
  aOut : ∀ b, ws.cAOut.encode b = [b] := by exact fun b => Bool.casesOn b rfl rfl
  ch : ∀ bs, bs = [] → ws.cCh.decodeOut bs = () := by exact fun _ _ => rfl
  in2 : ∀ y : Unit, ws.cIn₂.encode y = [] := by exact fun _ => rfl
  out : ∀ b, ws.cOut.decodeOut [b] = b := by exact fun b => Bool.casesOn b rfl rfl
  encQ : ∀ t, ws.game.encQ t = BitCodec.encode t := by exact fun _ => rfl
  decR : ∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs := by exact fun _ _ => rfl

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem twoStage_phases_eq_of_eq {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ pre₁ pre₂ cd₁ cd₂ res₁ res₂ post₁ post₂ fin₁ fin₂}
    (h : (⟨σ, π, i₁, pre₁, cd₁, res₁, post₁, fin₁⟩ :
        TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
      ⟨σ, π, i₂, pre₂, cd₂, res₂, post₂, fin₂⟩) :
    i₁ = i₂ ∧ pre₁ = pre₂ ∧ cd₁ = cd₂ ∧ res₁ = res₂ ∧ post₁ = post₂ ∧ fin₁ = fin₂ := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [SampleableType Pt] in
private structure Fs2PhasesOK {ι : Type} {T : OracleSpec ι}
    (J : Iface (atomicSig ℓ Pt) T) (A : AnsPred J) (EC : ExtCodeC pOps J)
    {rIn : Ty (atomicSig ℓ Pt)} (xIn : rIn.denote)
    (cInit : Comp pOps J [rIn] (.prod .unit (HybStT ℓ Pt)))
    (cPre : Comp pOps J [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.sum (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cCD : Comp pOps J [HybStT ℓ Pt, .bool] .unit)
    (cRes : Comp pOps J [HybStT ℓ Pt, .unit, .unit] (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (cPost : Comp pOps J [HybStT ℓ Pt, (RatchCd ℓ Pt).Q] (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (cFin : Comp pOps J [HybStT ℓ Pt, .bool, .unit] .bool) : Prop where
  init : SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC) (fun ρ => ρ = .cons xIn .nil) cInit
    (fun _ y => HybHsOK ℓ maxForwardJumps qR 0 y.2.1 ∧ HybSlotOK y.2.2) otherXMax
  pre : ∀ k t s, pubQ t → k < qR → HR1 (k + 1) s →
    SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC) (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil))
      cPre (fun _ y => HybPrePost maxForwardJumps qR k t y)
      (qR * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47))
  chDone : ∀ s b, SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC)
    (fun ρ => ρ = .cons s (.cons b .nil)) cCD (fun _ _ => True) otherXMax
  resume : ∀ t pv s y, pubQ t → HRP t pv s →
    SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC) (fun ρ => ρ = .cons s (.cons pv (.cons y .nil)))
      cRes (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qR v.1) otherXMax
  post : ∀ k t s, pubQ t → k < qR → HR2 (k + 1) s →
    SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC) (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil))
      cPost (fun _ v => v.1 = .inl none) otherXMax
  finish : ∀ s b y, SessOK w (aEnc ℓ Pt) A (fsSiteD (w := w) EC)
    (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) cFin (fun _ _ => True) otherXMax

section TwoStageGeneric

variable {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I_src : Iface (atomicSig ℓ Pt) T} {f : SampFn I_src} {Emb : TEmbed T T'}
  {tbl : OpQTbl (FsOps ℓ Pt ctx.P.C ctx.P.encT) T'} {Rt : RestQ (atomicSig ℓ Pt) T'} {rIn : Ty (atomicSig ℓ Pt)}

local notation "padJ" => LiftPadI I_src f Emb tbl Rt

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem liftPadR2_elimDyn_evals (hTbl : ∀ p, (tbl ((pEmb).toOp p)).isSome = false)
    (x : rIn.denote) (R_ext : FsExtRed2 ctx.P I_src rIn) :
    let RD := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift R_ext)
    let RS := LiftPadR2 I_src f Emb tbl Rt (inst2 ctx R_ext)
    let proj : R_ext.σ.denote → RD.σ.denote := fun s => (s, (ctx.idA, ctx.idB))
    (∀ qF Adv, (RD.eval1 Adv ((ctx.idA, ctx.idB), x) qF false >>= fun o => RD.eval2 o.2 () qF false) =
        (RS.eval1 Adv x qF false >>= fun o => RS.eval2 o.2 () qF false)) ∧
    (RD.init.eval (.cons ((ctx.idA, ctx.idB), x) .nil) =
      (fun p => (p.1, proj p.2)) <$> RS.init.eval (.cons x .nil)) ∧
    (∀ s qv, RD.handlePre.eval (.cons (proj s) (.cons qv .nil)) =
      mapPreOut rfl proj <$> RS.handlePre.eval (.cons s (.cons qv .nil))) ∧
    (∀ s pv y, RD.resume.eval (.cons (proj s) (.cons pv (.cons y .nil))) =
      (fun p => (p.1, proj p.2)) <$> RS.resume.eval (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ s qv, RD.handlePost.eval (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$> RS.handlePost.eval (.cons s (.cons qv .nil))) := by
  intro RD RS proj
  have h1 := liftPadC_elimDyn1_eval pEmb I_src f Emb tbl hTbl Rt ctx.idA ctx.idB
    R_ext.init R_ext.handlePost R_ext.chDone
  have h2 := liftPadC_elimDyn2_eval pEmb I_src f Emb tbl hTbl Rt ctx.idA ctx.idB
    R_ext.handlePre R_ext.resume R_ext.finish
  have hPre : ∀ s qv, RD.handlePre.eval (.cons (proj s) (.cons qv .nil)) =
      mapPreOut rfl proj <$> RS.handlePre.eval (.cons s (.cons qv .nil)) := fun s qv =>
    (h2.1 s qv).trans (congrArg (· <$> _) (funext fun o => by
      rcases o with ⟨_, _⟩ | ⟨_, _, _⟩
      all_goals rfl))
  exact ⟨fun qF Adv => twoStageRed_run_of_phase_map RD RS rfl proj ((ctx.idA, ctx.idB), x) x
      (h1.1 x) (fun s qv => (hPre s qv).trans (congrArg (· <$> _) (funext fun o => by
        rcases o with ⟨_, _⟩ | ⟨_, _, _⟩
        all_goals rfl)))
      h1.2.2 h2.2.1 h1.2.1 h2.2.2 Adv () qF qF false, h1.1 x, hPre, h2.2.1, h1.2.1⟩

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem chDone_queries_zero {R_ext : FsExtRed2 ctx.P I_src rIn}
    (hCD : (inst2 ctx R_ext).chDone = .ret .unit) :
    ∀ wt', (liftC (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))
      (reSampC f (inst2 ctx R_ext).chDone)).queries wt' (fun _ => 0) = 0 := fun _ => by
  rw [hCD]
  rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem dynFs2_run_cap_sim (hTbl : ∀ p, (tbl ((pEmb).toOp p)).isSome = false)
    (x : rIn.denote) (R_ext : FsExtRed2 ctx.P I_src rIn) {k : ℕ}
    (cls : Fin k → T'.Domain → Bool) (caps : Fin k → ℕ) (dflt : ∀ q : T'.Domain, T'.Range q)
    {sim : QueryImpl T' (OracleComp T)}
    (hAns : AnsOK (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) sim)
    (X : OracleComp (unifSpec + FsPubG Pt ℓ) Bool)
    (hQB : ∀ j, IsQueryBoundP (evalTwoStage1 (liftRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))
        (reSampR2 f (inst2 ctx R_ext))) qR false (fun _ => X) x) (fun i => cls j i = true) (caps j)) :
    let RD := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift R_ext)
    let RS := LiftPadR2 I_src f Emb tbl Rt (inst2 ctx R_ext)
    let runD := RD.eval1 (fun _ => X) ((ctx.idA, ctx.idB), x) qR false >>= fun o => RD.eval2 o.2 () qR false
    runD = (RS.eval1 (fun _ => X) x qR false >>= fun o => RS.eval2 o.2 () qR false) ∧
    capQ cls caps dflt runD = runD ∧
    simulateQ sim runD = evalTwoStage1 (reSampR2 f (inst2 ctx R_ext)) qR false (fun _ => X) x := by
  have hRun := (liftPadR2_elimDyn_evals ctx (f := f) (Emb := Emb) (Rt := Rt) hTbl x R_ext).1 qR (fun _ => X)
  refine ⟨hRun, capQ_eq_self cls caps dflt _ fun j => ?_,
    (congrArg (simulateQ sim) hRun).trans
      (simulateQ_liftRestRed2_run (Rt := Rt) hAns (reSampR2 f (inst2 ctx R_ext)) (fun _ => X) x qR qR () false)⟩
  rw [hRun]
  let RM := liftRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) (reSampR2 f (inst2 ctx R_ext))
  have hInl : ((inlRed2 _ Rt RM).eval1 (fun _ => X) x qR false >>= fun o => (inlRed2 _ Rt RM).eval2 o.2 () qR false) =
      evalTwoStage1 RM qR false (fun _ => X) x :=
    congrArg₂ Bind.bind (inlRed2_eval1 (Rt := Rt) RM (fun _ => X) x qR false)
      (funext fun o => inlRed2_eval2 (Rt := Rt) RM o.2 () qR false)
  exact hInl.symm ▸ hQB j

omit [SampleableType Pt] in
attribute [local irreducible] Comp.eval in
private theorem dynFs2_simRC_gen {ιS : Type} {sp : OracleSpec ιS}
    {sc : SampCode padJ} {qc : QueryCode padJ} (hTblPure : ∀ p, (tbl ((pEmb).toOp p)).isSome = false)
    [BitCodec (wireSpec padJ).Domain] [BitCodec (Σ qy : (wireSpec padJ).Domain, (wireSpec padJ).Range qy)]
    {A : AnsPred padJ} (hFin : GsuppFiniteAll _ A) [BitCodec (dynInTy rIn).denote]
    (haIn : adm ℓ Pt (dynInTy rIn) = true) (hfIn : tyFlat (dynInTy rIn) = true)
    (hDesIn : flatDesConst (dynInTy rIn) ≤ 2048) (xIn : rIn.denote) (hxInFit : ValFitsW w (aEnc ℓ Pt) rIn xIn)
    (hxInLen : (BitCodec.encode (((ctx.idA, ctx.idB), xIn) : (dynInTy rIn).denote)).length ≤ 1024)
    (hLayEnc : BitCodec.encode (((ctx.idA, ctx.idB), xIn) : (dynInTy rIn).denote) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy rIn) (adm_noTbl (dynInTy rIn) haIn)) ((ctx.idA, ctx.idB), xIn))
    (rInit_ext : Comp (dynExtOps pOps) I_src [rIn] (.prod .unit (HybStT ℓ Pt)))
    (rPre_ext : Comp (dynExtOps pOps) I_src [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.sum (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD_ext : Comp (dynExtOps pOps) I_src [HybStT ℓ Pt, .bool] .unit)
    (rRes_ext : Comp (dynExtOps pOps) I_src [HybStT ℓ Pt, .unit, .unit] (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rPost_ext : Comp (dynExtOps pOps) I_src [HybStT ℓ Pt, (RatchCd ℓ Pt).Q] (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rFin_ext : Comp (dynExtOps pOps) I_src [HybStT ℓ Pt, .bool, .unit] .bool)
    (hNo : Fs2NoLIds (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ :
      FsExtRed2 ctx.P I_src rIn))
    (ws : TwoStageWireSpec (FsPubG Pt ℓ) sp sp T' (dynInTy rIn).denote Unit Unit Unit Bool Bool)
    (hws : Fs2WireProps ctx ws xIn)
    (hsc : SampCodeOK (O := pOps) w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    (hqc : QueryCodeOKOn (O := pOps) w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => g.isLeft = true) qc)
    (hOpsDyn : Red2Ops pOpB (LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))))
    (hOps0 : ∀ iA iB, Red2Ops pOpB (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 pLift iA iB
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))))
    (hReq0 : Fs2Req0 pE (asmExtCodeC sc qc concreteCompMapCfmCode) (LiftPadR2 I_src f Emb tbl Rt (inst2 ctx
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))))
    (hCost0 : Fs2Cost0 ctx.q (LiftPadR2 I_src f Emb tbl Rt (inst2 ctx
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))))
    (hPh0 : let RL0 := LiftPadR2 I_src f Emb tbl Rt (inst2 ctx
        (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))
      Fs2PhasesOK ctx padJ A (asmExtCodeC sc qc concreteCompMapCfmCode) xIn
        RL0.init RL0.handlePre RL0.chDone RL0.resume RL0.handlePost RL0.finish)
    (XP : IdentityKey → IdentityKey → Env [HybStT ℓ Pt, (RatchCd ℓ Pt).Q] → ℕ)
    (hXPSum : ∀ iA iB, CompXBSum A pE (asmExtCodeC sc qc concreteCompMapCfmCode)
      (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 pLift iA iB
        (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ :
          FsExtRed2 ctx.P I_src rIn))).handlePre (XP iA iB))
    (hXPLe : ∀ k t s, pubQ t → k < qR → HR1 (k + 1) s →
      XP ctx.idA ctx.idB (.cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) ≤ otherXMax)
    (hReach0 : ReachOK2QYT (LiftPadR2 I_src f Emb tbl Rt (inst2 ctx
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn)))
      A pubQ (fun _ : Unit => True) HR1 HR2 HRP qR qR xIn) :
    let EC0 := asmExtCodeC sc qc concreteCompMapCfmCode
    let RL_dyn := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift
      (⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩ : FsExtRed2 ctx.P I_src rIn))
    ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A pubQ (fun _ => True) pE EC0 RL_dyn
        (fsRatchet2StageRC (dynInTy rIn) (adm_noTbl _ haIn) w hwPos n ctx.q pE EC0 RL_dyn)
        (ws.withBridges (wireBridgeT padJ) (wireBridgeT padJ))
        Inv1 Inv2 InvP Reach1D Reach2D ReachPD qR qR ((ctx.idA, ctx.idB), xIn) := by
  obtain ⟨hw64, hw128⟩ := ctx.hWin
  intro EC0 RL_dyn
  let Q : ∀ g' : (padJ).Tag, ((padJ).dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let sDflt := tyDflt pEnc (HybStT ℓ Pt) rfl
  let hW := ctx.hWin
  let iA := ctx.idA
  let iB := ctx.idB
  have hGen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A pE EC0 RL_dyn :=
    sumInl_gen2_of_asmOn_ops_sum (I := padJ) _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hw64) hsc hqc (concreteCompMapCfmCode_ok (by omega))
      hOpsDyn (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by omega) (by omega)
  have hTrI := elimDynInit_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rInit_ext xIn
  have hTrPre := elimDynHandlePre_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rPre_ext
  have hTrCD := elimDynFinish1_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rCD_ext
  have hTrRes := elimDynResume_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rRes_ext
  have hTrPost := elimDynHandle_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rPost_ext
  have hTrFin := elimDynFinish2_transfer pEmb hW I_src f Emb tbl hTblPure Rt A Q hFin pE EC0 iA iB rFin_ext
  have hReqPh := compReq_elimDynPhases_fs_le_gen hw64 pC pEnc true I_src f Emb tbl hTblPure Rt sc qc iA iB
  have hle : ∀ {a b : ℕ}, a ≤ b + 32 → b ≤ 2 ^ 14 → a ≤ 2 ^ 14 + 64 := fun h1 h2 => by omega
  have qDflt := tyDflt pEnc (RatchCd ℓ Pt).Q rfl
  have cNo : ∀ {Γ t} {c : Comp (dynExtOps pOps) I_src Γ t} {a b k : ℕ},
      noLIdsC c = true → a ≤ b + 12 * maxLIdsC c + 32 → b ≤ k → a ≤ k + 100 := fun hn h1 h2 => by
    rw [maxLIdsC_eq_zero_of_noLIds _ hn] at h1
    omega
  let Reach1D : ℕ → RL_dyn.σ.denote → Prop := fun k ⟨s, ids⟩ => (iA, iB) = ids ∧ HR1 k s
  let Reach2D : ℕ → RL_dyn.σ.denote → Prop := fun k ⟨s, ids⟩ => (iA, iB) = ids ∧ HR2 k s
  let ReachPD : (FsPubG Pt ℓ).Domain → RL_dyn.π.denote → RL_dyn.σ.denote → Prop :=
    fun t pv ⟨s, ids⟩ => (iA, iB) = ids ∧ HRP t pv s
  have hReachD : ReachOK2QYT RL_dyn A pubQ (fun _ : Unit => True) Reach1D Reach2D ReachPD qR qR
      ((iA, iB), xIn) :=
    { rInit := fun _ => of_eq_image (P := fun v => Reach1D qR v.2) hTrI.gsupp fun v hm0 => ⟨rfl, hReach0.rInit v hm0⟩
      rPre := fun k ⟨s, ids⟩ hk ⟨hIds, hs⟩ t ht _ hv => by
        subst hIds
        rcases (hTrPre s _).gsupp ▸ hv with ⟨⟨_, s'⟩ | ⟨_, _, s'⟩, hm0, rfl⟩
        all_goals exact ⟨rfl, hReach0.rPre k s hk hs t ht _ hm0⟩
      rCD := fun k ⟨s, _⟩ hk ⟨hIds, hs⟩ => ⟨hIds, hReach0.rCD k s hk hs⟩
      rRes := fun t pv ⟨s, _⟩ ht ⟨hIds, hs⟩ y hy _ =>
        hIds ▸ of_eq_image (P := fun v => Reach2D qR v.2) (hTrRes s pv y).gsupp fun v hm0 =>
          ⟨rfl, hReach0.rRes t pv s ht hs y hy v hm0⟩
      rPost := fun k ⟨s, _⟩ hk ⟨hIds, hs⟩ t ht _ =>
        hIds ▸ of_eq_image (P := fun v => Reach2D k v.2) (hTrPost s _).gsupp fun v hm0 =>
          ⟨rfl, hReach0.rPost k s hk hs t ht v hm0⟩ }
  have mkXB := fun {Γ t} (c : Comp (dynExtOps pOps) I_src Γ t)
      (hO : ∀ a b, CompOps pOpB (liftPadC I_src f Emb tbl Rt (instDynComp pLift a b c))) =>
    let h := fun a b => compXB_le_dynX_of_fsOpB hw64 A hFin EC0
      (liftPadC I_src f Emb tbl Rt (instDynComp pLift a b c)) (hO a b)
    (⟨fun a b => (h a b).choose, fun a b => CompXBSum.of_compXB (h a b).choose_spec.1,
      fun ρ => (h iA iB).choose_spec.2 ρ⟩ :
      Σ' X : IdentityKey → IdentityKey → Env Γ → ℕ,
        (∀ a b, CompXBSum A pE EC0 (liftPadC I_src f Emb tbl Rt (instDynComp pLift a b c)) (X a b)) ∧
        ∀ ρ, X iA iB ρ ≤ dynX A (fsSiteD (w := w) EC0)
          (liftPadC I_src f Emb tbl Rt (instDynComp pLift iA iB c)) ρ)
  have hQFit := fun {t} (ht : pubQ t) => valFitsW_qenc_of_pubQIn hW ctx.hℓ ctx.hW ht
  obtain ⟨XI, hXIS, hXIL⟩ := mkXB rInit_ext (fun a b => (hOps0 a b).1)
  obtain ⟨XCD, hXCDS, hXCDL⟩ := mkXB rCD_ext (fun a b => (hOps0 a b).2.2.1)
  obtain ⟨XR, hXRS, hXRL⟩ := mkXB rRes_ext (fun a b => (hOps0 a b).2.2.2.1)
  obtain ⟨XPo, hXPoS, hXPoL⟩ := mkXB rPost_ext (fun a b => (hOps0 a b).2.2.2.2.1)
  obtain ⟨XF, hXFS, hXFL⟩ := mkXB rFin_ext (fun a b => (hOps0 a b).2.2.2.2.2)
  obtain ⟨Inv1, Inv2, InvP, hh⟩ := redHoles2NYBT_fsRatchet_dyn (J := padJ) ctx.hPtF (dynInTy rIn) (adm_noTbl _ haIn)
    haIn hfIn hDesIn w hW n ctx.qep ctx.q ctx.hℓ ctx.hW EC0 RL_dyn
    (ws.withBridges (wireBridgeT padJ) (wireBridgeT padJ)) ((iA, iB), xIn)
    hws.in1 hws.aIn hws.aOut hws.ch hws.in2 hws.out hws.encQ hws.decR
    ⟨valFitsW_idsT (by omega) iA iB, hxInFit⟩ hxInLen hLayEnc Reach1D Reach2D ReachPD hGen
    ⟨hle (hReqPh.1 rInit_ext hNo.1) hReq0.1, hle (hReqPh.2.2.2.1 rPre_ext hNo.2.1) hReq0.2.1,
      hle (hReqPh.2.2.1 rCD_ext hNo.2.2.1) hReq0.2.2.1, hle (hReqPh.2.2.2.2.1 rRes_ext hNo.2.2.2.1) hReq0.2.2.2.1,
      hle (hReqPh.2.1 rPost_ext hNo.2.2.2.2.1) hReq0.2.2.2.2.1,
      hle (hReqPh.2.2.2.2.2 rFin_ext hNo.2.2.2.2.2) hReq0.2.2.2.2.2⟩
    ⟨cNo hNo.1 hTrI.cost hCost0.1, cNo hNo.2.1 (hTrPre sDflt qDflt).cost hCost0.2.1,
      cNo hNo.2.2.1 (hTrCD sDflt false).cost hCost0.2.2.1,
      cNo hNo.2.2.2.1 (hTrRes sDflt () ()).cost hCost0.2.2.2.1,
      cNo hNo.2.2.2.2.1 (hTrPost sDflt qDflt).cost hCost0.2.2.2.2.1,
      cNo hNo.2.2.2.2.2 (hTrFin sDflt false ()).cost hCost0.2.2.2.2.2⟩
    ⟨_, hTrI.xbSum hNo.1 XI hXIS, (hXIL _).trans (hPh0.init.dyn _ rfl ⟨hxInFit, trivial⟩)⟩
    ⟨_, (hTrPre sDflt qDflt).xbSum hNo.2.1 XP hXPSum,
      fun k t ⟨s, _⟩ ht hk ⟨hIds, hs⟩ => hIds ▸ hXPLe k t s ht hk hs⟩
    ⟨_, (hTrCD sDflt false).xbSum hNo.2.2.1 XCD hXCDS,
      fun _ ⟨s, _⟩ b _ ⟨hIds, hs⟩ => hIds ▸ (hXCDL _).trans ((hPh0.chDone s b).dyn _ rfl ⟨hs.1, trivial, trivial⟩)⟩
    ⟨_, (hTrRes sDflt () ()).xbSum hNo.2.2.2.1 XR hXRS,
      fun t pv ⟨s, _⟩ y ht ⟨hIds, hs⟩ =>
        hIds ▸ (hXRL _).trans ((hPh0.resume t pv s y ht hs).dyn _ rfl ⟨hs.2.1, trivial, trivial, trivial⟩)⟩
    ⟨_, (hTrPost sDflt qDflt).xbSum hNo.2.2.2.2.1 XPo hXPoS,
      fun k t ⟨s, _⟩ ht hk ⟨hIds, hs⟩ =>
        hIds ▸ (hXPoL _).trans ((hPh0.post k t s ht hk hs).dyn _ rfl ⟨hs, hQFit ht, trivial⟩)⟩
    ⟨_, (hTrFin sDflt false ()).xbSum hNo.2.2.2.2.2 XF hXFS,
      fun _ ⟨s, _⟩ b y _ ⟨hIds, hs⟩ =>
        hIds ▸ (hXFL _).trans ((hPh0.finish s b y).dyn _ rfl ⟨hs, trivial, trivial, trivial⟩)⟩
    ⟨hTrI.fits ⟨hxInFit, trivial⟩ (hPh0.init.fits (.cons xIn .nil) rfl ⟨hxInFit, trivial⟩),
      fun k t ⟨s, _⟩ ht hk ⟨hIds, hs⟩ => hIds ▸
        (hTrPre s _).fits ⟨hs.1, hQFit ht, trivial⟩ ((hPh0.pre k t s ht hk hs).fits _ rfl ⟨hs.1, hQFit ht, trivial⟩),
      fun _ ⟨s, _⟩ b _ ⟨hIds, hs⟩ => hIds ▸
        (hTrCD s b).fits ⟨hs.1, trivial, trivial⟩ ((hPh0.chDone s b).fits _ rfl ⟨hs.1, trivial, trivial⟩),
      fun t pv ⟨s, _⟩ y ht ⟨hIds, hs⟩ => hIds ▸ (hTrRes s pv y).fits ⟨hs.2.1, trivial, trivial, trivial⟩
        ((hPh0.resume t pv s y ht hs).fits _ rfl ⟨hs.2.1, trivial, trivial, trivial⟩),
      fun k t ⟨s, _⟩ ht hk ⟨hIds, hs⟩ => hIds ▸
        (hTrPost s _).fits ⟨hs, hQFit ht, trivial⟩ ((hPh0.post k t s ht hk hs).fits _ rfl ⟨hs, hQFit ht, trivial⟩),
      fun _ ⟨s, _⟩ b y _ ⟨hIds, hs⟩ => hIds ▸ (hTrFin s b y).fits ⟨hs, trivial, trivial, trivial⟩
        ((hPh0.finish s b y).fits _ rfl ⟨hs, trivial, trivial, trivial⟩)⟩
    (fun k t ⟨s, ids⟩ _ _ ht hk ⟨hIds, hs⟩ hv => by
      subst hIds
      rcases (hTrPre s _).gsupp ▸ hv with ⟨⟨_, _⟩ | ⟨_, _, _⟩, hm0, hEq'⟩
      · cases hEq'
        exact ((hPh0.pre k t s ht hk hs).post _ rfl ⟨hs.1, hQFit ht, trivial⟩ _ hm0).1
      · exact nomatch hEq')
    (fun t pv ⟨s, _⟩ y _ ht ⟨hIds, hs⟩ =>
      hIds ▸ of_eq_image (P := fun v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qR v.1) (hTrRes s pv y).gsupp
        fun _ hm0 => (hPh0.resume t pv s y ht hs).post _ rfl ⟨hs.2.1, trivial, trivial, trivial⟩ _ hm0)
    (fun k t ⟨s, _⟩ _ ht hk ⟨hIds, hs⟩ =>
      hIds ▸ of_eq_image (P := fun v => v.1 = .inl none) (hTrPost s _).gsupp
        fun _ hm0 => (hPh0.post k t s ht hk hs).post _ rfl ⟨hs, hQFit ht, trivial⟩ _ hm0)
    hReachD
  exact ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩

end TwoStageGeneric

section DynRam2Core

variable {ιS ιI : Type} {sp : OracleSpec ιS} [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
  {T_src : OracleSpec ιI} {I_src : Iface (atomicSig ℓ Pt) T_src} {f : SampFn I_src}
  {Emb : TEmbed T_src (unifSpec + sp)} {tbl : OpQTbl (FsOps ℓ Pt ctx.P.C ctx.P.encT) (unifSpec + sp)}
  {Rt : RestQ (atomicSig ℓ Pt) (unifSpec + sp)}

local notation "padJ" => LiftPadI I_src f Emb tbl Rt

omit [Zero Pt] [SampleableType Pt] in
/-- Unified 2-stage dynamic RAM congruence core with `prependConstIds2` wrapping, parameterized
over the challenge regime (`Coin2` vs `Adv2`). -/
private theorem dynRam2CongrOK_core [BitCodec (wireSpec padJ).Domain]
    [BitCodec (Σ q : (wireSpec padJ).Domain, (wireSpec padJ).Range q)]
    {rInS : Ty (atomicSig ℓ Pt)} [BitCodec rInS.denote]
    {A : AnsPred padJ} {EC : ExtCodeC pOps padJ} {R_atom : FsExtRed2 ctx.P I_src rInS} {rc2 : RedCode2}
    (ws : TwoStageWireSpec (FsPubG Pt ℓ) sp sp (unifSpec + sp) (dynInTy rInS).denote Unit Unit Unit Bool Bool)
    (xS : rInS.denote) (hxLen : (BitCodec.encode xS).length ≤ 512)
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (R_atom.σ.prod (IdsT ℓ Pt)).denote → Prop}
    {InvP : (FsPubG Pt ℓ).Domain → RAMSnapshot numRegs → R_atom.π.denote →
      (R_atom.σ.prod (IdsT ℓ Pt)).denote → Prop}
    {Reach1 Reach2 : ℕ → (R_atom.σ.prod (IdsT ℓ Pt)).denote → Prop}
    {ReachP : (FsPubG Pt ℓ).Domain → R_atom.π.denote → (R_atom.σ.prod (IdsT ℓ Pt)).denote → Prop}
    (hh : RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A pubQ (fun _ => True) pE EC
      (LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift R_atom)) rc2
      (ws.withBridges (wireBridgeT _) (wireBridgeT _)) Inv1 Inv2 InvP Reach1 Reach2 ReachP qR qR
      ((ctx.idA, ctx.idB), xS))
    (hTbl : ∀ p, (tbl ((pEmb).toOp p)).isSome = false) (hws : Fs2WireProps ctx ws xS)
    {k : ℕ} {BSt : Type} (chal₀ : QueryImpl (unifSpec + sp) (StateT BSt ProbComp))
    (hPhaseEq : ∀ {r : ℕ} (prog : RAMProgram r) fuel snap bs,
      simulateQ (chal₀ ∘ₛ (unifBridge sp).toQueryImpl)
          (evalRAMPhase (spec := sp) w RAMMacros.none prog fuel snap bs) =
        simulateQ (chal₀ ∘ₛ wireBridge padJ) (evalRAMPhase (spec := wireSpec padJ) w RAMMacros.none prog fuel snap bs))
    (getB : BSt → Fin k → ℕ) (SInvB : BSt → Prop) (bInit qI qPre qRes : Fin k → ℕ)
    (hBudLe : ∀ j, qI j + (qR * qPre j + qRes j) ≤ bInit j)
    (QBC : ∀ {Γ t}, Comp pOps I_src Γ t → Env Γ → (Fin k → ℕ) → Prop)
    (SimEv : ∀ {tS : Ty (atomicSig ℓ Pt)}, OracleComp T_src tS.denote → tS.denote → BSt → BSt → Prop)
    (hPhase : ∀ {ΓD ΓS tD tS} {α γ : Type} {Rel : α → γ → Prop} {X}
        (cD : Comp pOps padJ ΓD tD) (ρD : Env ΓD) (cS : Comp pOps I_src ΓS tS) (ρS : Env ΓS)
        (fMap : tS.denote → tD.denote), cD.eval ρD = fMap <$> (liftPadC I_src f Emb tbl Rt cS).eval ρS →
        (m : tD.denote → γ) →
        Coup Rel (simulateQ (liftImpl (implA padJ A)) X) (simulateQ (liftImpl (implA padJ A)) (m <$> wireEval cD ρD)) →
        compQFit A (fun g' _ => g'.isLeft = true) cD ρD → ∀ (qv : Fin k → ℕ), QBC cS ρS qv →
        ∀ bs, (∀ j, qv j ≤ getB bs j) → SInvB bs →
        ∀ p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge padJ) X).run bs),
          ∃ yS : tS.denote, m (fMap yS) ∈ gsupp padJ A (m <$> wireEval cD ρD) ∧
            SimEv (cS.eval ρS) yS bs p.2 ∧ (∀ j, getB bs j - qv j ≤ getB p.2 j) ∧ Rel p.1 (m (fMap yS)))
    (hQBI : QBC (inst2 ctx R_atom).init (.cons xS .nil) qI)
    (hQBP : ∀ s qv, QBC (inst2 ctx R_atom).handlePre (.cons s (.cons qv .nil)) qPre)
    (hQBR : ∀ s pv y, QBC (inst2 ctx R_atom).resume (.cons s (.cons pv (.cons y .nil))) qRes)
    (hQBO : ∀ s qv, QBC (inst2 ctx R_atom).handlePost (.cons s (.cons qv .nil)) (fun _ => 0))
    (SInv1 SInv2 : ℕ → R_atom.σ.denote → Prop)
    (hSInit : ∀ bs q₀ bs', SInvB bs → SimEv ((inst2 ctx R_atom).init.eval (.cons xS .nil)) q₀ bs bs' →
      SInv1 qR q₀.2 ∧ SInvB bs')
    (hSPre : ∀ fuel', fuel' < qR → ∀ t sR bs oPre bs', SInv1 (fuel' + 1) sR → SInvB bs →
      SimEv ((inst2 ctx R_atom).handlePre.eval (.cons sR (.cons ((RatchCd ℓ Pt).qenc t) .nil))) oPre bs bs' →
      SInvB bs' ∧
      match oPre with
      | .inl (ans, sR') => fsWF_pub Pt ℓ w ctx.q t ((RatchCd ℓ Pt).rdec t ans) ∧ SInv1 fuel' sR'
      | .inr (_, pv, sR₁) => ∀ qR' bs'',
          SimEv ((inst2 ctx R_atom).resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))) qR' bs' bs'' →
          fsWF_pub Pt ℓ w ctx.q t ((RatchCd ℓ Pt).rdec t qR'.1) ∧ SInv2 qR qR'.2 ∧ SInvB bs'')
    (hSPost : ∀ fuel', fuel' < qR → ∀ t sR bs qO bs', SInv2 (fuel' + 1) sR → SInvB bs →
      SimEv ((inst2 ctx R_atom).handlePost.eval (.cons sR (.cons ((RatchCd ℓ Pt).qenc t) .nil))) qO bs bs' →
      fsWF_pub Pt ℓ w ctx.q t ((RatchCd ℓ Pt).rdec t qO.1) ∧ SInv2 fuel' qO.2 ∧ SInvB bs') :
    let RD_lift := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 pLift R_atom)
    let Rram := compileRed2B 35 w pE EC RD_lift rc2
    let Rp := prependConstIds2 w (BitCodec.encode (ctx.idA, ctx.idB)) Rram
    let chal := chal₀ ∘ₛ (unifBridge sp).toQueryImpl
    let g := gameOf (FsPubG Pt ℓ)
    let L01 : ℕ → RAMSnapshot Rram.r → BSt → Prop := fun fuel snap bs => SInvB bs ∧
      (∀ j, fuel * qPre j + qRes j ≤ getB bs j) ∧
      ∃ sR : R_atom.σ.denote, Inv1 fuel snap (sR, (ctx.idA, ctx.idB)) ∧
        Reach1 fuel (sR, (ctx.idA, ctx.idB)) ∧ SInv1 fuel sR
    let L02 : ℕ → RAMSnapshot Rram.r → BSt → Prop := fun fuel snap bs => SInvB bs ∧
      ∃ sR : R_atom.σ.denote, Inv2 fuel snap (sR, (ctx.idA, ctx.idB)) ∧
        Reach2 fuel (sR, (ctx.idA, ctx.idB)) ∧ SInv2 fuel sR
    (∀ bs, getB bs = bInit → SInvB bs → ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w
        RAMMacros.none Rp.initP Rp.tInit (RAMSnapshot.empty Rp.r) (BitCodec.encode xS))).run bs),
      PrependSnap L01 qR p.1.2 p.2) ∧
    (∀ fuel', fuel' < qR → ∀ t, pubQ t → ∀ snap bs, PrependSnap L01 (fuel' + 1) snap bs →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
          Rp.handlePreP (stepFuel w Rp.tPre Rp.tPreK g t) snap (g.encQ t))).run bs),
        match p.1.1 with
        | true :: _ => ∀ r' ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
              Rp.resumeP Rp.tRes p.1.2 [])).run p.2),
            fsWF_pub Pt ℓ w ctx.q t (g.decR t r'.1.1) ∧ PrependSnap L02 qR r'.1.2 r'.2
        | false :: respBits => fsWF_pub Pt ℓ w ctx.q t (g.decR t respBits) ∧ PrependSnap L01 fuel' p.1.2 p.2
        | [] => fsWF_pub Pt ℓ w ctx.q t (g.decR t []) ∧ PrependSnap L01 fuel' p.1.2 p.2) ∧
    (∀ fuel', fuel' < qR → ∀ t, pubQ t → ∀ snap bs, PrependSnap L02 (fuel' + 1) snap bs →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
          Rp.handlePostP (stepFuel w Rp.tPost Rp.tPostK g t) snap (g.encQ t))).run bs),
        fsWF_pub Pt ℓ w ctx.q t (g.decR t p.1.1) ∧ PrependSnap L02 fuel' p.1.2 p.2) := by
  intro RD_lift Rram Rp chal g L01 L02
  let RS := inst2 ctx R_atom
  let proj : R_atom.σ.denote → RD_lift.σ.denote := fun s => (s, (ctx.idA, ctx.idB))
  have hB : 28 ≤ 35 := by decide
  obtain ⟨_, hInitEv, hPreEv, hResEv, hPostEv⟩ :=
    liftPadR2_elimDyn_evals ctx (f := f) (Emb := Emb) (Rt := Rt) hTbl xS R_atom
  obtain ⟨XI, gI, bXI⟩ := hh.gInit hB (hwB35 ctx)
  obtain ⟨XP, gP, bXP⟩ := hh.gPre hB (hwB35 ctx)
  obtain ⟨XR, gR, bXR⟩ := hh.gRes hB (hwB35 ctx)
  obtain ⟨XO, gO, bXO⟩ := hh.gPost hB (hwB35 ctx)
  have hr : 6 ≤ Rram.r := Nat.le_of_ble_eq_true rfl
  have mkCoupG := fun {Γ t} {c : Comp pOps padJ Γ t} {g X pc lB req}
      (hg : GenOKC w RAMMacros.none (aEnc ℓ Pt) A 35 g lB req X c) (hreq : req ≤ pc.room)
      {snap bs ρ} (hbX : X ρ ≤ pc.xMax) {β : Type} (m : t.denote → β)
      {Rel : List Bool × RAMSnapshot numRegs → β → Prop} (hds : _) (hfit : _) =>
    phaseOKG_coup w RAMMacros.none (aEnc ℓ Pt) A _ _ _ _ _ _ _ _
      (phaseOKG_of_genOKC hg pc hreq snap bs ρ hbX m Rel hds hfit) (implA padJ A) (answersIn_implA A)
  have stepR := fun {ΓD ΓS gC X pc lB req snap bsIn bs p} {cD : Comp pOps padJ ΓD (.prod (RatchCd ℓ Pt).R RD_lift.σ)}
      {ρD : Env ΓD} {cS : Comp pOps I_src ΓS (.prod (RatchCd ℓ Pt).R R_atom.σ)} {ρS : Env ΓS}
      (k2 : ℕ) (t : (FsPubG Pt ℓ).Domain)
      (hEv : cD.eval ρD = (fun q => (q.1, proj q.2)) <$> (liftPadC I_src f Emb tbl Rt cS).eval ρS)
      (hg : GenOKC w RAMMacros.none (aEnc ℓ Pt) A 35 gC lB req X cD) (hreq : req ≤ pc.room)
      (hbX : X ρD ≤ pc.xMax) (hds : _) (hfit : _) (hQf : compQFit A (fun g' _ => g'.isLeft = true) cD ρD)
      (hRch : ∀ v ∈ gsupp padJ A (wireEval cD ρD), Reach2 k2 v.2)
      (qv : Fin k → ℕ) (hQB : QBC cS ρS qv) (hBLe : ∀ j, qv j ≤ getB bs j) (hSI : SInvB bs)
      (hp : p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge padJ)
        (evalRAMPhase (spec := wireSpec padJ) w RAMMacros.none (phaseProg pc (gC pc.offs pc.dst pc.pre.length))
          (pc.tPre + (35 * cD.cost + pc.xMax) + pc.tSuf + 1) snap bsIn)).run bs))
      (hS : ∀ q2 bs', SimEv (cS.eval ρS) q2 bs bs' →
        fsWF_pub Pt ℓ w ctx.q t ((RatchCd ℓ Pt).rdec t q2.1) ∧ SInv2 k2 q2.2 ∧ SInvB bs') =>
    (by
      let m2 : ((RatchCd ℓ Pt).R.prod RD_lift.σ).denote → (FsPubG Pt ℓ).Range t × RD_lift.σ.denote :=
        fun q => ((RatchCd ℓ Pt).rdec t q.1, q.2)
      obtain ⟨⟨ans2, sR'⟩, -, hSim2, _, ⟨hDecEq, hI2'⟩, hR2'⟩ := hPhase cD ρD cS ρS (fun q => (q.1, proj q.2)) hEv m2
        (coup_restrict_map (implA padJ A) A (answersIn_implA A) _ (wireEval cD ρD) m2
          (fun q => Reach2 k2 q.2) hRch
          (mkCoupG hg hreq hbX m2 (Rel := fun q v => ws.game.decR t q.1 = v.1 ∧ Inv2 k2 q.2 v.2) hds hfit))
        hQf qv hQB bs hBLe hSI p hp
      obtain ⟨hWF2, hS2', hSI'⟩ := hS (ans2, sR') p.2 hSim2
      rw [← hws.decR t p.1.1, show ws.game.decR t p.1.1 = (RatchCd ℓ Pt).rdec t ans2 from hDecEq]
      exact ⟨hWF2, hSI', sR', hI2', hR2', hS2'⟩ : fsWF_pub Pt ℓ w ctx.q t (g.decR t p.1.1) ∧ L02 k2 p.1.2 p.2)
  dsimp only [Rp]
  simp only [prependConstIds2, hr, ↓reduceDIte]
  refine ⟨fun bs hBeq hSI _ hp => prependBits_init_transfer chal hr ctx.hWin.1 ctx.idA ctx.idB xS hxLen
      Rram.initP Rram.tInit (fun p hp => by
        rw [← hws.in1, hPhaseEq] at hp
        have hB0 : ∀ j, qI j + (qR * qPre j + qRes j) ≤ getB bs j := fun j => hBeq.symm ▸ hBudLe j
        obtain ⟨q₀, hgs, hSimI, hRem, _, hI1⟩ := hPhase RD_lift.init _ RS.init _ (fun q => (q.1, proj q.2)) hInitEv id
          (phaseOK_coup w RAMMacros.none (aEnc ℓ Pt) A _ _ _ _ _ _ _ _
            (phaseOK_of_genOKC gI rc2.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit)
            (implA padJ A) (answersIn_implA A))
          (compQFit_inlR_isLeft _ A _ _) qI hQBI bs (fun j => Nat.le_of_add_right_le (hB0 j)) hSI p hp
        rw [id_map] at hgs
        obtain ⟨hS1, hSI'⟩ := hSInit bs q₀ p.2 hSI hSimI
        exact ⟨hSI', fun j => (Nat.le_sub_of_add_le' (hB0 j)).trans (hRem j), q₀.2, hI1, hh.reach.rInit _ hgs, hS1⟩) hp,
    fun fuel' hlt t ht _ bs ⟨snap₀, hd, hSI, hb, sR, hI1, hR1, hS1⟩ p hp => ?_,
    fun fuel' hlt t ht _ bs ⟨_, hd, hSI, sR, hI2, hR2, hS2⟩ _ hp =>
      prependBits_step_transfer chal Rram.handlePostP _ t hd (fun p hp => by
        rw [show stepFuel w Rram.tPost Rram.tPostK g t = Rram.tPost from rfl,
          show g.encQ t = ws.game.encQ t from (hws.encQ t).symm, hPhaseEq] at hp
        exact stepR fuel' t (hPostEv sR _) gO hh.reqPost
          (bXO fuel' t _ (proj sR) ht hlt hI2 hR2) (hh.dsPost fuel' t _ (proj sR) ht hlt hI2 hR2)
          (hh.fitsPost fuel' t _ (proj sR) ht hlt hI2 hR2) (compQFit_inlR_isLeft _ A _ _)
          (fun v hv => hh.reach.rPost fuel' (proj sR) hlt hR2 t ht v hv)
          (fun _ => 0) (hQBO sR _) (fun _ => Nat.zero_le _) hSI hp
          (fun qO bs' => hSPost fuel' hlt t sR bs qO bs' hS2 hSI)) hp⟩
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (evalRAMPhase_data_congr (spec := sp) w RAMMacros.none Rram.handlePreP
      (stepFuel w Rram.tPre Rram.tPreK g t) hd (g.encQ t)) hp
  have hb' : ∀ j, qPre j + (fuel' * qPre j + qRes j) ≤ getB bs j := fun j => by
    have := hb j
    rw [Nat.succ_mul] at this
    omega
  rw [show stepFuel w Rram.tPre Rram.tPreK g t = Rram.tPre from rfl,
    show g.encQ t = ws.game.encQ t from (hws.encQ t).symm, hPhaseEq] at hp₀
  obtain ⟨oPreS, hgs, hSimP, hRem, hPreRel⟩ := hPhase RD_lift.handlePre _ RS.handlePre _
    (mapPreOut rfl proj) (hPreEv sR _) id
    (mkCoupG gP hh.reqPre (bXP fuel' t snap₀ (proj sR) ht hlt hI1 hR1) id
      (hh.dsPre fuel' t snap₀ (proj sR) ht hlt hI1 hR1) (hh.fitsPre fuel' t snap₀ (proj sR) ht hlt hI1 hR1))
    (compQFit_inlR_isLeft _ A _ _) qPre (hQBP sR _) bs (fun j => Nat.le_of_add_right_le (hb' j)) hSI p₀ hp₀
  rw [id_map] at hgs
  have hRchPre := hh.reach.rPre fuel' (proj sR) hlt hR1 t ht _ hgs
  obtain ⟨hSIP, hStepOut⟩ := hSPre fuel' hlt t sR bs oPreS p₀.2 hS1 hSI hSimP
  rcases oPreS with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
  · obtain ⟨resp, hp_eq, hDecEq, hI1'⟩ := hPreRel
    rw [← hout, hp_eq]
    dsimp only
    rw [← hws.decR t resp, show ws.game.decR t resp = (RatchCd ℓ Pt).rdec t ans from hDecEq]
    exact ⟨hStepOut.1, p₀.1.2, hd₀.symm, hbs₀ ▸ hSIP,
      hbs₀ ▸ fun j => (Nat.le_sub_of_add_le' (hb' j)).trans (hRem j), sR', hI1', hRchPre, hStepOut.2⟩
  · obtain ⟨_, hp_eq, _, hIP⟩ := hPreRel
    rw [← hout, hp_eq]
    intro r' hr'
    obtain ⟨r, hr, hrout, hdr₀, hrbs₀⟩ := support_evalRAMPhase_of_map_data chal
      (evalRAMPhase_data_congr (spec := sp) w RAMMacros.none Rram.resumeP Rram.tRes hd₀.symm []) hr'
    rw [← hbs₀, ← hws.in2 (), hPhaseEq] at hr
    obtain ⟨hWF_res, hL2⟩ := stepR qR t (hResEv sR₁ pv ()) gR hh.reqRes
      (bXR t p₀.1.2 pv (proj sR₁) () ht trivial hIP hRchPre)
      (hh.dsRes p₀.1.2 pv (proj sR₁) t () ht trivial hIP hRchPre)
      (hh.fitsRes t p₀.1.2 pv (proj sR₁) () ht trivial hIP hRchPre) (compQFit_inlR_isLeft _ A _ _)
      (fun v hv => hh.reach.rRes t pv (proj sR₁) ht hRchPre () trivial v hv)
      qRes (hQBR sR₁ pv ())
      (fun j => (Nat.le_add_left _ _).trans ((Nat.le_sub_of_add_le' (hb' j)).trans (hRem j))) hSIP hr hStepOut
    exact ⟨hrout ▸ hWF_res, r.1.2, hdr₀.symm, hrbs₀ ▸ hL2⟩

end DynRam2Core

omit [Inhabited Pt] [SampleableType Pt] in
private theorem coin2_phases_ok (iA iB : IdentityKey) (m : ℕ)
    (hm : m ≤ 2 * (qR + maxForwardJumps + 1))
    (pFin : ∀ a b, Comp (HOps0 pC ℓ pEnc (idsOf a b)) PrgI [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ s b y, hybCompOK (Γ := [stTy, .bool, .unit]) (idsOf iA iB) (coinLiftKit ℓ Pt pC pEnc w hwPos n)
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) (pFin iA iB) (fun _ _ => True) otherXMax)
    {rInit rPre rCD rRes rPost rFin}
    (hEq : let R0 := PrgRedStat ctx m pFin iA iB
      rInit = R0.init ∧ rPre = R0.handlePre ∧ rCD = R0.chDone ∧
        rRes = R0.resume ∧ rPost = R0.handlePost ∧ rFin = R0.finish) :
    let K := coinLiftKit ℓ Pt pC pEnc w hwPos n
    let RL := CoinLift2 ctx.P hwPos
      (⟨HybStT ℓ Pt, .unit, rInit, rPre, rCD, rRes, rPost, rFin⟩ : FsRed2 ctx.P coinI (.prod BV256 BV256))
    (∀ rc, Fs2PhasesOK ctx _ K.A K.EC rc RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish) ∧
    (∃ XP, CompXBSum K.A pE K.EC RL.handlePre XP ∧
      ∀ k t s, pubQ t → k < qR → HR1 (k + 1) s →
        XP (.cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) ≤ otherXMax) ∧
    (∀ rc : BitVec 256 × BitVec 256, ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc →
      ReachOK2QYT RL K.A pubQ (fun _ : Unit => True) HR1 HR2 HRP qR qR rc) := by
  intro K RL
  have hqR32 : qR < 2 ^ 32 := lt_trans (fsQ_lt_pow31 ctx.hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl
    omega
  let idOf := idsOf iA iB
  let P0 := prgZeroP ctx m iA iB
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos
  let sampId := fun {Δ} (ia : Expr (HOps0 pC ℓ pEnc idOf) Δ _) =>
    Comp.sample (O := HOps0 pC ℓ pEnc idOf) (I := PrgI)
      (.inl (.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia
  have hPh0 := coin2_lift_phases (w := w) (n := n) pC pEnc idOf hwPos P0.init P0.handlePre P0.chDone
    P0.resume P0.handlePost (pFin iA iB)
  have ok_eq := fun {Γ t} {c₁ c₂ : Comp pOps _ Γ t} {P Q B} (hc : c₁ = c₂) (h : K.ok P c₂ Q B) => hc ▸ h
  have hP : RL.handlePre = _ := (congrArg K.liftC hEq.2.1).trans hPh0.2.1
  have hInitOK := fun rc => ok_eq ((congrArg K.liftC hEq.1).trans hPh0.1)
    (prgInit_ok (n := n) (q := ctx.q) idOf K sampL queryM ctx.hWin maxForwardJumps qR m hm60 rc)
  have hPreOK := fun k t s ht hk (hs : HR1 (k + 1) s) => ok_eq hP
    (hybHandlePreC_ok (qep := ctx.qep) (q := ctx.q) idOf K sampL queryM ctx.hWin ctx.hPtF ctx.hℓ ctx.hW
      maxForwardJumps qR k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      sampId none none (fun ia hno _ hia => coinSampleIdeal_ok idOf hwPos ctx.hWin ctx.hPtF ctx.hℓ ctx.hW ia hno hia)
      (fun _ h => nomatch h) (fun _ h => nomatch h) t ht s ⟨hs.2.1, hs.2.2⟩)
  have hResOK := fun t pv s y (_ : pubQ t) (hp : HRP t pv s) =>
    ok_eq ((congrArg K.liftC hEq.2.2.2.1).trans hPh0.2.2.2.1)
      (hybResumeC_ok idOf K sampL queryM ctx.hWin ctx.hℓ ctx.hq32 ctx.hW (isLookaheadHop m) t pv y s hp)
  have hPostOK := fun (k : ℕ) t s (_ : pubQ t) (_ : k < qR) (_ : HR2 (k + 1) s) =>
    ok_eq ((congrArg K.liftC hEq.2.2.2.2.1).trans hPh0.2.2.2.2.1)
      (hybHandlePostC_ok (n := n) (q := ctx.q) idOf K sampL queryM t s)
  obtain ⟨XP, hSum, hLe⟩ := hybHandlePreC_compXBSum idOf K sampL queryM ctx.hWin ctx.hPtF ctx.hℓ ctx.hq32 ctx.hW
    (prgSampOps hwPos) (prgQueryOps hwPos) (m / 2) 0 (isLookaheadHop m) hm60 (by decide) sampId
    none none (fun ia hno P' hia => coinSampleIdeal_sum idOf hwPos ctx.hWin ctx.hPtF ctx.hℓ ctx.hW ia hno P' hia)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
  exact ⟨fun rc => ⟨hInitOK rc, hPreOK,
      fun s b => ok_eq ((congrArg K.liftC hEq.2.2.1).trans hPh0.2.2.1)
        (hybChDoneC_ok (n := n) (q := ctx.q) idOf K sampL queryM s b),
      hResOK, hPostOK, fun s b y => ok_eq ((congrArg K.liftC hEq.2.2.2.2.2).trans hPh0.2.2.2.2.2) (hFinOK s b y)⟩,
    ⟨XP, hP.symm ▸ hSum, hLe⟩,
    fun rc hrc_fit => hyb_reachOK2QYT K ctx.hWin ctx.hℓ ctx.hW hrc_fit RL.init RL.handlePre RL.chDone
      RL.resume RL.handlePost RL.finish _ (hInitOK rc) hPreOK hResOK hPostOK⟩

attribute [local irreducible] TwoStageCostedReduction.eval1 TwoStageCostedReduction.eval2
  runCoin2 fsRatchet2StageRC fsCoinQC fsCoinSampCode in
private theorem dynCoin2_of_prog (m : ℕ) (hm : m ≤ 2 * (qR + maxForwardJumps + 1))
    {R_guard R_atom_ext : FsExtRed2 ctx.P coinI (.prod BV256 BV256)}
    {R_cl : IdentityKey → IdentityKey → FsRed2 ctx.P coinI (.prod BV256 BV256)}
    (hG : R_guard = R_atom_ext) (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
    (hNo : Fs2NoLIds R_atom_ext)
    (pFin : ∀ iA iB, Comp (HOps0 pC ℓ pEnc (idsOf iA iB)) PrgI [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ iA iB s b y, hybCompOK (Γ := [stTy, .bool, .unit]) (idsOf iA iB) (coinLiftKit ℓ Pt pC pEnc w hwPos n)
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) (pFin iA iB) (fun _ _ => True) otherXMax)
    (hR0 : ∀ iA iB, R_cl iA iB = PrgRedStat ctx m pFin iA iB)
    (hInst : ∀ iA iB, instDynRed2 pLift iA iB R_guard = R_cl iA iB)
    (hOpsDyn0 : Red2Ops pOpB (CoinLift2 ctx.P hwPos (elimDynRed2 pLift R_guard)))
    (hOps0' : ∀ iA iB, Red2Ops pOpB (CoinLift2 ctx.P hwPos (R_cl iA iB)))
    (hReq0' : Fs2Req0 pE coinEC (CoinLift2 ctx.P hwPos (PrgRedStat ctx m pFin ctx.idA ctx.idB)))
    (hCost0' : Fs2Cost0 ctx.q (CoinLift2 ctx.P hwPos (PrgRedStat ctx m pFin ctx.idA ctx.idB)))
    (hStepWF' : ∀ rc, Dsl2CoinStepWF (fsWF_pub Pt ℓ w ctx.q) (fun _ => True) qR rc (R_cl ctx.idA ctx.idB))
    (hPost0' : ∀ wt', (liftC coinIR coinE coinT (noStbl coinIR)
      (reSampC fSmp (R_cl ctx.idA ctx.idB).handlePost)).queries wt' (fun _ => 0) = 0)
    (hTotalCost' : (R_cl ctx.idA ctx.idB).totalCost qR ≤ rBud) :
    let cd : FsCoin2CodeR ℓ Pt pC pEnc w hwPos :=
      ⟨35, pE, coinEC, fsRatchet2StageRC (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
        w hwPos n ctx.q pE coinEC (CoinLift2 ctx.P hwPos (elimDynRed2 pLift R_guard))⟩
    DynCoin2SimAndCongr ctx cd (elimDynRed2 pLift R_guard) (R_cl ctx.idA ctx.idB) := by
  subst hG
  have hR0f : R_cl = PrgRedStat ctx m pFin := funext fun iA => funext fun iB => hR0 iA iB
  subst hR0f
  rw [← hInst ctx.idA ctx.idB] at hStepWF' hPost0' hTotalCost' ⊢
  rcases R_guard with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ
  subst hσ
  subst hπ
  let R_ph : FsExtRed2 ctx.P coinI (.prod BV256 BV256) :=
    ⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  let _ : BitCodec (wireSpec coinPadI).Domain := coinDomCodecR ℓ Pt pC pEnc w hwPos
  let _ : BitCodec (Σ qy : (wireSpec coinPadI).Domain, (wireSpec coinPadI).Range qy) :=
    coinPairCodecR ℓ Pt pC pEnc w hwPos
  let _ : BitCodec (wireSpec (LiftPadI coinI fSmp coinE coinT coinRt)).Domain := coinDomCodecR ℓ Pt pC pEnc w hwPos
  let _ : BitCodec (Σ qy : (wireSpec (LiftPadI coinI fSmp coinE coinT coinRt)).Domain,
      (wireSpec (LiftPadI coinI fSmp coinE coinT coinRt)).Range qy) := coinPairCodecR ℓ Pt pC pEnc w hwPos
  let A := fsCoinPadA ℓ Pt pC pEnc w hwPos n
  let Q : ∀ g' : (coinPadI).Tag, ((coinPadI).dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let RD_lift := CoinLift2 ctx.P hwPos (elimDynRed2 pLift R_ph)
  let RS := inst2 ctx R_ph
  have hIU := coinOnlyBaseIface_fwdU ℓ Pt
  have hChDone0 := chDone_queries_zero ctx (f := fSmp) (Emb := coinE) (tbl := coinT) (R_ext := R_ph)
    (twoStage_phases_eq_of_eq (hInst ctx.idA ctx.idB)).2.2.1
  have hPhAll := fun iA iB =>
    coin2_phases_ok ctx iA iB m hm pFin (hFinOK iA iB) (twoStage_phases_eq_of_eq (hInst iA iB))
  have hEqAt := fun iA iB => congrArg (LiftPadR2 coinI fSmp coinE coinT coinRt) (hInst iA iB)
  have hwsC := fun rc : BitVec 256 × BitVec 256 =>
    ({} : Fs2WireProps ctx (rIn := .prod BV256 BV256) (coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) (dId, rc) ()) rc)
  have hSimRC := fun (rc : BitVec 256 × BitVec 256) =>
    have hrc_fit : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc :=
      ⟨valFitsW_bv256 ctx.hWin rc.1, valFitsW_bv256 ctx.hWin rc.2⟩
    dynFs2_simRC_gen ctx (I_src := coinI) (f := fSmp) (Emb := coinE) (tbl := coinT) (Rt := coinRt)
      fsTblCoin_pure_false (rIn := .prod BV256 BV256)
      (coinLiftKit ℓ Pt pC pEnc w hwPos n).hfin rfl rfl (by
        dsimp only [flatDesConst, dynInTy, BV256, B]
        omega) rc hrc_fit
      (by
        rw [encode_prod_len, encode_idKeyPair_length, encode_prod_len, encode_bitVec_length, encode_bitVec_length]
        decide)
      (sLayPt_layEnc (dynInTy (.prod BV256 BV256)) (adm_noTbl _ rfl) ((ctx.idA, ctx.idB), rc)).symm
      rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext hNo
      (coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) (dId, rc) ()) (hwsC rc)
      (sEnc_eq_aEnc (ℓ := ℓ) (Pt := Pt) ▸ fsCoinSampCode_ok35 ℓ Pt pC pEnc ctx.hWin.1 _)
      (fsCoinQC_ok pC pEnc hwPos ctx.hWin.1 ctx.hWin.2 ctx.hPtL (ptBitsOf_spec ctx.hPtF).2
        (fits_fsPrimAnsCap ctx.hWin ctx.hℓ ctx.hW))
      hOpsDyn0 (fun iA iB => (hEqAt iA iB).symm ▸ hOps0' iA iB) ((hEqAt ctx.idA ctx.idB).symm ▸ hReq0')
      ((hEqAt ctx.idA ctx.idB).symm ▸ hCost0') ((hPhAll ctx.idA ctx.idB).1 rc)
      (fun iA iB => (hPhAll iA iB).2.1.choose) (fun iA iB => (hPhAll iA iB).2.1.choose_spec.1)
      (hPhAll ctx.idA ctx.idB).2.1.choose_spec.2 ((hPhAll ctx.idA ctx.idB).2.2 rc hrc_fit)
  let hIso := WireIso.ofBij (coinWireBij ℓ Pt (fsCovCoin ℓ Pt pC pEnc) coinIR)
  let chal₀ := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) ctx.P.simCoin
  refine ⟨fun X hX rc => ?_, fun {X X'} hX' hXX' => ramCoin2CongrOK_prgEq (fun rc => ?_)
    (fsWF_pub_default ℓ w ctx.q) (allGameQueries_pubQIn hX') hXX'⟩
  · obtain ⟨_, _, _, _, _, _, hh⟩ := hSimRC rc
    obtain ⟨hRunEq, hcap_dsl, hsim_coin⟩ := dynFs2_run_cap_sim ctx (I_src := coinI) (f := fSmp) (Emb := coinE)
      (tbl := coinT) fsTblCoin_pure_false (Rt := coinRt) rc R_ph (coinCls ℓ Pt) ![rBud] (coinDflt ℓ Pt)
      (ansOK_fsTbl_simCoin ctx.P coinIR) X
      (liftRed2_coinCls_queryBound (I := coinIR) Empty.elim _ (fsTblCoin_one_le_cost pC pEnc) hIU
        (reSampR2 fSmp RS) hChDone0 hPost0' (totalCost_reSampR2 fSmp RS qR ▸ hTotalCost') (fun _ => X) rc)
    have hTargAns : TargetAnswersInSInvQ chal₀ (fun i => ∀ g' x', (coinPadI).enc g' x' = i → Q g' x')
        (fun _ => 0) (encAnsPred coinPadI A) (fun _ (_ : Fin 1 → ℕ) => True) := fun _ i b _ hqi _ p hp => by
      change p ∈ support (if ∃ j, coinCls ℓ Pt j i = true ∧ b j = 0 then pure (coinDflt ℓ Pt i, b)
        else (fun u => (u, capDec (coinCls ℓ Pt) i b)) <$> ctx.P.simCoin i) at hp
      split_ifs at hp with hblk
      · simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨fun g' x' he => by
            subst he
            exact fsCoinPadA_coinDflt pC pEnc hwPos g' x' (hqi g' x' rfl),
          trivial⟩
      · rw [support_map] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        exact ⟨fun g' x' he => by
            subst he
            exact fsCoinPadA_simCoin ctx.P hwPos g' x' (hqi g' x' rfl) u hu,
          trivial⟩
    have hCore := twoStage_run_tGuard_eq RD_lift _ (coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) (dId, rc) ()) hIso
      (fun q' => by
        dsimp only [coinWire2, hIso]
        rw [coin_bridgeCompat (c := fsCovCoin ℓ Pt pC pEnc) (I := coinIR) hIU q', wireBridgeT_toQueryImpl])
      rfl rfl hh (by decide) (hwB35 ctx) (allGameQueries_pubQIn hX)
      (hRunEq.symm ▸ allTargetQueries_fsLiftCoin2R_isLeft _ rc X qR)
      chal₀ (fun _ _ => True) hTargAns (s₀ := ![rBud]) trivial
    dsimp only [FsCoin2CodeR.compile]
    rw [show runCoin2 ctx.P (gameOf (FsPubG Pt ℓ)) (dId, rc) () w qR rBud
        (compileRed2B 35 w _ _ RD_lift _) (fun _ => X) ((ctx.idA, ctx.idB), rc) =
        evalTwoStage1 (reSampR2 fSmp RS) qR false (fun _ => X) rc from by
      unfold runCoin2
      rw [simulateQ_capQ, StateT.run'_eq]
      exact (congrArg (Prod.fst <$> ·) hCore).trans (by
        rw [← StateT.run'_eq, ← simulateQ_capQ]
        exact (congrArg (simulateQ ctx.P.simCoin) hcap_dsl).trans hsim_coin)]
    exact evalTwoStage1_reSampR2_coin fSmp (atomicSampR_deq w hwPos) hIU RS qR false _ rc
  · obtain ⟨_, _, _, _, _, _, hh⟩ := hSimRC rc
    obtain ⟨SInv1, SInv2, hSInit, hSPre, hSPost⟩ := (hStepWF' rc).step_fit
    have hAnsChal := answersInSInvQ_fsCapChal_coin ctx.P
      (fun g' x' hq => fsCoinPadA_coinDflt (n := n) pC pEnc hwPos g' x' hq)
      (fun g' x' hq u hu => fsCoinPadA_simCoin (n := n) ctx.P hwPos g' x' hq u hu)
    have hQB := fun {Γ t} (c : Comp pOps coinI Γ t) ρ => liftC_coinCls_reSampC_queryBound fSmp Empty.elim
      coinT (fsTblCoin_one_le_cost pC pEnc) hIU c ρ
    have hCore := dynRam2CongrOK_core ctx (coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) (dId, rc) ()) rc
      (by rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]) hh fsTblCoin_pure_false (hwsC rc) chal₀
      (fun {r} prog fuel snap bs => evalRAMPhase_transport_bridge (J := coinPadI) hIso
        (coin_bridgeCompat (c := fsCovCoin ℓ Pt pC pEnc) (I := coinIR) hIU) chal₀ (w := w) (r := r) prog fuel snap bs)
      id (fun _ => True) ![rBud] ![RS.init.cost] ![RS.handlePre.cost] ![RS.resume.cost]
      (Fin.forall_fin_one.mpr (twoStage_init_pre_res_cost_le RS hTotalCost'))
      (fun cS ρS qv => ∀ j : Fin 1, IsQueryBoundP ((liftC coinIR coinE coinT (noStbl coinIR)
        (reSampC fSmp cS)).eval ρS) (fun i => coinCls ℓ Pt j i = true) (qv j))
      (fun c y _ _ => y ∈ support c)
      (fun cD _ cS _ _ hEv m hC hQf qv hB _ hLe _ _ hp =>
        phase_step_coin_support (P := ctx.P) A Q hAnsChal cD _ cS _ _ hEv m hC hQf qv hB hLe hp)
      (hQB RS.init _) (fun _ _ => hQB RS.handlePre _) (fun _ _ _ => hQB RS.resume _)
      (fun _ _ => Fin.forall_fin_one.mpr (liftC_coinCls_zero_queryBound (I := coinIR)
        coinT hIU (reSampC fSmp RS.handlePost) _ (hPost0' (fun _ => 1)) 0))
      SInv1 SInv2 (fun _ q₀ _ _ h => ⟨hSInit q₀ h, trivial⟩)
      (fun f hlt t sR _ oPre _ h1 _ h => ⟨trivial, by
        rcases oPre with ⟨ans, sR'⟩ | ⟨c, pv, sR₁⟩
        · exact hSPre f hlt t trivial sR h1 _ h
        · exact fun qR' _ hR => ⟨(hSPre f hlt t trivial sR h1 _ h qR' hR).1,
            (hSPre f hlt t trivial sR h1 _ h qR' hR).2, trivial⟩⟩)
      (fun f hlt t sR _ qO _ h2 _ h => ⟨(hSPost f hlt t trivial sR h2 qO h).1,
        (hSPost f hlt t trivial sR h2 qO h).2, trivial⟩)
    dsimp only [FsCoin2CodeR.compile]
    exact ⟨_, _, hCore.1 ![rBud] rfl trivial, hCore.2.1, hCore.2.2⟩

attribute [local irreducible] TwoStageCostedReduction.eval1 TwoStageCostedReduction.eval2
  runAdv2 fsRatchet2StageRC slotOtccaQC fsAdvSampCode in
private theorem dynAdv2_of_prog (la : Bool)
    {R_guard R_atom_ext : FsExtRed2 ctx.P slotI .unit}
    {R_cl : IdentityKey → IdentityKey → FsRed2 ctx.P slotI .unit}
    (hG : R_guard = R_atom_ext) (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
    (hNo : Fs2NoLIds R_atom_ext)
    (pFin : ∀ iA iB, Comp (HOps0 pC ℓ pEnc (idsOf iA iB)) MultiI [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ iA iB s b y, hybCompOK (Γ := [stTy, .bool, .unit]) (idsOf iA iB) (slotLiftKit ℓ Pt pC pEnc w hwPos n)
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := pC) (encT := pEnc) (n := n) hwPos)
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) (pFin iA iB) (fun _ _ => True) otherXMax)
    (hR0 : ∀ iA iB, R_cl iA iB = MultiRedStat ctx la pFin iA iB)
    (hInst : ∀ iA iB, instDynRed2 pLift iA iB R_guard = R_cl iA iB)
    (hOpsDyn0 : Red2Ops pOpB (AdvLift2Slot ctx (elimDynRed2 pLift R_guard)))
    (hOps0' : ∀ iA iB, Red2Ops pOpB (AdvLift2Slot ctx (R_cl iA iB)))
    (hReq0' : Fs2Req0 pE slotEC0 (AdvLift2Slot ctx (MultiRedStat ctx la pFin ctx.idA ctx.idB)))
    (hCost0' : Fs2Cost0 ctx.q (AdvLift2Slot ctx (MultiRedStat ctx la pFin ctx.idA ctx.idB)))
    (hStepWF' : Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w ctx.q) (fun _ => True) qR () (R_cl ctx.idA ctx.idB))
    (hPost0' : ∀ wt', (liftC slotIR slotE2 slotT2 (noStbl slotIR)
      (reSampC fSmp (R_cl ctx.idA ctx.idB).handlePost)).queries wt' (fun _ => 0) = 0)
    (hqOut' : (R_cl ctx.idA ctx.idB).totalQueries (fun _ => 1) (fun _ => 0) qR ≤ qR)
    (hTotalCost' : (R_cl ctx.idA ctx.idB).totalCost qR ≤ rBud) :
    let cd : FsAdv2Code ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR :=
      ⟨35, pE, slotEC0, fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
        w hwPos n ctx.q pE slotEC0 (AdvLift2Slot ctx (elimDynRed2 pLift R_guard))⟩
    DynAdv2SimAndCongr ctx cd (elimDynRed2 pLift R_guard) (R_cl ctx.idA ctx.idB) := by
  subst hG
  have hR0f : R_cl = MultiRedStat ctx la pFin := funext fun iA => funext fun iB => hR0 iA iB
  subst hR0f
  rw [← hInst ctx.idA ctx.idB] at hStepWF' hPost0' hqOut' hTotalCost' ⊢
  rcases R_guard with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ
  subst hσ
  subst hπ
  let R_ph : FsExtRed2 ctx.P slotI .unit :=
    ⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  let _ : BitCodec (wireSpec slotPadI).Domain := padDomCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let _ : BitCodec (Σ qy : (wireSpec slotPadI).Domain, (wireSpec slotPadI).Range qy) :=
    padPairCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let _ : BitCodec (wireSpec (LiftPadI slotI fSmp slotE2 slotT2 slotRt2)).Domain :=
    padDomCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let _ : BitCodec (Σ qy : (wireSpec (LiftPadI slotI fSmp slotE2 slotT2 slotRt2)).Domain,
      (wireSpec (LiftPadI slotI fSmp slotE2 slotT2 slotRt2)).Range qy) :=
    padPairCodec ℓ Pt pC pEnc (SlotG Pt ℓ) slotIR slotSurj
  let Q : ∀ g' : (slotPadI).Tag, ((slotPadI).dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let RD_lift := AdvLift2Slot ctx (elimDynRed2 pLift R_ph)
  let RS := inst2 ctx R_ph
  have hIU := slotOtccaTargetIface_fwdU ℓ Pt
  have hf := atomicSampR_deq (ℓ := ℓ) (Pt := Pt) w hwPos
  have hChDone0 := chDone_queries_zero ctx (f := fSmp) (Emb := slotE2) (tbl := slotT2) (R_ext := R_ph)
    (twoStage_phases_eq_of_eq (hInst ctx.idA ctx.idB)).2.2.1
  have hPhAll := fun iA iB => adv2_phases_ok (qep := ctx.qep) ctx.hWin ctx.hPtF pC iA iB pEnc
    ctx.hℓ ctx.hq32 ctx.hW la (pFin iA iB) (hFinOK iA iB) _ _ _ _ _ _ (twoStage_phases_eq_of_eq (hInst iA iB))
  have hEqAt := fun iA iB => congrArg (LiftPadR2 slotI fSmp slotE2 slotT2 slotRt2) (hInst iA iB)
  have hwsA : Fs2WireProps ctx (rIn := .unit) (advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) ()) () := {}
  obtain ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', hXP_id, hReach0⟩ := hPhAll ctx.idA ctx.idB
  obtain ⟨_, _, _, _, _, _, hh⟩ :=
    dynFs2_simRC_gen ctx (I_src := slotI) (f := fSmp) (Emb := slotE2) (tbl := slotT2) (Rt := slotRt2)
      (fsTblAdv_pure_false (SlotG Pt ℓ)) (rIn := .unit)
      (@gsuppFiniteAll_fsSlotPadA ℓ w n Pt _ ⟨0⟩ _ pC pEnc hwPos) rfl rfl (by
        dsimp only [flatDesConst, dynInTy]
        omega) () trivial (by
        rw [encode_prod_len, encode_idKeyPair_length, encode_unit_length]
        decide)
      (sLayPt_layEnc (dynInTy .unit) (adm_noTbl _ rfl) ((ctx.idA, ctx.idB), ())).symm
      rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext hNo
      (advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) ()) hwsA
      (sEnc_eq_aEnc (ℓ := ℓ) (Pt := Pt) ▸ fsAdvSampCode_ok35 ℓ Pt pC pEnc (SlotG Pt ℓ) ctx.hWin.1 _ rfl)
      (slotOtccaQC_ok pC pEnc hwPos ctx.hWin.1 ctx.hWin.2 ctx.hPtL (ptBitsOf_spec ctx.hPtF).2
        (fits_fsPrimAnsCap ctx.hWin ctx.hℓ ctx.hW) (fits_fsSlotAnsCap ctx.hWin ctx.hℓ ctx.hW))
      hOpsDyn0 (fun iA iB => (hEqAt iA iB).symm ▸ hOps0' iA iB) ((hEqAt ctx.idA ctx.idB).symm ▸ hReq0')
      ((hEqAt ctx.idA ctx.idB).symm ▸ hCost0') ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK'⟩
      (fun iA iB => (hPhAll iA iB).2.2.2.2.2.2.1.choose)
      (fun iA iB => (hPhAll iA iB).2.2.2.2.2.2.1.choose_spec.1) hXP_id.choose_spec.2 hReach0
  let hIso := WireIso.ofSurj (padWireSurj ℓ Pt (SlotG Pt ℓ) (fsCovAdv ℓ Pt pC pEnc (SlotG Pt ℓ)) slotIR slotSurj)
  refine ⟨fun X hX => ?_, fun {X X'} hX' hXX' => ramAdv2CongrOK_advEqW (fun {σ} impl Inv hcW hFit => ?_)
    (fsWF_pub_default ℓ w ctx.q) (allGameQueries_pubQIn hX') hXX'⟩
  · obtain ⟨hRunEq, hcap_dsl, hsim_dsl⟩ := dynFs2_run_cap_sim ctx (I_src := slotI) (f := fSmp) (Emb := slotE2)
      (tbl := slotT2) (fsTblAdv_pure_false (SlotG Pt ℓ)) (Rt := slotRt2) () R_ph
      (advCls ℓ Pt _) ![qR, rBud] (advDflt ℓ Pt (SlotG Pt ℓ)) (ansOK_fsTbl_simAdv ctx.P (SlotG Pt ℓ) slotIR) X
      (liftRed2_advCls_queryBound (I := slotIR) _ (fsTblAdv_one_le_cost pC pEnc (SlotG Pt ℓ))
        (fsTblAdv_advCls0_false pC pEnc (SlotG Pt ℓ)) hIU (reSampR2 fSmp RS) hChDone0 hPost0'
        (totalQueries_reSampR2 fSmp RS (fun _ => 1) (fun _ => 0) qR ▸ hqOut')
        (totalCost_reSampR2 fSmp RS qR ▸ hTotalCost') (fun _ => X) ())
    have hPrim' : ∀ g' x', (∀ g'' x'', (slotPadI).enc g'' x'' = (slotPadI).enc g' x' → g''.isLeft = true) →
        (∃ pq, (slotPadI).enc g' x' = .inr (.inl pq)) →
        ∀ u ∈ support (ctx.P.simAdv (SlotG Pt ℓ) ((slotPadI).enc g' x')), slotPadA g' x' ((slotPadI).dec g' x' u) := by
      rintro ((o | ⟨_, hs⟩ | g₀) | r) x' hq ⟨_, heq⟩ u hu
      · exact fsSlotPadA_simAdv ctx.P hwPos o x' u hu
      · exact nomatch hs
      · exact nomatch ((congrArg (slotE2).emb ((slotSurj).enc_eq g₀ x')).symm.trans heq)
      · exact Bool.noConfusion (hq _ x' rfl)
    intro σ impl Inv hc hFit s₀ hs₀
    have hCore := twoStage_run_tGuard_eq RD_lift _
      (advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) ()) hIso
      (fun q' => by
        dsimp only [advWire2, hIso]
        rw [pad_bridgeCompat (c := fsCovAdv ℓ Pt pC pEnc (SlotG Pt ℓ)) slotSurj hIU q', wireBridgeT_toQueryImpl])
      rfl rfl hh (by decide) (hwB35 ctx) (allGameQueries_pubQIn hX)
      (hRunEq.symm ▸ allTargetQueries_fsLiftRest2_isLeft (I := slotIR) hIU (reSampR2 fSmp RS) X qR)
      (capChalS (advCls ℓ Pt _) (advDflt ℓ Pt (SlotG Pt ℓ)) (impl ∘ₛ ctx.P.simAdv (SlotG Pt ℓ)))
      (fun _ bs => Inv bs.2)
      (targetAnswersInSInvQ_fsAdv2 ctx.P slotSurj
        (QT := fun i => ∀ g' x', (slotPadI).enc g' x' = i → g'.isLeft = true)
        (fun g' x' hq => fsSlotPadA_advDflt pC pEnc hwPos g' x' (hq g' x' rfl))
        hPrim' (fun g₀ x' _ y hwf => fsSlotPadA_chal pC pEnc hwPos g₀ x' y hwf) hFit)
      (s₀ := (![qR, rBud], s₀)) hs₀
    dsimp only [FsAdv2Code.compile]
    rw [show (simulateQ impl (runAdv2 ctx.P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) () w qR qR rBud
        (compileRed2B 35 w _ _ RD_lift _) (fun _ => X) ((ctx.idA, ctx.idB), ()))).run s₀ =
        (simulateQ impl (evalTwoStage1 (reSampR2 fSmp RS) qR false (fun _ => X) ())).run s₀ from by
      unfold runAdv2
      rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ]
      exact ((congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans (run_simulateQ_capQ _ _ _ _ _ s₀).symm).trans <|
        congrArg (fun c => c.run s₀) <|
          (congrArg (simulateQ (impl ∘ₛ ctx.P.simAdv (SlotG Pt ℓ))) hcap_dsl).trans <|
            (QueryImpl.simulateQ_compose _ _ _).trans (congrArg (simulateQ impl) hsim_dsl)]
    exact AdvEq.toAdvEqW (evalTwoStage1_reSampR2 fSmp hf RS qR false _ ()) σ impl Inv hc hFit s₀ hs₀
  · obtain ⟨SInv1, SInv2, hSInit, _, _, hSPre, hSPost⟩ := hStepWF'.step_fit hFit
    let chal₀ := capChalS (advCls ℓ Pt _) (advDflt ℓ Pt (SlotG Pt ℓ)) (impl ∘ₛ ctx.P.simAdv (SlotG Pt ℓ))
    have hAnsChal := answersInSInvQ_fsCapChalS (A := slotPadA) ctx.P slotSurj hIU
      (fun g' x' hq => fsSlotPadA_advDflt pC pEnc hwPos g' x' hq)
      (fun o x' _ u hu => fsSlotPadA_simAdv ctx.P hwPos o x' u hu)
      (fun _ _ hq _ _ => Bool.noConfusion hq)
      (fun g₀ x' _ y hwf => fsSlotPadA_chal pC pEnc hwPos g₀ x' y hwf) hFit
    have hQB := fun {Γ t} (c : Comp _ _ Γ t) ρ => liftC_advCls_reSampC_queryBound fSmp
      slotT2 (fsTblAdv_one_le_cost pC pEnc (SlotG Pt ℓ)) (fsTblAdv_advCls0_false pC pEnc (SlotG Pt ℓ)) hIU c ρ
    have hCore := dynRam2CongrOK_core ctx (advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) ()) ()
      (by simp [encode_unit_length]) hh (fsTblAdv_pure_false (SlotG Pt ℓ)) hwsA chal₀
      (fun {r} prog fuel snap bs => evalRAMPhase_transport_bridge (J := slotPadI) hIso
        (pad_bridgeCompat (c := fsCovAdv ℓ Pt pC pEnc (SlotG Pt ℓ)) slotSurj hIU) chal₀
        (w := w) (r := r) prog fuel snap bs)
      Prod.fst (fun bs : (Fin 2 → ℕ) × σ => Inv bs.2) ![qR, rBud]
      ![RS.init.queries (fun _ => 1) (fun _ => 0), RS.init.cost]
      ![RS.handlePre.queries (fun _ => 1) (fun _ => 0), RS.handlePre.cost]
      ![RS.resume.queries (fun _ => 1) (fun _ => 0), RS.resume.cost]
      (Fin.forall_fin_two.mpr
        ⟨((Nat.add_assoc _ _ _).symm.le.trans
            (Nat.add_le_add
              (Nat.add_le_add_left
                (Nat.mul_le_mul_left qR (le_max_left _ (RS.handlePost.queries (fun _ => 1) (fun _ => 0)))) _)
              (le_max_right (RS.chDone.queries (fun _ => 1) (fun _ => 0)) _))).trans
            ((Nat.le_add_right _ (RS.finish.queries (fun _ => 1) (fun _ => 0))).trans hqOut'),
          twoStage_init_pre_res_cost_le RS hTotalCost'⟩)
      (fun cS ρS qv => ∀ j : Fin 2, IsQueryBoundP ((liftC slotIR slotE2 slotT2 (noStbl slotIR)
        (reSampC fSmp cS)).eval ρS) (fun i => advCls ℓ Pt _ j i = true) (qv j))
      (fun c y bs bs' => (y, bs'.2) ∈ support ((simulateQ impl c).run bs.2))
      (fun cD _ cS _ _ hEv m hC hQf qv hB _ hLe hI' _ hp =>
        phase_step_adv_support (P := ctx.P) hf rfl hcW slotPadA Q hAnsChal cD _ cS _ _ hEv m hC hQf qv hB hLe hI' hp)
      (hQB RS.init _) (fun _ _ => hQB RS.handlePre _) (fun _ _ _ => hQB RS.resume _)
      (fun _ _ =>
        let h0 := liftC_advCls_zero_queryBound (I := slotIR) slotT2 hIU (reSampC fSmp RS.handlePost) _
          (hPost0' (fun _ => 1))
        Fin.forall_fin_two.mpr ⟨h0 0, h0 1⟩)
      SInv1 SInv2 (fun bs q₀ bs' hI' h => hSInit bs.2 hI' (q₀, bs'.2) h)
      (fun f hlt t sR bs oPre bs' h1 hI' h =>
        let ⟨hIP, hOut⟩ := hSPre f hlt t trivial sR bs.2 h1 hI' (oPre, bs'.2) h
        ⟨hIP, by
          rcases oPre with ⟨ans, sR'⟩ | ⟨c, pv, sR₁⟩
          · exact hOut
          · exact fun qR' bs'' hR => hOut (qR', bs''.2) hR⟩)
      (fun f hlt t sR bs qO bs' h2 hI' h => hSPost f hlt t trivial sR bs.2 h2 hI' (qO, bs'.2) h)
    dsimp only [FsAdv2Code.compile]
    exact ⟨_, _,
      fun _ _ _ s u q ⟨s₀, hd, hInvS, hb, sR, hI1, hR1, hS1⟩ hq =>
        ⟨s₀, hd, implWFit_advCoin_inv hFit u hInvS hq, hb, sR, hI1, hR1, hS1⟩,
      fun _ _ _ s u q ⟨s₀, hd, hInvS, sR, hI2, hR2, hS2⟩ hq =>
        ⟨s₀, hd, implWFit_advCoin_inv hFit u hInvS hq, sR, hI2, hR2, hS2⟩,
      fun s₀ hs₀ => hCore.1 (![qR, rBud], s₀) rfl hs₀, hCore.2.1, hCore.2.2⟩

private theorem dynPrgRed_simAndCongr (isAuth : Bool) (j : ℕ) (hj : j < fsSlotCount qR) :
    let m := slotToHybridHopIndex qR j
    if isAuth then
      DynCoin2SimAndCongr ctx ((cdInst).prgRedAuth m) (dynFsPrgRedAuth (Pt := Pt) ℓ pC pEnc qR m)
        ((R0Inst).prgRedAuth m)
    else
      DynCoin2SimAndCongr ctx ((cdInst).prgRedZero m) (dynFsPrgRedZero (Pt := Pt) ℓ pC pEnc qR m)
        ((R0Inst).prgRedZero m) := by
  intro m
  have hm : m ≤ 2 * (qR + maxForwardJumps + 1) := slotToHybridHopIndex_le qR j hj
  have hNo := fun {Γ t} => hybPrgZeroExt_noLIds (Pt := Pt) (ℓ := ℓ) pC pEnc (Γ := Γ) (t := t)
  have hbd := fsBounds
  cases isAuth with
  | false =>
    exact dynCoin2_of_prog ctx m hm (guardTwoStageRed_pos ⟨ctx.hℓ, hm⟩ _ _ _ _ _) rfl rfl
      ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩
      (fun iA iB => (prgZeroP ctx m iA iB).finish)
      (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ (isLookaheadHop m) s b y)
      (fun _ _ => guardTwoStageRed_pos ⟨ctx.hℓ, hm⟩ _ _ _ _ _)
      (fun iA iB => dynFsPrgRedZeroExt_inst_fs ℓ pC pEnc iA iB qR m)
      (dynFsPrgRedZeroR_ops ℓ pC pEnc hwPos qR m)
      (fun iA iB => prgRedZeroR_ops (ℓ := ℓ) (Pt := Pt) pC pEnc (idsOf iA iB) hwPos qR m)
      (prgRedZero_phase_req pC pEnc idPair hwPos ctx.hWin.1) (prgRedZero_phase_costs pC pEnc idPair hwPos ctx.hℓ hm)
      (fun rc => prgRedZero_dsl2CoinStepWF ctx.hWin.1 ctx.hℓ ctx.hq32 pC ctx.idA ctx.idB pEnc m rc)
      (prgRedZeroR_handlePost_zero (P := ctx.P) (idOf := idPair) qR m) (hbd.2.1 j hj).1
  | true =>
    exact dynCoin2_of_prog ctx m hm (guardTwoStageRed_pos ⟨ctx.hℓ, hm⟩ _ _ _ _ _) rfl rfl
      ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩
      (fun iA iB => (prgRedAuthProg (lAeadR pC cPSC ℓ pEnc (idsOf iA iB))
        (lChainPRG (pC).F) 1 1 (lIdeal pC cPSC ℓ pEnc) 1 qR maxForwardJumps m).finish)
      (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
      (fun _ _ => guardTwoStageRed_pos ⟨ctx.hℓ, hm⟩ _ _ _ _ _)
      (fun iA iB => dynFsPrgRedAuthExt_inst_fs ℓ pC pEnc iA iB qR m)
      (dynFsPrgRedAuthR_ops ℓ pC pEnc hwPos qR m)
      (fun iA iB => prgRedAuthR_ops (ℓ := ℓ) (Pt := Pt) pC pEnc (idsOf iA iB) hwPos qR m)
      (prgRedAuth_phase_req pC pEnc idPair hwPos ctx.hWin.1) (prgRedAuth_phase_costs pC pEnc idPair hwPos ctx.hℓ hm)
      (fun rc => prgRedAuth_dsl2CoinStepWF ctx.hWin.1 ctx.hℓ ctx.hq32 pC ctx.idA ctx.idB pEnc m rc)
      (prgRedAuthR_handlePost_zero (P := ctx.P) (idOf := idPair) qR m) (hbd.2.2.2.2.2.2.2.1 j hj).1

private theorem dynMultiRed_simAndCongr (isAuth la : Bool) :
    if isAuth then
      DynAdv2SimAndCongr ctx ((cdInst).multiRedAuth la) (dynFsMultiRedAuth (Pt := Pt) ℓ pC pEnc qR la)
        ((R0Inst).multiRedAuth la)
    else
      DynAdv2SimAndCongr ctx ((cdInst).multiRed la) (dynFsMultiRed (Pt := Pt) ℓ pC pEnc qR la)
        ((R0Inst).multiRed la) := by
  have hNo := fun {Γ t} => hybMultiExt_noLIds (Pt := Pt) (ℓ := ℓ) pC pEnc (Γ := Γ) (t := t)
  have hbd := fsBounds
  cases isAuth with
  | false =>
    exact dynAdv2_of_prog ctx la (guardTwoStageRed_pos ctx.hℓ _ _ _ _ _) rfl rfl
      ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩ (fun iA iB => (multiBaseP ctx la iA iB).finish)
      (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ la s b y)
      (fun _ _ => guardTwoStageRed_pos ctx.hℓ _ _ _ _ _)
      (fun iA iB => dynFsMultiRedExt_inst_fs ℓ pC pEnc iA iB qR la) (dynFsMultiRedR_ops ℓ pC pEnc hwPos qR la)
      (fun iA iB => multiRedR_ops (ℓ := ℓ) (Pt := Pt) pC pEnc (idsOf iA iB) hwPos qR la)
      (multiRed_phase_req pC pEnc idPair hwPos ctx.hWin.1 la) (multiRed_phase_costs pC pEnc idPair hwPos ctx.hℓ la)
      (multiRed_dsl2StepWF ctx.hWin.1 ctx.hℓ ctx.hq32 pC ctx.idA ctx.idB pEnc la)
      (multiRedR_handlePost_zero (P := ctx.P) (idOf := idPair) qR la) (hbd.2.2.1 la).2.2.1 (hbd.2.2.1 la).1
  | true =>
    exact dynAdv2_of_prog ctx la (guardTwoStageRed_pos ctx.hℓ _ _ _ _ _) rfl rfl
      ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩
      (fun iA iB => (multiRedAuthProg (lAeadR pC cPSC ℓ pEnc (idsOf iA iB))
        (lChainPRG (pC).F) 1 1 (lIdeal pC cPSC ℓ pEnc) 1 qR maxForwardJumps
        (if la then qR + (maxForwardJumps + 1) else qR) la).finish)
      (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
      (fun _ _ => guardTwoStageRed_pos ctx.hℓ _ _ _ _ _)
      (fun iA iB => dynFsMultiRedAuthExt_inst_fs ℓ pC pEnc iA iB qR la) (dynFsMultiRedAuthR_ops ℓ pC pEnc hwPos qR la)
      (fun iA iB => multiRedAuthR_ops (ℓ := ℓ) (Pt := Pt) pC pEnc (idsOf iA iB) hwPos qR la)
      (multiRedAuth_phase_req pC pEnc idPair hwPos ctx.hWin.1 la)
      (multiRedAuth_phase_costs pC pEnc idPair hwPos ctx.hℓ la)
      (multiRedAuth_dsl2StepWF ctx.hWin.1 ctx.hℓ ctx.hq32 pC ctx.idA ctx.idB pEnc la)
      (multiRedAuthR_handlePost_zero (P := ctx.P) (idOf := idPair) qR la)
      (hbd.2.2.2.2.2.2.2.2 la).2.2.1 (hbd.2.2.2.2.2.2.2.2 la).1

end TwoStage

end FsCtxSection

end ConcreteDynFs

public section

/-- **Unconditional Dynamic FS Congruence & Agreement (`#30–#39`, Zero Residual)** on
`dynFsMapsAt P w (fsQ q) (qep + 1) idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)` for
arbitrary `lam : Pt` (including `lam = 0`). -/
theorem dynFs_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hn : sessionWireMin ≤ n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let wf : WFits Pt ℓ :=
      { f8 := WF_f8, df := WF_df, fs := sharedWF_fs Pt ℓ w n q,
        pub := fsWF_pub Pt ℓ w q, slot := fsWF_slot Pt ℓ w,
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
    let Kc := sessionClassesAbs Pt ℓ w n q
    let M_fs := dynFsMapsAt P w (fsQ q) (qep + 1) idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    FsCongrW wf Kc (min (2 * q) (q + 2)) M_fs ∧
      FsAgreeW wf Kc (min (2 * q) (q + 2)) M_fs M_cl.fs := by
  let _ := hn
  intro hw0 P wf Kc M_fs M_cl
  let ctx : FsCtx Pt ℓ w n := ⟨hWin, hPtL, hPtF, P, idA, idB, qep, q, hℓ, hq32, hW⟩
  have h6 : 6 ≤ numRegs := by decide
  dsimp only [M_fs]
  rw [← wrapFsRAMReds_toMaps_eq_record P hWin.1 (fsQ q) (qep + 1) idA idB _
    h6 (fun _ => h6) (fun _ => h6) (fun _ => h6) h6 (fun _ => h6) h6 (fun _ => h6) (fun _ => h6)]
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  rw [show M_cl.fs = fsDslMaps (min (2 * q) (q + 2)) R0 from
    congrArg (fsDslMaps (min (2 * q) (q + 2)))
      (v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)]
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    hWin.1 n q (fsQ q) (qep + 1) idA idB
  have hPub := dynPubRed_simAndCongr ctx
  have hSS := dynSlotSaltRed_simAndCongr ctx
  have hLS := dynLSaltRed_simAndCongr ctx
  have hSW := dynSlotWireRed_simAndCongr ctx
  have hLW := dynLWireRed_simAndCongr ctx
  have hPZ := dynPrgRed_simAndCongr ctx false
  have hPA := dynPrgRed_simAndCongr ctx true
  have hMR := dynMultiRed_simAndCongr ctx false
  have hMA := dynMultiRed_simAndCongr ctx true
  exact
    ⟨{ pubRed := hPub.congr
       prgRedZero := fun j hj => (hPZ j hj).congr
       multiRed := fun la => (hMR la).congr
       slotSaltRed := fun j hj => (hSS j hj).congr
       lSaltRed := fun hX' hXX' => advEqW_true_iff.mp (hLS.congr hX' hXX')
       slotWireRed := fun j hj => (hSW j hj).congr
       lWireRed := hLW.congr
       prgRedAuth := fun j hj => (hPA j hj).congr
       multiRedAuth := fun la => (hMA la).congr },
     { pubRed := fun X hX => (hToMaps.1 X) ▸ hPub.advEqW X hX
       prgRedZero := fun j hj X hX rc => (hToMaps.2.1 _ X rc) ▸ (hPZ j hj).prgEq X hX rc
       multiRed := fun la X hX => (hToMaps.2.2.1 la X) ▸ (hMR la).advEqW X hX
       slotSaltRed := fun j hj X hX => (hToMaps.2.2.2.1 _ X) ▸ (hSS j hj).advEqW X hX
       lSaltRed := fun X hX => (hToMaps.2.2.2.2.1 X) ▸ advEqW_true_iff.mp (hLS.advEqW X hX)
       slotWireRed := fun j hj X hX => (hToMaps.2.2.2.2.2.1 _ X) ▸ (hSW j hj).advEqW X hX
       lWireRed := fun X hX => (hToMaps.2.2.2.2.2.2.1 X) ▸ hLW.advEqW X hX
       prgRedAuth := fun j hj X hX rc => (hToMaps.2.2.2.2.2.2.2.1 _ X rc) ▸ (hPA j hj).prgEq X hX rc
       multiRedAuth := fun la X hX => (hToMaps.2.2.2.2.2.2.2.2 la X) ▸ (hMA la).advEqW X hX }⟩

end

end Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr
