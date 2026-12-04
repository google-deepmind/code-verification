/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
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
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# SessionTouchedLWireBase — `restrictDomain` wire wrappers and IterSumHT

**Not trusted.** Split sub-module of `SessionTouchedLWire` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetFsAdapterBudgetN)
open _root_.CryptoVerification.E2E.Abstract (saltPrfAnsBudget sessionWireMin wireAnsBudget)
open _root_.CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advWire advWire2
  coinWire2 fsQ gameOf sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (fsSlotCount)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum packBits stepFuel wordsFor)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFsOps atomicPureOps atomicSig coinOnlyBaseIface
  fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec iterM liftRen saltPrfTargetIface
  slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_prod lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsPubRedAtomic)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompIter (JSpec_loopN codeIter fits_iter guard_loopN
  iterDec iterDec_facts iterDec_length iterDec_safe iterInit iterInit_facts iterInit_length
  iterInit_safe iterModel iterRound)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_opTableOKSize compMFOpB
  compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase compileRed
  phaseFuel phaseOK_of_genOKC phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG RedGenOK1 compQFit
  compileRedB desSerOKG_of_desSerOK phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FramePre.mono_head Mid pre_of_mid
  seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast compileExpr
  exprExtra exprLen exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW exprFitsW guardRun gsupp numRegs regFp regHp wireBridge wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM queriesIn_inlR queriesIn_liftC
  queriesIn_renameM redQueriesIn2_inlRed2 redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK regC regT regX
  stStoreCode)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Prims (SafeAll exec execs loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExprOKT GenOKT GenOKT.toGenOK
  framePre_win_lt_hp instrsTouchedBelow_append isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  copyFin_instrsTouchedBelow copyFin_isSimpleAll genCHT_bind genCHT_caseOpt genCHT_caseSum
  genCHT_foldM genCHT_ite genCHT_sample iterDec_instrsTouchedBelow iterInit_instrsTouchedBelow
  iterInit_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn genCHT_anyM genCHT_findM)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP
  cdPCN_touched_where fin2PCN_touched_where finishPCN_touched_where handlePCN_touched_where
  initPCN_touched_where prePCN_touched_where ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  resPCN_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT CompOKGHT_ret ExtOKCHaltOn GenOKCHT GenOKCHT.mono_X
  GenOKCHT.toGenOKC QueryCodeOKOnHT blockExitsHaltTouchedWhere_loop blockExitsHaltTouchedWhere_of_det
  blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (specWhere)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound stageQBufOK)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPt_layEnc
  sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv appendEnv_get_botVar
  appendEnv_get_wkBotVar botVar dynExtOps dynInTy elimDynComp elimDynComp_cost_le_of_noLIds
  elimDynComp_cost_le_two elimDynComp_eval elimDynExpr elimDynExpr_cost_le_of_noLIds
  elimDynExpr_eval elimDynRed elimDynRed2 instDynComp instDynComp_cost instDynExpr
  instDynExpr_cost instDynRed instDynRed2 liftC_elimDynComp_queries_eq liftE_elimDynExpr_queries_eq
  noLIdsC noLIdsE prependIdsRed pureOpLiftFs qFree_elimDynExpr_eq ren2 ren3 ren4 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLWireRed dynFsLWireRedExt dynFsLWireRedExt_inst_fs dynFsMultiRed
  dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedExt
  dynFsMultiRedExt_inst_fs dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedAuthExt_inst_fs
  dynFsPrgRedZero dynFsPrgRedZeroExt dynFsPrgRedZeroExt_inst_fs dynFsSlotSaltRed
  dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs dynFsSlotWireRed dynFsSlotWireRedExt
  dynFsSlotWireRedExt_inst_fs)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds dynFsPubCC dynFsPubRedR_ops dynFsSlotCC dynOneStageGameCodecCode wrapFsRAMReds)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj
  fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsCompileCodeInst
  fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubCC fsPubTD fsPubTS
  fsPubXMax fsRatchet2StageRC fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl
  fsRatchetPreBitTSer_bits_inr fsSlotAnsCap fsSlotCC fsWF_pub fsWF_slot
  fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrClose (FsRemainingSimRW)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl fsAdvSampCode fsAdvSampCode_R
  fsCoinSampCode fsCoinSampCode_R fsEMF fsEMF0 fsEMF0_extR fsOpB fsOpB0)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompOKG_iter_sum CompXBSum IterInvSum
  IterInvSum.data RedGenOK1Sum RedGenOKSum envRen iterInvSum_k0 iterRound_JSpec_sum iterSum
  iterSum_le_of_le iterSum_sub_succ iter_bodyPre_sum iter_exit_sum iter_init_sum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (liftC_renameM_cost liftE_renameM_cost)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsRatchetQLOfQ flatNSer
  fsPubQL fsPubQLOfQ fsPubQL_adm fsPubQL_layEnc fsPubRTSer
  fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc fsRatchetRTSer
  oneStageGameCodecCode phaseDesAssoc6Code
  phaseDesCode singlePhaseCodecCode slotQ_adm slotQ_layEnc slotRTSer)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst
  regQ_ge13 tyFlat)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR liftC_reSampC_cost
  saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR
  wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desStep_pub
  fsCovPrimAns_dflt fsDelta gsuppFiniteAll_of_padA hmax_fs_fits pubHandle_nodes valFitsW_fsPubQenc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  cDepth_inlR cDepth_liftC_le cDepth_liftC_reSampC compQFit_inlR_isLeft compReq_asm_le_cDepth
  cost_inlR cost_inlR_liftC_reSampC fits_hmax_fsRatchetDelta
  fsRatchetDelta fsTbl_postE_eDepth_le
  gsuppFiniteAll_fsCoinPadA gsuppFiniteAll_fsSlotPadA inOK_fsHB_of_le liftE_of_qFree
  multiRedAuth_phase_costs multiRedAuth_phase_req multiRed_phase_costs multiRed_phase_req
  prgRedAuth_phase_costs prgRedAuth_phase_req prgRedZero_phase_costs
  prgRedZero_phase_req pubQueryFit_encode_le)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (Fs2StepRuntime multiRedAuth_step_runtime
  multiRed_step_runtime prgRedAuth_step_runtime prgRedZero_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN fsCoinPadA fsCovPrimAns fsPubPadA fsSaltPadA
  fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec
  padPairCodec padWireAnsA redQueriesIn2_liftRestRed2_isLeft redQueriesIn_liftRestRed_isLeft
  slotOtcca_ans_layEnc valFitsW_of_fsCovPrimAns valFitsW_of_fsPubPadA wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (lSalt_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (desStep_slot lWire_finish_cost
  lWire_finish_nodes lWire_handle_cost lWire_handle_nodes lWire_init_cost lWire_init_nodes
  serStep_slot_inl serStep_slot_inr valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pub_fitsStep pub_serStep)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (pubHandle_cost pub_xStep)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (inlR_renameM)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (slotSalt_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (slotWire_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsSlotAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit pubQueryFit sessQueryMaxFs
  sessQueryMaxPub sessQueryMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKey_length encode_pair_length
  prependConstIds prependConstIds2 prependMaxTouched)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (RedGenOK1HT RedGenOK2HT dynFsSlotCC_desOKT_rIn dynLWireRed_genHT dynPubRed_genHT dynSlotSaltRed_genHT fsCoinEC_extOKCHaltOn fsRatchetCCC fsRatchetCCC_desOKT fsRatchetCCC_serNatOKPT fsRatchetCCF fsRatchetCCF_desOKT fsRatchetCCF_serNatOKPT fsRatchetCCI fsRatchetCCI_serNatOKPT fsRatchetCCO fsRatchetCCO_serNatOKPT fsRatchetCCP fsRatchetCCP_serNatOKPT fsRatchetCCR fsRatchetCCR_desOKT fsRatchetCCR_serNatOKPT fsSlotCC_desOKT_bool fsSlotCC_serNatOKPT_R fsSlotCC_serNatOKPT_bool fsSlotCC_serNatOKPT_unit saltPrfEC_extOKCHaltOn slotOtccaEC_extOKCHaltOn)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (Step1HaltStep ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser desSerOKG_finishN
  desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le)

namespace Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase

/-! ## §2. `CompOKGHT_iter_sum`, `genCHT_iter_sum`, & `RedGenOK{1,2}HTSum` for Dynamic `Fs` -/

section LoopTemplate
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}

/-- **`iter n e body` step-indexed template (`CompOKGHT P`)**, lifting `FsIterSum.CompOKG_iter_sum`
to `CompOKGHT P`. -/
theorem CompOKGHT_iter_sum {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S}
    (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (offs : Slots) (dst room o le lb : Nat)
    (tE : Env Γ → Nat) (tb : Env (t :: Γ) → Nat) (tK : Nat → Env Γ → Nat)
    (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK j ρ)
    (hE : ExprOKT w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKGHT P w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGHT P w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) := by
  refine ⟨CompOKG_iter_sum n e body offs dst room o le lb tE tb tK hroom htk hE.1 hinit hbr hB.1
    hstp hjmp hfin, ?_⟩
  intro ρ hb Td c₀ res ⟨hpc₀, hP₀, hfit₀⟩ hres
  dsimp only at hP₀
  set Ttot := tE ρ + iterSum (fun j => tK j ρ + 17) n + 12
  set B0 := c₀.data.regs regHp + Ttot
  obtain ⟨gE, hgE⟩ := hE.1 ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB.1 (.cons s ρ) hb
  obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit₀
  let fsem := fun a : t.denote => wireEval body (.cons a ρ)
  have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  have hESpec := hgE.mono
    (Pre' := fun c => c.pc = o ∧ c = c₀)
    (fun c ⟨hpc, hc⟩ => by subst hc; exact ⟨hpc, hPe, hfe⟩) (fun _ _ _ h => h) le_rfl
  have hETch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o le
      (fun c => c = c₀) (fun _ => B0) :=
    ((blockExitsHaltTouchedWhere_of_det (P := P) hgE (hE.2 ρ hb (spec := wireSpec I))
      (fun _ _ h => h)).toBlockHaltTouchedWhere).mono
      (fun c _ hc => by subst hc; exact ⟨hPe, hfe⟩)
      (fun c _ hc => by subst hc; simp only [B0, Ttot]; omega)
  have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
  rw [iterInit_length] at hInSpec
  have hInSpec' := hInSpec.mono
    (Pre' := fun c₁ => c₁.pc = o + le ∧ c₁ = gE c₀)
    (fun c₁ ⟨hpc₁, hc₁⟩ => by
      subst hc₁
      obtain ⟨⟨-, -, -, hd⟩, -⟩ := hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)
      exact ⟨hpc₁, (iter_init_sum (A := A) fsem (X := fun j => tK j ρ + 17) hroom
        (by simp only [Ttot]; omega) hn hP₀ hd).1⟩)
    (fun _ _ _ h => h) le_rfl
  have hInEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + le) 5
      (fun c₁ => c₁ = gE c₀) (fun _ => B0) := by
    simpa [iterInit_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (iterInit n dst) hinit (iterInit_isSimpleAll n dst)
        (fun c₁ _ hc₁ => by
          subst hc₁
          obtain ⟨⟨-, -, -, hd⟩, -⟩ := hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)
          have hfp1 : (gE c₀).data.regs regFp = c₀.data.regs regFp := hd.1
          have hd2 := framePre_win_lt_hp hP₀ (j := 2) (by omega)
          exact iterInit_instrsTouchedBelow n dst (by simp only [B0, Ttot]; omega))
  have hPreSpec := seq_det hESpec hInSpec' (fun _ _ hc _ => by subst hc; rfl)
  have hPreTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (le + 5)
      (fun c => c = c₀) (fun _ => B0) :=
    blockHaltTouchedWhere_seq hESpec hETch hInEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun _ _ _ hc _ _ ⟨hc₁, _⟩ => by subst hc hc₁; exact ⟨rfl, le_rfl⟩)
  have hRoundSpec := iterRound_JSpec_sum n e body offs dst room o le lb tE tb tK hroom htk hstp
    ρ hb c₀ hP₀ hfit₀ hB'
  have hRoundTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + (le + 5) + 1)
      (lb + 15)
      (fun c => IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
          (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧
        condHolds c (.eq r2 r3) = false)
      (fun _ => B0) := by
    intro k s
    obtain ⟨Fb_s, -, hJb_s⟩ := hB.1 (.cons s ρ) hb
    let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
    have hStpEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p
        ((o + (le + 5) + 1) + lb) 15
        (fun c₂ => c₂.data.regs regFp = c₀.data.regs regFp) (fun _ => B0) := by
      have hstp' : BlockAt p ((o + (le + 5) + 1) + lb) stp := by
        simpa [stp, Nat.add_assoc] using hstp
      have hlen_stp : stp.length = 15 := by simp [stp]
      have hsimp_stp : isSimpleAll stp = true := by simp [stp]
      simpa [hlen_stp] using
        simple_blockExitsHaltTouchedWhere (P := P) stp hstp' hsimp_stp
          (fun c₂ _ hfp₂ => by
            have hd1 := framePre_win_lt_hp hP₀ (j := 1) (by omega)
            have hd2 := framePre_win_lt_hp hP₀ (j := 2) (by omega)
            have hd3 : c₀.data.regs regFp + (dst + 3) ≤ c₀.data.regs regHp := by
              have := hP₀.2.2.2.1; have := hP₀.2.2.2.2.1; omega
            simp only [stp,
              Computational.Proofs.WordRAM.Compile.Touched.Basic.instrsTouchedBelow_append]
            refine ⟨copyFin_instrsTouchedBelow (dst + 3) (dst + 1)
              (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega), ?_⟩
            have hfp_c : (execs (copyFin (dst + 3) (dst + 1)) c₂).data.regs regFp =
                c₂.data.regs regFp := by
              simp [copyFin, loadSlot, storeSlot, exec,
                MainSecurity.RAMData.set, r2, r4, regFp]
            exact iterDec_instrsTouchedBelow dst (by simp only [B0, Ttot]; omega))
    have hPreB : ∀ c : RAMCfg numRegs,
        IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
            (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧
          condHolds c (.eq r2 r3) = false →
        FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3)
          (tb (.cons s ρ)) c ∧ compFitsW w enc A body (.cons s ρ) ∧
        c.data.regs regHp + tb (.cons s ρ) ≤ B0 := by
      intro c ⟨hI, _⟩
      obtain ⟨hk, hs, -, -, -, -, hm⟩ := id hI
      obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by omega) s hs
      have htb_le := htk ρ _ (by omega) s hs
      have e1 := iterSum_sub_succ (fun j => tK j ρ + 17) hk
      have e2 := iterSum_le_of_le (fun j => tK j ρ + 17) (a := n - k) (b := n) (by omega)
      have hhp_c : c.data.regs regHp ≤
          c₀.data.regs regHp + (tE ρ + iterSum (fun j => tK j ρ + 17) (n - (k + 1))) :=
        hm.2.2.1
      exact ⟨iter_bodyPre_sum (X := fun j => tK j ρ + 17) hroom (by simp only [Ttot]; omega)
        (by omega) hP₀ hI hvs, hcs, by simp only [B0, Ttot]; omega⟩
    exact blockHaltTouchedWhere_seq hJb_s.toBlockSpec
      ((hB.2 (.cons s ρ) hb).mono (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩)
        (fun c _ h => (hPreB c h).2.2))
      hStpEx
      (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩)
      (fun _ _ _ => le_rfl)
      (fun c c₂ _ ⟨hI, _⟩ _ _ ⟨_, _, hd, _⟩ => ⟨hd.1.trans hI.2.2.2.2.2.2.1, le_rfl⟩)
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p)
    (o := o + (le + 5)) (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
    (Inv := IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
      (fun j => tK j ρ + 17) c₀)
    (s0 := fun _ => e.eval ρ) (tB := fun k => tK (n - (k + 1)) ρ + 15) (FB := iterRound dst Fb)
    hbr hjmp (fun _ _ _ _ hc h => IterInvSum.data hc h)
    (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    (fun _ _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    hRoundSpec
  have hLoopEx := blockExitsHaltTouchedWhere_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (o := o + (le + 5)) (lb := lb + 15) (K := n) (.eq r2 r3)
    (Inv := IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
      (fun j => tK j ρ + 17) c₀)
    (s0 := fun _ => e.eval ρ) (tB := fun k => tK (n - (k + 1)) ρ + 15)
    (FB := iterRound dst Fb) (B := B0)
    hbr hjmp (fun _ _ _ _ hc h => IterInvSum.data hc h)
    (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    hRoundSpec hRoundTch
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p
      ((o + (le + 5)) + (lb + 15 + 2)) 6
      (fun c_ex => c_ex.data.regs regFp = c₀.data.regs regFp) (fun _ => B0) := by
    have hfin' : BlockAt p ((o + (le + 5)) + (lb + 15 + 2)) (copyFin (dst + 1) dst) := by
      simpa [Nat.add_assoc] using hfin
    simpa [copyFin_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 1) dst) hfin'
        (copyFin_isSimpleAll _ _)
        (fun c_ex _ hfp_ex => by
          have hd0 := framePre_win_lt_hp hP₀ (j := 0) (by omega)
          have hd1 := framePre_win_lt_hp hP₀ (j := 1) (by omega)
          exact copyFin_instrsTouchedBelow (dst + 1) dst
            (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega))
  have hLoopFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (le + 5))
      ((lb + 15 + 2) + 6)
      (fun c => IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
        (fun j => tK j ρ + 17) c₀ n (e.eval ρ) c)
      (fun _ => B0) :=
    blockExitsHaltTouchedWhere_seq hLoopSpec.toBlockSpec hLoopEx.toBlockHaltTouchedWhere hFinEx
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (by
        intro _ c_ex _ _ _ _ ⟨_, _, _, c_l, hI_l, _, hc_ex⟩
        subst hc_ex
        exact ⟨by simp only [goto_data]; exact hI_l.2.2.2.2.2.2.1, le_rfl⟩)
  have hAll := blockHaltTouchedWhere_seq hPreSpec hPreTch hLoopFinEx
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by
      subst c hc₁
      obtain ⟨⟨-, -, -, hd⟩, -⟩ := hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)
      exact ⟨(iter_init_sum (A := A) fsem (X := fun j => tK j ρ + 17) hroom
        (by simp only [Ttot]; omega) hn hP₀ hd).2, le_rfl⟩)
  have hlen_eq : (le + 5) + ((lb + 15 + 2) + 6) = le + lb + 28 := by omega
  rw [hlen_eq] at hAll
  exact hAll Td c₀ res ⟨hpc₀, rfl⟩ hres

private theorem iterSum_body_overhead_ht (cb B : Nat) (f : Nat → Nat) (hB17 : 17 ≤ B) :
    ∀ n : Nat, iterSum (fun k => (B * cb + f k) + 17) n ≤ n * (B * cb + B) + iterSum f n
  | 0 => by simp [iterSum]
  | n + 1 => by
      have ih := iterSum_body_overhead_ht cb B f hB17 n
      simp only [iterSum, Nat.succ_mul]
      omega

/-- Generator-level `Comp.iter` combinator accepting step-indexed `Y : Nat → Env Γ → Nat`. -/
theorem genCHT_iter_sum {B le lb re rb : Nat} {gE gB : Gen}
    {Γ : List (Ty S)} {t : Ty S} {X : Env Γ → Nat} {Xb : Env (t :: Γ) → Nat}
    (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (Y : Nat → Env Γ → Nat)
    (hE : GenOKT w M enc B gE le re X e)
    (hB : GenOKCHT P w M enc A B gB lb rb Xb body)
    (hY : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y j ρ)
    (hB17 : 17 ≤ B) :
    GenOKCHT P w M enc A B (codeIter n gE le gB lb)
      (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (fun ρ => X ρ + iterSum (Y · ρ) n) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + iterSum (fun k => (B * body.cost + Y k ρ) + 17) n + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn := iterSum_body_overhead_ht body.cost B (fun k => Y k ρ) hB17 n
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce
    omega
  intro p offs dst room o hr hblk
  simp only [codeIter] at hblk
  have hlI := iterInit_length n dst
  have hA := hblk.left.left.left.left.left.left
  have hI := blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right
    (by simp only [List.length_append, hlE, hlI]))
  have hBd := blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI]; try omega)
  have hS := blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB]
        try omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega))
  have hF := blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega)
  exact CompOKGHT_iter_sum P n e body offs dst room o le lb tE tb
    (fun k ρ => B * body.cost + Y k ρ) (by omega)
    (fun ρ j hj' a ha => by
      have h1 := hbB (.cons a ρ); dsimp only at h1 ⊢; have h2 := hY ρ j hj' a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hA) hI hbr
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) hBd) hS hj hF

end LoopTemplate

/-- 1-stage `RedGenOK1HT` accepting `CompXBSum`. -/
structure RedGenOK1HTSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init)
      X R.init
  handle : ∀ {X}, CompXBSum A E EC R.handle X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

/-- 2-stage `RedGenOK2HT` accepting `CompXBSum`. -/
structure RedGenOK2HTSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init)
      X R.init
  handlePre : ∀ {X}, CompXBSum A E EC R.handlePre X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre)
      (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXBSum A E EC R.chDone X →
    GenOKCHT P w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone)
      (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXBSum A E EC R.resume X →
    GenOKCHT P w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume)
      (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXBSum A E EC R.handlePost X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost)
      (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

theorem compileComp_fsEMF97_okHTSum {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {U : I.Tag → Prop}
    (hw : 64 ≤ w) (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (sc : SampCode I) (qc : QueryCode I)
    (hEC : ExtOKCHaltOn P U w M (aEnc ℓ Pt) A B
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hOc : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm)
    (hUc : QueriesIn U cm) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    GenOKCHT P w M (aEnc ℓ Pt) A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      X cm := by
  intro E EC
  have hExpr := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (he : ExprOps fsOpB e) =>
    compileExpr_fsEMF97_okT (M := M) hw hB hwB e he
  revert hOc hUc
  induction hX with
  | ret e X h =>
      intro hO' _
      obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
      refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
        CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
      have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk =>
      intro hO' hU'; exact genCHT_bind P c k (ihc hO'.1 hU'.1) (ihk hO'.2 hU'.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO' hU'
      exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO'.1) (ihc hO'.2.1 hU'.1)
        (ihd hO'.2.2 hU'.2)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO' hU'
      exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO'.1) (ihn hO'.2.1 hU'.1)
        (ihs hO'.2.2 hU'.2)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO' hU'
      exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO'.1) (ihl hO'.2.1 hU'.1)
        (ihr hO'.2.2 hU'.2)).mono_X h
  | sample s e _ h =>
      intro hO' _; exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO')).mono_X h
  | query g e _ h =>
      intro hO' hU'; exact (hEC.query_ok g e _ _ _ _ hU' (hExpr e hO')).mono_X h
  | iterSum n e body _ Y _ _ hY h ihb =>
      intro hO' hU'
      dsimp only [E, EC, compileComp, compLen, compReq, asmExtCodeC]
      exact (genCHT_iter_sum P n e body Y (hExpr e hO'.1) (ihb hO'.2 hU') hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
      intro hO' hU'
      exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2 hU')).mono_X h
  | anyM K l p _ _ _ h ihp =>
      intro hO' hU'
      exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2 hU')).mono_X h
  | mapM K l f _ _ _ h ihf =>
      intro hO' hU'
      exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hO'.2 hU')).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
      intro hO' hU'
      exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1)
        (ihp hO'.2.1 hU') (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
      intro hO' hU'
      exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO'.1) (hExpr z hO'.2.1)
        (ihf hO'.2.2 hU') hY).mono_X h

theorem dynSlotWireRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).EC
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ I_slot P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).E P hPrim hSlot
  have hO := DynIdsFsSim.dynFsSlotWireRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

theorem dynLSaltRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let I_salt := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_salt).Domain, (wireSpec I_salt).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSalt : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.EC
        (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))) := by
  intro _ _ I_salt P hPrim hSalt
  have hEC := saltPrfEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP
    (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.E P hPrim hSalt
  have hO := DynIdsFsSim.dynFsLSaltRedR_ops (Pt := Pt) ℓ C encT hw0
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

theorem dynPrgRedZero_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).EC
        (fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedZero (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ I_coin P hPrim
  have hEC := fsCoinEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).E P hPrim
  have hO := DynIdsFsSim.dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init
      handlePre := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre
      chDone := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone
      resume := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume
      handlePost := fun hX =>
        compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.1
          (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.2
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish }

theorem dynPrgRedAuth_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).EC
        (fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ I_coin P hPrim
  have hEC := fsCoinEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).E P hPrim
  have hO := DynIdsFsSim.dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init
      handlePre := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre
      chDone := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone
      resume := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume
      handlePost := fun hX =>
        compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.1
          (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.2
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish }

theorem dynMultiRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).EC
        (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRed (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro _ _ I_slot P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).E P hPrim hSlot
  have hO := DynIdsFsSim.dynFsMultiRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init
      handlePre := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre
      chDone := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone
      resume := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume
      handlePost := fun hX =>
        compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.1
          (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.2
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish }

theorem dynMultiRedAuth_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).EC
        (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro _ _ I_slot P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).E P hPrim hSlot
  have hO := DynIdsFsSim.dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init
      handlePre := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre
      chDone := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone
      resume := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.1
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume
      handlePost := fun hX =>
        compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.1
          (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.2
        (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish }


end Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
