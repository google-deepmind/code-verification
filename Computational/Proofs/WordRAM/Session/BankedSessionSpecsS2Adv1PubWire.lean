/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec and sess* caps/predicates appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported theorem types
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import wireAnsBudget appears in exported theorem types
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# Unconditional `#22` (`TCH-2` Slice `s2`) Banked Phase Specs for Dynamic `pubRed` & `lWireRed` (`BankedSessionSpecsS2Adv1PubWire`)

**Not trusted.** Proves `BankedSessionSpecs.SessAdv1Spec` unconditionally (zero `Fits w (qep + 1)`
side conditions) for `(dynFsCompiledReds …).pubRed` and `(dynFsCompiledReds …).lWireRed` — and their
`dynSessionRAMRedsTight` projections — matching `SessionRedsPhaseSpecs.pubRed` and
`SessionRedsPhaseSpecs.lWireRed` verbatim, plus closed `0`-hypothesis Regime A (`w = 64`) and
Regime B (`w = 192`) witnesses.

LEAVES: `#22` (`TCH-2` Slice `s2` `pubRed`, `lWireRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lIds lPubOf)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  wireAnsBudget)
open CryptoVerification.E2E.RAM (FsG FsPubG PtPrfG SessPrimArgs SlotG WireG fsQ gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum packBits ramProgramBits stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr IdKey Iface Ops PK PlainT
  PtT Sig Ty U32 U64 U8 Var atomicFsOps atomicPureOps atomicSig extractPtPrfBaseIface foldML
  fsaeadPubCodec fsaeadPubTargetIface get_liftRen iterM lctT lctV liftRen lpubOfV lpubT lpubV
  salt32OfV salt32V slotAdOfV slotAdT slotAdV slotOtccaCodec wireOtccaTargetIface wireSaltCtOfV
  wireSaltCtT wireSaltCtV wireSignalHdrOfV wireSignalHdrT wireSignalHdrV)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLWireRedAtomic
  fsPubRedAtomic lWireMacroBundle pubMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr
  compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec eqSaltExpr
  eqWireSignalHdrExpr fitPlainExpr lHeaderExpr lIdsExpr lPubOfExpr lPubOfExpr_eval
  opPtEncPk opPure optBytesEqExpr pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_sum_inl_len encode_sum_inr_len encode_unit_len
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB compMFOpB
  compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen
  exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
   asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (stepFuel_nil_of)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec fsNatFit60 fsQueryFit
  pubNatFit60 pubPairFit pubQueryFit sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessFsAnsCap
  sessFsQPred sessFsQPred_encode_le sessPhaseTimePub sessPhaseTimeSlot sessPubAnsCap
  sessPubAnsCap_pos sessPubQPred sessPubQPred_encode_le sessQueryMaxFs sessQueryMaxPub
  sessQueryMaxSlot sessQueryMaxWire sessSendMaxFs sessSendMaxPub sessSendMaxSlot sessSlotAnsCap
  sessSlotQPred sessSlotQPred_encode_le shortAnsNonemptyAt_sessAllPrimCap slotNatFit60 slotPairFit
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB inlR_renameM_comm queries_renameM_eq)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLWireRed_fsPreSmall
  dynFsPubRed_fsPreSmall fsLiftRest1_reSampR_small_and_ops fsPadSmallTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonOn_at
  fsPubPadClamp fsPubPadRawA shortAnsAt_fsPad_game_pad shortAnsAt_fsPad_prim
  shortAnsAt_to_fsWirePadA stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad wireOtccaQC_canonAt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsPubCCTight dynFsPubRed_clamp_and_canon dynFsPubRed_phases_closed dynFsSlot1_phases_closed
  fsPubActualXF fsPubActualXI fsPubActualXS fsPubTightDelta fsPubTightTD fsPubTightTS
  fsPubTight_bank_and_fits fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_fsaeadPubQC_XQ
  mul_1536_wtStageExtra_le_wireOtccaQC_XQ)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed instDynComp instDynExpr
  instDynRed liftC_elimDynComp_queries_eq noLIdsC prependIdsRed pureOpLiftFs ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLWireRed dynFsLWireRedExt
  dynFsLWireRedExt_inst_fs dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt_isLeft)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsPubRedR_ops dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff
  compFitsW_renameM_iff compNodes_inlR compQFit_inlR_iff compQFit_renameM_iff cost_inlR
  exactX_inlR_eq exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds
  maxLIdsE pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fsG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubXMax fsWireAnsCap fsaeadPubQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compileExpr_sumInl_okOn fsAdvSampCode
  fsAdvSampCode_R fsAdvSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsOpB0 lWireAd66)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (fsPubQL fsPubQLOfQ fsPubQL_adm
  fsPubQL_layEnc fsPubRTSer fsPubRTSer_bits_arm0 fsPubRTSer_bits_arm1 fsPubRTSer_bits_arm2
  fsPubRTSer_bits_arm3 slotQ_adm slotQ_layEnc slotRTSer slotRTSer_bits_inl slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn fsG_range_lawful
  gsuppFiniteAll_of_padA nativeWire_decodeOut slotG_range_lawful valFitsW_fsPubQLOfQ)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsPubG_sigma_split fsPubPadA fsWirePadA
  fsaeadPub_ans_layEnc padDomCodec padPairCodec redQueriesIn_liftRestRed_isLeft wireG_sigma_split
  wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (LWireOK bv256Eq_opX_le bytesEq32_opX_le
  bytesLit66_opX_le compCost_renameM_eq encode_ids_len encode_signalHeader_len encode_slotAd_pub_le
  fitPlain_opX_le fits_fsQ fits_of_le_pow32 fsCov_ptEnc_XQ_le fsEMF0_opX_le lWireQ lWireReach
  lWire_handle_cost lWire_init_cost lWire_finish_cost lWire_ioW_fits loopX_le_mul pbytesLit32_opX_le
  pkEq_opX_le pkOfPbytes_opX_le u32Eq_opX_le u32OfNat_opX_le u8Eq_opX_le u8Lit_opX_le
  valFitsW_bv256 valFitsW_bytes_fixed valFitsW_pk valFitsW_plain valFitsW_slotQenc valFitsW_u32
  valFitsW_u64 valFitsW_u8 valFitsW_wireSaltList wireQC_XQ_dec_le wireQC_XQ_enc_le)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_step_qFit_runtime)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pubRT_bits_ch pubRT_bits_cr pubRT_bits_cs
  pubRT_bits_tr pubRT_time_arm0 pubRT_time_arm1 pubRT_time_arm2 pubRT_time_arm3 pub_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK slotRTSer_time_le)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij slotAdOfV_slotAdV
  wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKey_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (dynLWireRed_genHT dynPubRed_genHT)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq liftE_renameM_eq)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire

/-! ## §1. Shared `ShortAnsNonemptyAt`, `NatFit60 → natFieldsFit`, & `renameM` / `inlR` Bridges -/

section SharedBridges

private theorem shortAnsNonemptyAt_sum_pub {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ)
      (ansBudgetSum bPrim (sessPubAnsCap ℓ q)) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hNE pq
    exact ⟨a, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)
      bPrim (sessPubAnsCap ℓ q) pq a).2 ha⟩
  · refine ⟨(default : (FsPubG Pt ℓ).Range gq),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)
        bPrim (sessPubAnsCap ℓ q) gq default).2 ?_⟩
    show (BitCodec.encode (⟨gq, default⟩ : Σ q', (FsPubG Pt ℓ).Range q')).length ≤
      (BitCodec.encode gq).length + sessPubAnsCap ℓ q gq
    rw [fsPubG_sigma_split gq default, List.length_append]
    have hpos := sessPubAnsCap_pos ℓ q gq
    have hlen : ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) gq).encode default).length = 1 := by
      rcases gq with ((((_ | _) | _) | _) | _) | _ <;> rfl
    omega

private theorem shortAnsNonemptyAt_sum_wire {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + WireG ℓ)
      (ansBudgetSum bPrim (wireAnsBudget ℓ)) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hNE pq
    exact ⟨a, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) (WireG ℓ)
      bPrim (wireAnsBudget ℓ) pq a).2 ha⟩
  · refine ⟨(default : (WireG ℓ).Range gq),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (WireG ℓ)
        bPrim (wireAnsBudget ℓ) gq default).2 ?_⟩
    show (BitCodec.encode (⟨gq, default⟩ : Σ q', (WireG ℓ).Range q')).length ≤
      (BitCodec.encode gq).length + wireAnsBudget ℓ gq
    rw [wireG_sigma_split gq default, List.length_append]
    have hpos : 1 ≤ wireAnsBudget ℓ gq := by
      dsimp only [wireAnsBudget]; omega
    have hlen : ((OracleRangeCodec.codec (G := WireG ℓ) gq).encode default).length = 1 := by
      rcases gq with _ | _ <;> rfl
    omega

private theorem natFieldsFit_fs_of_natFit60 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (t : (FsG Pt ℓ).Domain) (h : fsNatFit60 t) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t := by
  have h60 : 2 ^ 60 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 ^ 60 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  rcases t with (((((⟨h0, p, _⟩ | ⟨h0, ⟨p0, _⟩, ⟨p1, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h0, c⟩) | ⟨h0, c⟩)
  · dsimp only [fsNatFit60] at h
    dsimp only [natFieldsFit, fsaeadPubCodec, lpubV]
    exact ⟨⟨lt_trans h h60, by cases h0.2 <;> trivial⟩,
      ⟨trivial, trivial, trivial, by cases p.addrs <;> trivial⟩, trivial⟩
  · dsimp only [fsNatFit60] at h
    dsimp only [natFieldsFit, fsaeadPubCodec, lpubV]
    exact ⟨⟨lt_trans h h60, by cases h0.2 <;> trivial⟩,
      ⟨⟨trivial, trivial, trivial, by cases p0.addrs <;> trivial⟩, trivial⟩,
      ⟨⟨trivial, trivial, trivial, by cases p1.addrs <;> trivial⟩, trivial⟩⟩
  · trivial
  · trivial
  · dsimp only [fsNatFit60] at h
    dsimp only [natFieldsFit, fsaeadPubCodec, lctV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, by cases h0.2 <;> trivial⟩,
      lt_trans h.2 h60, ⟨trivial, trivial⟩, trivial⟩
  · dsimp only [fsNatFit60] at h
    dsimp only [natFieldsFit, fsaeadPubCodec, lctV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, by cases h0.2 <;> trivial⟩,
      lt_trans h.2 h60, ⟨trivial, trivial⟩, trivial⟩

private theorem natFieldsFit_slot_of_natFit60 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (t : (SlotG Pt ℓ).Domain) (h : slotNatFit60 t) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t := by
  have h60 : 2 ^ 60 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 ^ 60 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  rcases t with ⟨a, _⟩ | ⟨a, _⟩
  · dsimp only [slotNatFit60] at h
    dsimp only [natFieldsFit, slotOtccaCodec, slotAdV, ReductionDsl.fig8PubAdV, lpubV]
    exact ⟨⟨lt_trans h.1 h60, ⟨lt_trans h.2 h60, by cases a.2.1.2 <;> trivial⟩,
      trivial, trivial, trivial, by cases a.2.2.addrs <;> trivial⟩, trivial⟩
  · dsimp only [slotNatFit60] at h
    dsimp only [natFieldsFit, slotOtccaCodec, slotAdV, ReductionDsl.fig8PubAdV, lpubV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, ⟨lt_trans h.2 h60, by cases a.2.1.2 <;> trivial⟩,
      trivial, trivial, trivial, by cases a.2.2.addrs <;> trivial⟩,
      ⟨trivial, trivial⟩, trivial⟩

private theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) :
    (fun ⦃_⦄ v => liftRen (a := a) ξ₂ (liftRen ξ₁ v)) =
      liftRen (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  funext _ v; cases v <;> rfl

private theorem expr_renameM_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S} (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ e
  induction e generalizing Δ Ε <;>
    simp only [Expr.renameM, liftRen_comp, *]

private theorem comp_renameM_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S} (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (c : Comp O I Γ t),
      (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ c
  induction c generalizing Δ Ε <;>
    simp only [Comp.renameM, expr_renameM_renameM, liftRen_comp, *]

private theorem qFree_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (tbl : OpQTbl O T) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem liftE_of_qFree_local {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I : Iface S T₁) (Emb : TEmbed T₁ T₂) (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have ho : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    dsimp only [liftE, guardQ]
    simp only [ho, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  | _ =>
    dsimp only [liftE, guardQ]
    simp only [hq, ↓reduceIte]

private theorem queries_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T)
    (wQ : (Iface.addRest I r).Tag → ℕ) (wS : (Iface.addRest I r).smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (Comp.inlR I r c).queries wQ wS = c.queries (fun g => wQ (.inl g)) wS := by
  intro _ _ c
  induction c <;> simp only [Comp.inlR, Comp.queries, *]

private theorem queriesIn_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (U : (Iface.addRest I r).Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn U (Comp.inlR I r c) ↔ QueriesIn (fun g => U (.inl g)) c := by
  intro _ _ c
  induction c <;> simp only [Comp.inlR, QueriesIn, *]

private theorem noChalInLoops_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (U : (Iface.addRest I r).Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoChalInLoops U (Comp.inlR I r c) ↔ NoChalInLoops (fun g => U (.inl g)) c := by
  intro _ _ c
  induction c with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.inlR, NoChalInLoops]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.inlR, NoChalInLoops, ih1, ih2]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _
  | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
    dsimp only [Comp.inlR, NoChalInLoops, QueriesIn]
    exact queriesIn_inlR_iff I r U b

private theorem sessAllPrimCap_eq_local (ℓ : ℕ) (o : SessionPrim.SessOp) :
    Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o =
      sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> rfl
  · cases grpOp <;> rfl
  · cases spqrOp <;> rfl
  · rfl
  · rfl
  · cases curveOp <;> rfl
  · rfl

private theorem inOK_fsHB_of_slot_le {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {bs : List Bool} (hbs : bs.length ≤ sessQueryMaxSlot ℓ n) :
    InOK w (fsHB ℓ n) bs := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hfit := Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot_fits_headroom48
    hWin hℓ hW
  have hle : sessQueryMaxSlot ℓ n ≤
      1024 * w * (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot ℓ n +
        48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot]
    nlinarith
  have hpk : (packBits w bs).length = MainSecurity.wordsFor w bs.length :=
    Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw0 bs
  dsimp only [MainSecurity.wordsFor] at hpk
  rw [ite_eq_right (by omega : ¬ w = 0)] at hpk
  have hdiv : (bs.length + w - 1) / w ≤ (bs.length + 191) / 64 :=
    (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left hw64 (by decide))
  refine ⟨lt_of_le_of_lt (hbs.trans hle) hfit, ?_⟩
  dsimp only [fsHB, fsFB, sessQueryMaxSlot,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hbs ⊢
  omega

private theorem if_true_eq_local {α : Type} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private theorem noChalInLoops_of_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g = U₂ g)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} (hc : NoChalInLoops U₁ c) :
    NoChalInLoops U₂ c :=
  (funext h) ▸ hc

private theorem queriesIn_of_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g = U₂ g)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} (hc : QueriesIn U₁ c) :
    QueriesIn U₂ c :=
  (funext h) ▸ hc

private theorem queries_congr_wQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₁ w₂ : I.Tag → ℕ} (h : ∀ g, w₁ g = w₂ g)
    (wS : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries w₁ wS = c.queries w₂ wS := by
  rw [funext h]

private theorem compQFit_of_q_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (h : ∀ g x, Q₁ g x = Q₂ g x)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {ρ : Env Γ}
    (hc : compQFit A Q₁ c ρ) : compQFit A Q₂ c ρ :=
  (funext₂ h) ▸ hc

private theorem genCanonC_of_q_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (wireSpec I).Domain]
    [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (h : ∀ g x, Q₁ g x = Q₂ g x)
    {qBuf w enc A B code len req} {Γ : List (Ty S)} {t : Ty S} {X : Env Γ → ℕ} {c : Comp O I Γ t}
    (hc : GenCanonC P Q₁ qBuf w enc A B code len req X c) :
    GenCanonC P Q₂ qBuf w enc A B code len req X c :=
  (funext₂ h) ▸ hc

private theorem wireEval_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind (.ret e) k) ρ = wireEval k (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => wireEval k (.cons x ρ))

private theorem wireEval_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = (wireEval c ρ >>= fun x => wireEval k (.cons x ρ)) :=
  rfl

private theorem wireEval_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a : Ty S}
    (e : Expr O Γ a) (ρ : Env Γ) :
    wireEval (I := I) (.ret e) ρ = pure (e.eval ρ) :=
  rfl

private theorem exactX_bind_ret_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (he : exprExtra E e ρ = 0)
    (hk : exactX A E EC k (.cons (e.eval ρ) ρ) ≤ M) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M := by
  dsimp only [exactX, wireEval]
  rw [he, zero_add]
  refine csSup_le' ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_gsupp_pure hx with rfl
  exact hk

private theorem exactX_bind_ret_val_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (v : a.denote) (M : ℕ)
    (he : exprExtra E e ρ = 0) (hv : e.eval ρ = v)
    (hk : exactX A E EC k (.cons v ρ) ≤ M) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M := by
  dsimp only [exactX, wireEval]
  rw [he, zero_add, hv]
  refine csSup_le' ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_gsupp_pure hx with rfl
  exact hk

private theorem exactX_bind_ret_add_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (he : exprExtra E e ρ ≤ M₁)
    (hk : exactX A E EC k (.cons (e.eval ρ) ρ) ≤ M₂) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M₁ + M₂ := by
  dsimp only [exactX, wireEval]
  refine Nat.add_le_add he (csSup_le' ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_gsupp_pure hx with rfl
  exact hk

private theorem exactX_bind_ret_add_any_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (he : exprExtra E e ρ ≤ M₁)
    (hk : ∀ v : a.denote, exactX A E EC k (.cons v ρ) ≤ M₂) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M₁ + M₂ := by
  dsimp only [exactX, wireEval]
  refine Nat.add_le_add he (csSup_le' ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_gsupp_pure hx with rfl
  exact hk _

private theorem exactX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (hc : exactX A E EC c ρ ≤ M₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ M₂) :
    exactX A E EC (.bind c k) ρ ≤ M₁ + M₂ :=
  Nat.add_le_add hc (csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact hk x hx))

private theorem exactX_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a.opt) (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (he : exprExtra E e ρ = 0)
    (hn : e.eval ρ = none → exactX A E EC n ρ ≤ M)
    (hs : ∀ v, e.eval ρ = some v → exactX A E EC s (.cons v ρ) ≤ M) :
    exactX A E EC (.caseOpt e n s) ρ ≤ M := by
  dsimp only [exactX]
  rw [he, zero_add]
  cases h : e.eval ρ with
  | none => exact hn h
  | some v => exact hs v h

private theorem exactX_bind_ret_sfx_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (e : Expr O (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (hc : exactX A E EC c ρ ≤ M)
    (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX A E EC (.bind c (.ret e)) ρ ≤ M := by
  dsimp only [exactX]
  refine (Nat.add_le_add hc (csSup_le' ?_)).trans (Nat.add_zero M).le
  rintro _ ⟨x, _, rfl⟩
  exact (he x).le

private theorem of_mem_gsupp_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (x : a.denote) (v : b.denote)
    {P : Prop} (hx : e.eval ρ = x)
    (hk : v ∈ gsupp I A (wireEval k (.cons x ρ)) → P) :
    v ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ) → P :=
  fun hv => hk (hx ▸ (wireEval_bind_ret e k ρ ▸ hv))

private theorem of_mem_gsupp_bind_any {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (v : b.denote)
    {P : Prop} (hk : ∀ x, v ∈ gsupp I A (wireEval k (.cons x ρ)) → P) :
    v ∈ gsupp I A (wireEval (.bind c k) ρ) → P := by
  intro hv
  obtain ⟨x, _, hv'⟩ := mem_gsupp_bind (I := I) (A := A) hv
  exact hk x hv'

private theorem wireEval_ite_cases {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Γ : List (Ty S)} {a : Ty S}
    (b : Expr O Γ .bool) (c₁ c₂ : Comp O I Γ a) (ρ : Env Γ) (v : a.denote) {P : Prop}
    (ht : b.eval ρ = true → v ∈ gsupp I A (wireEval c₁ ρ) → P)
    (hf : b.eval ρ = false → v ∈ gsupp I A (wireEval c₂ ρ) → P) :
    v ∈ gsupp I A (wireEval (.ite b c₁ c₂) ρ) → P := by
  dsimp only [wireEval]
  cases hb : b.eval ρ
  · intro hv; exact hf hb (by simpa [hb] using hv)
  · intro hv; exact ht hb (by simpa [hb] using hv)

private theorem exactX_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a : Ty S}
    (b : Expr O Γ .bool) (c₁ c₂ : Comp O I Γ a) (ρ : Env Γ) (M : ℕ)
    (ht : b.eval ρ = true → exprExtra E b ρ + exactX A E EC c₁ ρ ≤ M)
    (hf : b.eval ρ = false → exprExtra E b ρ + exactX A E EC c₂ ρ ≤ M) :
    exactX A E EC (.ite b c₁ c₂) ρ ≤ M := by
  dsimp only [exactX]
  cases hb : b.eval ρ
  · simpa [hb] using hf hb
  · simpa [hb] using ht hb

private theorem elimDynRed_fsLiftRest1_eqs {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)}
    (C : Crypto) (encT : Pt → PublicKey)
    (f : SampFn I)
    (X₀ : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn .bool .bool) :
    let L := pureOpLiftFs ℓ Pt C encT
    let I_R := reSampI I f
    let R₀ := fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (elimDynRed L X₀))
    let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
    let restL := padRestL ℓ Pt W fsCov
    (R₀.init =
      Comp.bind (Γ := [dynInTy rIn]) (.ret (.fst (.var .zero)))
        (Comp.bind (.ret (.snd (.var (.succ .zero))))
          (Comp.bind
            ((Comp.inlR I_op restL
                (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                  (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
                  (elimDynComp L (reSampC f X₀.init)))).renameM ren2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))))) ∧
    (R₀.handle =
      Comp.bind (Γ := [X₀.σ.prod (IdsT ℓ Pt), Cd.Q]) (.ret (.snd (.var .zero)))
        (Comp.bind (.ret (.var (.succ (.succ .zero))))
          (Comp.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            (Comp.bind
              ((Comp.inlR I_op restL
                  (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                    (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
                    (elimDynComp L (reSampC f X₀.handle)))).renameM ren3)
              (.ret (.pair (.fst (.var .zero))
                (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))))))) ∧
    (R₀.finish =
      Comp.bind (Γ := [X₀.σ.prod (IdsT ℓ Pt), .bool]) (.ret (.snd (.var .zero)))
        (Comp.bind (.ret (.var (.succ (.succ .zero))))
          (Comp.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            ((Comp.inlR I_op restL
                (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                  (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
                  (elimDynComp L (reSampC f X₀.finish)))).renameM ren3)))) := by
  intro L I_R R₀ I_op restL
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v1, Expr.v2]
    dsimp only [reSampC, liftC, Comp.inlR]
    simp only [liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.init]
  · dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v2, Expr.v3]
    dsimp only [reSampC, liftC, Comp.inlR]
    simp only [liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.handle]
  · dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v2]
    dsimp only [reSampC, liftC, Comp.inlR]
    simp only [liftE, guardQ, qFree, ↓reduceIte, Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.finish]

end SharedBridges

/-! ## §2. Dynamic `pubRed` (`D.fs.pubRed`) Closer -/

section PubRedCloser

private theorem lPubOfExpr_renameM_local {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    Expr.renameM ξ (lPubOfExpr ℓ Pt C encT cV) = lPubOfExpr ℓ Pt C encT (Expr.renameM ξ cV) :=
  rfl

private theorem pubRed_tight_ser_and_post_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (a : Header Pt) (c : ℕ × LCt) (s : RL0.σ.denote),
      let t : (FsG Pt ℓ).Domain := .inr (a, c)
      sessFsQPred ℓ n_red t →
      compQFit A Q_dom RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ∧
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red t ∧
        BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t
            ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
            Σ q', (FsG Pt ℓ).Range q') =
          BitCodec.encode t ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  let _ := hℓ
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0 a c s t ⟨hqf, hNat60⟩
  change Bool at s
  have hDecSplit : ∀ (outBits : List Bool) (r₀ : (FsG Pt ℓ).Range t),
      outBits = (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode r₀ →
      BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits := by
    intro outBits r₀ hout
    rw [hout]
    have hd := @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
      (fsG_range_lawful hLaw t) (OracleRangeCodec.dflt (G := FsG Pt ℓ) t) r₀
    change BitCodec.encode (⟨_, (@nativeWire _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
      (OracleRangeCodec.dflt (G := FsG Pt ℓ) t)).decodeOut _⟩ : Σ q', (FsG Pt ℓ).Range q') = _
    rw [hd, fsG_sigma_split]
  have h1_get_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_get_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
      (x : v.denote) (ρ : Env Γ) (vr : Var Γ u),
      (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  have hwsc_lct : ∀ c' : ℕ × LCt,
      wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c').2 = c'.2 :=
    fun c' => congrArg Prod.snd (Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV c')
  have hlpub_all : ∀ (p : LibsignalMsgPublicPart),
      lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by
    rintro ⟨pn, pqmsg, salt, addrs⟩; simp [lpubOfV, lpubV]
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface,
    reSampI, hw0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy, fsaeadPubCodec, t]
  dsimp only [fsQueryFit, t] at hqf
  simp only [encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  have hc_split := encode_prod_len c
  dsimp only [liftC, reSampC, Comp.inlR,
    compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE,
    CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
    Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
  simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
    qFree, Bool.and_self, ↓reduceIte]
  dsimp only [liftE, guardQ, qFree]
  simp only [Bool.and_self, ↓reduceIte]
  dsimp only [Comp.inlR]
  simp only [compQFit, wireEval, lPubOfExpr_eval, Expr.eval, h1_get_s, h1_get_z, hwsc_lct]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · rcases s with _ | _ <;>
    · dsimp only [Option.map, cond, compQFit, wireEval]
      refine ⟨trivial, fun v hv => ?_⟩
      cases mem_gsupp_pure hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      first
      | (have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits
             (.inr (.inr (.inr (some (Sum.inl ())))))).length ≤ 3 := by
           rw [fsPubRTSer_bits_arm3]; exact Nat.le_of_ble_eq_true rfl
         have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w (some (Sum.inl ()))
         exact ⟨by dsimp only [fsPubTightTS] at hlen ht0 ⊢; omega,
           hlen.trans (by dsimp only [sessFsAnsCap]; omega),
           hDecSplit _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] (some (Sum.inl ())))⟩)
      | (have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits
             (.inr (.inr (.inr none)))).length ≤ 3 := by
           rw [fsPubRTSer_bits_arm3]; exact Nat.le_of_ble_eq_true rfl
         have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w none
         exact ⟨by dsimp only [fsPubTightTS] at hlen ht0 ⊢; omega,
           hlen.trans (by dsimp only [sessFsAnsCap]; omega),
           hDecSplit _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] none)⟩)
  · dsimp only [Option.map, Comp.inlR, compQFit, wireEval, Expr.eval, Env.get]
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := hlpub_all p
    have hlct : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c) = c :=
      Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV c
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inr ((a, p), c)) := by
      refine ⟨?_, hNat60, ?_, ?_⟩
      · dsimp only [pubQueryFit, sessQueryMaxPub, sessQueryMaxFs] at hqf ⊢
        simp only [encode_sum_inr_len,
          encode_prod_len (((a, p), c)), encode_prod_len (a, p)] at hqf ⊢
        omega
      · rw [encode_prod_len (a, p)]
        dsimp only [sessQueryMaxFs] at hqf ⊢; omega
      · omega
    refine ⟨?_, fun v hv => ?_⟩
    · refine ⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hy
      refine ⟨rfl, ?_⟩
      have htoQ : hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c) =
          .inr ((a, p), c) := by
        change (.inr
          (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (a, p)),
           ReductionDsl.lctOfV (lctV c)) : (FsPubG Pt ℓ).Domain) = _
        rw [Computational.Proofs.WordRAM.Session.FsWireSurj.fig8PubAdOfV_fig8PubAdV, hlct]
      show sessPubQPred (Pt := Pt) ℓ n_red
          (hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c)) ∧
        (BitCodec.encode (hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c))).length ≤
          sessQueryMaxPub ℓ n_red
      rw [htoQ]
      exact ⟨hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ij)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ij))) x1).length ≤
          fsPubAnsCap ℓ q .ij := (gsupp_query_inr_subset A _ _ hx').1
      let rV : (ReductionDsl.fsRrT (lpubT (ℓ := ℓ) (Pt := Pt) |>.prod PlainT)).opt.denote :=
        match x1 with
        | none => none
        | some x => some (match x with
          | .inl _ => .inl ()
          | .inr y => .inr (y.1, match y.2 with | none => none | some m => some (lpubV p, m)))
      have hv1_eq : v.1 = .inr (.inr (.inr rV)) := by
        have h := congrArg Prod.fst (mem_gsupp_pure hv')
        dsimp only [Expr.eval, Env.get, Option.elim, Sum.elim] at h
        rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> exact h
      have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rV)))).length ≤
          sessQueryMaxFs ℓ n_red + 9 * ℓ + 2 ^ 13 := by
        rw [fsPubRTSer_bits_arm3]
        rcases x1 with _ | (_ | ⟨st, _ | m⟩)
        · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
        · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
        · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
            (some (.inr (st, none)))] at hA1
          dsimp only [rV, fsaeadPubWireBij,
            ReductionDsl.fsRrDec,
            OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
          exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
        · change (true :: true :: (BitCodec.encode st ++
            (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++
              BitCodec.encode m)))).length ≤ _
          rw [hlpub]
          rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
            (some (.inr (st, some m)))] at hA1
          change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
            9 * ℓ + 2 ^ 12 at hA1
          simp only [List.length_cons, List.length_append] at hA1 ⊢
          dsimp only [sessQueryMaxFs] at hqf ⊢
          omega
      have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w rV
      rw [hv1_eq]
      refine ⟨by dsimp only [sessQueryMaxFs, fsPubTightTS] at hlen ht0 ⊢; omega,
        hlen.trans (by dsimp only [sessQueryMaxFs, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] rV)⟩

private theorem pubRed_tight_ser_and_post_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (a : Header Pt) (c : ℕ × LCt) (s : RL0.σ.denote),
      let t : (FsG Pt ℓ).Domain := .inl (.inr (a, c))
      sessFsQPred ℓ n_red t →
      compQFit A Q_dom RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ∧
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red t ∧
        BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t
            ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
            Σ q', (FsG Pt ℓ).Range q') =
          BitCodec.encode t ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  let _ := hℓ
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0 a c s t ⟨hqf, hNat60⟩
  change Bool at s
  have hDecSplit : ∀ (outBits : List Bool) (r₀ : (FsG Pt ℓ).Range t),
      outBits = (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode r₀ →
      BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits := by
    intro outBits r₀ hout
    rw [hout]
    have hd := @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
      (fsG_range_lawful hLaw t) (OracleRangeCodec.dflt (G := FsG Pt ℓ) t) r₀
    change BitCodec.encode (⟨_, (@nativeWire _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
      (OracleRangeCodec.dflt (G := FsG Pt ℓ) t)).decodeOut _⟩ : Σ q', (FsG Pt ℓ).Range q') = _
    rw [hd, fsG_sigma_split]
  have h1_get_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_get_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
      (x : v.denote) (ρ : Env Γ) (vr : Var Γ u),
      (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  have hwsc_lct : ∀ c' : ℕ × LCt,
      wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c').2 = c'.2 :=
    fun c' => congrArg Prod.snd (Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV c')
  have hlpub_all : ∀ (p : LibsignalMsgPublicPart),
      lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by
    rintro ⟨pn, pqmsg, salt, addrs⟩; simp [lpubOfV, lpubV]
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface,
    reSampI, hw0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy, fsaeadPubCodec, t]
  dsimp only [fsQueryFit, t] at hqf
  simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  have hc_split := encode_prod_len c
  dsimp only [liftC, reSampC, Comp.inlR,
    compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE,
    CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
    Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
  simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
    qFree, Bool.and_self, ↓reduceIte]
  dsimp only [liftE, guardQ, qFree]
  simp only [Bool.and_self, ↓reduceIte]
  dsimp only [Comp.inlR]
  simp only [compQFit, wireEval, lPubOfExpr_eval, Expr.eval, h1_get_s, h1_get_z, hwsc_lct]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · dsimp only [Option.map, compQFit, wireEval]
    refine ⟨trivial, fun v hv => ?_⟩
    cases mem_gsupp_pure hv
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr none)))).length = 1 := by
      rw [fsPubRTSer_bits_arm3, Option.map_none, encode_option_none_len]
    have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w none
    refine ⟨by dsimp only [fsPubTightTS] at hlen ht0 ⊢; omega,
      by dsimp only [sessFsAnsCap] at hlen ⊢; omega,
      hDecSplit _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] none)⟩
  · dsimp only [Option.map, Comp.inlR, compQFit, wireEval, Expr.eval, Env.get]
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := hlpub_all p
    have hlct : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c) = c :=
      Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV c
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inr ((a, p), c))) := by
      refine ⟨?_, hNat60, ?_, ?_⟩
      · dsimp only [pubQueryFit, sessQueryMaxPub, sessQueryMaxFs] at hqf ⊢
        simp only [encode_sum_inl_len, encode_sum_inr_len,
          encode_prod_len (((a, p), c)), encode_prod_len (a, p)] at hqf ⊢
        omega
      · rw [encode_prod_len (a, p)]
        dsimp only [sessQueryMaxFs] at hqf ⊢; omega
      · omega
    refine ⟨?_, fun v hv => ?_⟩
    · refine ⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hy
      refine ⟨rfl, ?_⟩
      have htoQ : hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c) =
          .inl (.inr ((a, p), c)) := by
        change (.inl (.inr
          (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (a, p)),
           ReductionDsl.lctOfV (lctV c))) : (FsPubG Pt ℓ).Domain) = _
        rw [Computational.Proofs.WordRAM.Session.FsWireSurj.fig8PubAdOfV_fig8PubAdV, hlct]
      show sessPubQPred (Pt := Pt) ℓ n_red
          (hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c)) ∧
        (BitCodec.encode (hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c))).length ≤
          sessQueryMaxPub ℓ n_red
      rw [htoQ]
      exact ⟨hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .dl)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .dl))) x1).length ≤
          fsPubAnsCap ℓ q .dl := (gsupp_query_inr_subset A _ _ hx').1
      let rV : (ReductionDsl.fsRrT (lpubT (ℓ := ℓ) (Pt := Pt) |>.prod PlainT)).opt.denote :=
        match x1 with
        | none => none
        | some x => some (match x with
          | .inl _ => .inl ()
          | .inr y => .inr (y.1, match y.2 with | none => none | some m => some (lpubV p, m)))
      have hv1_eq : v.1 = .inr (.inr (.inr rV)) := by
        have h := congrArg Prod.fst (mem_gsupp_pure hv')
        dsimp only [Expr.eval, Env.get, Option.elim, Sum.elim] at h
        rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> exact h
      have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rV)))).length ≤
          sessQueryMaxFs ℓ n_red + 9 * ℓ + 2 ^ 13 := by
        rw [fsPubRTSer_bits_arm3]
        rcases x1 with _ | (_ | ⟨st, _ | m⟩)
        · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
        · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
        · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
            (some (.inr (st, none)))] at hA1
          dsimp only [rV, fsaeadPubWireBij,
            ReductionDsl.fsRrDec,
            OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
          exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
        · change (true :: true :: (BitCodec.encode st ++
            (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++
              BitCodec.encode m)))).length ≤ _
          rw [hlpub]
          rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
            (some (.inr (st, some m)))] at hA1
          change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
            9 * ℓ + 2 ^ 12 at hA1
          simp only [List.length_cons, List.length_append] at hA1 ⊢
          dsimp only [sessQueryMaxFs] at hqf ⊢
          omega
      have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w rV
      rw [hv1_eq]
      refine ⟨by dsimp only [sessQueryMaxFs, fsPubTightTS] at hlen ht0 ⊢; omega,
        hlen.trans (by dsimp only [sessQueryMaxFs, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] rV)⟩

private theorem pubRed_tight_ser_and_post {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote),
      sessFsQPred ℓ n_red t →
      compQFit A Q_dom RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ∧
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red t ∧
        BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t
            ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
            Σ q', (FsG Pt ℓ).Range q') =
          BitCodec.encode t ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  let _ := hℓ
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0 t s hQt
  rcases t with (t | ⟨a, c⟩) | ⟨a, c⟩
  swap
  · exact pubRed_tight_ser_and_post_dl (n_red := n_red) (q := q) hWin hLaw hℓ C encT a c s hQt
  swap
  · exact pubRed_tight_ser_and_post_ij (n_red := n_red) (q := q) hWin hLaw hℓ C encT a c s hQt
  obtain ⟨hqf, hNat60⟩ := hQt
  change Bool at s
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface,
    reSampI, hw0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy, fsaeadPubCodec]
  have hDecSplit : ∀ (outBits : List Bool) (r₀ : (FsG Pt ℓ).Range (.inl (.inl t))),
      outBits = (OracleRangeCodec.codec (G := FsG Pt ℓ) (.inl (.inl t))).encode r₀ →
      BitCodec.encode (⟨.inl (.inl t), (gameOf (FsG Pt ℓ)).decR (.inl (.inl t)) outBits⟩ :
          Σ q', (FsG Pt ℓ).Range q') =
        BitCodec.encode (.inl (.inl t) : (FsG Pt ℓ).Domain) ++ outBits := by
    intro outBits r₀ hout
    rcases t with (((t0 | t0) | t0) | t0) <;>
      (rw [hout]
       have hd := @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := FsG Pt ℓ) _)
         (fsG_range_lawful hLaw _) (OracleRangeCodec.dflt (G := FsG Pt ℓ) _) r₀
       change BitCodec.encode (⟨_, (@nativeWire _ (OracleRangeCodec.codec (G := FsG Pt ℓ) _)
         (OracleRangeCodec.dflt (G := FsG Pt ℓ) _)).decodeOut _⟩ : Σ q', (FsG Pt ℓ).Range q') = _
       rw [hd, fsG_sigma_split])
  have h1_get_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_get_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
      (x : v.denote) (ρ : Env Γ) (vr : Var Γ u),
      (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  rcases t with (((⟨h, p, msg⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩)
  · -- `.tr`
    have hPred : sessPubQPred ℓ n_red
        (.inl (.inl (.inl (.inl (.inl ((h, p), msg)))))) := by
      refine ⟨?_, hNat60, trivial⟩
      dsimp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub] at hqf ⊢
      simp only [encode_sum_inl_len, encode_prod_len] at hqf ⊢
      omega
    dsimp only [liftC, liftE, guardQ, reSampC, Comp.inlR,
      compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE,
      CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
      Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
    simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
      qFree, Bool.and_self, ↓reduceIte, Comp.inlR,
      Expr.eval, wireEval, h1_get_s, h1_get_z]
    dsimp only [compQFit, wireEval, Expr.eval, Env.get]
    refine ⟨⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    · cases mem_gsupp_pure hy
      refine ⟨rfl, ?_⟩
      have htoQ : hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg) =
          .inl (.inl (.inl (.inl (.inl ((h, p), msg))))) := by
        change (.inl (.inl (.inl (.inl (.inl
          (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (h, p)), msg))))) :
          (FsPubG Pt ℓ).Domain) = _
        rw [Computational.Proofs.WordRAM.Session.FsWireSurj.fig8PubAdOfV_fig8PubAdV]
      show sessPubQPred ℓ n_red
          (hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg)) ∧
        (BitCodec.encode (hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg))).length ≤
          sessQueryMaxPub ℓ n_red
      rw [htoQ]
      exact ⟨hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rcases mem_gsupp_pure hv' with rfl
      dsimp only
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .tr))) x).length ≤
          fsPubAnsCap ℓ q .tr := (gsupp_query_inr_subset A _ _ hx').1
      have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
      have hbits := (pubRT_bits_tr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
      refine ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
        hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm0 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.ch`
    have hPred : sessPubQPred ℓ n_red
        (.inl (.inl (.inl (.inl (.inr ((h, p0), m0, m1)))))) := by
      refine ⟨?_, hNat60, trivial⟩
      dsimp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub] at hqf ⊢
      simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hqf ⊢
      omega
    dsimp only [liftC, liftE, guardQ, reSampC, Comp.inlR,
      compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE,
      CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
      Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
    simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
      qFree, Bool.and_self, ↓reduceIte, Comp.inlR,
      Expr.eval, wireEval, h1_get_s, h1_get_z]
    dsimp only [compQFit, wireEval, Expr.eval, Env.get]
    refine ⟨⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    · cases mem_gsupp_pure hy
      refine ⟨rfl, ?_⟩
      have htoQ : hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1)) =
          .inl (.inl (.inl (.inl (.inr ((h, p0), (m0, m1)))))) := by
        change (.inl (.inl (.inl (.inl (.inr
          (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (h, p0)), (m0, m1)))))) :
          (FsPubG Pt ℓ).Domain) = _
        rw [Computational.Proofs.WordRAM.Session.FsWireSurj.fig8PubAdOfV_fig8PubAdV]
      show sessPubQPred ℓ n_red
          (hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1))) ∧
        (BitCodec.encode (hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1)))).length ≤
          sessQueryMaxPub ℓ n_red
      rw [htoQ]
      exact ⟨hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rcases mem_gsupp_pure hv' with rfl
      dsimp only
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ch))) x).length ≤
          fsPubAnsCap ℓ q .ch := (gsupp_query_inr_subset A _ _ hx').1
      have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
      have hbits := (pubRT_bits_ch (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
      refine ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
        hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm0 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.cs`
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inl (.inl (.inr ())))) := by
      refine ⟨?_, trivial, trivial⟩
      simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len,
        encode_unit_len]
      omega
    dsimp only [liftC, liftE, guardQ, reSampC, Comp.inlR,
      compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE,
      CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
      Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
    simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
      qFree, Bool.and_self, ↓reduceIte, Comp.inlR,
      Expr.eval, wireEval, h1_get_s, h1_get_z]
    dsimp only [compQFit, wireEval, Expr.eval, Env.get]
    refine ⟨⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    · cases mem_gsupp_pure hy
      exact ⟨rfl, hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rcases mem_gsupp_pure hv' with rfl
      dsimp only
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cs))) x).length ≤
          fsPubAnsCap ℓ q .cs := (gsupp_query_inr_subset A _ _ hx').1
      have ht0 := pubRT_time_arm1 (ℓ := ℓ) (Pt := Pt) w x
      have hbits := (pubRT_bits_cs (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
      refine ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
        hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm1 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.cr`
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inl (.inr ()))) := by
      refine ⟨?_, trivial, trivial⟩
      simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len,
        encode_unit_len]
      omega
    dsimp only [liftC, liftE, guardQ, reSampC, Comp.inlR,
      compilePureExpr, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE,
      CryptoGames.FSAEAD.Costed.pubCodec, CryptoGames.FSAEAD.Costed.fsaeadIface,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
      Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
    simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
      qFree, Bool.and_self, ↓reduceIte, Comp.inlR,
      Expr.eval, wireEval, h1_get_s, h1_get_z]
    dsimp only [compQFit, wireEval, Expr.eval, Env.get]
    refine ⟨⟨⟨trivial, fun y hy => ?_⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    · cases mem_gsupp_pure hy
      exact ⟨rfl, hPred, sessPubQPred_encode_le hPred⟩
    · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rcases mem_gsupp_pure hv' with rfl
      dsimp only
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
      have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cr))) x).length ≤
          fsPubAnsCap ℓ q .cr := (gsupp_query_inr_subset A _ _ hx').1
      have ht0 := pubRT_time_arm2 (ℓ := ℓ) (Pt := Pt) w x
      have hbits := (pubRT_bits_cr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
      refine ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
        hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; omega),
        hDecSplit _ _ (fsPubRTSer_bits_arm2 (ℓ := ℓ) (Pt := Pt) w [] x)⟩

private theorem pubRed_noChalInLoops_and_noPrim {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let R := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
    let U_prim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => True | _ => False
    let U_noPrim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
    let wPrim : I_pub.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
    let wGame : I_pub.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
    (NoChalInLoops U_prim R.init ∧ NoChalInLoops U_prim R.handle ∧ NoChalInLoops U_prim R.finish) ∧
    (QueriesIn U_noPrim R.init ∧ QueriesIn U_noPrim R.handle ∧ QueriesIn U_noPrim R.finish) ∧
    (R.init.queries wPrim (fun _ => 0) = 0 ∧
      R.handle.queries wPrim (fun _ => 0) = 0 ∧
      R.finish.queries wPrim (fun _ => 0) = 0) ∧
    (R.init.queries wGame (fun _ => 0) = 0 ∧
      R.handle.queries wGame (fun _ => 0) ≤ 1 ∧
      R.finish.queries wGame (fun _ => 0) = 0) := by
  intro I_pub R U_prim U_noPrim wPrim wGame
  let R_p := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))
  have hR_eq : R = R_p := by
    have hDyn : dynFsPubRed (Pt := Pt) ℓ C encT =
        prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) :=
      congrArg prependIdsRed (if_true_eq_local hℓ _ _)
    dsimp only [R, R_p]; rw [hDyn]
  rw [hR_eq]
  have hInitEq : R_p.init =
      Comp.bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false))) := rfl
  have hFinEq : R_p.finish = Comp.ret (.var (.succ .zero)) := rfl
  let I_op_pub := withOpQ (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0))
  let restL_pub := padRestL ℓ Pt (FsPubG Pt ℓ) fsCov
  let cHdl_pub := liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0))
    (reSampC (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT).handle)
  have hHdlEq : R_p.handle = Comp.inlR I_op_pub restL_pub cHdl_pub := rfl
  have hI_no : NoChalInLoops U_prim R_p.init := by
    rw [hInitEq]; dsimp only [NoChalInLoops]; exact ⟨trivial, trivial⟩
  have hF_no : NoChalInLoops U_prim R_p.finish := by rw [hFinEq]; trivial
  have hI_qin : QueriesIn U_noPrim R_p.init := by
    rw [hInitEq]; dsimp only [QueriesIn]; exact ⟨trivial, trivial⟩
  have hF_qin : QueriesIn U_noPrim R_p.finish := by rw [hFinEq]; trivial
  have hI_qp : R_p.init.queries wPrim (fun _ => 0) = 0 := by rw [hInitEq]; rfl
  have hF_qp : R_p.finish.queries wPrim (fun _ => 0) = 0 := by rw [hFinEq]; rfl
  have hI_qg : R_p.init.queries wGame (fun _ => 0) = 0 := by rw [hInitEq]; rfl
  have hF_qg : R_p.finish.queries wGame (fun _ => 0) = 0 := by rw [hFinEq]; rfl
  rw [hHdlEq]
  let U_prim0 : I_op_pub.Tag → Prop := fun g => match g with | .inl _ => True | _ => False
  let U_noPrim0 : I_op_pub.Tag → Prop := fun g => match g with | .inl _ => False | _ => True
  let wPrim0 : I_op_pub.Tag → ℕ := fun g => match g with | .inl _ => 1 | _ => 0
  let wGame0 : I_op_pub.Tag → ℕ := fun g => match g with | .inr (.inr _) => 1 | _ => 0
  have hBase0 : NoChalInLoops U_prim0 cHdl_pub ∧ QueriesIn U_noPrim0 cHdl_pub ∧
      cHdl_pub.queries wPrim0 (fun _ => 0) = 0 ∧
      cHdl_pub.queries wGame0 (fun _ => 0) ≤ 1 := by
    dsimp only [I_op_pub, withOpQ, cHdl_pub, fsPubRedAtomic, compilePureRed,
      CryptoGames.FSAEAD.Costed.pubRedProg,
      CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
      CryptoGames.FSAEAD.Costed.withPubE,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.pubBaseTy,
      CryptoGames.FSAEAD.Costed.pubCodec,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
      ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local, Comp.renameM, Expr.renameM,
      reSampC, liftC, liftE, guardQ, fsTblAdv, fsTbl]
    simp only [Computational.Proofs.WordRAM.Session.FsSimPubXStep.qFree_lPubOfExpr,
      qFree, Bool.and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [NoChalInLoops]
      repeat' first | exact True.intro | refine ⟨?_, ?_⟩
    · dsimp only [QueriesIn, U_noPrim0]
      repeat' first | exact True.intro | refine ⟨?_, ?_⟩
    · simp only [Comp.queries, wPrim0]; omega
    · simp only [Comp.queries, wGame0]; omega
  refine ⟨⟨hI_no, ?_, hF_no⟩, ⟨hI_qin, ?_, hF_qin⟩, ⟨hI_qp, ?_, hF_qp⟩, ⟨hI_qg, ?_, hF_qg⟩⟩
  · exact (noChalInLoops_inlR_iff I_op_pub restL_pub U_prim cHdl_pub).2
      (noChalInLoops_of_eq (by rintro (_ | _ | _) <;> rfl) hBase0.1)
  · exact (queriesIn_inlR_iff I_op_pub restL_pub U_noPrim cHdl_pub).2
      (queriesIn_of_eq (by rintro (_ | _ | _) <;> rfl) hBase0.2.1)
  · exact (queries_inlR_eq I_op_pub restL_pub wPrim (fun _ => 0) cHdl_pub).trans
      ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_pub).trans hBase0.2.2.1)
  · exact le_of_eq_of_le
      ((queries_inlR_eq I_op_pub restL_pub wGame (fun _ => 0) cHdl_pub).trans
        (queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_pub))
      hBase0.2.2.2

private theorem pubRed_phaseTime_sum_le {ℓ n_red qep q cI cS cF : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hcI : cI ≤ 40 * ℓ + 2 ^ 18)
    (hcS : cS ≤ 40 * ℓ + 2 ^ 18) (hcF : cF ≤ 40 * ℓ + 2 ^ 18) :
    let tI := (1 + (fsPubTightTD ℓ n_red + 5)) + (35 * cI + fsPubActualXI) +
      (7 + (2 + fsPubTightTS ℓ n_red q)) + 1
    let tS := (fsPubTightTD ℓ n_red + 5) + (35 * cS + fsPubActualXS ℓ n_red q) +
      (7 + (2 + fsPubTightTS ℓ n_red q)) + 1
    let tF := (fsPubTightTD ℓ n_red + 5) + (35 * cF + fsPubActualXF) +
      (3 + (2 + fsPubTightTS ℓ n_red q)) + 1
    tI + fsQ q * tS + tF ≤
      sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
  intro tI tS tF
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have htI_le : tI ≤ 340 * (n_red + 1) + 2 ^ 20 * ℓ + 2 ^ 35 * (q + 3) + 2 ^ 34 := by
    dsimp only [tI, fsPubTightTD, fsPubActualXI, fsPubTightTS]; omega
  have htF_le : tF ≤ 340 * (n_red + 1) + 2 ^ 20 * ℓ + 2 ^ 35 * (q + 3) + 2 ^ 34 := by
    dsimp only [tF, fsPubTightTD, fsPubActualXF, fsPubTightTS]; omega
  have htS_le : tS ≤ 820 * (n_red + 1) + 2 ^ 21 * (ℓ + 1) + 2 ^ 38 * (q + 3) := by
    dsimp only [tS, fsPubTightTD, fsPubActualXS, fsPubXMax, fsPubTightTS]; omega
  have hmul : fsQ q * tS ≤
      fsQ q * (820 * (n_red + 1)) + fsQ q * (2 ^ 21 * (ℓ + 1)) + fsQ q * (2 ^ 38 * (q + 3)) := by
    have h1 := Nat.mul_le_mul_left (fsQ q) htS_le
    nlinarith
  have hmul_q : fsQ q * (2 ^ 38 * (q + 3)) ≤ 2 ^ 38 * (q + 3) ^ 2 := by nlinarith
  have hmul_l : fsQ q * (2 ^ 21 * (ℓ + 1)) ≤ 2 ^ 21 * (q + 2) * (ℓ + 1) := by nlinarith
  dsimp only [sessPhaseTimePub]
  norm_num at htI_le htF_le hmul hmul_q hmul_l ⊢
  nlinarith

private theorem pubRed_dyn_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let sc := fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0
    let qc := fsaeadPubQC ℓ Pt C encT w hw0 n_red q
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
    let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ)
        (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
    let C_max := 40 * ℓ + 2 ^ 18
    let Q_domPub : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let PostStep : (FsG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessFsAnsCap ℓ q n_red t ∧
      BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits
    (R.init.cost ≤ C_max ∧ R.handle.cost ≤ C_max ∧ R.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish)) ∧
    (∀ xIn, exactX A E EC R.init (.cons xIn .nil) ≤ fsPubActualXI) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k t s, k < fsQ q → sessFsQPred ℓ n_red t →
      exactX A E EC R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤
        fsPubActualXS ℓ n_red q) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k s b, k ≤ fsQ q →
      exactX A E EC R.finish (.cons s (.cons b .nil)) ≤ fsPubActualXF) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k t s, k < fsQ q → sessFsQPred ℓ n_red t →
      ∀ v ∈ gsupp I_pub A (wireEval R.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        PostStep t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)) ∧
    (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
      compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil)) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k t s, k < fsQ q → sessFsQPred ℓ n_red t →
      compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k s b, k ≤ fsQ q →
      compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil))) ∧
    (∀ xIn, compQFit A Q_domPub R.init (.cons xIn .nil)) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k t s, k < fsQ q → sessFsQPred ℓ n_red t →
      compQFit A Q_domPub R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) k s b, k ≤ fsQ q →
      compQFit A Q_domPub R.finish (.cons s (.cons b .nil))) := by
  intro hw0 hI I_R _ _ I_pub A E sc qc EC R C_max Q_domPub PostStep
  have hw64 : 64 ≤ w := hWin.1
  let R_p : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ)
      (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
    (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  have hX_pub : dynFsPubRed (Pt := Pt) ℓ C encT =
      prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) :=
    congrArg prependIdsRed (if_true_eq_local hℓ _ _)
  have hR_eq : R = R_p := by dsimp only [R, R_p]; rw [hX_pub]
  have hInitRp : R_p.init =
      Comp.bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false))) := rfl
  have hHdlRp : R_p.handle = RL0.handle := rfl
  have hFinRp : R_p.finish = RL0.finish := rfl
  have hPubRt := pub_step_runtime hWin hLaw hPtF C defaultIdKey defaultIdKey encT hℓ hq32 hW
  dsimp only [fsCompileCodeInst] at hPubRt
  have hRtTight := pubRed_tight_ser_and_post (n_red := n_red) (q := q) hWin hLaw hℓ C encT
  have hReqI : compReq E EC R.init ≤ 4000 := by
    rw [hR_eq, hInitRp]; exact Nat.le_of_ble_eq_true rfl
  have hReqS : compReq E EC R.handle ≤ 4000 := by
    rw [hR_eq, hHdlRp]; exact hPubRt.2.2.2.2.2.2.1.2.1
  have hReqF : compReq E EC R.finish ≤ 4000 := by
    rw [hR_eq, hFinRp]; exact hPubRt.2.2.2.2.2.2.1.2.2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR_eq, hInitRp]
    exact (Nat.le_of_ble_eq_true rfl : _ ≤ 10).trans (by dsimp only [C_max]; omega)
  · rw [hR_eq, hHdlRp]
    exact hPubRt.2.2.2.2.2.2.2.1.2.1.trans (by dsimp only [C_max]; omega)
  · rw [hR_eq, hFinRp]
    exact hPubRt.2.2.2.2.2.2.2.1.2.2.trans (by dsimp only [C_max]; omega)
  · exact ⟨by decide, by dsimp only [fsFB, fsHB]; omega, by dsimp only [fsHB, fsDst]; omega⟩
  · exact ⟨by decide, by dsimp only [fsFB, fsHB]; omega, by dsimp only [fsHB, fsDst]; omega⟩
  · exact ⟨by decide, by dsimp only [fsFB, fsHB]; omega, by dsimp only [fsHB, fsDst]; omega⟩
  · intro xIn; rw [hR_eq, hInitRp]; dsimp only [exactX]
    have h0 : ∀ {s : Set ℕ}, (∀ y ∈ s, y ≤ 0) → sSup s ≤ 0 := fun h => csSup_le' h
    refine (Nat.add_le_add_left (h0 ?_) 0).trans (Nat.zero_le _)
    rintro _ ⟨_, _, rfl⟩; exact le_rfl
  · intro _ _ t s _ ⟨hqf, hNat60⟩; revert s; rw [hR_eq]; intro s; rw [hHdlRp]
    exact hPubRt.2.1 t s ⟨hqf, natFieldsFit_fs_of_natFit60 hw64 t hNat60⟩
  · intro _ _ s b _; revert s; rw [hR_eq]; intro s
    have hFin0 : R_p.finish = .ret (.var (.succ .zero)) := rfl
    rw [hFin0]; exact Nat.zero_le _
  · intro _ _ t s _ hQt v hv; revert s v hv; rw [hR_eq]; intro s v hv; rw [hHdlRp] at hv
    obtain ⟨ht_ser, hlen_ser, hdec_ser⟩ := (hRtTight t s hQt).2 v hv
    exact ⟨ht_ser, hlen_ser, hdec_ser⟩
  · intro _ _; rw [hR_eq, hInitRp]
    exact ⟨trivial, fun x hx => by cases mem_gsupp_pure hx; exact ⟨trivial, trivial, trivial⟩⟩
  · intro _ _ t s _ ⟨hqf, hNat60⟩; revert s; rw [hR_eq]; intro s; rw [hHdlRp]
    exact hPubRt.2.2.2.2.1 t s ⟨hqf, natFieldsFit_fs_of_natFit60 hw64 t hNat60⟩
  · intro _ _ s b _; revert s; rw [hR_eq]; intro s; rw [hFinRp]
    exact hPubRt.2.2.2.2.2.1 s b
  · intro _; rw [hR_eq, hInitRp]; exact ⟨trivial, fun _ _ => trivial⟩
  · intro _ _ t s _ hQt; revert s; rw [hR_eq]; intro s; rw [hHdlRp]
    exact compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hRtTight t s hQt).1
  · intro _ _ s b _; revert s; rw [hR_eq]; intro s
    have hFin0 : R_p.finish = .ret (.var (.succ .zero)) := rfl
    rw [hFin0]; trivial

/-- **Unconditional `bPrim`-parametric `SessAdv1Spec` for `(dynFsCompiledReds …).pubRed`**
(`0` `Fits w (qep + 1)` binders), matching `SessionRedsPhaseSpecs.pubRed` verbatim. -/
theorem dynFsCompiledReds_pubRed_sessAdv1Spec_bPrim {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have h2w192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  let C_max := 40 * ℓ + 2 ^ 18
  have hC_max : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by dsimp only [C_max]; omega
  let B := Hmax (fsHB ℓ n_red) (fsPubTightDelta ℓ n_red q C_max) (fsQ q) + fsPubTightTS ℓ n_red q
  obtain ⟨hBFits, hBBank⟩ := fsPubTight_bank_and_fits hWin hℓ hW hC_max
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hcapPub := fits_fsPubAnsCap (q := q) hWin hℓ hq32
  have hHB_le_B : fsHB ℓ n_red ≤ B := by
    dsimp only [B, Hmax]; omega
  have hFB_le_HB : fsFB ℓ n_red ≤ fsHB ℓ n_red := by dsimp only [fsFB, fsHB]; omega
  have hStatic := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hW hPtLe).1
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let B_surj := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let e := WireIso.ofSurj B_surj
  let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let sc := fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0
  let qc := fsaeadPubQC ℓ Pt C encT w hw0 n_red q
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
  let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ)
      (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hFinA : GsuppFiniteAll I_pub A :=
    gsuppFiniteAll_of_padA hLaw (fun _ _ _ h => h)
      (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩)
      (fun _ _ _ h => h)
  let XI := exactX A E EC R.init
  let XS := exactX A E EC R.handle
  let XF := exactX A E EC R.finish
  have hXI : CompXB A E EC R.init XI := compXB_exactX A E EC hFinA R.init
  have hXS : CompXB A E EC R.handle XS := compXB_exactX A E EC hFinA R.handle
  have hXF : CompXB A E EC R.finish XF := compXB_exactX A E EC hFinA R.finish
  let ReachPub : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop :=
    fun _ _ _ => True
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, hXI_le, hXS_le0, hXF_le0, hRtime0,
      hFitsI, hFitsS0, hFitsF0, hQOutI, hQOutS0, hQOutF0⟩ :=
    pubRed_dyn_runtime_bundle (Pt := Pt) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hansOut : ∀ g₀ x₀, sessPubAnsCap ℓ q (hI.toQ g₀ x₀) ≤ fsPubAnsCap ℓ q g₀ := by
    intro g₀ _; cases g₀ <;> exact le_rfl
  let P_sa := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim (sessPubAnsCap ℓ q) ∘ e.toQ)
  have hbPrim0 : ∀ pq : (sessPrimSpec ℓ Pt).Domain,
      bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm ▸ hbPrim pq
  have hGenHT := dynPubRed_genHT (n := n_red) (q := q) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapPub P_sa
    (fun o x r hr => shortAnsAt_fsPad_prim fsPubG_sigma_split hI hbPrim0 o x r hr)
    (fun g₀ x r hr => shortAnsAt_fsPad_game_pad fsPubG_sigma_split hI g₀ (fsPubAnsCap ℓ q g₀)
      x r (hansOut g₀ x) hr)
  have hO := dynFsPubRedR_ops (Pt := Pt) (ℓ := ℓ) C encT hw0
  have hQLeft_all := redQueriesIn_liftRestRed_isLeft
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
    (noStbl I_R) (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hQLeft : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.init ∧
      QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.handle ∧
      QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.finish :=
    ⟨hQLeft_all.init, hQLeft_all.handle, hQLeft_all.finish⟩
  have hQSmall_all := (fsLiftRest1_reSampR_small_and_ops
    (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT) (dynFsPubRed_fsPreSmall C encT)).1
  have hQSmall : QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.init ∧
      QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.handle ∧
      QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.finish :=
    ⟨hQSmall_all.init, hQSmall_all.handle, hQSmall_all.finish⟩
  obtain ⟨hNoChal, hNoPrim, hQPrim0, hQGame1⟩ :=
    pubRed_noChalInLoops_and_noPrim (Pt := Pt) hℓ hw0 C encT
  have hExprPub := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (hex : ExprOps fsOpB ex) =>
    (compileExpr_fsEMF97_okT (M := RAMMacros.none) hw64 (by decide : 28 ≤ 35)
      (by omega) ex hex).toGenOK
  obtain ⟨hClampI, hCanI⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub
    E hExprPub bPrim (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red)
    hXI hO.1 hQLeft.1 (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.1)
  obtain ⟨hClampS, hCanS⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub
    E hExprPub bPrim (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red)
    hXS hO.2.1 hQLeft.2.1 (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.2.1)
  obtain ⟨hClampF, hCanF⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub
    E hExprPub bPrim (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red)
    hXF hO.2.2 hQLeft.2.2 (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.2.2)
  have hQok : ∀ t, sessFsQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) ∧
      66 * (BitCodec.encode t).length + w + 4220 ≤ fsPubTightTD ℓ n_red := by
    intro t ht
    have hlen := sessFsQPred_encode_le ht
    have hNat := natFieldsFit_fs_of_natFit60 hw64 t ht.2
    refine ⟨inOK_fsHB_of_slot_le hWin hℓ hW
        (hlen.trans (by dsimp only [sessQueryMaxFs, sessQueryMaxSlot]; omega)),
      ?_, by dsimp only [sessQueryMaxFs, fsPubTightTD] at hlen ⊢; omega⟩
    exact valFitsW_fsPubQLOfQ hWin hℓ hW t ht.1 hNat
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨0, 1, 512, 0⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let PostStep : (FsG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessFsAnsCap ℓ q n_red t ∧
    BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits
  obtain ⟨⟨hrEq, hTK, htI, htS, htF⟩, Inv, hPhases0⟩ :=
    dynFsPubRed_phases_closed hWin hLaw hPtF C encT le_rfl hBFits hBBank hcapPub
      E sc qc R bPrim (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red) PostStep
      (shortAnsNonemptyAt_sum_pub hNE) hbPrim0 hansOut
      (mul_1536_wtStageExtra_le_fsaeadPubQC_XQ C encT hw64 hw0 hbPrim0)
      hQSmall hQLeft hcI hcS hcF hLI hLS hLF
      (Reach := ReachPub) (Q_ok := sessFsQPred ℓ n_red) hQok
      XI hXI hXI_le XS hXS (fun xIn k t s hk hQt _ => hXS_le0 xIn k t s hk hQt)
      XF hXF (fun xIn k s b hk _ => hXF_le0 xIn k s b hk)
      (hGenHT.init hXI) (hGenHT.handle hXS) (hGenHT.finish hXF)
      hClampI hClampS hClampF hCanI hCanS hCanF
      (fun xIn k t s hk hQt _ v hv =>
        let h := hRtime0 xIn k t s hk hQt v hv
        ⟨h.1, h.2, trivial⟩)
      (fun _ _ _ => trivial)
      hFitsI (fun xIn k t s hk hQt _ => hFitsS0 xIn k t s hk hQt)
      (fun xIn k s b hk _ => hFitsF0 xIn k s b hk)
      (fun xIn => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutI xIn))
      (fun xIn k t s hk hQt _ =>
        compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutS0 xIn k t s hk hQt))
      (fun xIn k s b hk _ =>
        compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutF0 xIn k s b hk))
      Q_init Q_step Q_fin
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.1),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQPrim0.1)
          (Nat.zero_le _),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQGame1.1)
          (Nat.zero_le _)⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.2.1),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle).trans hQPrim0.2.1)
          (Nat.zero_le _),
        le_of_eq_of_le
          (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle)
          hQGame1.2.1⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.2.2),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQPrim0.2.2)
          (Nat.zero_le _),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQGame1.2.2)
          (Nat.zero_le _)⟩
  have hTpub_eq : Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsPubCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q)) =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed := rfl
  have hPubInitP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsPubCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q))).initP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.initP := rfl
  have hPubHdlP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsPubCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q))).handleP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.handleP := rfl
  have hPubFinP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsPubCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q))).finishP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.finishP := rfl
  rw [hTpub_eq] at hrEq hTK htI htS htF
  rw [hPubInitP, hPubHdlP, hPubFinP] at hPhases0
  let rcTight := nativeRC E EC R (dynFsPubCCTight ℓ Pt w hw0 n_red q)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst fsPubActualXI (fsPubActualXS ℓ n_red q) fsPubActualXF
  let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) +
    rcTight.init.tSuf + 1
  let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) +
    rcTight.step.tSuf + 1
  let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) +
    rcTight.fin.tSuf + 1
  have hTimeEqPub : ∀ (R_any : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ)
        (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool),
      let rc := nativeRC E EC R_any (dynFsPubCCTight ℓ Pt w hw0 n_red q)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst fsPubActualXI (fsPubActualXS ℓ n_red q) fsPubActualXF
      (rc.init.tPre + (35 * R_any.init.cost + rc.init.xMax) + rc.init.tSuf + 1) +
        fsQ q * (rc.step.tPre + (35 * R_any.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) +
        (rc.fin.tPre + (35 * R_any.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1) =
      ((1 + (fsPubTightTD ℓ n_red + 5)) + (35 * R_any.init.cost + fsPubActualXI) +
        (7 + (2 + fsPubTightTS ℓ n_red q)) + 1) +
        fsQ q * ((fsPubTightTD ℓ n_red + 5) + (35 * R_any.handle.cost + fsPubActualXS ℓ n_red q) +
          (7 + (2 + fsPubTightTS ℓ n_red q)) + 1) +
        ((fsPubTightTD ℓ n_red + 5) + (35 * R_any.finish.cost + fsPubActualXF) +
          (3 + (2 + fsPubTightTS ℓ n_red q)) + 1) :=
    fun _ => rfl
  have hTimeSum : tInitTight + fsQ q * tStepTight + tFinTight ≤
      sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
    dsimp only [tInitTight, tStepTight, tFinTight, rcTight]
    rw [hTimeEqPub R]
    exact pubRed_phaseTime_sum_le hℓ hcI hcS hcF
  have htS_fuel : ∀ gq : (FsG Pt ℓ).Domain, sessFsQPred ℓ n_red gq →
      (BitCodec.encode gq).length ≤ sessQueryMaxFs ℓ n_red →
      tStepTight ≤ stepFuel w
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.tStep
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.tStepK
        (gameOf (FsG Pt ℓ)) gq := by
    intro gq _ _
    rw [stepFuel_nil_of hTK]
    exact htS
  have hPhasesSem : ∀ x : (IdentityKey × IdentityKey) × Unit,
      (BitCodec.encode x).length ≤ 4096 →
      (MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.initP tInitTight Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim (sessPubAnsCap ℓ q)) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => Inv x (fsQ q) snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim
        (sessPubAnsCap ℓ q) (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.initP
        tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x (fuel + 1) snap →
        ∀ gq : (FsG Pt ℓ).Domain, sessFsQPred ℓ n_red gq →
          (BitCodec.encode gq).length ≤ sessQueryMaxFs ℓ n_red →
          MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
            (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.handleP tStepTight Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim (sessPubAnsCap ℓ q)) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ sessFsAnsCap ℓ q n_red gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsG Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (FsG Pt ℓ).Range q') =
                BitCodec.encode gq ++ outBits ∧
              True ∧
              Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim
            (sessPubAnsCap ℓ q) (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.handleP
            tStepTight Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x fuel snap → ∀ b : Bool,
        MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
          (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.finishP tFinTight Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim (sessPubAnsCap ℓ q)) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim
          (sessPubAnsCap ℓ q) (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.finishP
          tFinTight Q_fin snap [b]) := by
    intro x _
    obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x
    refine ⟨⟨hPI.1, hPI.2.2⟩, fun fuel snap hInv gq hQt _ => ?_, fun fuel snap hInv b => ?_⟩
    · obtain ⟨hHS, _, hQS⟩ := hPS fuel snap hInv gq hQt
      exact ⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + FsPubG Pt ℓ)
        (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, trivial, h3⟩) hHS, hQS⟩
    · obtain ⟨hHF, _, hQF⟩ := hPF fuel snap hInv b
      exact ⟨hHF, hQF⟩
  refine
    { hr_lo := by change 6 ≤ numRegs; decide
      hr_hi := by change numRegs ≤ 256; decide
      hProgBits := hStatic.1
      hProgLen := hStatic.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le
        (ansG_in := sessFsAnsCap ℓ q n_red) (n_in := sessQueryMaxFs ℓ n_red)
        (ansG_out := sessPubAnsCap ℓ q) (dA := ())
        (w := w) (qF := fsQ q) (qOut := fsQ q)
        (primImpl := primImpl)
        (R := (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed)
        (qPredIn := sessFsQPred ℓ n_red) (ansPredIn := fun _ _ => True)
        (bPrim := bPrim) (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin)
        (Inv := Inv)
        htI htS_fuel htF
        (by dsimp only [Q_init, Q_step, Q_fin]; omega) hPhasesSem
      hPhases := ⟨tInitTight, tStepTight, tFinTight, Q_init, Q_step, Q_fin, Inv,
        htI, htS_fuel, htF, hTimeSum,
        by dsimp only [Q_init, Q_step, Q_fin]; omega,
        by decide, by decide, by decide,
        by decide, by decide, by decide,
        by dsimp only [Q_init, Q_step, Q_fin]; omega,
        fun x hx => by
          obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x
          obtain ⟨hSI, hSS, hSF⟩ := hPhasesSem x hx
          exact ⟨⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
              _ (fun _ _ h => ⟨rfl, h⟩) hSI.1, hPI.2.1, hSI.2⟩,
            fun fuel snap hInv gq hQt hglen =>
              ⟨(hSS fuel snap hInv gq hQt hglen).1,
               (hPS fuel snap hInv gq hQt).2.1,
               (hSS fuel snap hInv gq hQt hglen).2⟩,
            fun fuel snap hInv b =>
              ⟨(hSF fuel snap hInv b).1,
               (hPF fuel snap hInv b).2.1,
               (hSF fuel snap hInv b).2⟩⟩⟩ }

/-- **Unconditional `SessAdv1Spec` for `(dynFsCompiledReds …).pubRed` at `sessAllPrimCap`**
(`0` `Fits w (qep + 1)` binders). -/
theorem dynFsCompiledReds_pubRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hEq⟩ := hPtF
  exact dynFsCompiledReds_pubRed_sessAdv1Spec_bPrim hWin hLaw ⟨k, hk, hEq⟩ hℓ hq32 hW
    C encT primImpl (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap (fun p => (hEq p).trans_le hk))

/-- **Unconditional `SessAdv1Spec` for `(dynSessionRAMRedsTight …).fs.pubRed`**
polymorphic over explicit `(hop2PrgParams, hop2PrfParams, xSFig8)`. -/
theorem dynSessionRAMRedsTight_pubRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynFsCompiledReds_pubRed_sessAdv1Spec hWin hLaw hPtF hℓ hq32 hW C encT primImpl

end PubRedCloser

/-! ## §3. Dynamic `lWireRed` (`D.fs.lWireRed`) Tight `exactX`, Dynamic Transfer, & Closer -/

section LWireRedCloser

private def qPredStrongWire (ℓ n_red : ℕ) : (WireG ℓ).Domain → Prop
  | .inl (_, h, m) =>
      (BitCodec.encode h).length + (BitCodec.encode m).length ≤ sessSendMaxSlot ℓ + 328
  | .inr (_, ser, _) =>
      (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n_red

private theorem wireAnsBudget_le_cap_of_strong {ℓ n_red : ℕ} (wq : (WireG ℓ).Domain)
    (hq : qPredStrongWire ℓ n_red wq) :
    wireAnsBudget ℓ wq ≤
      (match wq with
       | .inl _ => fsWireAnsCap ℓ n_red .enc
       | .inr _ => fsWireAnsCap ℓ n_red .dec) := by
  rcases wq with ⟨ids, h, m⟩ | ⟨ids, ser, tag⟩
  · dsimp only [qPredStrongWire] at hq
    have hids := encode_ids_len ids
    dsimp only [wireAnsBudget, fsWireAnsCap, sessSendMaxSlot] at hq ⊢
    simp only [encode_sum_inl_len, encode_prod_len, hids]
    omega
  · dsimp only [qPredStrongWire] at hq
    have hids := encode_ids_len ids
    have htag : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
    dsimp only [wireAnsBudget, fsWireAnsCap, sessQueryMaxSlot,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hq ⊢
    simp only [encode_sum_inr_len, encode_prod_len, hids, htag]
    omega

private theorem lWireQ_imp_qDomWire {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      lWireQ ℓ w n_red hw0 C encT g x →
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
        | _, _ => True := by
  intro hI I_pad
  rintro ((o | ⟨_, hs⟩ | (g₀ : ReductionDsl.OTCCATag)) | _) x hQ
  · exact ⟨rfl, trivial⟩
  · exact nomatch hs
  · refine ⟨rfl, ?_⟩
    cases g₀ with
    | enc =>
      rcases x with ⟨ids, hdr, m⟩
      dsimp only [lWireQ] at hQ
      refine ⟨hQ, ?_⟩
      have hids := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
      change (BitCodec.encode (.inl (ReductionDsl.fitBytesN 66 ids, wireSignalHdrOfV hdr, m) :
        (WireG ℓ).Domain)).length ≤ sessQueryMaxWire ℓ n_red
      simp only [encode_sum_inl_len, encode_prod_len, hids]
      dsimp only [sessSendMaxSlot, sessQueryMaxWire,
        Computational.Proofs.WordRAM.Session.LinkSlices.sessSendMaxSlot] at hQ ⊢
      omega
    | dec =>
      rcases x with ⟨ids, ser, tag⟩
      dsimp only [lWireQ] at hQ
      refine ⟨hQ, ?_⟩
      have hids := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
      have htag : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
      change (BitCodec.encode (.inr (ReductionDsl.fitBytesN 66 ids, ser, tag) :
        (WireG ℓ).Domain)).length ≤ sessQueryMaxWire ℓ n_red
      simp only [encode_sum_inr_len, encode_prod_len, hids, htag]
      dsimp only [sessQueryMaxSlot, sessQueryMaxWire,
        Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hQ ⊢
      omega
  · exact False.elim hQ

private theorem lIdsRhsExtra_fsEMF0_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    lIdsRhsExtra (pureOpLiftFs ℓ Pt C encT) (fsEMF0 ℓ Pt C encT w) idA idB ≤ 2 ^ 18 := by
  have hSerLen : ∀ ik : IdentityKey,
      ((atomicPureOps ℓ Pt).eval .idKeySerialize ik).length = 33 := fun ik => by
    change (0x05#8 :: ik.publicKey.bytes.toList).length = 33
    simp [ik.publicKey.bytes.toList_length]
  have hSer : ∀ ik : IdentityKey,
      (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) ik ≤ 55000 := by
    intro ik
    have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .idKeySerialize rfl ik
    have h1 : 1377 * (atomicPureOps ℓ Pt).cost .idKeySerialize +
        1377 * compSz ℓ Pt w .idKeySerialize ik ≤ 55000 := by
      dsimp only [compSz, atomicPureOps, ReductionDsl.Ops.ioW,
        ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
        ReductionDsl.AtomicPureOp.cost, ReductionDsl.IdKey, ReductionDsl.B,
        ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
      rw [hSerLen ik]
      omega
    exact h.trans h1
  have hCat : ∀ k1 k2 : IdentityKey,
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33))
        (((atomicPureOps ℓ Pt).eval .idKeySerialize k1),
         ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)) ≤ 110000 := by
    intro k1 k2
    have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.bytesCat 33 33) rfl
      (((atomicPureOps ℓ Pt).eval .idKeySerialize k1),
       ((atomicPureOps ℓ Pt).eval .idKeySerialize k2))
    have hCatLen : ((atomicPureOps ℓ Pt).eval (.bytesCat 33 33)
        (((atomicPureOps ℓ Pt).eval .idKeySerialize k1),
         ((atomicPureOps ℓ Pt).eval .idKeySerialize k2))).length = 66 := by
      change (((atomicPureOps ℓ Pt).eval .idKeySerialize k1) ++
        ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)).length = 66
      rw [List.length_append, hSerLen k1, hSerLen k2]
    have h1 : 1377 * (atomicPureOps ℓ Pt).cost (.bytesCat 33 33) +
        1377 * compSz ℓ Pt w (.bytesCat 33 33)
          (((atomicPureOps ℓ Pt).eval .idKeySerialize k1),
           ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)) ≤ 110000 := by
      dsimp only [compSz, atomicPureOps, ReductionDsl.Ops.ioW,
        ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
        ReductionDsl.AtomicPureOp.cost, ReductionDsl.B,
        ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
      rw [hSerLen k1, hSerLen k2, hCatLen]
      dsimp only [PNat.val_ofNat]
      omega
    exact h.trans h1
  have hA := hSer idA
  have hB := hSer idB
  have hAB := hCat idA idB
  have hBA := hCat idB idA
  change max
    ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idA +
      (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idB)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33))
        (((atomicPureOps ℓ Pt).eval .idKeySerialize idA),
         ((atomicPureOps ℓ Pt).eval .idKeySerialize idB)))
    ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idB +
      (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idA)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33))
        (((atomicPureOps ℓ Pt).eval .idKeySerialize idB),
         ((atomicPureOps ℓ Pt).eval .idKeySerialize idA))) ≤ 2 ^ 18
  exact max_le (by omega) (by omega)

private theorem maxLIdsC_reSampC_eq_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (reSampC f c) = maxLIdsC c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
    simp only [reSampC, maxLIdsC, maxLIdsC_reSampC_eq_local f c, maxLIdsC_reSampC_eq_local f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
    simp only [reSampC, maxLIdsC, maxLIdsC_reSampC_eq_local f c, maxLIdsC_reSampC_eq_local f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    simp only [reSampC, maxLIdsC, maxLIdsC_reSampC_eq_local f b]

private theorem maxLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      maxLIdsE (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE e) = 0 := by
  intro Γ t e
  induction e <;>
    simp only [Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE, maxLIdsE, *,
      Nat.mul_zero, Nat.add_zero, max_self]

private theorem maxLIdsC_liftStaticC_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      maxLIdsC (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticC c) = 0 := by
  intro Γ t c
  induction c <;>
    simp only [Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticC, maxLIdsC,
      maxLIdsE_liftStaticE_local, *, Nat.mul_zero, Nat.add_zero, max_self]

private theorem maxLIdsE_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (dynExtOps O) Γ t),
      maxLIdsE (e.renameM ξ) = maxLIdsE e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | op o a iha =>
    rcases o with _ | (_ | _) <;> simp only [Expr.renameM, maxLIdsE, iha]
  | _ => simp only [Expr.renameM, maxLIdsE, *]

private theorem maxLIdsC_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (c.renameM ξ) = maxLIdsC c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, maxLIdsC, maxLIdsE_renameM_local, *]

private def srcMaxLIdsE {S : Sig} {O : Ops S} (fOp : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcMaxLIdsE fOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => srcMaxLIdsE fOp a + srcMaxLIdsE fOp b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      srcMaxLIdsE fOp c + max (srcMaxLIdsE fOp a) (srcMaxLIdsE fOp b)
  | _, _, .tset c a b => srcMaxLIdsE fOp c + srcMaxLIdsE fOp a + srcMaxLIdsE fOp b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      srcMaxLIdsE fOp l + K * srcMaxLIdsE fOp p
  | _, _, .foldrB K l z f => srcMaxLIdsE fOp l + srcMaxLIdsE fOp z + K * srcMaxLIdsE fOp f
  | _, _, .op o a => srcMaxLIdsE fOp a + fOp o

private def srcMaxLIdsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (fOp : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcMaxLIdsE fOp e
  | _, _, .bind c k => srcMaxLIdsC fOp c + srcMaxLIdsC fOp k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      srcMaxLIdsE fOp b + max (srcMaxLIdsC fOp c) (srcMaxLIdsC fOp d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
      srcMaxLIdsE fOp e + n * srcMaxLIdsC fOp body
  | _, _, .consumeFirstM K l p mk =>
      srcMaxLIdsE fOp l + K * (srcMaxLIdsC fOp p + srcMaxLIdsE fOp mk)
  | _, _, .foldM K l z f => srcMaxLIdsE fOp l + srcMaxLIdsE fOp z + K * srcMaxLIdsC fOp f

private theorem maxLIdsE_compilePureExpr_eq {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    (fOp : O₁.Op → ℕ) (hOp : ∀ o, maxLIdsE (M.opMacro o) = fOp o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      maxLIdsE (compilePureExpr M e) = srcMaxLIdsE fOp e := by
  intro Γ t e
  induction e with
  | op o a iha =>
    dsimp only [compilePureExpr, maxLIdsE, srcMaxLIdsE, ReductionDsl.Expr.wkTop1]
    rw [iha, maxLIdsE_renameM_local, hOp]
  | _ => simp only [compilePureExpr, maxLIdsE, srcMaxLIdsE, *]

private theorem maxLIdsC_compilePureComp_eq {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    (fOp : O₁.Op → ℕ) (hOp : ∀ o, maxLIdsE (M.opMacro o) = fOp o)
    (hSamp : ∀ s, maxLIdsC (M.sampMacro s) = 0)
    (hQuery : ∀ g, maxLIdsC (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      maxLIdsC (compilePureComp M c) = srcMaxLIdsC fOp c := by
  have he : ∀ {Γ₀ : List (Ty S₁)} {t₀ : Ty S₁} (e : Expr O₁ Γ₀ t₀),
      maxLIdsE (compilePureExpr M e) = srcMaxLIdsE fOp e :=
    fun e => maxLIdsE_compilePureExpr_eq M fOp hOp e
  intro Γ t c
  induction c with
  | sample s a =>
    dsimp only [compilePureComp, maxLIdsC, srcMaxLIdsC,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1]
    rw [he a, maxLIdsC_renameM_local, hSamp s, Nat.add_zero]
  | query g a =>
    dsimp only [compilePureComp, maxLIdsC, srcMaxLIdsC,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1]
    rw [he a, maxLIdsC_renameM_local, hQuery g, Nat.add_zero]
  | bind _ _ ih1 ih2 => simp only [compilePureComp, maxLIdsC, srcMaxLIdsC, ih1, ih2]
  | _ => simp only [compilePureComp, maxLIdsC, srcMaxLIdsC, *]

private def swOpLIdsCnt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf
      (Pt := Pt) ℓ C encT defaultIdOf).Op → ℕ
  | .inr (.inr .idsOf) => 1
  | .inl .enc =>
      maxLIdsE ((Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt
        (Pt := Pt) ℓ C encT).opMacro (.inl .enc))
  | .inl .dec =>
      maxLIdsE ((Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt
        (Pt := Pt) ℓ C encT).opMacro (.inl .dec))
  | .inr (.inl .enc) =>
      maxLIdsE ((Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt
        (Pt := Pt) ℓ C encT).opMacro (.inr (.inl .enc)))
  | .inr (.inl .dec) =>
      maxLIdsE ((Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt
        (Pt := Pt) ℓ C encT).opMacro (.inr (.inl .dec)))
  | _ => 0

private theorem maxLIdsC_fsLWireRedAtomicExt_bounds {ℓ qR : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT qR
    maxLIdsC X₀.init = 0 ∧ maxLIdsC X₀.handle ≤ 4 ∧ maxLIdsC X₀.finish = 0 := by
  intro X₀
  refine ⟨maxLIdsC_eq_zero_of_noLIds _ rfl, ?_, maxLIdsC_eq_zero_of_noLIds _ rfl⟩
  let M := Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT
  have hOp : ∀ o, maxLIdsE (M.opMacro o) = swOpLIdsCnt (Pt := Pt) (ℓ := ℓ) C encT o := by
    rintro ((_ | _) | ((_ | _) | (_ | _)))
    · rfl
    · rfl
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · rfl
    · rfl
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · rfl
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
    · exact maxLIdsE_liftStaticE_local _
  have hSamp : ∀ s, maxLIdsC (M.sampMacro s) = 0 := fun s => maxLIdsC_liftStaticC_local _
  have hQuery : ∀ g, maxLIdsC (M.queryMacro g) = 0 := fun g => maxLIdsC_liftStaticC_local _
  change maxLIdsC (compilePureComp M
    (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg C clampedProtoSignalCodec ℓ encT
      defaultIdOf 1 0 qR).handle) ≤ 4
  rw [maxLIdsC_compilePureComp_eq M _ hOp hSamp hQuery]
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
    CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
    CryptoGames.Ratchet.LibsignalInst.Costed.orE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    srcMaxLIdsC, srcMaxLIdsE, swOpLIdsCnt]
  omega

private theorem qFree_opPure_fsTblAdv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    (o : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) :
    qFree (fsTblAdv ℓ Pt C encT W) (opPure ℓ Pt C encT o e) =
      qFree (fsTblAdv ℓ Pt C encT W) e := by
  have h : (fsTblAdv ℓ Pt C encT W (.inl o)).isSome = false := rfl
  simp only [opPure, qFree, h, Bool.not_false, Bool.true_and]
  rfl

private theorem qFree_saltOfSlotAdExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) :
    qFree (fsTblAdv ℓ Pt C encT W) (saltOfSlotAdExpr ℓ Pt C encT e) =
      qFree (fsTblAdv ℓ Pt C encT W) e :=
  rfl

private theorem qFree_fitPlainExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (atomicFsOps ℓ Pt C encT) Γ (B 32)) :
    qFree (fsTblAdv ℓ Pt C encT W) (fitPlainExpr ℓ Pt C encT e) =
      qFree (fsTblAdv ℓ Pt C encT W) e :=
  qFree_opPure_fsTblAdv C encT .fitPlain e

private theorem qFree_eqSaltExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e1 e2 : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) :
    qFree (fsTblAdv ℓ Pt C encT W) (eqSaltExpr ℓ Pt C encT e1 e2) =
      (qFree (fsTblAdv ℓ Pt C encT W) e1 && qFree (fsTblAdv ℓ Pt C encT W) e2) := by
  simp [eqSaltExpr, qFree_opPure_fsTblAdv, qFree]

private theorem qFree_lIdsExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    (idOf : CryptoGames.Party → IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) :
    qFree (fsTblAdv ℓ Pt C encT W) (lIdsExpr ℓ Pt C encT idOf e) =
      qFree (fsTblAdv ℓ Pt C encT W) e := by
  simp [lIdsExpr, qFree_opPure_fsTblAdv, qFree]

private theorem qFree_eqWireSignalHdrExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e1 e2 : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) :
    qFree (fsTblAdv ℓ Pt C encT W) (eqWireSignalHdrExpr ℓ Pt C encT e1 e2) =
      (qFree (fsTblAdv ℓ Pt C encT W) e1 && qFree (fsTblAdv ℓ Pt C encT W) e2) := by
  simp [eqWireSignalHdrExpr, optBytesEqExpr, qFree_opPure_fsTblAdv, Expr.renameM, qFree]

private theorem liftE_eqWireSignalHdrExpr_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (I0 : Iface (atomicSig ℓ Pt) (unifSpec + WireG ℓ))
    (C : Crypto) (encT : Pt → PublicKey) :
    liftE I0 (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I0)
      (eqWireSignalHdrExpr ℓ Pt C encT (Γ := [.prod wireSignalHdrT wireSignalHdrT])
        (.fst (.var .zero)) (.snd (.var .zero))) =
    .ret (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) :=
  liftE_of_qFree_local I0 _ _ _ _ rfl

private theorem liftE_lHeaderExpr_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (I_R : Iface (atomicSig ℓ Pt) (unifSpec + WireG ℓ))
    (C : Crypto) (encT : Pt → PublicKey) :
    liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) =
    Comp.bind (.ret (.var .zero))
      (Comp.bind
        (Comp.bind (.ret (opPure ℓ Pt C encT
            (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit))
          (Comp.bind
            (Comp.bind
              (Comp.bind (.ret (.snd (.fst (.snd (.var (.succ .zero))))))
                (.caseOpt (.var .zero)
                  (.ret (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey))
                  (Comp.bind (.ret (.var .zero))
                    (Comp.bind
                      (.query (I := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R))
                        (Sum.inl ⟨.inr (.inl .ptEncPk), rfl⟩) (.var .zero))
                      (.ret (.var .zero))))))
              (Comp.bind
                (.ret (.pair
                  (opPure ℓ Pt C encT .u32OfNat
                    (.sub (.fst (.var (.succ (.succ .zero)))) (.nat 1)))
                  (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
        (Comp.bind
          (.ret (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
            (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))))
          (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
  dsimp only [lHeaderExpr, liftE, guardQ, qFree, opPure, opPtEncPk, pkLitExpr,
    fsTblAdv, fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
    Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl]
  simp only [Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some,
    Option.get_some, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.wk1, Comp.renameM, Expr.renameM]
  rfl

private theorem lHeaderExpr_opX_and_post {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (hav : ValFitsW w (aEnc ℓ Pt) slotAdT av) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    let restL := padRestL ℓ Pt (WireG ℓ) fsCov
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let A₀ : AnsPred I_op := fun g x y => A (.inl g) x y
    let E := fsEMF0 ℓ Pt C encT w
    let EC := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0)
      (wireOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let EC₀ := unpadEC I_op restL EC
    let cHdr := liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))
    exactX A₀ E EC₀ cHdr (.cons av .nil) ≤ 2 ^ 22 ∧
    ∀ hdr, gsupp I_op A₀ (wireEval cHdr (.cons av .nil)) hdr →
      hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 := by
  intro hw0 I_R I_op restL A A₀ E EC EC₀ cHdr
  rcases av with ⟨av_i, ⟨av_t, av_opt⟩, av_pub⟩
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hpk32 : (CryptoVerification.E2E.vecU8
      CryptoGames.Ratchet.LibsignalInst.dummyKey.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
  have hu8 := u8Lit_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT
    CryptoGames.LibsignalSession.currentVersion
  have hpb := pbytesLit32_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ hpk32
  have hpk := pkOfPbytes_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ hpk32
  have hu32_1 := u32OfNat_opX_le (Pt := Pt) (ℓ := ℓ) hw64 hw192 C encT (av_i - 1)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hav.1)
  have hSupLe : ∀ {α : Type} {s : Set α} (f : α → ℕ) (M : ℕ),
      (∀ x ∈ s, f x ≤ M) → sSup (f '' s) ≤ M := by
    intro α s f M hf
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  let qComp0 : Comp (atomicFsOps ℓ Pt C encT) I_op
      [PtT, PtT, .opt PtT, U8, slotAdT, slotAdT] PK :=
    .query (I := I_op) (Sum.inl ⟨.inr (.inl .ptEncPk), rfl⟩) (.var .zero)
  have hcHdr_eq : cHdr =
      Comp.bind (.ret (.var .zero))
        (Comp.bind
          (Comp.bind (.ret (opPure ℓ Pt C encT
              (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit))
            (Comp.bind
              (Comp.bind
                (Comp.bind (.ret (.snd (.fst (.snd (.var (.succ .zero))))))
                  (.caseOpt (.var .zero)
                    (.ret (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey))
                    (Comp.bind (.ret (.var .zero))
                      (Comp.bind qComp0 (.ret (.var .zero))))))
                (Comp.bind
                  (.ret (.pair
                    (opPure ℓ Pt C encT .u32OfNat
                      (.sub (.fst (.var (.succ (.succ .zero)))) (.nat 1)))
                    (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
                  (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
              (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
          (Comp.bind
            (.ret (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
              (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))))
            (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
    dsimp only [cHdr, qComp0]
    exact liftE_lHeaderExpr_eq I_R C encT
  generalize hqC : qComp0 = qComp at hcHdr_eq
  rw [hcHdr_eq]
  have hOpPureExtra : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
      (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) (ρ : Env Γ),
      exprExtra E (opPure ℓ Pt C encT o a) ρ =
        exprExtra E a ρ + E.opX (.inl o) (a.eval ρ) :=
    fun _ _ _ => rfl
  refine ⟨?_, ?_⟩
  · dsimp only [exactX, exprExtra, wireEval, Expr.eval, Env.get]
    refine (Nat.add_le_add_left (hSupLe _ (2 ^ 22) fun av0 hav0 => ?_) 0).trans (by omega)
    cases mem_gsupp_pure hav0
    rw [hOpPureExtra, show exprExtra E (.unit : Expr _ _ .unit) _ = 0 from rfl,
        Nat.zero_add, Nat.add_assoc]
    refine (Nat.add_le_add hu8
      (Nat.add_le_add (hSupLe _ (2 ^ 21 + 2 ^ 19) fun u8v hu8v => ?_)
        (hSupLe _ 0 fun _ _ =>
          (Nat.add_le_add_left (hSupLe _ 0 fun _ _ => le_rfl) 0).trans (by omega)))).trans
      (by omega)
    cases mem_gsupp_pure hu8v
    refine (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (hSupLe _ (2 ^ 21) fun optv hoptv => ?_) 0)
        (hSupLe _ (2 ^ 19) fun _ _ =>
          (Nat.add_le_add
            (Nat.add_le_add_right (Nat.add_le_add_left hu32_1 0) 0)
            (hSupLe _ 0 fun _ _ => le_rfl)).trans (by omega)))
      (hSupLe _ 0 fun _ _ => le_rfl)).trans (by omega)
    cases mem_gsupp_pure hoptv
    cases av_opt with
    | none =>
      dsimp only [exactX, exprExtra, Option.elim, pkLitExpr, Expr.eval, Env.get]
      rw [hOpPureExtra, hOpPureExtra]
      exact (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hpb 0) hpk) 0).trans
        (by omega)
    | some ptVal =>
      have h00 : ∀ {n : ℕ}, n ≤ 2 ^ 21 → 0 + (0 + n) ≤ 2 ^ 21 := by omega
      dsimp only [exactX, exprExtra, Option.elim, wireEval, Expr.eval, Env.get]
      refine h00 (hSupLe _ (2 ^ 21) fun ptv hpt => ?_)
      cases mem_gsupp_pure hpt
      subst hqC
      have hxq := fsCov_ptEnc_XQ_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT hPtF ptVal
      dsimp only [qComp0]
      dsimp only [exactX, exprExtra, wireEval, Expr.eval, Env.get,
        EC₀, unpadEC, EC, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]
      refine (Nat.add_le_add (show 0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ
            (Sum.inl (Sum.inl ⟨Sum.inr (Sum.inl .ptEncPk), rfl⟩)) ptVal + 6) ≤ 2 ^ 20 by omega)
        (hSupLe _ 0 fun _ _ => le_rfl)).trans (by omega)
  · intro hdr hhdr
    dsimp only [wireEval, Expr.eval, Env.get] at hhdr
    obtain ⟨av0, hav0, h0⟩ := mem_gsupp_bind hhdr; cases mem_gsupp_pure hav0
    obtain ⟨_, _, h1⟩ := mem_gsupp_bind h0
    obtain ⟨p2, hp2, h2⟩ := mem_gsupp_bind h1
    cases mem_gsupp_pure hp2
    cases mem_gsupp_pure h2
    exact ⟨rfl, rfl⟩

set_option linter.constructorNameAsVariable false in
private theorem lWire_static_handle_enc_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    let restL := padRestL ℓ Pt (WireG ℓ) fsCov
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let A₀ : AnsPred I_op := fun g x y => A (.inl g) x y
    let E := fsEMF0 ℓ Pt C encT w
    let EC := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0)
      (wireOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let EC₀ := unpadEC I_op restL EC
    let σ_lw : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
    let tQ_lw : Ty (atomicSig ℓ Pt) := .sum (.prod slotAdT PlainT) (.prod slotAdT wireSaltCtT)
    let cEnc0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT PlainT, σ_lw, tQ_lw]
        (.prod (slotOtccaCodec ℓ Pt).R σ_lw) :=
      liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
            (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC
              C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
              (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
                Pt ℓ).Q]))))
    ∀ rem (a : ℕ × Header Pt × LibsignalMsgPublicPart) (m : Plain ℓ)
      (st : σ_lw.denote),
      sessSlotQPred ℓ n_red (.inl (a, m)) → lWireReach q (rem + 1) st →
      (∀ v, v ∈ gsupp I_op A₀
          (wireEval cEnc0 (.cons (slotAdV a, m)
            (.cons (t := σ_lw) st (.cons (t := tQ_lw) (.inl (slotAdV a, m)) .nil)))) →
        lWireReach q rem v.2) ∧
      exactX A₀ E EC₀ cEnc0
        (.cons (slotAdV a, m)
          (.cons (t := σ_lw) st (.cons (t := tQ_lw) (.inl (slotAdV a, m)) .nil))) ≤
        705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
  intro hw0 I_R I_op restL _ _ A A₀ E EC EC₀ σ_lw tQ_lw cEnc0 rem a m st ⟨hqf, hNat60, _⟩ hReach
  have hw64 : 64 ≤ w := hWin.1
  let idOf := idsOf idA idB
  have hSupLe : ∀ {α : Type} {s : Set α} (f : α → ℕ) (M : ℕ),
      (∀ x ∈ s, f x ≤ M) → sSup (f '' s) ≤ M := by
    intro α s f M hf
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  have hNat := natFieldsFit_slot_of_natFit60 hw64 (.inl (a, m)) hNat60
  have hqFit := valFitsW_slotQenc hWin hℓ hW (.inl (a, m)) hqf hNat
  rcases st with ⟨salts, aborted, didEnc⟩
  dsimp only [lWireReach] at hReach
  have hlen_lt : salts.length < fsQ q := by have := hReach.1; omega
  have hws_step : ∀ (salt : BitVec 256),
      let r := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt))
        (salts.length, (salt, salts.length) :: salts)
        (fun p => (p.2, salts))
      loopX (fsQ q) salts (fun x => E.opX (.inl .bv256Eq) (x.1, salt)) ≤ fsQ q * 2 ^ 16 ∧
      lWireReach q rem (r.2, (aborted, didEnc)) ∧
      lWireReach q rem (r.2, (true, true)) ∧
      lWireReach q rem (r.2, (aborted, true)) := by
    intro salt r
    have hloop : loopX (fsQ q) salts (fun x => E.opX (.inl .bv256Eq) (x.1, salt)) ≤
        fsQ q * 2 ^ 16 :=
      loopX_le_mul (fsQ q) salts _ (2 ^ 16)
        (fun x _ => bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT x.1 salt)
    have hr2 : r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q := by
      dsimp only [r]
      cases hf : (salts.take (fsQ q)).find? (fun x => x.1 == salt) with
      | none =>
        refine ⟨by simp only [Option.elim, List.length_cons]; have := hReach.1; omega, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hlen_lt
        · exact hReach.2 u hu
      | some p =>
        exact ⟨by simp only [Option.elim]; have := hReach.1; omega, hReach.2⟩
    exact ⟨hloop, hr2, hr2, hr2⟩
  have hids_x : ∀ (t0 : ℕ),
      (if (t0 % 2 == 1) = true then
        E.opX (.inl (.bytesLit 66 (lIds idOf 1).toList)) ()
      else
        E.opX (.inl (.bytesLit 66 (lIds idOf 0).toList)) ()) ≤ 2 ^ 19 := by
    intro t0
    split_ifs
    · exact bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _)
    · exact bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _)
  have hHdrSub : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))}
      (ξ : ∀ ⦃u⦄, Var [slotAdT] u → Var (slotAdT :: Γ') u)
      (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote),
      ValFitsW w (aEnc ℓ Pt) slotAdT av →
      ξ .zero = .zero →
      ∀ (ρ' : Env (slotAdT :: Γ')), ρ'.get .zero = av →
      let c0 := liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))
      exactX A₀ E EC₀ (c0.renameM ξ) ρ' ≤ 2 ^ 22 ∧
      ∀ hdr, gsupp I_op A₀ (wireEval (c0.renameM ξ) ρ') hdr →
        hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 := by
    intro Γ' ξ av hav hξ0 ρ' hρ0 c0
    have hξ : ∀ ⦃u⦄ (v : Var [slotAdT] u), ρ'.get (ξ v) = (Env.cons av .nil).get v := by
      intro u v; cases v with
      | zero => rw [hξ0]; exact hρ0
      | succ w => exact nomatch w
    have hBase := lHeaderExpr_opX_and_post (n_red := n_red) hWin hPtF C encT av hav
    rw [exactX_renameM_eq A₀ E EC₀ ξ c0 hξ, wireEval_renameM_eq ξ c0 hξ]
    exact hBase
  have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
  have hOpPureExtra : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
      (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) (ρ : Env Γ),
      exprExtra E (opPure ℓ Pt C encT o a) ρ =
        exprExtra E a ρ + E.opX (.inl o) (a.eval ρ) :=
    fun _ _ _ => rfl
  have hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT (slotAdV a) := hqFit.1
  have hpub_a := encode_slotAd_pub_le a
  have ha_m_le : (BitCodec.encode a).length + (BitCodec.encode m).length + 1 ≤
      sessSendMaxSlot ℓ := by
    dsimp only [BankedSessionSpecs.slotQueryFit,
      Computational.Proofs.WordRAM.Session.LinkSlices.slotQueryFit,
      sessSendMaxSlot,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessSendMaxSlot] at hqf ⊢
    simp only [encode_sum_inl_len, encode_prod_len (a, m)] at hqf
    omega
  have htot_enc : fsQ q * 2 ^ 16 + (2 ^ 14 * ℓ + 2 ^ 30) ≤
      705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by omega
  have hOpt0 : ∀ {α : Type} (o : Option α), o.elim 0 (fun _ => 0) = 0 := fun o => by cases o <;> rfl
  have hcEnc0 : cEnc0 = liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (reSampC (fsSampFn ℓ Pt w hw0)
        (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC
            C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
            (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
              Pt ℓ).Q])))) := rfl
  rw [hcEnc0]; clear hcEnc0
  dsimp only [compilePureComp, compilePureExpr,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
    lWireMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotAdTy,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.lctTy,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.saltWireOps,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireOps,
    ReductionDsl.Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireRedIface,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireIface,
    ReductionDsl.Iface.withSamp,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    Comp.renameM, Expr.renameM,
    ReductionDsl.Expr.wkTop1]
  cases didEnc
  · -- `didEnc = false`
    have ⟨hloop, _, hR_tt, hR_at⟩ := hws_step (slotAdV (ℓ := ℓ) a).2.2.2.2.1
    dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
    simp only [qFree_renameM_local, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr,
      qFree_lIdsExpr, qFree, Bool.and_self, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
    try simp only [liftE_renameM_eq]
    try simp only [comp_renameM_renameM]
    refine ⟨?_, ?_⟩
    · intro v hv
      revert hv
      refine wireEval_ite_cases _ _ _ _ v
        (fun h => Bool.noConfusion h) (fun _ => ?_)
      let salt0 := (slotAdV (ℓ := ℓ) a).2.2.2.2.1
      let wsRes := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt0))
        (salts.length, (salt0, salts.length) :: salts)
        (fun p => (p.2, salts))
      refine of_mem_gsupp_bind_ret A₀ _ _ _ salts v rfl ?_
      refine of_mem_gsupp_bind_ret A₀ _ _ _ salt0 v rfl ?_
      refine of_mem_gsupp_bind_ret A₀ _ _ _ wsRes v
        (by
          have hbv_eval : ∀ x y, (atomicFsOps ℓ Pt C encT).eval (.inl .bv256Eq) (x, y) = (x == y) :=
            fun _ _ => rfl
          dsimp only [wsRes, salt0, eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
          simp only [Expr.eval, Env.get, hbv_eval]
          cases (salts.take (fsQ q)).find? (fun x => x.1 == (slotAdV (ℓ := ℓ) a).2.2.2.2.1) <;>
            rfl) ?_
      refine wireEval_ite_cases _ _ _ _ v
        (fun _ hv3 => by
          cases mem_gsupp_pure hv3
          exact hR_tt)
        (fun _ hv3 => by
          rw [wireEval_bind] at hv3
          obtain ⟨_, _, hv4⟩ := by with_reducible exact mem_gsupp_bind hv3
          rw [wireEval_ret] at hv4
          rcases mem_gsupp_pure hv4 with rfl
          exact hR_at)
    · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _
        (fun h => Bool.noConfusion h) (fun _ => ?_)
      dsimp only [exprExtra]
      rw [Nat.zero_add]
      refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ salts _ rfl rfl ?_
      refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ (slotAdV (ℓ := ℓ) a).2.2.2.2.1 _ rfl rfl ?_
      refine (exactX_bind_ret_add_le A₀ E EC₀ _ _ _ (fsQ q * 2 ^ 16) (2 ^ 14 * ℓ + 2 ^ 30)
        ?_ ?_).trans htot_enc
      · dsimp only [eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
        simp only [exprExtra, Expr.eval, Env.get, zero_add]
        rw [hOpt0, Nat.add_zero]
        exact hloop
      · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _
          (fun _ => by simp only [exactX, exprExtra]; exact Nat.zero_le _)
          (fun _ => ?_)
        -- Query `.enc` branch: `argE` evaluation + `.query .enc` + pure `.ret`
        dsimp only [exprExtra]
        rw [Nat.zero_add]
        dsimp only [exactX]
        refine (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (by
                dsimp only [lIdsExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
                simp only [exprExtra, Expr.eval, zero_add]
                exact max_le
                  (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _))
                  (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _)))
              (hSupLe _ (2 ^ 22) fun ids hids => ?_))
            (hSupLe _ (2 ^ 13 * ℓ + 2 ^ 29) fun qx hqx => ?_))
          (hSupLe _ 0 fun rOut _ => ?_)).trans (by clear * - ℓ; omega)
        · cases mem_gsupp_pure hids
          dsimp only [exactX, exprExtra, wireEval, Expr.eval, Env.get]
          refine le_of_le_of_eq (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add_left (hSupLe _ (2 ^ 22) fun av1 hav1 => ?_) 0)
              (hSupLe _ 0 fun _ _ => le_of_le_of_eq
                (Nat.add_le_add_left (hSupLe _ 0 fun _ _ => le_rfl) 0) rfl))
            (hSupLe _ 0 fun _ _ => le_rfl))
            (by rw [Nat.zero_add, Nat.add_zero])
          cases mem_gsupp_pure hav1
          exact (hHdrSub _ (slotAdV a) hval_a rfl _ rfl).1
        · rw [wireEval_bind] at hqx
          obtain ⟨ids, _, hqx1⟩ := by with_reducible exact mem_gsupp_bind hqx
          rw [wireEval_bind] at hqx1
          obtain ⟨p2, hp2, hqx2⟩ := by with_reducible exact mem_gsupp_bind hqx1
          rw [wireEval_ret] at hqx2
          have hqx2_eq : qx = (ids, p2) := mem_gsupp_pure hqx2
          rw [wireEval_bind] at hp2
          obtain ⟨hdr, hhdr, hp2'⟩ := by with_reducible exact mem_gsupp_bind hp2
          rw [wireEval_bind] at hhdr
          obtain ⟨av1, hav1, hhdr'⟩ := by with_reducible exact mem_gsupp_bind hhdr
          have hav1_eq : av1 = slotAdV a := mem_gsupp_pure hav1
          have hav1_get : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ'),
              (Env.cons av1 ρ').get .zero = slotAdV a := fun _ => hav1_eq
          have hhdr_eq : hdr.2.1 = (slotAdV a).2.2.2.1 ∧ hdr.2.2 = (slotAdV a).2.2.2.2.2 := by
            have hmem : ∀ {α : Type} {s : Set α} {x : α}, x ∈ s → s x := fun h => h
            with_reducible exact (hHdrSub _ (slotAdV a) hval_a rfl (Env.cons av1 _) (hav1_get _)).2 hdr (hmem hhdr')
          rw [wireEval_bind] at hp2'
          obtain ⟨m1, hm1, hp2''⟩ := by with_reducible exact mem_gsupp_bind hp2'
          have hm1_len : (BitCodec.encode m1).length = (BitCodec.encode m).length :=
            congrArg (fun x => (BitCodec.encode x).length) (mem_gsupp_pure hm1)
          rw [wireEval_ret] at hp2''
          have hp2_eq : p2 = (hdr, m1) := mem_gsupp_pure hp2''
          have hqx_val : qx = (ids, (hdr, m1)) := hqx2_eq.trans (congrArg (Prod.mk ids) hp2_eq)
          have hLiftQ : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (g : I_R.Tag)
              (x : (I_R.dom g).denote) (ρ : Env Γ),
              exactX A₀ E EC₀
                (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                  (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (.query g (.var .zero))) (.cons x ρ) =
                0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ (.inl (.inr (.inr g))) x + 6) :=
            fun _ _ _ => rfl
          erw [hLiftQ (g := .enc) qx]
          rw [hqx_val]
          have hlen_hdr : (BitCodec.encode (wireSignalHdrOfV hdr)).length =
              328 + (BitCodec.encode a.2.2.pqmsg).length +
                (BitCodec.encode a.2.2.addrs).length := by
            have hs := encode_signalHeader_len (wireSignalHdrOfV hdr)
            change _ = 328 + (BitCodec.encode hdr.2.1).length +
              (BitCodec.encode hdr.2.2).length at hs
            rw [hhdr_eq.1, hhdr_eq.2] at hs
            exact hs
          have hxq := wireQC_XQ_enc_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
            (ids, (hdr, m1))
          dsimp only [sessSendMaxSlot, fsWireAnsCap,
            Computational.Proofs.WordRAM.Session.LinkSlices.sessSendMaxSlot] at ha_m_le hxq ⊢
          omega
        · simp only [exprExtra, Expr.eval, Env.get]
          cases rOut <;> exact le_rfl
  · -- `didEnc = true`
    dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
    simp only [qFree_renameM_local, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr,
      qFree_lIdsExpr, qFree, Bool.and_self, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
    refine ⟨fun v hv =>
      wireEval_ite_cases _ _ _ _ v
        (fun _ hv' => by
          cases mem_gsupp_pure hv'
          simp only [lWireReach, Expr.eval, Env.get]
          exact ⟨by have := hReach.1; omega, hReach.2⟩)
        (fun h => Bool.noConfusion h) hv,
      exactX_ite_le A₀ E EC₀ _ _ _ _ _
        (fun _ => by simp only [exactX, exprExtra]; exact Nat.zero_le _)
        (fun h => Bool.noConfusion h)⟩

private theorem exactX_eqWireSignalHdrExpr_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {ℓ w n_red : ℕ} (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (A : AnsPred I)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var [wireSignalHdrT.prod wireSignalHdrT] u →
      Var (wireSignalHdrT.prod wireSignalHdrT :: Γ) u)
    (hξ0 : ξ .zero = .zero)
    (h1 h2 : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (a : ℕ × Header Pt × LibsignalMsgPublicPart)
    (hh2_1 : h2.2.1 = (slotAdV a).2.2.2.1) (hh2_2 : h2.2.2 = (slotAdV a).2.2.2.2.2)
    (hpq9 : 9 * a.2.2.pqmsg.length ≤ sessQueryMaxSlot ℓ n_red)
    (haddr_le : (BitCodec.encode a.2.2.addrs).length ≤ sessQueryMaxSlot ℓ n_red)
    (ρ : Env Γ) :
    exactX A (fsEMF0 ℓ Pt C encT w) EC
      ((Comp.ret (eqWireSignalHdrExpr ℓ Pt C encT (Expr.var Var.zero).fst (Expr.var Var.zero).snd)).renameM ξ)
      (.cons (h1, h2) ρ) ≤ 6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20 := by
  dsimp only [slotAdV, ReductionDsl.fig8PubAdV, lpubV] at hh2_1 hh2_2
  have hξ : ∀ ⦃u⦄ (v : Var [wireSignalHdrT.prod wireSignalHdrT] u),
      (Env.cons (h1, h2) ρ).get (ξ v) = (Env.cons (h1, h2) .nil).get v := by
    intro u v; cases v with
    | zero => rw [hξ0]; rfl
    | succ w => exact nomatch w
  rw [exactX_renameM_eq A (fsEMF0 ℓ Pt C encT w) EC ξ _ hξ]
  dsimp only [eqWireSignalHdrExpr, optBytesEqExpr, opPure, ReductionDsl.liftRen,
    Expr.renameM, exactX]
  simp only [exprExtra, Expr.eval, Env.get]
  have hu8 := u8Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.1 h2.1.1
  have hpk := pkEq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.1 h2.1.2.1
  have hc1 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.2.1 h2.1.2.2.1
  have hc2 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.2.2 h2.1.2.2.2
  have hpq := bytesEq32_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.2.1 h2.2.1
  have hpq_w : min h1.2.1.length h2.2.1.length / w ≤ a.2.2.pqmsg.length / 64 := by
    rw [hh2_1]
    exact (Nat.div_le_div_right (Nat.min_le_right _ _)).trans
      (Nat.div_le_div_left hw64 (by decide))
  have hpq_x : (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (h1.2.1, h2.2.1) ≤
      3 * sessQueryMaxSlot ℓ n_red + 2 ^ 18 + 1377 := by
    have : 576 * (a.2.2.pqmsg.length / 64) ≤ 9 * a.2.2.pqmsg.length := by omega
    omega
  have hopt_x : Option.elim h1.2.2 (Option.elim h2.2.2 0 fun _ => 0) (fun b1 =>
      Option.elim h2.2.2 0 (fun b2 =>
        (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (b1, b2))) ≤
      3 * sessQueryMaxSlot ℓ n_red + 2 ^ 18 + 1377 := by
    cases h1.2.2 with
    | none => cases h2.2.2 <;> exact Nat.zero_le _
    | some b1 =>
      rw [hh2_2]
      cases haddr : a.2.2.addrs with
      | none => exact Nat.zero_le _
      | some b2 =>
        dsimp only [Option.elim]
        have had := bytesEq32_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT b1 b2
        have hb2_9 : 9 * b2.length ≤ sessQueryMaxSlot ℓ n_red := by
          have hb2_enc : (BitCodec.encode b2).length ≤
              (BitCodec.encode a.2.2.addrs).length := by
            rw [haddr, encode_option_some_len]; omega
          rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_bytes_length]
            at hb2_enc
          omega
        have had_w : min b1.length b2.length / w ≤ b2.length / 64 :=
          (Nat.div_le_div_right (Nat.min_le_right _ _)).trans
            (Nat.div_le_div_left hw64 (by decide))
        have : 576 * (b2.length / 64) ≤ 9 * b2.length := by omega
        omega
  simp only [zero_add, add_zero]
  omega

set_option linter.constructorNameAsVariable false in
private theorem lWire_static_handle_dec_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    let restL := padRestL ℓ Pt (WireG ℓ) fsCov
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let A₀ : AnsPred I_op := fun g x y => A (.inl g) x y
    let E := fsEMF0 ℓ Pt C encT w
    let EC := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0)
      (wireOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let EC₀ := unpadEC I_op restL EC
    let σ_lw : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
    let tQ_lw : Ty (atomicSig ℓ Pt) := .sum (.prod slotAdT PlainT) (.prod slotAdT wireSaltCtT)
    let cDec0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT wireSaltCtT, σ_lw, tQ_lw]
        (.prod (slotOtccaCodec ℓ Pt).R σ_lw) :=
      liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
            (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC
              C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
              (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
                Pt ℓ).Q]))))
    ∀ rem (a : ℕ × Header Pt × LibsignalMsgPublicPart)
      (ct : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      (st : σ_lw.denote),
      sessSlotQPred ℓ n_red (.inr (a, ct)) → lWireReach q (rem + 1) st →
      (∀ v, v ∈ gsupp I_op A₀
          (wireEval cDec0 (.cons (slotAdV a, wireSaltCtV ct)
            (.cons (t := σ_lw) st (.cons (t := tQ_lw) (.inr (slotAdV a, wireSaltCtV ct)) .nil)))) →
        lWireReach q rem v.2) ∧
      exactX A₀ E EC₀ cDec0
        (.cons (slotAdV a, wireSaltCtV ct)
          (.cons (t := σ_lw) st (.cons (t := tQ_lw) (.inr (slotAdV a, wireSaltCtV ct)) .nil))) ≤
        705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
  intro hw0 I_R I_op restL _ _ A A₀ E EC EC₀ σ_lw tQ_lw cDec0 rem a ct st
    ⟨hqf, hNat60, _⟩ hReach
  rcases ct with ⟨⟨ser, tag⟩, ctSalt⟩
  have hw64 : 64 ≤ w := hWin.1
  let idOf := idsOf idA idB
  have hSupLe : ∀ {α : Type} {s : Set α} (f : α → ℕ) (M : ℕ),
      (∀ x ∈ s, f x ≤ M) → sSup (f '' s) ≤ M := by
    intro α s f M hf
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  have hNat := natFieldsFit_slot_of_natFit60 hw64 (.inr (a, ((ser, tag), ctSalt))) hNat60
  have hqFit := valFitsW_slotQenc hWin hℓ hW (.inr (a, ((ser, tag), ctSalt))) hqf hNat
  rcases st with ⟨salts, aborted, didEnc⟩
  dsimp only [lWireReach] at hReach
  have hlen_lt : salts.length < fsQ q := by have := hReach.1; omega
  have hws_step : ∀ (salt : BitVec 256),
      let r := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt))
        (salts.length, (salt, salts.length) :: salts)
        (fun p => (p.2, salts))
      loopX (fsQ q) salts (fun x => E.opX (.inl .bv256Eq) (x.1, salt)) ≤ fsQ q * 2 ^ 16 ∧
      lWireReach q rem (r.2, (aborted, didEnc)) ∧
      lWireReach q rem (r.2, (true, true)) ∧
      lWireReach q rem (r.2, (aborted, true)) := by
    intro salt r
    have hloop : loopX (fsQ q) salts (fun x => E.opX (.inl .bv256Eq) (x.1, salt)) ≤
        fsQ q * 2 ^ 16 :=
      loopX_le_mul (fsQ q) salts _ (2 ^ 16)
        (fun x _ => bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT x.1 salt)
    have hr2 : r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q := by
      dsimp only [r]
      cases hf : (salts.take (fsQ q)).find? (fun x => x.1 == salt) with
      | none =>
        refine ⟨by simp only [Option.elim, List.length_cons]; have := hReach.1; omega, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hlen_lt
        · exact hReach.2 u hu
      | some p =>
        exact ⟨by simp only [Option.elim]; have := hReach.1; omega, hReach.2⟩
    exact ⟨hloop, hr2, hr2, hr2⟩
  have hids_x : ∀ (t0 : ℕ),
      (if (t0 % 2 == 1) = true then
        E.opX (.inl (.bytesLit 66 (lIds idOf 1).toList)) ()
      else
        E.opX (.inl (.bytesLit 66 (lIds idOf 0).toList)) ()) ≤ 2 ^ 19 := by
    intro t0
    split_ifs
    · exact bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _)
    · exact bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _)
  have hHdrSub : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))}
      (ξ : ∀ ⦃u⦄, Var [slotAdT] u → Var (slotAdT :: Γ') u)
      (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote),
      ValFitsW w (aEnc ℓ Pt) slotAdT av →
      ξ .zero = .zero →
      ∀ (ρ' : Env (slotAdT :: Γ')), ρ'.get .zero = av →
      let c0 := liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))
      exactX A₀ E EC₀ (c0.renameM ξ) ρ' ≤ 2 ^ 22 ∧
      ∀ hdr, gsupp I_op A₀ (wireEval (c0.renameM ξ) ρ') hdr →
        hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 := by
    intro Γ' ξ av hav hξ0 ρ' hρ0 c0
    have hξ : ∀ ⦃u⦄ (v : Var [slotAdT] u), ρ'.get (ξ v) = (Env.cons av .nil).get v := by
      intro u v; cases v with
      | zero => rw [hξ0]; exact hρ0
      | succ w => exact nomatch w
    have hBase := lHeaderExpr_opX_and_post (n_red := n_red) hWin hPtF C encT av hav
    rw [exactX_renameM_eq A₀ E EC₀ ξ c0 hξ, wireEval_renameM_eq ξ c0 hξ]
    exact hBase
  have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
  have hOpPureExtra : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
      (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) (ρ : Env Γ),
      exprExtra E (opPure ℓ Pt C encT o a) ρ =
        exprExtra E a ρ + E.opX (.inl o) (a.eval ρ) :=
    fun _ _ _ => rfl
  have hcDec0 : cDec0 = liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (reSampC (fsSampFn ℓ Pt w hw0)
        (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC
            C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
            (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
              Pt ℓ).Q])))) := rfl
  refine (?_ : _)
  ·
      have hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT (slotAdV a) := hqFit.1
      have hpub_a := encode_slotAd_pub_le a
      have hdec_parts : (BitCodec.encode a).length + (BitCodec.encode ser).length + 1 ≤
          sessQueryMaxSlot ℓ n_red := by
        dsimp only [BankedSessionSpecs.slotQueryFit,
          Computational.Proofs.WordRAM.Session.LinkSlices.slotQueryFit,
          sessQueryMaxSlot,
          Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hqf ⊢
        simp only [encode_sum_inr_len, encode_prod_len (a, ((ser, tag), ctSalt)),
          encode_prod_len ((ser, tag), ctSalt), encode_prod_len (ser, tag)] at hqf
        omega
      have ⟨hloop, hR_dec, _, _⟩ := hws_step (slotAdV (ℓ := ℓ) a).2.2.2.2.1
      have hbvX := bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT
        (salt32V ctSalt) (slotAdV (ℓ := ℓ) a).2.2.2.2.1
      have hOpt0 : ∀ {α : Type} (o : Option α), o.elim 0 (fun _ => 0) = 0 :=
        fun o => by cases o <;> rfl
      rw [hcDec0]; clear hcDec0
      dsimp only [compilePureComp, compilePureExpr,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
        CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        lWireMacroBundle,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
        Computational.Proofs.ReductionDsl.MacroLift.mapTy,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotAdTy,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.lctTy,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.saltWireOps,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireOps,
        ReductionDsl.Ops.sum, Sum.elim,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireRedIface,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireIface,
        ReductionDsl.Iface.withSamp,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
        Comp.renameM, Expr.renameM,
        ReductionDsl.Expr.wkTop1]
      dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
      simp only [qFree_renameM_local, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr,
        qFree_lIdsExpr, qFree_eqWireSignalHdrExpr, qFree_fitPlainExpr,
        qFree, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
      try simp only [liftE_renameM_eq, liftE_eqWireSignalHdrExpr_eq]
      try simp only [comp_renameM_renameM]
      refine ⟨?_, ?_⟩
      · intro v hv
        revert hv
        refine wireEval_ite_cases _ _ _ _ v
          (fun _ hv => by
            cases mem_gsupp_pure hv
            simp only [lWireReach, Expr.eval, Env.get]
            exact ⟨by have := hReach.1; omega, hReach.2⟩)
          (fun _ => ?_)
        let salt0 := (slotAdV (ℓ := ℓ) a).2.2.2.2.1
        let wsRes := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt0))
          (salts.length, (salt0, salts.length) :: salts)
          (fun p => (p.2, salts))
        refine of_mem_gsupp_bind_ret A₀ _ _ _ salts v rfl ?_
        refine of_mem_gsupp_bind_ret A₀ _ _ _ salt0 v rfl ?_
        refine of_mem_gsupp_bind_ret A₀ _ _ _ wsRes v
          (by
            have hbv_eval : ∀ x y, (atomicFsOps ℓ Pt C encT).eval (.inl .bv256Eq) (x, y) = (x == y) :=
              fun _ _ => rfl
            dsimp only [wsRes, salt0, eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
            simp only [Expr.eval, Env.get, hbv_eval]
            cases (salts.take (fsQ q)).find? (fun x => x.1 == (slotAdV (ℓ := ℓ) a).2.2.2.2.1) <;>
              rfl) ?_
        refine wireEval_ite_cases _ _ _ _ v
          (fun _ hv3 => by
            refine of_mem_gsupp_bind_any A₀ _ _ _ v (fun _ hv4 => ?_) hv3
            refine of_mem_gsupp_bind_any A₀ _ _ _ v (fun _ hv5 => ?_) hv4
            refine of_mem_gsupp_bind_ret A₀ _ _ _ (wsRes.2, (aborted, didEnc)) v rfl (fun hv6 => ?_) hv5
            cases mem_gsupp_pure hv6
            exact hR_dec)
          (fun _ hv3 => by
            cases mem_gsupp_pure hv3
            exact hR_dec)
      · let xQ := 97 * (530 + sessQueryMaxSlot ℓ n_red + 64) +
          67 * fsWireAnsCap ℓ n_red .dec + 2 ^ 18 + 6
        let xPost := 2 ^ 22 + (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20) +
          (5 * fsWireAnsCap ℓ n_red .dec + 100 * ℓ + 2 ^ 16)
        have htot : 2 ^ 16 + (fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost)) ≤
            705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
          dsimp only [xQ, xPost, fsWireAnsCap, sessQueryMaxSlot,
            Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot]
          omega
        have h216 : 2 ^ 16 + 0 ≤ 705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 :=
          Nat.le_trans (by decide : 2 ^ 16 + 0 ≤ 2 ^ 33) (Nat.le_add_left _ _)
        refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine (Nat.add_le_add (b := 2 ^ 16) (d := 0) ?_ ?_).trans h216
          · dsimp only [eqSaltExpr, saltOfSlotAdExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
            simp only [exprExtra, Expr.eval, Env.get, zero_add]
            exact max_le (Nat.zero_le _) hbvX
          · simp only [exactX, exprExtra]
            exact le_rfl
        · refine (Nat.add_le_add (b := 2 ^ 16) ?_ ?_).trans htot
          · dsimp only [eqSaltExpr, saltOfSlotAdExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
            simp only [exprExtra, Expr.eval, Env.get, zero_add]
            exact max_le (Nat.zero_le _) hbvX
          · refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ salts _ rfl rfl ?_
            refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ (slotAdV (ℓ := ℓ) a).2.2.2.2.1 _ rfl rfl ?_
            refine exactX_bind_ret_add_any_le A₀ E EC₀ _ _ _ (fsQ q * 2 ^ 16) (2 ^ 19 + xQ + xPost) ?_ fun _ => ?_
            · dsimp only [eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
              simp only [exprExtra, Expr.eval, Env.get, zero_add]
              rw [hOpt0, Nat.add_zero]
              exact hloop
            · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
              · dsimp only [exprExtra]
                rw [Nat.zero_add]
                refine (exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 19 + xQ) xPost ?_ fun rOut hrOut => ?_).trans
                  (by rw [Nat.add_assoc])
                · refine exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 19) xQ ?_ fun qx hqx => ?_
                  · dsimp only [exactX, lIdsExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
                    simp only [exprExtra, Expr.eval, zero_add]
                    exact max_le
                      (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _))
                      (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT _ (List.Vector.toList_length _))
                  · rcases qx with ⟨ids, qx2⟩
                    have hqx2 : qx2 = (ser, tag) := congrArg Prod.snd (mem_gsupp_pure hqx)
                    subst qx2
                    have hLiftQ : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (g : I_R.Tag)
                        (x : (I_R.dom g).denote) (ρ : Env Γ),
                        exactX A₀ E EC₀
                          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (.query g (.var .zero))) (.cons x ρ) =
                          0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ (.inl (.inr (.inr g))) x + 6) :=
                      fun _ _ _ => rfl
                    erw [hLiftQ (g := .dec) (ids, (ser, tag))]
                    have hxq := wireQC_XQ_dec_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
                      (ids, (ser, tag))
                    dsimp only [xQ, sessQueryMaxSlot,
                      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hdec_parts hxq ⊢
                    omega
                · obtain ⟨qx, _, hrOut'⟩ := mem_gsupp_bind hrOut
                  have hA_dec : A (.inl (.inr (.inr .dec))) qx rOut :=
                    gsupp_query_inr_subset A₀ (.inr (.inr .dec)) qx hrOut'
                  refine (exactX_bind_le A₀ E EC₀ _ _ _ xPost 0 ?_ fun _ _ =>
                    exactX_bind_ret_le A₀ E EC₀ _ _ _ 0 rfl (Nat.zero_le _)).trans (Nat.add_zero _).le
                  refine exactX_bind_ret_sfx_le A₀ E EC₀ _ _ _ xPost ?_ (fun _ => rfl)
                  refine exactX_bind_ret_le A₀ E EC₀ _ _ _ xPost rfl ?_
                  refine exactX_caseOpt_le A₀ E EC₀ _ _ _ _ xPost rfl
                    (fun _ => Nat.zero_le _) (fun v hv => ?_)
                  rcases rOut with _ | ⟨hdr, raw⟩
                  · cases hv
                  · cases hv
                    have hlay := wireOtcca_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dec qx (some (hdr, raw))
                    dsimp only [A, fsWirePadA] at hA_dec
                    rw [hlay] at hA_dec
                    change (true :: (BitCodec.encode (wireSignalHdrOfV hdr) ++
                      BitCodec.encode raw)).length ≤ fsWireAnsCap ℓ n_red .dec at hA_dec
                    simp only [List.length_cons, List.length_append] at hA_dec
                    have hraw_le : (BitCodec.encode raw).length ≤ fsWireAnsCap ℓ n_red .dec := by omega
                    have hraw9 : 9 * raw.length ≤ fsWireAnsCap ℓ n_red .dec := by
                      rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_bytes_length]
                        at hraw_le
                      omega
                    have hpq9 : 9 * a.2.2.pqmsg.length ≤ sessQueryMaxSlot ℓ n_red := by
                      have h1 : (BitCodec.encode a.2.2.pqmsg).length ≤ sessQueryMaxSlot ℓ n_red := by
                        omega
                      rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_bytes_length] at h1
                      omega
                    refine exactX_bind_le A₀ E EC₀ _ _ _
                      (2 ^ 22 + (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20))
                      (5 * fsWireAnsCap ℓ n_red .dec + 100 * ℓ + 2 ^ 16) ?_ fun _ _ => ?_
                    · refine exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 22)
                        (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20) ?_ fun prHdr hprHdr => ?_
                      · refine exactX_bind_ret_le A₀ E EC₀ _ _ _ (2 ^ 22) rfl ?_
                        refine exactX_bind_ret_sfx_le A₀ E EC₀ _ _ _ (2 ^ 22) ?_ (fun _ => rfl)
                        refine exactX_bind_ret_le A₀ E EC₀ _ _ _ (2 ^ 22) rfl ?_
                        exact (hHdrSub _ (slotAdV a) hval_a rfl _ rfl).1
                      · rw [wireEval_bind] at hprHdr
                        obtain ⟨h1, hh1, hpr1⟩ := by with_reducible exact mem_gsupp_bind hprHdr
                        have hh1_eq : h1 = hdr := mem_gsupp_pure hh1
                        rw [wireEval_bind] at hpr1
                        obtain ⟨h2, hh2, hpr2⟩ := by with_reducible exact mem_gsupp_bind hpr1
                        rw [wireEval_bind] at hh2
                        obtain ⟨av1, hav1, hh2'⟩ := by with_reducible exact mem_gsupp_bind hh2
                        have hav1_eq : av1 = slotAdV a := mem_gsupp_pure hav1
                        have hav1_get : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ'),
                            (Env.cons av1 ρ').get .zero = slotAdV a := fun _ => hav1_eq
                        have hh2_eq : h2.2.1 = (slotAdV a).2.2.2.1 ∧ h2.2.2 = (slotAdV a).2.2.2.2.2 := by
                          have hmem : ∀ {α : Type} {s : Set α} {x : α}, x ∈ s → s x := fun h => h
                          with_reducible exact (hHdrSub _ (slotAdV a) hval_a rfl (Env.cons av1 _) (hav1_get _)).2 h2 (hmem hh2')
                        rw [wireEval_ret] at hpr2
                        have hprHdr_eq : prHdr = (h1, h2) := mem_gsupp_pure hpr2
                        rw [hprHdr_eq, hh1_eq]
                        exact exactX_eqWireSignalHdrExpr_le hw64 C encT A₀ EC₀ _ rfl hdr h2 a
                          hh2_eq.1 hh2_eq.2 hpq9 (by omega) _
                    · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => ?_) (fun _ => Nat.zero_le _)
                      have hfp := fitPlain_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT raw
                      have : 288 * (raw.length / 32) ≤ 9 * raw.length := by omega
                      have : (raw.length + 31) / 32 ≤ raw.length / 32 + 1 := by omega
                      have : 1377 * (2 * (ℓ / 32)) ≤ 100 * ℓ := by omega
                      change 0 + (0 + (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .fitPlain) raw)) ≤ _
                      omega
              · exact Nat.zero_le _

private theorem lWire_static_handle_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R (wireOtccaSurjR ℓ Pt w hw0)
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let EC := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0)
      (wireOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0)
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    exactX A E EC RL0.init (.cons () .nil) = 0 ∧
    (∀ (st : (Ty.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)).denote) b,
      exactX A E EC RL0.finish (.cons st (.cons b .nil)) ≤ 6) ∧
    (∀ rem t (st : (Ty.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)).denote),
      sessSlotQPred ℓ n_red t → lWireReach q (rem + 1) st →
      (∀ v, gsupp I_pad A (wireEval RL0.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) v →
        lWireReach q rem v.2) ∧
      exactX A E EC RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
        705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33) ∧
    (∀ v, gsupp I_pad A (wireEval RL0.init (.cons () .nil)) v → lWireReach q (fsQ q) v.2) := by
  let _ := hLaw; let _ := hq32
  intro hw0 I_R I_pad _ _ A E EC RL0
  let idOf := idsOf idA idB
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  let A₀ : AnsPred I_op := fun g x y => A (.inl g) x y
  let EC₀ := unpadEC I_op restL EC
  have hSupLe : ∀ {α : Type} {s : Set α} (f : α → ℕ) (M : ℕ),
      (∀ x ∈ s, f x ≤ M) → sSup (f '' s) ≤ M := by
    intro α s f M hf
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  have hInit0 : RL0.init = .ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))) := rfl
  refine ⟨by rw [hInit0]; rfl, ?_, ?_, ?_⟩
  · intro st b
    have hFinEq : RL0.finish = Comp.ite
        (Expr.ite (.fst (.snd (.var .zero))) (.bool true)
          (.and (.not (.snd (.snd (.var .zero)))) (.not (.eqN (.nat 0) (.nat 0)))))
        (Comp.bind (.ret .unit)
          (.sample (I := I_pad) ReductionDsl.UniformSamplerTag.bool .unit))
        (.ret (.var (.succ .zero))) := rfl
    rw [hFinEq]
    dsimp only [exactX, exprExtra, wireEval]
    split_ifs
    · have hxs : (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0).XS
          (ReductionDsl.UniformSamplerTag.bool : I_pad.smp.Samp) () = 0 :=
        Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS (I := I_pad)
          (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0)
          rfl ReductionDsl.UniformSamplerTag.bool ()
      simp only [max_self, zero_add]
      refine hSupLe _ 6 fun _ _ => ?_
      dsimp only [exactX, exprExtra, EC, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, Expr.eval]
      rw [hxs]
    · exact Nat.zero_le _
  · intro rem t st hQt hReach
    let σ_lw : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
    let tQ_lw : Ty (atomicSig ℓ Pt) := .sum (.prod slotAdT PlainT) (.prod slotAdT wireSaltCtT)
    let cHdl : Comp (atomicFsOps ℓ Pt C encT) I_op [σ_lw, tQ_lw]
        (.prod (slotOtccaCodec ℓ Pt).R σ_lw) :=
      liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)).handle)
    have hGsuppEq : gsupp I_pad A
        (wireEval RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) =
        gsupp I_op A₀
          (wireEval cHdl
            (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil))) :=
      gsupp_inlR_eq I_op restL A cHdl
        (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil))
    have hExactXEq : exactX A E EC RL0.handle
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) =
        exactX A₀ E EC₀ cHdl
          (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
      exactX_inlR_eq I_op restL A E EC cHdl
        (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil))
    suffices hBoth :
        (∀ v, v ∈ gsupp I_op A₀
            (wireEval cHdl
              (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
          lWireReach q rem v.2) ∧
        exactX A₀ E EC₀ cHdl
          (.cons (t := σ_lw) st (.cons (t := tQ_lw) ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
          705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 from
      ⟨fun v hv => hBoth.1 v (Eq.mp (congrFun hGsuppEq v) hv),
       le_of_eq_of_le hExactXEq hBoth.2⟩
    obtain ⟨cEnc0, hcEnc0⟩ :
        ∃ cEnc0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT PlainT, σ_lw, tQ_lw]
          (.prod (slotOtccaCodec ℓ Pt).R σ_lw),
        cEnc0 = liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
          (reSampC (fsSampFn ℓ Pt w hw0)
            (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
              (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC
                C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
                (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
                  Pt ℓ).Q])))) := ⟨_, rfl⟩
    obtain ⟨cDec0, hcDec0⟩ :
        ∃ cDec0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT wireSaltCtT, σ_lw, tQ_lw]
          (.prod (slotOtccaCodec ℓ Pt).R σ_lw),
        cDec0 = liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
          (reSampC (fsSampFn ℓ Pt w hw0)
            (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
              (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC
                C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
                (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec
                  Pt ℓ).Q])))) := ⟨_, rfl⟩
    have hHdlSplit : cHdl = Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0 := by
      rw [hcEnc0, hcDec0]; rfl
    have hWE_inl : ∀ (st' : σ_lw.denote) (qx : (Ty.prod slotAdT PlainT).denote),
        wireEval (Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0)
          (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inl qx) .nil)) =
          wireEval cEnc0 (.cons qx (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inl qx) .nil))) :=
      fun _ _ => rfl
    have hEX_inl : ∀ (st' : σ_lw.denote) (qx : (Ty.prod slotAdT PlainT).denote),
        exactX A₀ E EC₀ (Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0)
          (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inl qx) .nil)) =
          exactX A₀ E EC₀ cEnc0
            (.cons qx (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inl qx) .nil))) :=
      fun _ _ => Nat.zero_add _
    have hWE_inr : ∀ (st' : σ_lw.denote) (qy : (Ty.prod slotAdT wireSaltCtT).denote),
        wireEval (Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0)
          (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inr qy) .nil)) =
          wireEval cDec0 (.cons qy (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inr qy) .nil))) :=
      fun _ _ => rfl
    have hEX_inr : ∀ (st' : σ_lw.denote) (qy : (Ty.prod slotAdT wireSaltCtT).denote),
        exactX A₀ E EC₀ (Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0)
          (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inr qy) .nil)) =
          exactX A₀ E EC₀ cDec0
            (.cons qy (.cons (t := σ_lw) st' (.cons (t := tQ_lw) (.inr qy) .nil))) :=
      fun _ _ => Nat.zero_add _
    rw [hHdlSplit]
    rcases t with ⟨a, m⟩ | ⟨a, ct⟩
    · dsimp only [slotOtccaCodec]
      rw [hWE_inl, hEX_inl, hcEnc0]
      exact lWire_static_handle_enc_tight_x (n_red := n_red) (qep := qep) (q := q)
        hWin hPtF hℓ hW C idA idB encT rem a m st hQt hReach
    · dsimp only [slotOtccaCodec]
      rw [hWE_inr, hEX_inr, hcDec0]
      exact lWire_static_handle_dec_tight_x (n_red := n_red) (qep := qep) (q := q)
        hWin hPtF hℓ hW C idA idB encT rem a ct st hQt hReach
  · intro v hv
    rw [hInit0] at hv
    cases mem_gsupp_pure (I := I_pad) (A := A) hv
    exact ⟨by change 0 + fsQ q ≤ fsQ q; omega, fun _ h => by cases h⟩

private theorem valFitsW_idsT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (ids : IdentityKey × IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) ids := by
  have h1 : ∀ ik : IdentityKey, ValFitsW w (aEnc ℓ Pt) IdKey ik := by
    intro ik
    change Fits w (BitCodec.encode ik).length
    rw [encode_idKey_length ik]
    exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  exact ⟨h1 ids.1, h1 ids.2⟩

private theorem fsLWireRedAtomicExt_inst_eq {ℓ qR : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
        (Pt := Pt) ℓ C encT qR) =
      fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) qR := by
  have hX : Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT qR = dynFsLWireRedExt (Pt := Pt) ℓ C encT qR :=
    (if_true_eq_local hℓ _ _).symm
  have hFs : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).lWireRed =
      fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) qR :=
    if_true_eq_local hℓ _ _
  exact (congrArg (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB) hX).trans
    ((dynFsLWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB qR).trans hFs)

private theorem congr_instDynRed_reSampC_init_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : instDynRed L idA idB X = R)
    {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ → Comp O (reSampI I f) [rIn] (.prod aIn σ) → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.init)) =
      F R.σ hσR (reSampC f R.init) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.init]

private theorem congr_instDynRed_reSampC_handle_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : instDynRed L idA idB X = R)
    {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ →
      Comp O (reSampI I f) [σ, Cd.Q] (.prod Cd.R σ) → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.handle)) =
      F R.σ hσR (reSampC f R.handle) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.handle]

private theorem congr_instDynRed_reSampC_finish_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : instDynRed L idA idB X = R)
    {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ →
      Comp O (reSampI I f) [σ, aOut] out → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.finish)) =
      F R.σ hσR (reSampC f R.finish) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.finish]

private theorem lWireRed_phaseTime_sum_le {ℓ n_red qep q cI cS cF : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hcI : cI ≤ 2 ^ 27 + 2 ^ 14 * fsQ q)
    (hcS : cS ≤ 2 ^ 27 + 2 ^ 14 * fsQ q) (hcF : cF ≤ 2 ^ 27 + 2 ^ 14 * fsQ q) :
    let tI := (1 + (fsOtherTD ℓ n_red + 5)) + (35 * cI + fsSlotActualXI q) +
      (7 + (2 + fsOtherTS ℓ q)) + 1
    let tS := (fsOtherTD ℓ n_red + 5) + (35 * cS + fsSlotActualXS ℓ n_red q) +
      (7 + (2 + fsOtherTS ℓ q)) + 1
    let tF := (fsOtherTD ℓ n_red + 5) + (35 * cF + fsSlotActualXF) +
      (3 + (2 + fsOtherTS ℓ q)) + 1
    tI + fsQ q * tS + tF ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
  intro tI tS tF
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have htI_le : tI ≤ 280 * (n_red + 1) + 2 ^ 20 * (ℓ + 1) + 2 ^ 36 * (q + 3) := by
    dsimp only [tI, fsOtherTD, fsSlotActualXI, fsOtherTS]; omega
  have htF_le : tF ≤ 280 * (n_red + 1) + 2 ^ 20 * (ℓ + 1) + 2 ^ 36 * (q + 3) := by
    dsimp only [tF, fsOtherTD, fsSlotActualXF, fsOtherTS]; omega
  have htS_le : tS ≤ 1000 * (n_red + 1) + 2 ^ 21 * (ℓ + 1) + 2 ^ 36 * (q + 3) := by
    dsimp only [tS, fsOtherTD, fsSlotActualXS, fsOtherTS]; omega
  have hmul : fsQ q * tS ≤
      fsQ q * (1000 * (n_red + 1)) + fsQ q * (2 ^ 21 * (ℓ + 1)) + fsQ q * (2 ^ 36 * (q + 3)) := by
    have h1 := Nat.mul_le_mul_left (fsQ q) htS_le
    nlinarith
  have hmul_q : fsQ q * (2 ^ 36 * (q + 3)) ≤ 2 ^ 36 * (q + 3) ^ 2 := by nlinarith
  have hmul_l : fsQ q * (2 ^ 21 * (ℓ + 1)) ≤ 2 ^ 21 * (q + 2) * (ℓ + 1) := by nlinarith
  dsimp only [sessPhaseTimeSlot]
  norm_num at htI_le htF_le hmul hmul_q hmul_l ⊢
  nlinarith

private theorem lWireRed_queries_bounds {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let U_noPrim : I_pad.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
    let wPrim : I_pad.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
    let wGame : I_pad.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
    QueriesIn U_noPrim R.init ∧ QueriesIn U_noPrim R.finish ∧
    R.init.queries wPrim (fun _ => 0) = 0 ∧
    R.init.queries wGame (fun _ => 0) = 0 ∧
    R.handle.queries wPrim (fun _ => 0) ≤ 2 ∧
    R.handle.queries wGame (fun _ => 0) ≤ 1 ∧
    R.finish.queries wPrim (fun _ => 0) = 0 ∧
    R.finish.queries wGame (fun _ => 0) = 0 := by
  intro I_R I_pad R U_noPrim wPrim wGame
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
    (Pt := Pt) ℓ C encT (fsQ q)
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (elimDynRed L X₀))
  have hX_eq : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = X₀ :=
    if_true_eq_local hℓ _ _
  have hR_eq : R = R₀ := by
    dsimp only [R, R₀, dynFsLWireRed]; rw [hX_eq]
  have hPure : ∀ p : AtomicPureOp,
      qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
        (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true :=
    Computational.Proofs.WordRAM.Session.ElimDynTransferEval.emb_qFree_pure emb
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (fun _ => rfl)
  have hInitNoPrim : QueriesIn U_noPrim R.init ∧
      R.init.queries wPrim (fun _ => 0) = 0 ∧ R.init.queries wGame (fun _ => 0) = 0 := by
    rw [hR_eq]
    have hInit0 : R₀.init =
        Comp.bind (.ret (.fst (.var .zero)))
          (Comp.bind (.ret (.snd (.var (.succ .zero))))
            (Comp.bind (.ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))))
              (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
                (.var (.succ (.succ .zero)))))))) := rfl
    rw [hInit0]
    exact ⟨by dsimp only [QueriesIn]; exact ⟨trivial, trivial, trivial, trivial⟩, rfl, rfl⟩
  have hFinNoPrim : QueriesIn U_noPrim R.finish ∧
      R.finish.queries wPrim (fun _ => 0) = 0 ∧ R.finish.queries wGame (fun _ => 0) = 0 := by
    rw [hR_eq]
    have hFin0 : R₀.finish =
        Comp.bind (.ret (.snd (.var .zero)))
          (Comp.bind (.ret (.var (.succ (.succ .zero))))
            (Comp.bind (.ret (.fst (.var (.succ (.succ .zero)))))
              (Comp.ite
                (Expr.ite (.fst (.snd (.var .zero))) (.bool true)
                  (.and (.not (.snd (.snd (.var .zero)))) (.not (.eqN (.nat 0) (.nat 0)))))
                (Comp.bind (.ret .unit)
                  (.sample (I := I_pad) ReductionDsl.UniformSamplerTag.bool .unit))
                (.ret (.var (.succ .zero)))))) := rfl
    rw [hFin0]
    exact ⟨by dsimp only [QueriesIn]; exact ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩,
      rfl, rfl⟩
  let I_op_w := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL_w := padRestL ℓ Pt (WireG ℓ) fsCov
  let idOf0 := idsOf defaultIdKey defaultIdKey
  let cHdl_dyn := liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    (reSampC f (elimDynRed L X₀).handle)
  let cHdl_stat := liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q)).handle)
  let wPrim0 : I_op_w.Tag → ℕ := fun g => match g with | .inl _ => 1 | _ => 0
  let wGame0 : I_op_w.Tag → ℕ := fun g => match g with | .inr (.inr _) => 1 | _ => 0
  have hHdlQ0 : ∀ (wQ0 : I_op_w.Tag → ℕ),
      cHdl_dyn.queries wQ0 (fun _ => 0) = cHdl_stat.queries wQ0 (fun _ => 0) := by
    intro wQ0
    dsimp only [cHdl_dyn, cHdl_stat, elimDynRed, Expr.v0, Expr.v2, Expr.v3, reSampC, liftC]
    repeat rw [liftE_of_qFree_local _ _ _ _ _ rfl]
    dsimp only [Comp.queries]
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_zero]
    rw [reSampC_renameM, liftC_renameM_eq]
    refine (queries_renameM_eq wQ0 (fun _ => 0) ren3 _).trans ?_
    rw [reSampC_elimDynComp L f X₀.handle,
        liftC_elimDynComp_queries_eq L I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) hPure defaultIdKey defaultIdKey
          wQ0 (fun _ => 0) (reSampC f X₀.handle)]
    let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
    have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey
      (σ₀ := σ₀) rfl rfl
      (fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT
        defaultIdKey defaultIdKey)
      (fun _ _ c => (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c).queries wQ0 (fun _ => 0))
    exact hEq
  have hStaticQ0 : cHdl_stat.queries wPrim0 (fun _ => 0) ≤ 2 ∧
      cHdl_stat.queries wGame0 (fun _ => 0) ≤ 1 := by
    have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
        (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
    refine ⟨?_, ?_⟩
    all_goals
      dsimp only [cHdl_stat, I_op_w, I_R, wireOtccaTargetIfaceR, wireOtccaTargetIface,
        reSampI, wPrim0, wGame0, fsLWireRedAtomic, compilePureRed,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
        CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        lWireMacroBundle, compilePureComp, compilePureExpr,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
        Computational.Proofs.ReductionDsl.MacroLift.mapTy,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy,
        slotOtccaCodec, wireSaltCtV,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotAdTy,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.lctTy,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.saltWireOps,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireOps,
        ReductionDsl.Ops.sum, Sum.elim,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireRedIface,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireIface,
        ReductionDsl.Iface.withSamp,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
        Comp.renameM, Expr.renameM,
        ReductionDsl.Expr.wkTop1, reSampC, liftC, liftE, guardQ, Comp.wk1]
      simp only [qFree_renameM_local, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr,
        qFree_lIdsExpr, qFree_eqWireSignalHdrExpr, qFree_fitPlainExpr,
        qFree, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
      simp only [liftE_renameM_eq, liftE_eqWireSignalHdrExpr_eq, liftE_lHeaderExpr_eq]
      dsimp only [Comp.renameM]
      simp only [Comp.queries]
      omega
  refine ⟨hInitNoPrim.1, hFinNoPrim.1, hInitNoPrim.2.1, hInitNoPrim.2.2, ?_, ?_,
    hFinNoPrim.2.1, hFinNoPrim.2.2⟩
  · rw [hR_eq]
    refine le_of_eq_of_le
      ((queries_inlR_eq I_op_w restL_w wPrim (fun _ => 0) cHdl_dyn).trans
        ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_dyn).trans
          (hHdlQ0 wPrim0)))
      hStaticQ0.1
  · rw [hR_eq]
    refine le_of_eq_of_le
      ((queries_inlR_eq I_op_w restL_w wGame (fun _ => 0) cHdl_dyn).trans
        ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_dyn).trans
          (hHdlQ0 wGame0)))
      hStaticQ0.2

private theorem eDepth_eq_fs2 {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth e =
        Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth e := by
  intro _ _ e
  induction e <;>
    simp only [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth,
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, *]

private theorem cDepth_eq_fs2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth c =
        Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth c := by
  intro _ _ c
  induction c <;>
    simp only [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth,
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, eDepth_eq_fs2, *]

private def srcEDepth {S : Sig} {O : Ops S} (dOp : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcEDepth dOp a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b =>
      max (srcEDepth dOp a) (srcEDepth dOp b) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      srcEDepth dOp a + srcEDepth dOp b + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (srcEDepth dOp c) (max (srcEDepth dOp a) (srcEDepth dOp b)) + 1
  | _, _, .foldrB _ c a b =>
      srcEDepth dOp c + srcEDepth dOp a + srcEDepth dOp b + 1
  | _, _, .op o a => max (srcEDepth dOp a) (dOp o) + 1

private def srcCDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (dOp : O.Op → ℕ) (dSQ : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcEDepth dOp e + 1
  | _, _, .sample _ e | _, _, .query _ e => max (srcEDepth dOp e + 1) dSQ + 1
  | _, _, .bind c k => max (srcCDepth dOp dSQ c) (srcCDepth dOp dSQ k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (srcEDepth dOp b) (max (srcCDepth dOp dSQ c) (srcCDepth dOp dSQ d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (srcEDepth dOp e) (srcCDepth dOp dSQ b) + 1
  | _, _, .consumeFirstM _ l p mk =>
      max (srcEDepth dOp l) (max (srcCDepth dOp dSQ p) (srcEDepth dOp mk)) + 1
  | _, _, .foldM _ l z f =>
      max (srcEDepth dOp l) (max (srcEDepth dOp z) (srcCDepth dOp dSQ f)) + 1

private theorem eDepth_compilePureExpr_le_src {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (dOp : O₁.Op → ℕ)
    (hOp : ∀ o, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (M.opMacro o) ≤ dOp o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (compilePureExpr M e) ≤
        srcEDepth dOp e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    exact le_rfl
  | op o a iha =>
    have ho := hOp o
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth,
      srcEDepth, ReductionDsl.Expr.wkTop1,
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth_renameM]
    omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    omega
  | foldrB _ c a b ihc iha ihb =>
    simp only [compilePureExpr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, srcEDepth]
    omega

private theorem cDepth_compilePureComp_le_src {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂)
    (dOp : O₁.Op → ℕ) (dSQ : ℕ)
    (hOp : ∀ o, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (M.opMacro o) ≤ dOp o)
    (hSamp : ∀ s, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth (M.sampMacro s) ≤ dSQ)
    (hQuery : ∀ g, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth (M.queryMacro g) ≤ dSQ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth (compilePureComp M c) ≤
        srcCDepth dOp dSQ c := by
  have he : ∀ {Γ₀ : List (Ty S₁)} {t₀ : Ty S₁} (e : Expr O₁ Γ₀ t₀),
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (compilePureExpr M e) ≤
        srcEDepth dOp e :=
    fun e => eDepth_compilePureExpr_le_src M dOp hOp e
  intro Γ t c
  induction c with
  | ret e =>
    have h1 := he e
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega
  | sample s e =>
    have h1 := he e; have hs := hSamp s
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_renameM]
    omega
  | query g e =>
    have h1 := he e; have hq := hQuery g
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_renameM]
    omega
  | bind c k ihc ihk =>
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := he b
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    have h1 := he e
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega
  | consumeFirstM _ l p mk ihp =>
    have hl := he l; have hm := he mk
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega
  | foldM _ l z f ihf =>
    have hl := he l; have hz := he z
    simp only [compilePureComp, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, srcCDepth]
    omega

private theorem cDepth_castHandle_local {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {σ Q₁ R₁ Q₂ R₂ : Ty S}
    (hQ : Q₁ = Q₂) (hR : R₁ = R₂) (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle hQ hR c) =
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth c := by
  cases hQ; cases hR; rfl

private theorem lWire_static_cDepth_bounds {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ qR : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR
    Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth R_st.init ≤ 20 ∧
    Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth R_st.handle ≤ 120 ∧
    Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth R_st.finish ≤ 30 := by
  intro R_st
  let M := lWireMacroBundle (Pt := Pt) C ℓ encT idOf
  let dOp : (Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.saltWireOps
      C clampedProtoSignalCodec ℓ encT idOf 1).Op → ℕ := fun o =>
    match o with
    | .inl .saltOf | .inr (.inl .saltOf)
    | .inl .eqSalt | .inr (.inl .eqSalt)
    | .inr (.inr .idsOf) | .inr (.inr .hdrOf)
    | .inr (.inr .eqHdr) | .inr (.inr .fitPlainOp) => 25
    | o => Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (M.opMacro o)
  have hr : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (y : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (y.renameM ξ) =
        Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth y :=
    fun ξ y => Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth_renameM y ξ
  have hOp : ∀ o, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth (M.opMacro o) ≤ dOp o := by
    rintro (op1 | op2 | op3)
    · cases op1 with
      | saltOf | eqSalt =>
        dsimp only [M, lWireMacroBundle,
          Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          saltOfSlotAdExpr, eqSaltExpr, opPure, dOp,
          Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
        omega
      | _ => exact le_rfl
    · cases op2 with
      | saltOf | eqSalt =>
        dsimp only [M, lWireMacroBundle,
          Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          saltOfSlotAdExpr, eqSaltExpr, opPure, dOp,
          Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
        omega
      | _ => exact le_rfl
    · cases op3 with
      | idsOf | hdrOf | eqHdr | fitPlainOp =>
        dsimp only [M, lWireMacroBundle,
          Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          lIdsExpr, lHeaderExpr, eqWireSignalHdrExpr, optBytesEqExpr, fitPlainExpr, pkLitExpr,
          opPure, opPtEncPk, ReductionDsl.Expr.wkTop1, dOp,
          Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
        try simp only [hr, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
        omega
  have hSamp : ∀ s, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth (M.sampMacro s) ≤ 5 := by
    intro s
    cases s with
    | inl e => exact nomatch e
    | inr u =>
      cases u with
      | bool | index _ =>
        dsimp only [M, lWireMacroBundle,
          Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth,
          Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
        omega
      | base e => exact nomatch e
  have hQuery : ∀ g, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth (M.queryMacro g) ≤ 5 := by
    intro g
    cases g <;>
      (dsimp only [M, lWireMacroBundle,
        Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth,
        Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth]
       omega)
  refine ⟨(cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans ?_, ?_,
    (cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans ?_⟩
  · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg, srcCDepth, srcEDepth]
    omega
  · dsimp only [R_st, fsLWireRedAtomic, compilePureRed]
    rw [cDepth_castHandle_local]
    refine (cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans ?_
    dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
      CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
      CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
      CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
      CryptoGames.Ratchet.LibsignalInst.Costed.orE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, dOp,
      srcCDepth, srcEDepth]
    omega
  · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
      CryptoGames.Ratchet.LibsignalInst.Costed.orE,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC, Expr.v0, Expr.v1,
      srcCDepth, srcEDepth]
    omega

private theorem lWire_atomic_qFit_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let Q_l := lWireQ (Pt := Pt) ℓ w n_red hw0 C encT
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let σ₀ := Ty.prod (S := atomicSig ℓ Pt) (.list (.prod BV256 .nat)) (.prod .bool .bool)
    ∃ Reach_rt : IdentityKey → IdentityKey → ℕ → σ₀.denote → Prop,
      ∀ idA idB,
        let Rl := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
          (reSampR (fsSampFn ℓ Pt w hw0)
            (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
        compFitsW w (aEnc ℓ Pt) A Rl.init (.cons () .nil) ∧
        (∀ rem t st, Q_in t → Reach_rt idA idB (rem + 1) st →
          compFitsW w (aEnc ℓ Pt) A Rl.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach_rt idA idB rem st →
          compFitsW w (aEnc ℓ Pt) A Rl.finish (.cons st (.cons b .nil))) ∧
        compQFit A Q_l Rl.init (.cons () .nil) ∧
        (∀ rem t st, Q_in t → Reach_rt idA idB (rem + 1) st →
          compQFit A Q_l Rl.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach_rt idA idB rem st →
          compQFit A Q_l Rl.finish (.cons st (.cons b .nil))) ∧
        (∀ v ∈ gsupp I_pad A (wireEval Rl.init (.cons () .nil)),
          Reach_rt idA idB (fsQ q) v.2) ∧
        (∀ rem t st, rem < fsQ q → Q_in t → Reach_rt idA idB (rem + 1) st →
          ∀ v ∈ gsupp I_pad A (wireEval Rl.handle
              (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            (match t with
             | .inl _ => match v.1 with
               | .inl o => ∀ ct, o = some ct →
                   (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤
                     48 * ℓ + 2 ^ 23 - 1
               | .inr _ => False
             | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            Reach_rt idA idB rem v.2) := by
  intro hw0 hI I_R I_pad _ _ A Q_l Q_in σ₀
  have hex : ∀ idA idB : IdentityKey,
      let Rl := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
      ∃ Reach : ℕ → σ₀.denote → Prop,
        compFitsW w (aEnc ℓ Pt) A Rl.init (.cons () .nil) ∧
        (∀ rem t st, Q_in t → Reach (rem + 1) st →
          compFitsW w (aEnc ℓ Pt) A Rl.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach rem st →
          compFitsW w (aEnc ℓ Pt) A Rl.finish (.cons st (.cons b .nil))) ∧
        compQFit A Q_l Rl.init (.cons () .nil) ∧
        (∀ rem t st, Q_in t → Reach (rem + 1) st →
          compQFit A Q_l Rl.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach rem st →
          compQFit A Q_l Rl.finish (.cons st (.cons b .nil))) ∧
        (∀ v ∈ gsupp I_pad A (wireEval Rl.init (.cons () .nil)),
          Reach (fsQ q) v.2) ∧
        (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
          ∀ v ∈ gsupp I_pad A (wireEval Rl.handle
              (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            (match t with
             | .inl _ => match v.1 with
               | .inl o => ∀ ct, o = some ct →
                   (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤
                     48 * ℓ + 2 ^ 23 - 1
               | .inr _ => False
             | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            Reach rem v.2) := by
    intro idA idB
    have h0 := lWire_step_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red) (qep := qep)
      (q := q) hWin hLaw hPtF C idA idB encT hℓ hq32 hW
    dsimp only at h0
    have hFsEq : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
        (fsQ q)).lWireRed = fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) :=
      if_true_eq_local hℓ _ _
    rw [hFsEq] at h0
    obtain ⟨Reach, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
    exact ⟨Reach, h1, h2, h3, h4, h5, h6, h7, h8⟩
  choose Reach_rt hSpec using fun (p : IdentityKey × IdentityKey) => hex p.1 p.2
  exact ⟨fun idA idB => Reach_rt (idA, idB), fun idA idB => hSpec (idA, idB)⟩

private theorem lWireRed_dyn_cost_and_layout {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let E := fsEMF0 ℓ Pt C encT w
    let sc := fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0
    let qc := wireOtccaQC ℓ Pt C encT w hw0 n_red
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let C_max := 2 ^ 27 + 2 ^ 14 * fsQ q
    (R.init.cost ≤ C_max ∧ R.handle.cost ≤ C_max ∧ R.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish)) := by
  intro hw0 I_R E sc qc EC R C_max
  have hw64 : 64 ≤ w := hWin.1
  let f := fsSampFn ℓ Pt w hw0
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
    (Pt := Pt) ℓ C encT (fsQ q)
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (elimDynRed L X₀))
  have hX_eq' : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = X₀ :=
    if_true_eq_local hℓ _ _
  have hR_eq : R = R₀ := by
    dsimp only [R, R₀, L, dynFsLWireRed]; rw [hX_eq']
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  have hInst0 := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q)
    hℓ C encT defaultIdKey defaultIdKey
  have hMaxLIds := maxLIdsC_fsLWireRedAtomicExt_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q) C encT
  have hR0_init_eq : R₀.init =
      Comp.bind (.ret (.fst (.var .zero)))
        (Comp.bind (.ret (.snd (.var (.succ .zero))))
          (Comp.bind
            ((Comp.inlR I_op restL
                (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                  (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
                  (elimDynComp L (reSampC f X₀.init)))).renameM ren2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))))))) := by
    dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v1, Expr.v2]
    dsimp only [reSampC, liftC, Comp.inlR]
    repeat rw [liftE_of_qFree_local _ _ _ _ _ rfl]
    dsimp only [Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.init]
  have hR0_hdl_eq : R₀.handle =
      Comp.bind (.ret (.snd (.var .zero)))
        (Comp.bind (.ret (.var (.succ (.succ .zero))))
          (Comp.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            (Comp.bind
              ((Comp.inlR I_op restL
                  (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                     (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
                    (elimDynComp L (reSampC f X₀.handle)))).renameM ren3)
              (.ret (.pair (.fst (.var .zero))
                (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))))) := by
    dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v2, Expr.v3]
    dsimp only [reSampC, liftC, Comp.inlR]
    repeat rw [liftE_of_qFree_local _ _ _ _ _ rfl]
    dsimp only [Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.handle]
  have hR0_fin_eq : R₀.finish =
      Comp.bind (.ret (.snd (.var .zero)))
        (Comp.bind (.ret (.var (.succ (.succ .zero))))
          (Comp.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            ((Comp.inlR I_op restL
                (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
                  (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
                  (elimDynComp L (reSampC f X₀.finish)))).renameM ren3))) := by
    dsimp only [R₀, elimDynRed, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
      Expr.v0, Expr.v2]
    dsimp only [reSampC, liftC, Comp.inlR]
    repeat rw [liftE_of_qFree_local _ _ _ _ _ rfl]
    dsimp only [Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, inlR_renameM_comm, reSampC_elimDynComp L f X₀.finish]
  have hexpr_cost : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
      (v0 : Var Γ (.prod a b)) (v1 : Var Γ c),
      (Expr.pair (O := atomicFsOps ℓ Pt C encT) (.fst (.var v0))
        (.pair (.snd (.var v0)) (.var v1))).cost = 7 := fun _ _ => rfl
  have hexpr_eDepth : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
      (v0 : Var Γ (.prod a b)) (v1 : Var Γ c),
      Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth
        (Expr.pair (O := atomicFsOps ℓ Pt C encT) (.fst (.var v0))
          (.pair (.snd (.var v0)) (.var v1))) = 4 := fun _ _ => rfl
  have hcI : R.init.cost ≤ C_max := by
    rw [hR_eq, hR0_init_eq]
    dsimp only [Comp.cost, Expr.cost]
    erw [compCost_renameM_eq, cost_inlR, hexpr_cost]
    have htr := cost_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
      (reSampC f X₀.init)
    have hEq := congr_instDynRed_reSampC_init_sigma L f defaultIdKey defaultIdKey
      (σ₀ := σ₀) rfl rfl hInst0
      (fun _ _ c => (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c).cost)
    rw [maxLIdsC_reSampC_eq_local, hMaxLIds.1, hEq] at htr
    have hst := lWire_init_cost (Pt := Pt) (ℓ := ℓ) hw0 C encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)
    dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed] at hst
    rw [cost_inlR] at hst
    dsimp only [L, f, I_R, Expr.cost, C_max] at htr hst ⊢; omega
  have hcS : R.handle.cost ≤ C_max := by
    rw [hR_eq, hR0_hdl_eq]
    dsimp only [Comp.cost, Expr.cost]
    erw [compCost_renameM_eq, cost_inlR, hexpr_cost]
    have htr := cost_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
      (reSampC f X₀.handle)
    have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey
      (σ₀ := σ₀) rfl rfl hInst0
      (fun _ _ c => (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c).cost)
    rw [maxLIdsC_reSampC_eq_local, hEq] at htr
    have hst := lWire_handle_cost (Pt := Pt) hw0 hℓ C encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)
    dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed] at hst
    rw [cost_inlR] at hst
    have hm := hMaxLIds.2.1
    dsimp only [X₀, L, f, I_R, Expr.cost, C_max] at hm htr hst ⊢; omega
  have hcF : R.finish.cost ≤ C_max := by
    rw [hR_eq, hR0_fin_eq]
    dsimp only [Comp.cost, Expr.cost]
    erw [compCost_renameM_eq, cost_inlR]
    have htr := cost_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
      (reSampC f X₀.finish)
    have hEq := congr_instDynRed_reSampC_finish_sigma L f defaultIdKey defaultIdKey
      (σ₀ := σ₀) rfl rfl hInst0
      (fun _ _ c => (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c).cost)
    rw [maxLIdsC_reSampC_eq_local, hMaxLIds.2.2, hEq] at htr
    have hst := lWire_finish_cost (Pt := Pt) (ℓ := ℓ) hw0 C encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)
    dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed] at hst
    rw [cost_inlR] at hst
    dsimp only [L, f, I_R, Expr.cost, C_max] at htr hst ⊢; omega
  have hExtR : ExtR 7 E := fsEMF0_extR ℓ Pt C encT w hw64
  have hscR := (fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) (J := I_R) (C_R := 7) hw0 (by decide)).req_le
  have hsc5 : ∀ s, sc.rS s ≤ 5 := fun s => by dsimp only [sc]; have := hscR s; omega
  have hqc5 : ∀ g, qc.rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · exact (by decide : 1 ≤ 5)
    · exact nomatch hs
    · exact (by decide : 1 ≤ 5)
    · exact (by decide : 1 ≤ 5)
  have hStD := lWire_static_cDepth_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q)
    C encT (idsOf defaultIdKey defaultIdKey)
  have hLI : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) := by
    refine ⟨by decide, by dsimp only [fsFB, fsHB]; omega, ?_⟩
    have h1 := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compReq_asm_le_cDepth
      E hExtR sc qc hsc5 hqc5 R.init
    have h2 : Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth R.init ≤ 500 := by
      rw [hR_eq, hR0_init_eq]
      dsimp only [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth,
        Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth]
      erw [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_renameM,
          Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_inlR, hexpr_eDepth]
      have htr := Computational.Proofs.WordRAM.Session.ElimDynTransferEval.cDepth_liftC_elimDynComp_le
        emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
        (reSampC f X₀.init)
      have hEq := congr_instDynRed_reSampC_init_sigma L f defaultIdKey defaultIdKey
        (σ₀ := σ₀) rfl rfl hInst0
        (fun _ _ c => Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c))
      rw [hEq] at htr
      conv at htr =>
        rhs
        rw [cDepth_eq_fs2]
        dsimp only [I_R, wireOtccaTargetIfaceR]
        rw [Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_reSampC]
      have hl := Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_le
        (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ))
        (Computational.Proofs.WordRAM.Session.FsSim2Base.fsTbl_postE_eDepth_le C encT _)
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).init
      have hd := hStD.1
      dsimp only [L] at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
          (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).init) = d1 at htr hl
      generalize Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC f X₀.init))) = d0 at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).init = d2 at hl hd
      omega
    exact (Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_left 7 h2))
      (fsFB ℓ n_red + fsDst)).trans (by dsimp only [fsHB, fsFB, fsDst]; omega)
  have hLS : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handle) := by
    refine ⟨by decide, by dsimp only [fsFB, fsHB]; omega, ?_⟩
    have h1 := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compReq_asm_le_cDepth
      E hExtR sc qc hsc5 hqc5 R.handle
    have h2 : Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth R.handle ≤ 2500 := by
      rw [hR_eq, hR0_hdl_eq]
      dsimp only [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth,
        Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth]
      erw [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_renameM,
          Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_inlR, hexpr_eDepth]
      have htr := Computational.Proofs.WordRAM.Session.ElimDynTransferEval.cDepth_liftC_elimDynComp_le
        emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
        (reSampC f X₀.handle)
      have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey
        (σ₀ := σ₀) rfl rfl hInst0
        (fun _ _ c => Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c))
      rw [hEq] at htr
      conv at htr =>
        rhs
        rw [cDepth_eq_fs2]
        dsimp only [I_R, wireOtccaTargetIfaceR]
        rw [Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_reSampC]
      have hl := Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_le
        (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ))
        (Computational.Proofs.WordRAM.Session.FsSim2Base.fsTbl_postE_eDepth_le C encT _)
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).handle
      have hd := hStD.2.1
      dsimp only [L] at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
          (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).handle) = d1 at htr hl
      generalize Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC f X₀.handle))) = d0 at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).handle = d2 at hl hd
      omega
    exact (Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_left 7 h2))
      (fsFB ℓ n_red + fsDst)).trans (by dsimp only [fsHB, fsFB, fsDst]; omega)
  have hLF : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish) := by
    refine ⟨by decide, by dsimp only [fsFB, fsHB]; omega, ?_⟩
    have h1 := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compReq_asm_le_cDepth
      E hExtR sc qc hsc5 hqc5 R.finish
    have h2 : Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth R.finish ≤ 700 := by
      rw [hR_eq, hR0_fin_eq]
      dsimp only [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth,
        Computational.Proofs.WordRAM.Session.ElimDynTransferBase.eDepth]
      erw [Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_renameM,
          Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth_inlR]
      have htr := Computational.Proofs.WordRAM.Session.ElimDynTransferEval.cDepth_liftC_elimDynComp_le
        emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) defaultIdKey defaultIdKey
        (reSampC f X₀.finish)
      have hEq := congr_instDynRed_reSampC_finish_sigma L f defaultIdKey defaultIdKey
        (σ₀ := σ₀) rfl rfl hInst0
        (fun _ _ c => Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c))
      rw [hEq] at htr
      conv at htr =>
        rhs
        rw [cDepth_eq_fs2]
        dsimp only [I_R, wireOtccaTargetIfaceR]
        rw [Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_reSampC]
      have hl := Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_le
        (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ))
        (Computational.Proofs.WordRAM.Session.FsSim2Base.fsTbl_postE_eDepth_le C encT _)
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).finish
      have hd := hStD.2.2
      dsimp only [L] at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
          (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).finish) = d1 at htr hl
      generalize Computational.Proofs.WordRAM.Session.ElimDynTransferBase.cDepth
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC f X₀.finish))) = d0 at htr ⊢
      generalize Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q)).finish = d2 at hl hd
      omega
    exact (Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_left 7 h2))
      (fsFB ℓ n_red + fsDst)).trans (by dsimp only [fsHB, fsFB, fsDst]; omega)
  exact ⟨⟨hcI, hcS, hcF⟩, hLI, hLS, hLF⟩

private noncomputable def lWireRtReach {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    IdentityKey → IdentityKey → ℕ →
      (Ty.prod (S := atomicSig ℓ Pt) (.list (.prod BV256 .nat)) (.prod .bool .bool)).denote → Prop :=
  Classical.choose
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)

private theorem lWireR0_sigma_eq {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0)
        (elimDynRed (pureOpLiftFs ℓ Pt C encT)
          (Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
            (Pt := Pt) ℓ C encT (fsQ q))))).σ =
      Ty.prod (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) (IdsT ℓ Pt) := rfl

private theorem lWireX0_sigma_eq {ℓ q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    (Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)).σ =
      Ty.prod (.list (.prod BV256 .nat)) (.prod .bool .bool) := rfl

private theorem lWireRst_sigma_eq {ℓ q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).σ =
      Ty.prod (.list (.prod BV256 .nat)) (.prod .bool .bool) := rfl

private theorem lWireRL0_sigma_eq {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0)
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))).σ =
      Ty.prod (.list (.prod BV256 .nat)) (.prod .bool .bool) := rfl

private theorem mem_gsupp_elimDyn_red_init {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type}
    (W : OracleSpec ιW) {G : OracleSpec κ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G} {rInX rInR aIn σ₀ : Ty (atomicSig ℓ Pt)}
    (hrIn : rInX = rInR) (f : SampFn I) (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rInX aIn .bool .bool}
    {R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rInR aIn .bool .bool}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X) R)
    (A : AnsPred (fsPadIface ℓ Pt C encT W (reSampI I f)))
    (hσ0 : (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ = Ty.prod σ₀ (IdsT ℓ Pt))
    (hσRL : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ = σ₀)
    (xIn : (dynInTy rInX).denote) (hxIds : xIn.1 = (idA, idB))
    (uR : rInR.denote) (hu : HEq xIn.2 uR)
    (v : (Ty.prod aIn (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ).denote)
    (hv : v ∈ gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).init
        (.cons xIn .nil))) :
    (hσ0 ▸ v.2).2 = (idA, idB) ∧
    gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).init
        (.cons uR .nil))
      (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1) := by
  subst hrIn; cases hu; cases h; cases hσX
  have hhR : hσR = rfl := Subsingleton.elim _ _; subst hhR
  have hh0 : hσ0 = rfl := Subsingleton.elim _ _; subst hh0
  have hhRL : hσRL = rfl := Subsingleton.elim _ _; subst hhRL
  let L := pureOpLiftFs ℓ Pt C encT
  let I_R := reSampI I f
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
  let restL := padRestL ℓ Pt W fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  obtain ⟨hInitEq, _, _⟩ := elimDynRed_fsLiftRest1_eqs (W := W) C encT f X
  rw [hInitEq] at hv
  obtain ⟨ids1, hids1, hv1⟩ := mem_gsupp_bind hv
  have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hxIds; subst h1
  obtain ⟨u1, hu1, hv2⟩ := mem_gsupp_bind hv1
  have hu1_eq : u1 = xIn.2 := mem_gsupp_pure hu1; subst hu1_eq
  obtain ⟨v0, hv0, hv3⟩ := mem_gsupp_bind hv2
  have hv_eq : v = (v0.1, (v0.2, (idA, idB))) := mem_gsupp_pure hv3
  subst hv_eq
  refine ⟨rfl, ?_⟩
  have hRen : ∀ ⦃u⦄ (vr : Var ([rInX] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := rInX) xIn.2 (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil))).get (ren2 vr) =
        (appendEnv (.cons (t := rInX) xIn.2 .nil) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get vr := by
    intro _ vr
    cases vr with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 => exact nomatch v2
  have h1 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
      (wireEval ((Comp.inlR I_op restL
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (elimDynComp L (reSampC f X.init)))).renameM ren2)
        (.cons (t := rInX) xIn.2 (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil)))) =
      gsupp I_op (fun g x y => A_add (.inl g) x y)
        (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (instDynComp L idA idB (reSampC f X.init)))
          (.cons (t := rInX) xIn.2 .nil)) := by
    change gsupp (Iface.addRest I_op restL) A_add (wireEval (I := Iface.addRest I_op restL) _ _) = _
    rw [wireEval_renameM_eq (I := Iface.addRest I_op restL) ren2 _ hRen,
        gsupp_inlR_eq I_op restL A_add,
        wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R
          (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (fun _ => rfl) idA idB (reSampC f X.init) (.cons (t := rInX) xIn.2 .nil)]
  have h2 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).init
        (.cons (t := rInX) xIn.2 .nil)) =
      gsupp I_op (fun g x y => A_add (.inl g) x y)
        (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (instDynComp L idA idB (reSampC f X.init)))
          (.cons (t := rInX) xIn.2 .nil)) := by
    have h0 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).init
          (.cons (t := rInX) xIn.2 .nil)) =
        gsupp I_op (fun g x y => A_add (.inl g) x y)
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (reSampC f (instDynRed L idA idB X).init))
            (.cons (t := rInX) xIn.2 .nil)) :=
      gsupp_inlR_eq I_op restL A_add _ (.cons (t := rInX) xIn.2 .nil)
    rw [h0]; dsimp only [instDynRed]
    rw [reSampC_instDynComp L f idA idB X.init]
  exact h2.symm ▸ (h1 ▸ hv0)

private theorem mem_gsupp_elimDyn_red_handle {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type}
    (W : OracleSpec ιW) {G : OracleSpec κ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G} {rInX rInR aIn σ₀ : Ty (atomicSig ℓ Pt)}
    (hrIn : rInX = rInR) (f : SampFn I) (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rInX aIn .bool .bool}
    {R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rInR aIn .bool .bool}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X) R)
    (A : AnsPred (fsPadIface ℓ Pt C encT W (reSampI I f)))
    (s : (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ.denote)
    (hσ0 : (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ = Ty.prod σ₀ (IdsT ℓ Pt))
    (hσRL : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ = σ₀)
    (hs : (hσ0 ▸ s).2 = (idA, idB))
    (stR : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ.denote)
    (hstR : HEq (hσ0 ▸ s).1 stR)
    (qv : Cd.Q.denote)
    (v : (Ty.prod Cd.R (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ).denote)
    (hv : v ∈ gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).handle
        (.cons s (.cons qv .nil)))) :
    (hσ0 ▸ v.2).2 = (idA, idB) ∧
    gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).handle
        (.cons stR (.cons qv .nil)))
      (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1) := by
  subst hrIn; cases h; cases hσX
  have hhR : hσR = rfl := Subsingleton.elim _ _; subst hhR
  have hh0 : hσ0 = rfl := Subsingleton.elim _ _; subst hh0
  have hhRL : hσRL = rfl := Subsingleton.elim _ _; subst hhRL
  cases hstR
  let L := pureOpLiftFs ℓ Pt C encT
  let I_R := reSampI I f
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
  let restL := padRestL ℓ Pt W fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  obtain ⟨_, hHdlEq, _⟩ := elimDynRed_fsLiftRest1_eqs (W := W) C encT f X
  rw [hHdlEq] at hv
  obtain ⟨ids1, hids1, hv1⟩ := mem_gsupp_bind hv
  have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hs; subst h1
  obtain ⟨qv1, hqv1, hv2⟩ := mem_gsupp_bind hv1
  cases mem_gsupp_pure hqv1
  obtain ⟨st1, hst1, hv3⟩ := mem_gsupp_bind hv2
  cases mem_gsupp_pure hst1
  obtain ⟨v0, hv0, hv4⟩ := mem_gsupp_bind hv3
  have hv_eq : v = (v0.1, (v0.2, (idA, idB))) := mem_gsupp_pure hv4
  subst hv_eq
  refine ⟨rfl, ?_⟩
  have hRen : ∀ ⦃u⦄ (vr : Var ([X.σ, Cd.Q] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := X.σ) s.1 (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons s (.cons qv .nil))))).get (ren3 vr) =
        (appendEnv (.cons (t := X.σ) s.1 (.cons qv .nil)) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get vr := by
    intro _ vr
    cases vr with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 =>
        cases v2 with
        | zero => rfl
        | succ v3 => exact nomatch v3
  have h1 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
      (wireEval ((Comp.inlR I_op restL
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (elimDynComp L (reSampC f X.handle)))).renameM ren3)
        (.cons (t := X.σ) s.1 (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
          (.cons s (.cons qv .nil)))))) =
      gsupp I_op (fun g x y => A_add (.inl g) x y)
        (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (instDynComp L idA idB (reSampC f X.handle)))
          (.cons (t := X.σ) s.1 (.cons qv .nil))) := by
    change gsupp (Iface.addRest I_op restL) A_add (wireEval (I := Iface.addRest I_op restL) _ _) = _
    rw [wireEval_renameM_eq (I := Iface.addRest I_op restL) ren3 _ hRen,
        gsupp_inlR_eq I_op restL A_add,
        wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R
          (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (fun _ => rfl) idA idB (reSampC f X.handle) (.cons (t := X.σ) s.1 (.cons qv .nil))]
  have h2 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
      (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).handle
        (.cons (t := X.σ) s.1 (.cons qv .nil))) =
      gsupp I_op (fun g x y => A_add (.inl g) x y)
        (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
          (instDynComp L idA idB (reSampC f X.handle)))
          (.cons (t := X.σ) s.1 (.cons qv .nil))) := by
    have h0 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).handle
          (.cons (t := X.σ) s.1 (.cons qv .nil))) =
        gsupp I_op (fun g x y => A_add (.inl g) x y)
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (reSampC f (instDynRed L idA idB X).handle))
            (.cons (t := X.σ) s.1 (.cons qv .nil))) :=
      gsupp_inlR_eq I_op restL A_add _ (.cons (t := X.σ) s.1 (.cons qv .nil))
    rw [h0]; dsimp only [instDynRed]
    rw [reSampC_instDynComp L f idA idB X.handle]
  exact h2.symm ▸ (h1 ▸ hv0)

private theorem compFitsW_elimDyn_red_init {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {C : Crypto}
    {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rInX rInR aIn σ₀ : Ty (atomicSig ℓ Pt)} (hrIn : rInX = rInR)
    (f : SampFn I) (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rInX aIn .bool .bool}
    {R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rInR aIn .bool .bool}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X) R)
    (A : AnsPred (fsPadIface ℓ Pt C encT W (reSampI I f)))
    (hσRL : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ = σ₀)
    (xIn : (dynInTy rInX).denote) (hxIds : xIn.1 = (idA, idB))
    (uR : rInR.denote) (hu : HEq xIn.2 uR)
    (hFitsIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) xIn.1)
    (hFitsX : ValFitsW w (aEnc ℓ Pt) rInX xIn.2)
    (hCF : compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).init (.cons uR .nil))
    (hPost : ∀ v0 : (Ty.prod aIn (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ).denote,
      gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).init (.cons uR .nil)) v0 →
      ValFitsW w (aEnc ℓ Pt) aIn v0.1 ∧ ValFitsW w (aEnc ℓ Pt) σ₀ (hσRL ▸ v0.2)) :
    compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).init
      (.cons xIn .nil) := by
  subst hrIn; cases hu; cases h; cases hσX
  have hhR : hσR = rfl := Subsingleton.elim _ _; subst hhR
  have hhRL : hσRL = rfl := Subsingleton.elim _ _; subst hhRL
  let L := pureOpLiftFs ℓ Pt C encT
  let I_R := reSampI I f
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
  let restL := padRestL ℓ Pt W fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  obtain ⟨hInitEq, _, _⟩ := elimDynRed_fsLiftRest1_eqs (W := W) C encT f X
  have hRen : ∀ ⦃u⦄ (vr : Var ([rInX] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := rInX) xIn.2 (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil))).get (ren2 vr) =
        (appendEnv (.cons (t := rInX) xIn.2 .nil) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get vr := by
    intro _ vr
    cases vr with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 => exact nomatch v2
  rw [hInitEq]
  refine ⟨trivial, fun ids1 hids1 => ?_⟩
  have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hxIds; subst h1
  refine ⟨hxIds ▸ hFitsIds, trivial, fun u1 hu1 => ?_⟩
  have h2 : u1 = xIn.2 := mem_gsupp_pure hu1; subst h2
  refine ⟨hFitsX, ?_, fun v0 hv0 => ?_⟩
  · change compFitsW (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add _ _
    rw [compFitsW_renameM_iff (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add ren2 _ hRen,
        compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
    refine compFitsW_liftC_elimDynComp (pureOpEmbFs ℓ Pt C encT) hWin I_R
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
      (fun _ => rfl) A₀ idA idB (reSampC f X.init) (.cons xIn.2 .nil) ?_
    have h0 := (compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add
      (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
        (reSampC f (instDynRed L idA idB X).init)) (.cons xIn.2 .nil)).1 hCF
    dsimp only [instDynRed] at h0
    rwa [reSampC_instDynComp L f idA idB X.init] at h0
  · have h1g : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval ((Comp.inlR I_op restL
          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (elimDynComp L (reSampC f X.init)))).renameM ren2)
          (.cons (t := rInX) xIn.2 (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil)))) =
        gsupp I_op A₀
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (instDynComp L idA idB (reSampC f X.init)))
            (.cons (t := rInX) xIn.2 .nil)) := by
      change gsupp (Iface.addRest I_op restL) A_add (wireEval (I := Iface.addRest I_op restL) _ _) = _
      rw [wireEval_renameM_eq (I := Iface.addRest I_op restL) ren2 _ hRen,
          gsupp_inlR_eq I_op restL A_add,
          wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R
            (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (fun _ => rfl) idA idB (reSampC f X.init) (.cons (t := rInX) xIn.2 .nil)]
    have h2g : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).init
          (.cons (t := rInX) xIn.2 .nil)) =
        gsupp I_op A₀
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (instDynComp L idA idB (reSampC f X.init)))
            (.cons (t := rInX) xIn.2 .nil)) := by
      have h0 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
          (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).init
            (.cons (t := rInX) xIn.2 .nil)) =
          gsupp I_op A₀
            (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
              (reSampC f (instDynRed L idA idB X).init))
              (.cons (t := rInX) xIn.2 .nil)) :=
        gsupp_inlR_eq I_op restL A_add _ (.cons (t := rInX) xIn.2 .nil)
      rw [h0]; dsimp only [instDynRed]
      rw [reSampC_instDynComp L f idA idB X.init]
    have hv0' : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).init
          (.cons (t := rInX) xIn.2 .nil)) v0 := h2g.symm ▸ (h1g ▸ hv0)
    exact ⟨hPost v0 hv0', trivial, trivial, trivial⟩

private theorem compFitsW_elimDyn_red_handle {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {C : Crypto}
    {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rInX rInR aIn σ₀ : Ty (atomicSig ℓ Pt)} (hrIn : rInX = rInR)
    (f : SampFn I) (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rInX aIn .bool .bool}
    {R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rInR aIn .bool .bool}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀)
    (h : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X) R)
    (A : AnsPred (fsPadIface ℓ Pt C encT W (reSampI I f)))
    (s : (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ.denote)
    (hσ0 : (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).σ = Ty.prod σ₀ (IdsT ℓ Pt))
    (hσRL : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ = σ₀)
    (hs : (hσ0 ▸ s).2 = (idA, idB))
    (stR : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ.denote)
    (hstR : HEq (hσ0 ▸ s).1 stR)
    (qv : Cd.Q.denote)
    (hFitsIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hFitsQv : ValFitsW w (aEnc ℓ Pt) Cd.Q qv)
    (hFitsSt : ValFitsW w (aEnc ℓ Pt) σ₀ (hσ0 ▸ s).1)
    (hCF : compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).handle
      (.cons stR (.cons qv .nil)))
    (hPost : ∀ v0 : (Ty.prod Cd.R (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).σ).denote,
      gsupp (fsPadIface ℓ Pt C encT W (reSampI I f)) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).handle
          (.cons stR (.cons qv .nil))) v0 →
      ValFitsW w (aEnc ℓ Pt) Cd.R v0.1 ∧ ValFitsW w (aEnc ℓ Pt) σ₀ (hσRL ▸ v0.2)) :
    compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))).handle
      (.cons s (.cons qv .nil)) := by
  subst hrIn; cases h; cases hσX
  have hhR : hσR = rfl := Subsingleton.elim _ _; subst hhR
  have hh0 : hσ0 = rfl := Subsingleton.elim _ _; subst hh0
  have hhRL : hσRL = rfl := Subsingleton.elim _ _; subst hhRL
  cases hstR
  let L := pureOpLiftFs ℓ Pt C encT
  let I_R := reSampI I f
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
  let restL := padRestL ℓ Pt W fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  obtain ⟨_, hHdlEq, _⟩ := elimDynRed_fsLiftRest1_eqs (W := W) C encT f X
  have hRen : ∀ ⦃u⦄ (vr : Var ([X.σ, Cd.Q] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := X.σ) s.1 (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons s (.cons qv .nil))))).get (ren3 vr) =
        (appendEnv (.cons (t := X.σ) s.1 (.cons qv .nil)) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get vr := by
    intro _ vr
    cases vr with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 =>
        cases v2 with
        | zero => rfl
        | succ v3 => exact nomatch v3
  rw [hHdlEq]
  refine ⟨trivial, fun ids1 hids1 => ?_⟩
  have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hs; subst h1
  refine ⟨hFitsIds, trivial, fun qv1 hqv1 => ?_⟩
  have h2 : qv1 = qv := mem_gsupp_pure hqv1; subst qv1
  refine ⟨hFitsQv, trivial, fun st1 hst1 => ?_⟩
  have h3 : st1 = s.1 := mem_gsupp_pure hst1; subst h3
  refine ⟨hFitsSt, ?_, fun v0 hv0 => ?_⟩
  · change compFitsW (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add _ _
    erw [compFitsW_renameM_iff (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add ren3 _ hRen,
         compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
    refine compFitsW_liftC_elimDynComp (pureOpEmbFs ℓ Pt C encT) hWin I_R
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
      (fun _ => rfl) A₀ idA idB (reSampC f X.handle) (.cons s.1 (.cons qv .nil)) ?_
    have h0 := (compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add
      (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
        (reSampC f (instDynRed L idA idB X).handle)) (.cons s.1 (.cons qv .nil))).1 hCF
    dsimp only [instDynRed] at h0
    rwa [reSampC_instDynComp L f idA idB X.handle] at h0
  · have h1g : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval ((Comp.inlR I_op restL
          (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (elimDynComp L (reSampC f X.handle)))).renameM ren3)
          (.cons (t := X.σ) s.1 (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
            (.cons s (.cons qv .nil)))))) =
        gsupp I_op A₀
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (instDynComp L idA idB (reSampC f X.handle)))
            (.cons (t := X.σ) s.1 (.cons qv .nil))) := by
      change gsupp (Iface.addRest I_op restL) A_add (wireEval (I := Iface.addRest I_op restL) _ _) = _
      rw [wireEval_renameM_eq (I := Iface.addRest I_op restL) ren3 _ hRen,
          gsupp_inlR_eq I_op restL A_add,
          wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R
            (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (fun _ => rfl) idA idB (reSampC f X.handle) (.cons (t := X.σ) s.1 (.cons qv .nil))]
    have h2g : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).handle
          (.cons (t := X.σ) s.1 (.cons qv .nil))) =
        gsupp I_op A₀
          (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
            (instDynComp L idA idB (reSampC f X.handle)))
            (.cons (t := X.σ) s.1 (.cons qv .nil))) := by
      have h0 : gsupp (fsPadIface ℓ Pt C encT W I_R) A
          (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).handle
            (.cons (t := X.σ) s.1 (.cons qv .nil))) =
          gsupp I_op A₀
            (wireEval (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
              (reSampC f (instDynRed L idA idB X).handle))
              (.cons (t := X.σ) s.1 (.cons qv .nil))) :=
        gsupp_inlR_eq I_op restL A_add _ (.cons (t := X.σ) s.1 (.cons qv .nil))
      rw [h0]; dsimp only [instDynRed]
      rw [reSampC_instDynComp L f idA idB X.handle]
    have hv0' : gsupp (fsPadIface ℓ Pt C encT W I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed L idA idB X))).handle
          (.cons (t := X.σ) s.1 (.cons qv .nil))) v0 := h2g.symm ▸ (h1g ▸ hv0)
    exact ⟨hPost v0 hv0', trivial, trivial, trivial⟩

private theorem lWireRed_dyn_runtime_x {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let sc := fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0
    let qc := wireOtccaQC ℓ Pt C encT w hw0 n_red
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    (∀ xIn, exactX A E EC R₀.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach0 xIn (k + 1) s →
      exactX A E EC R₀.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
        fsSlotActualXS ℓ n_red q) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach0 xIn k s →
      exactX A E EC R₀.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) := by
  intro hw0 hI I_R _ _ A E sc qc EC f L X₀ R₀ Reach0
  have hw64 : 64 ≤ w := hWin.1
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let emb := pureOpEmbFs ℓ Pt C encT
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let EC_add : ExtCodeC (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) := EC
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hFinA0 : GsuppFiniteAll I_op A₀ := by
    refine Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite A₀
      fun g x => ?_
    rcases g with o | ⟨s, hs⟩ | g₀
    · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.fsCovPrimAns_finite o).subset
        fun _ hy => hy
    · exact nomatch hs
    · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.finite_of_layEnc_le hLaw
        ((wireOtccaTargetIfaceR ℓ Pt w hw0).cod g₀) (wireOtccaCod_adm g₀)
        (fsWireAnsCap ℓ n_red g₀)).subset fun _ hy => hy
  let EC₀ := unpadEC I_op restL EC_add
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q)
    hℓ C encT idA idB
  have hMaxLIds := maxLIdsC_fsLWireRedAtomicExt_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q) C encT
  obtain ⟨hR0_init_eq, hR0_hdl_eq, hR0_fin_eq⟩ :=
    elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hTight := fun idA idB =>
    lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C idA idB encT
  have hRen2Env : ∀ {tX : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (xIn : tX.denote)
      ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var ([.unit] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil))).get (ren2 v) =
        (appendEnv (.cons (t := .unit) () .nil) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ _ v
    cases v with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 => exact nomatch v2
  have hRen3Env : ∀ {tQ tS : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
      (st : X₀.σ.denote) (qv : tQ.denote) (sOuter : tS.denote)
      ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var ([X₀.σ, tQ] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := X₀.σ) st (.cons (t := tQ) qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons sOuter (.cons (t := tQ) qv .nil))))).get (ren3 v) =
        (appendEnv (.cons (t := X₀.σ) st (.cons (t := tQ) qv .nil))
          (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ _ _ _ _ v
    cases v with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 =>
        cases v2 with
        | zero => rfl
        | succ v3 => exact nomatch v3
  have hIpad_ex : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ),
      exactX (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A E EC c ρ =
        exactX (I := Iface.addRest I_op restL) A_add E EC_add c ρ :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro xIn
    let idA := xIn.1.1
    let idB := xIn.1.2
    rw [hR0_init_eq]
    refine exactX_bind_ret_val_le A E EC _ _ _ (idA, idB) _ rfl rfl ?_
    refine exactX_bind_ret_val_le A E EC _ _ _ () _ rfl rfl ?_
    refine exactX_bind_ret_sfx_le A E EC _ _ _ _ ?_ (fun _ => rfl)
    erw [hIpad_ex,
         exactX_renameM_eq (I := Iface.addRest I_op restL) A_add E EC_add ren2 _
           (hRen2Env idA idB xIn),
         exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀ hFinA0
      E EC₀ idA idB (reSampC f X₀.init) (.cons () .nil)
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun _ _ c => exactX A₀ E EC₀
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c) (.cons () .nil))
    rw [maxLIdsC_reSampC_eq_local, hMaxLIds.1, Nat.mul_zero, Nat.add_zero, hEq] at htr
    exact htr.trans
      (le_of_eq_of_le (exactX_inlR_eq I_op restL A_add E EC_add _ _).symm
        ((hTight idA idB).1.le.trans (Nat.zero_le _)))
  · intro xIn k t s _ hQt ⟨hidsEq, hR_lw, _⟩
    let idA := xIn.1.1
    let idB := xIn.1.2
    let st : X₀.σ.denote := (lWireR0_sigma_eq (q := q) hw0 C encT ▸ s).1
    let qv := (slotOtccaCodec ℓ Pt).qenc t
    rw [hR0_hdl_eq]
    refine exactX_bind_ret_val_le A E EC _ _ _ (idA, idB) _ rfl (by exact hidsEq) ?_
    refine exactX_bind_ret_val_le A E EC _ _ _ qv _ rfl rfl ?_
    refine exactX_bind_ret_val_le A E EC _ _ _ st _ rfl rfl ?_
    refine exactX_bind_ret_sfx_le A E EC _ _ _ _ ?_ (fun _ => rfl)
    erw [hIpad_ex,
         exactX_renameM_eq (I := Iface.addRest I_op restL) A_add E EC_add ren3 _
           (hRen3Env idA idB st qv s),
         exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀ hFinA0
      E EC₀ idA idB (reSampC f X₀.handle) (.cons (t := X₀.σ) st (.cons qv .nil))
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    let cHdl : Comp (atomicFsOps ℓ Pt C encT) I_op [σ₀, (slotOtccaCodec ℓ Pt).Q]
        (.prod (slotOtccaCodec ℓ Pt).R σ₀) :=
      liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).handle)
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => exactX A₀ E EC₀
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil)))
    have hX : exactX A E EC RL0.handle (.cons (t := RL0.σ) st (.cons qv .nil)) =
        exactX A₀ E EC₀ cHdl (.cons (t := σ₀) st (.cons qv .nil)) :=
      exactX_inlR_eq I_op restL A_add E EC_add cHdl (.cons (t := σ₀) st (.cons qv .nil))
    have hmul : lIdsRhsExtra L E idA idB * maxLIdsC (reSampC f X₀.handle) ≤ 4 * 2 ^ 18 := by
      rw [maxLIdsC_reSampC_eq_local f X₀.handle]
      exact (Nat.mul_le_mul (lIdsRhsExtra_fsEMF0_le (Pt := Pt) (ℓ := ℓ) hw64 C encT idA idB)
        hMaxLIds.2.1).trans (by omega)
    exact (htr.trans
      (Nat.add_le_add
        (le_of_eq_of_le (hEq.trans hX.symm)
          ((hTight idA idB).2.2.1 k t st hQt hR_lw).2)
        hmul)).trans (by dsimp only [fsSlotActualXS]; omega)
  · intro xIn k s b _ ⟨hidsEq, _, _⟩
    let idA := xIn.1.1
    let idB := xIn.1.2
    let st : X₀.σ.denote := (lWireR0_sigma_eq (q := q) hw0 C encT ▸ s).1
    rw [hR0_fin_eq]
    refine exactX_bind_ret_val_le A E EC _ _ _ (idA, idB) _ rfl (by exact hidsEq) ?_
    refine exactX_bind_ret_val_le A E EC _ _ _ b _ rfl rfl ?_
    refine exactX_bind_ret_val_le A E EC _ _ _ st _ rfl rfl ?_
    erw [hIpad_ex,
         exactX_renameM_eq (I := Iface.addRest I_op restL) A_add E EC_add ren3 _
           (hRen3Env idA idB st b s),
         exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀ hFinA0
      E EC₀ idA idB (reSampC f X₀.finish) (.cons (t := X₀.σ) st (.cons b .nil))
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    let cFin : Comp (atomicFsOps ℓ Pt C encT) I_op [σ₀, .bool] .bool :=
      liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).finish)
    have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => exactX A₀ E EC₀
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
    have hX : exactX A E EC RL0.finish (.cons (t := RL0.σ) st (.cons b .nil)) =
        exactX A₀ E EC₀ cFin (.cons (t := σ₀) st (.cons b .nil)) :=
      exactX_inlR_eq I_op restL A_add E EC_add cFin (.cons (t := σ₀) st (.cons b .nil))
    have hmul0 : lIdsRhsExtra L E idA idB * maxLIdsC (reSampC f X₀.finish) = 0 := by
      rw [maxLIdsC_reSampC_eq_local f X₀.finish, hMaxLIds.2.2, Nat.mul_zero]
    exact (htr.trans
      (Nat.add_le_add
        (le_of_eq_of_le (hEq.trans hX.symm)
          ((hTight idA idB).2.1 st b))
        hmul0.le)).trans (by dsimp only [fsSlotActualXF]; omega)

set_option linter.constructorNameAsVariable false in
private theorem lWireRed_dyn_runtime_reach_init {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    ∀ xIn v, v ∈ gsupp I_pad A (wireEval R₀.init (.cons xIn .nil)) →
      Reach0 xIn (fsQ q) v.2 := by
  intro hw0 hI I_R _ _ I_pad A f L X₀ R₀ Reach0 xIn v hv
  let _ := hI; let _ := L
  let idA := xIn.1.1
  let idB := xIn.1.2
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)
  have hrIn : ReductionDsl.MacroLift.mapTy
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit =
      ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit := rfl
  let hσ0 := lWireR0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C encT
  let hσRL : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ = σ₀ :=
    lWireRL0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C idA idB encT
  have hInst := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  have hInstH : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X₀) R_st := heq_of_eq hInst
  have huH : HEq xIn.2 (() : (ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit).denote) := HEq.rfl
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hTight := lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hPtF hℓ hq32 hW C idA idB encT
  have hres : (hσ0 ▸ v.2).2 = (idA, idB) ∧
      gsupp I_pad A
        (wireEval (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).init (.cons () .nil))
        (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1) := by
    with_reducible
      exact mem_gsupp_elimDyn_red_init (WireG ℓ) (I := wireOtccaTargetIface ℓ Pt) (σ₀ := σ₀)
        hrIn f idA idB (X := X₀) (R := R_st)
        (lWireX0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C encT)
        (lWireRst_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C idA idB encT)
        hInstH A hσ0 hσRL xIn rfl () huH v hv
  let vR : (Ty.prod .unit (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ).denote :=
    (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1)
  have hR_lw_raw : lWireReach q (fsQ q) vR.2 := by
    with_reducible exact hTight.2.2.2 vR hres.2
  have hToMem : ∀ {α : Type} {s : Set α} {x : α}, s x → x ∈ s := fun h => h
  have hR_rt_raw : lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT idA idB (fsQ q) vR.2 := by
    dsimp only [lWireRtReach]
    with_reducible exact (hRtSpec idA idB).2.2.2.2.2.2.1 vR (hToMem hres.2)
  have g1 : (lWireR0_sigma_eq (q := q) hw0 C encT ▸ v.2).2 = xIn.1 := by
    with_reducible exact hres.1
  have hvR2 : vR.2 = (hσ0 ▸ v.2).1 := rfl
  exact ⟨g1, hvR2 ▸ hR_lw_raw, hvR2 ▸ hR_rt_raw⟩

set_option linter.constructorNameAsVariable false in
private theorem lWireRed_dyn_runtime_reach_handle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits
    ∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach0 xIn (k + 1) s →
      ∀ v ∈ gsupp I_pad A (wireEval R₀.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
        PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧
        Reach0 xIn k v.2 := by
  intro hw0 hI I_R _ _ I_pad A f L X₀ R₀ Reach0 PostStep xIn k t s hk hQt ⟨hidsEq, hR_lw, hR_rt⟩ v hv
  let _ := hI; let _ := L
  have hw64 : 64 ≤ w := hWin.1
  let idA := xIn.1.1
  let idB := xIn.1.2
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)
  have hrIn : ReductionDsl.MacroLift.mapTy
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit =
      ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit := rfl
  let hσ0 := lWireR0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C encT
  let hσRL : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ = σ₀ :=
    lWireRL0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C idA idB encT
  let st : σ₀.denote := (hσ0 ▸ s).1
  let stR : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ.denote := st
  have hstR : HEq (hσ0 ▸ s).1 stR := HEq.rfl
  let qv := (slotOtccaCodec ℓ Pt).qenc t
  have hInst := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  have hInstH : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X₀) R_st := heq_of_eq hInst
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hTight := lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hPtF hℓ hq32 hW C idA idB encT
  have hDecSlot : ∀ (t : (SlotG Pt ℓ).Domain) (outBits : List Bool) (r₀ : (SlotG Pt ℓ).Range t),
      outBits = (OracleRangeCodec.codec (G := SlotG Pt ℓ) t).encode r₀ →
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ :
        Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits := by
    intro t outBits r₀ hout
    rcases t with t0 | t0 <;>
      (rw [hout]
       have hd := @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) _)
         (slotG_range_lawful hLaw _) (OracleRangeCodec.dflt (G := SlotG Pt ℓ) _) r₀
       change BitCodec.encode (⟨_, (@nativeWire _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) _)
         (OracleRangeCodec.dflt (G := SlotG Pt ℓ) _)).decodeOut _⟩ : Σ q', (SlotG Pt ℓ).Range q') = _
       rw [hd, Computational.Proofs.WordRAM.Session.FsSimBase.slotG_sigma_split])
  have hQin : slotQueryFit ℓ n_red t ∧
      natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    ⟨hQt.1, natFieldsFit_slot_of_natFit60 hw64 t hQt.2.1⟩
  have hres : (hσ0 ▸ v.2).2 = (idA, idB) ∧
      gsupp I_pad A
        (wireEval (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).handle
          (.cons stR (.cons qv .nil)))
        (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1) := by
    with_reducible
      exact mem_gsupp_elimDyn_red_handle (WireG ℓ) (I := wireOtccaTargetIface ℓ Pt) (σ₀ := σ₀)
        hrIn f idA idB (X := X₀) (R := R_st)
        (lWireX0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C encT)
        (lWireRst_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C idA idB encT)
        hInstH A s hσ0 hσRL hidsEq stR hstR qv v hv
  let vR : (Ty.prod (slotOtccaCodec ℓ Pt).R
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ).denote :=
    (v.1, hσRL.symm ▸ (hσ0 ▸ v.2).1)
  have hR_lw_raw : lWireReach q k vR.2 := by
    with_reducible exact (hTight.2.2.1 k t st hQt hR_lw).1 vR hres.2
  have hToMem : ∀ {α : Type} {s : Set α} {x : α}, s x → x ∈ s := fun h => h
  dsimp only [lWireRtReach] at hR_rt
  with_reducible have hRtOut := (hRtSpec idA idB).2.2.2.2.2.2.2 k t st hk hQin hR_rt vR (hToMem hres.2)
  obtain ⟨hResp, htSer, hR_rt_raw⟩ := hRtOut
  dsimp only [vR] at hResp htSer
  have g1 : (lWireR0_sigma_eq (q := q) hw0 C encT ▸ v.2).2 = xIn.1 := by
    with_reducible exact hres.1
  have hvR2 : vR.2 = (hσ0 ▸ v.2).1 := rfl
  have hR_lw' : lWireReach q k (hσ0 ▸ v.2).1 := hvR2 ▸ hR_lw_raw
  have hR_rt' : lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT idA idB k (hσ0 ▸ v.2).1 :=
    hvR2 ▸ hR_rt_raw
  refine ⟨htSer, ?_, g1, hR_lw', hR_rt'⟩
  rcases t with t0 | t0
  · rcases hv1 : v.1 with o | o
    · rw [hv1] at hResp; dsimp only at hResp
      have hbits := slotRTSer_bits_inl (ℓ := ℓ) (Pt := Pt) w o
      refine ⟨?_, hDecSlot (.inl t0) _ (o.map wireSaltCtOfV) hbits⟩
      rw [hbits]
      rcases o with _ | ct
      · change 1 ≤ 48 * ℓ + 2 ^ 23; omega
      · have hct := hResp ct rfl
        change (true :: BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23
        simp only [List.length_cons]; omega
    · rw [hv1] at hResp; dsimp only at hResp
  · rcases hv1 : v.1 with o | o
    · rw [hv1] at hResp; dsimp only at hResp
    · have hbits := slotRTSer_bits_inr (ℓ := ℓ) (Pt := Pt) w o
      refine ⟨?_, hDecSlot (.inr t0) _ o hbits⟩
      rw [hbits]
      rcases o with _ | m
      · change 1 ≤ 9 * ℓ + 2 ^ 12; omega
      · have hm : (BitCodec.encode m).length = 8 * ℓ :=
          Computational.Proofs.WordRAM.Session.FsSim1Inst.encode_vec8_length m
        change (true :: BitCodec.encode m).length ≤ 9 * ℓ + 2 ^ 12
        simp only [List.length_cons, hm]; omega

private theorem lWireRed_dyn_runtime_fits_init {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
      compFitsW w (aEnc ℓ Pt) A R₀.init (.cons xIn .nil) := by
  intro hw0 hI I_R _ _ A f L X₀ R₀ xIn ⟨hFitsIds, _⟩
  let _ := hI; let _ := L
  have hw64 : 64 ≤ w := hWin.1
  let idA := xIn.1.1
  let idB := xIn.1.2
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)
  have hrIn : ReductionDsl.MacroLift.mapTy
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit =
      ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit := rfl
  let hσRL : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ = σ₀ :=
    lWireRL0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C idA idB encT
  have hInst := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  have hInstH : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X₀) R_st := heq_of_eq hInst
  have huH : HEq xIn.2 (() : (ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit).denote) := HEq.rfl
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hTight := lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hPtF hℓ hq32 hW C idA idB encT
  have hValSt0 : ∀ k (st : σ₀.denote),
      lWireReach q k st → ValFitsW w (aEnc ℓ Pt) σ₀ st := by
    intro k st hRst
    exact ⟨valFitsW_wireSaltList hw64 hq32 st.1 (by have := hRst.1; omega) hRst.2,
      trivial, trivial⟩
  have hFitsX : ValFitsW w (aEnc ℓ Pt)
      (ReductionDsl.MacroLift.mapTy
        (Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit)
      xIn.2 := trivial
  have hCF : compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).init (.cons () .nil) := by
    with_reducible exact (hRtSpec idA idB).1
  have hPost : ∀ v0 : (Ty.prod .unit (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ).denote,
      gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).init (.cons () .nil)) v0 →
      ValFitsW w (aEnc ℓ Pt) .unit v0.1 ∧ ValFitsW w (aEnc ℓ Pt) σ₀ (hσRL ▸ v0.2) := by
    intro v0 hv0
    have hR0 : lWireReach q (fsQ q) v0.2 := by with_reducible exact hTight.2.2.2 v0 hv0
    have hhRL : hσRL = rfl := Subsingleton.elim _ _
    rw [hhRL]
    exact ⟨trivial, hValSt0 (fsQ q) v0.2 hR0⟩
  with_reducible
    exact compFitsW_elimDyn_red_init hWin (WireG ℓ) (I := wireOtccaTargetIface ℓ Pt) (σ₀ := σ₀)
      hrIn f idA idB (X := X₀) (R := R_st)
      (lWireX0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C encT)
      (lWireRst_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C idA idB encT)
      hInstH A hσRL xIn rfl () huH hFitsIds hFitsX hCF hPost

private theorem lWireRed_dyn_runtime_fits_handle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    ∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach0 xIn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R₀.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 hI I_R _ _ A f L X₀ R₀ Reach0 xIn k t s hk hQt ⟨hidsEq, hR_lw, hR_rt⟩
  let _ := hI; let _ := L
  have hw64 : 64 ≤ w := hWin.1
  let idA := xIn.1.1
  let idB := xIn.1.2
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)
  have hrIn : ReductionDsl.MacroLift.mapTy
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit =
      ReductionDsl.MacroLift.mapTy
      (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)).baseTy .unit := rfl
  let hσ0 := lWireR0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C encT
  let hσRL : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ = σ₀ :=
    lWireRL0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) hw0 C idA idB encT
  let st : σ₀.denote := (hσ0 ▸ s).1
  let stR : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ.denote := st
  have hstR : HEq (hσ0 ▸ s).1 stR := HEq.rfl
  let qv := (slotOtccaCodec ℓ Pt).qenc t
  have hInst := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  have hInstH : HEq (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB X₀) R_st := heq_of_eq hInst
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hTight := lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hPtF hℓ hq32 hW C idA idB encT
  have hValSt0 : ∀ k (st : σ₀.denote),
      lWireReach q k st → ValFitsW w (aEnc ℓ Pt) σ₀ st := by
    intro k st hRst
    exact ⟨valFitsW_wireSaltList hw64 hq32 st.1 (by have := hRst.1; omega) hRst.2,
      trivial, trivial⟩
  have hQin : slotQueryFit ℓ n_red t ∧
      natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    ⟨hQt.1, natFieldsFit_slot_of_natFit60 hw64 t hQt.2.1⟩
  have hFitsQv := valFitsW_slotQenc hWin hℓ hW t hQin.1 hQin.2
  have hFitsIds := valFitsW_idsT (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  have hFitsSt := hValSt0 (k + 1) st hR_lw
  dsimp only [lWireRtReach] at hR_rt
  have hCF : compFitsW w (aEnc ℓ Pt) A
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).handle
      (.cons stR (.cons qv .nil)) := by
    with_reducible exact (hRtSpec idA idB).2.1 k t st hQin hR_rt
  have hPost : ∀ v0 : (Ty.prod (slotOtccaCodec ℓ Pt).R
        (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).σ).denote,
      gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A
        (wireEval (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f R_st)).handle
          (.cons stR (.cons qv .nil))) v0 →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).R v0.1 ∧
        ValFitsW w (aEnc ℓ Pt) σ₀ (hσRL ▸ v0.2) := by
    intro v0 hv0
    have hR0 : lWireReach q k v0.2 := by
      with_reducible exact (hTight.2.2.1 k t st hQt hR_lw).1 v0 hv0
    have hToMem : ∀ {α : Type} {s : Set α} {x : α}, s x → x ∈ s := fun h => h
    with_reducible have hRt0 := (hRtSpec idA idB).2.2.2.2.2.2.2 k t st hk hQin hR_rt v0 (hToMem hv0)
    have hv0_1 : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).R v0.1 := by
      have hResp := hRt0.1
      rcases t with _ | _
      · rcases hv1 : v0.1 with (_ | ⟨⟨ser', tag'⟩, salt'⟩) | _
        · trivial
        · rw [hv1] at hResp; dsimp only at hResp
          have hct := hResp ((ser', tag'), salt') rfl
          change (BitCodec.encode ((ser', tag'), salt32OfV salt')).length ≤
            48 * ℓ + 2 ^ 23 - 1 at hct
          rw [encode_prod_len, encode_prod_len] at hct
          dsimp only at hct
          exact ⟨⟨show (BitCodec.encode ser').length < 2 ^ w from fits_of_le_pow32 hw64 (by omega),
            valFitsW_u64 hw64 tag'⟩, valFitsW_bv256 hw64 salt'⟩
        · rw [hv1] at hResp; dsimp only at hResp
      · rcases hv1 : v0.1 with _ | (_ | m')
        · rw [hv1] at hResp; dsimp only at hResp
        · trivial
        · exact valFitsW_plain hw64 hℓ m'
    have hhRL : hσRL = rfl := Subsingleton.elim _ _
    rw [hhRL]
    exact ⟨hv0_1, hValSt0 k v0.2 hR0⟩
  with_reducible
    exact compFitsW_elimDyn_red_handle hWin (WireG ℓ) (I := wireOtccaTargetIface ℓ Pt) (σ₀ := σ₀)
      hrIn f idA idB (X := X₀) (R := R_st)
      (lWireX0_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C encT)
      (lWireRst_sigma_eq (Pt := Pt) (ℓ := ℓ) (q := q) C idA idB encT)
      hInstH A s hσ0 hσRL hidsEq stR hstR qv hFitsIds hFitsQv hFitsSt hCF hPost

private theorem lWireRed_dyn_runtime_fits_finish {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    ∀ xIn k s b, k ≤ fsQ q → Reach0 xIn k s →
      compFitsW w (aEnc ℓ Pt) A R₀.finish (.cons s (.cons b .nil)) := by
  intro hw0 hI I_R _ _ A f L X₀ R₀ Reach0 xIn k s b _ ⟨hidsEq, hR_lw, hR_rt⟩
  have hw64 : 64 ≤ w := hWin.1
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let emb := pureOpEmbFs ℓ Pt C encT
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q)
    hℓ C encT idA idB
  obtain ⟨_, _, hR0_fin_eq⟩ :=
    elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hRen3Env : ∀ {tQ tS : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
      (st : X₀.σ.denote) (qv : tQ.denote) (sOuter : tS.denote)
      ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var ([X₀.σ, tQ] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := X₀.σ) st (.cons (t := tQ) qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons sOuter (.cons (t := tQ) qv .nil))))).get (ren3 v) =
        (appendEnv (.cons (t := X₀.σ) st (.cons (t := tQ) qv .nil))
          (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ _ _ _ _ v
    cases v with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 =>
        cases v2 with
        | zero => rfl
        | succ v3 => exact nomatch v3
  have hValSt0 : ∀ k (st : X₀.σ.denote),
      lWireReach q k st → ValFitsW w (aEnc ℓ Pt) X₀.σ st := by
    intro k st hRst
    exact ⟨valFitsW_wireSaltList hw64 hq32 st.1 (by have := hRst.1; omega) hRst.2,
      trivial, trivial⟩
  have hIpad_cf : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ),
      compFitsW (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) w (aEnc ℓ Pt) A c ρ =
        compFitsW (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add c ρ :=
    fun _ _ => rfl
  let idA := xIn.1.1
  let idB := xIn.1.2
  let st : X₀.σ.denote := (lWireR0_sigma_eq (q := q) hw0 C encT ▸ s).1
  have hFitsIds := valFitsW_idsT (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  have hFitsSt := hValSt0 k st hR_lw
  rw [hR0_fin_eq]
  refine ⟨trivial, fun ids1 hids1 => ?_⟩
  have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hidsEq; subst h1
  refine ⟨hFitsIds, trivial, fun b1 hb1 => ?_⟩
  have : b1 = b := mem_gsupp_pure hb1; subst b1
  refine ⟨trivial, trivial, fun st1 hst1 => ?_⟩
  have h3 : st1 = st := mem_gsupp_pure hst1; subst h3
  refine ⟨hFitsSt, ?_⟩
  erw [hIpad_cf,
       compFitsW_renameM_iff (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add ren3 _
         (hRen3Env idA idB st b s),
       compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
  refine compFitsW_liftC_elimDynComp emb hWin I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀ idA idB
    (reSampC f X₀.finish) (.cons (t := X₀.σ) st (.cons b .nil)) ?_
  have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB
    (σ₀ := σ₀) rfl rfl (hInst idA idB)
    (fun σ hσ c => compFitsW w (aEnc ℓ Pt) A₀
      (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c)
      (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
  exact Eq.mp hEq.symm
    ((compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add _ _).1
      ((hRtSpec idA idB).2.2.1 k st b hR_rt))

private theorem lWireRed_dyn_runtime_qfit {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let f := fsSampFn ℓ Pt w hw0
    let L := pureOpLiftFs ℓ Pt C encT
    let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
      (Pt := Pt) ℓ C encT (fsQ q)
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
      (reSampR f (elimDynRed L X₀))
    let Q_domWire : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
        | _, _ => True
    let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
      fun xIn k s =>
        let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
        s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
        lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
    (∀ xIn, compQFit A Q_domWire R₀.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach0 xIn (k + 1) s →
      compQFit A Q_domWire R₀.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach0 xIn k s →
      compQFit A Q_domWire R₀.finish (.cons s (.cons b .nil))) := by
  intro hw0 hI I_R _ _ I_pad A f L X₀ R₀ Q_domWire Reach0
  have hw64 : 64 ≤ w := hWin.1
  let σ₀ : Ty (atomicSig ℓ Pt) := .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
  let emb := pureOpEmbFs ℓ Pt C encT
  let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let Q_domAdd : ∀ g : (Iface.addRest I_op restL).Tag,
      ((Iface.addRest I_op restL).dom g).denote → Prop := Q_domWire
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q)
    hℓ C encT idA idB
  obtain ⟨hR0_init_eq, hR0_hdl_eq, hR0_fin_eq⟩ :=
    elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hRtSpec := Classical.choose_spec
    (lWire_atomic_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT)
  have hRen2Env : ∀ {tX : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (xIn : tX.denote)
      ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var ([.unit] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons xIn .nil))).get (ren2 v) =
        (appendEnv (.cons (t := .unit) () .nil) (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ _ v
    cases v with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 => exact nomatch v2
  have hRen3Env : ∀ {tQ tS : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
      (st : X₀.σ.denote) (qv : tQ.denote) (sOuter : tS.denote)
      ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var ([X₀.σ, tQ] ++ [IdsT ℓ Pt]) u),
      (Env.cons (t := X₀.σ) st (.cons (t := tQ) qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons sOuter (.cons (t := tQ) qv .nil))))).get (ren3 v) =
        (appendEnv (.cons (t := X₀.σ) st (.cons (t := tQ) qv .nil))
          (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ _ _ _ _ v
    cases v with
    | zero => rfl
    | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ v2 =>
        cases v2 with
        | zero => rfl
        | succ v3 => exact nomatch v3
  have hQFitMono : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ t) (ρ : Env Γ),
      compQFit A (lWireQ ℓ w n_red hw0 C encT) c ρ → compQFit A Q_domWire c ρ := by
    intro Γ t c
    induction c with
    | ret _ | sample _ _ => intro _ _; trivial
    | query g e =>
      intro ρ h
      have h0 := lWireQ_imp_qDomWire hw0 C encT g (e.eval ρ) h
      rcases g with ((_ | ⟨_, hs⟩ | _) | _)
      · exact h0
      · exact nomatch hs
      · exact h0
      · exact h0
    | bind _ _ ih1 ih2 => intro ρ h; exact ⟨ih1 ρ h.1, fun x hx => ih2 (.cons x ρ) (h.2 x hx)⟩
    | ite b _ _ ih1 ih2 =>
      intro ρ; dsimp only [compQFit]
      split_ifs <;> intro h
      · exact ih1 ρ h
      · exact ih2 ρ h
    | caseOpt e _ _ ih1 ih2 =>
      intro ρ; dsimp only [compQFit]
      cases e.eval ρ <;> dsimp only <;> intro h
      · exact ih1 ρ h
      · exact ih2 _ h
    | caseSum e _ _ ih1 ih2 =>
      intro ρ; dsimp only [compQFit]
      cases e.eval ρ <;> dsimp only <;> intro h
      · exact ih1 _ h
      · exact ih2 _ h
    | iter _ _ _ ih => intro ρ h k hk a ha; exact ih _ (h k hk a ha)
    | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x hx; exact ih _ (h x hx)
    | foldM _ _ _ _ ih => intro ρ h j hj x hx acc hacc; exact ih _ (h j hj x hx acc hacc)
  have hIpad_qf : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ),
      compQFit (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A Q_domWire c ρ =
        compQFit (I := Iface.addRest I_op restL) A_add Q_domAdd c ρ :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro xIn
    let idA := xIn.1.1
    let idB := xIn.1.2
    rw [hR0_init_eq]
    refine ⟨trivial, fun ids1 hids1 => ?_⟩
    have h1 : ids1 = (idA, idB) := mem_gsupp_pure hids1; subst h1
    refine ⟨trivial, fun u1 hu1 => ?_⟩
    have h2 : u1 = () := mem_gsupp_pure hu1; subst h2
    refine ⟨?_, fun _ _ => trivial⟩
    erw [hIpad_qf,
         compQFit_renameM_iff (I := Iface.addRest I_op restL) A_add Q_domAdd ren2 _
           (hRen2Env idA idB xIn),
         compQFit_inlR_iff I_op restL A_add Q_domAdd,
         compQFit_liftC_elimDynComp_iff emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
           (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀
           (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.init) (.cons () .nil)]
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun _ _ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x)
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c) (.cons () .nil))
    exact Eq.mp hEq.symm
      ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
        (hQFitMono _ _ (hRtSpec idA idB).2.2.2.1))
  · intro xIn k t s _ hQt ⟨hidsEq, _, hR_rt⟩
    let idA := xIn.1.1
    let idB := xIn.1.2
    let st : σ₀.denote := (lWireR0_sigma_eq (q := q) hw0 C encT ▸ s).1
    let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨hQt.1, natFieldsFit_slot_of_natFit60 hw64 t hQt.2.1⟩
    rw [hR0_hdl_eq]
    refine ⟨trivial, fun ids1 hids1 => ?_⟩
    have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hidsEq; subst h1
    refine ⟨trivial, fun qv1 hqv1 => ?_⟩
    have h2 : qv1 = qv := mem_gsupp_pure hqv1; subst h2
    refine ⟨trivial, fun st1 hst1 => ?_⟩
    have h3 : st1 = st := mem_gsupp_pure hst1; subst h3
    refine ⟨?_, fun _ _ => trivial⟩
    erw [hIpad_qf,
         compQFit_renameM_iff (I := Iface.addRest I_op restL) A_add Q_domAdd ren3 _
           (hRen3Env idA idB st qv s),
         compQFit_inlR_iff I_op restL A_add Q_domAdd,
         compQFit_liftC_elimDynComp_iff emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
           (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀
           (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.handle)
           (.cons st (.cons qv .nil))]
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x)
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil)))
    exact Eq.mp hEq.symm
      ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
        (hQFitMono _ _ ((hRtSpec idA idB).2.2.2.2.1 k t st hQin hR_rt)))
  · intro xIn k s b _ ⟨hidsEq, _, hR_rt⟩
    let idA := xIn.1.1
    let idB := xIn.1.2
    let st : σ₀.denote := (lWireR0_sigma_eq (q := q) hw0 C encT ▸ s).1
    rw [hR0_fin_eq]
    refine ⟨trivial, fun ids1 hids1 => ?_⟩
    have h1 : ids1 = (idA, idB) := (mem_gsupp_pure hids1).trans hidsEq; subst h1
    refine ⟨trivial, fun b1 hb1 => ?_⟩
    have : b1 = b := mem_gsupp_pure hb1; subst b1
    refine ⟨trivial, fun st1 hst1 => ?_⟩
    have h3 : st1 = st := mem_gsupp_pure hst1; subst h3
    erw [hIpad_qf,
         compQFit_renameM_iff (I := Iface.addRest I_op restL) A_add Q_domAdd ren3 _
           (hRen3Env idA idB st b s),
         compQFit_inlR_iff I_op restL A_add Q_domAdd,
         compQFit_liftC_elimDynComp_iff emb I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
           (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (fun _ => rfl) A₀
           (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.finish)
           (.cons st (.cons b .nil))]
    have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB
      (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x)
        (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
    exact Eq.mp hEq.symm
      ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
        (hQFitMono _ _ ((hRtSpec idA idB).2.2.2.2.2.1 k st b hR_rt)))

private theorem lWireRed_dyn_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let sc := fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0
    let qc := wireOtccaQC ℓ Pt C encT w hw0 n_red
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let Q_domWire : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
        | _, _ => True
    let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits
    ∃ Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop,
      (∀ xIn, exactX A E EC R.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        exactX A E EC R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
          fsSlotActualXS ℓ n_red q) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        exactX A E EC R.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧
          Reach xIn k v.2) ∧
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R.init (.cons xIn .nil)) →
        Reach xIn (fsQ q) v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
        compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil))) ∧
      (∀ xIn, compQFit A Q_domWire R.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        compQFit A Q_domWire R.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        compQFit A Q_domWire R.finish (.cons s (.cons b .nil))) := by
  intro hw0 hI I_R _ _ I_pad A E sc qc EC R Q_domWire PostStep
  let f := fsSampFn ℓ Pt w hw0
  let L := pureOpLiftFs ℓ Pt C encT
  let X₀ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fsLWireRedAtomicExt
    (Pt := Pt) ℓ C encT (fsQ q)
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt)
    (reSampR f (elimDynRed L X₀))
  have hX_eq' : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = X₀ :=
    if_true_eq_local hℓ _ _
  have hR_eq : R = R₀ := by
    dsimp only [R, R₀, L, dynFsLWireRed]; rw [hX_eq']
  let Reach0 : ((IdentityKey × IdentityKey) × Unit) → ℕ → R₀.σ.denote → Prop :=
    fun xIn k s =>
      let s' := lWireR0_sigma_eq (q := q) hw0 C encT ▸ s
      s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧
      lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1
  obtain ⟨hXI0_le, hXS0_le, hXF0_le⟩ :=
    lWireRed_dyn_runtime_x (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtF hℓ hq32 hW C encT
  have hInitReach0 :=
    lWireRed_dyn_runtime_reach_init (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hRtime0 :=
    lWireRed_dyn_runtime_reach_handle (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hFitsI0 :=
    lWireRed_dyn_runtime_fits_init (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hFitsS0 :=
    lWireRed_dyn_runtime_fits_handle (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hFitsF0 :=
    lWireRed_dyn_runtime_fits_finish (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  obtain ⟨hQOutI0, hQOutS0, hQOutF0⟩ :=
    lWireRed_dyn_runtime_qfit (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hTransR : ∀ (R' : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ)
        (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool),
      R' = R₀ →
      ∃ Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R'.σ.denote → Prop,
        (∀ xIn, exactX A E EC R'.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          exactX A E EC R'.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
            fsSlotActualXS ℓ n_red q) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
          exactX A E EC R'.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          ∀ v ∈ gsupp I_pad A (wireEval R'.handle
              (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧
            Reach xIn k v.2) ∧
        (∀ xIn v, v ∈ gsupp I_pad A (wireEval R'.init (.cons xIn .nil)) →
          Reach xIn (fsQ q) v.2) ∧
        (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
          compFitsW w (aEnc ℓ Pt) A R'.init (.cons xIn .nil)) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) A R'.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
          compFitsW w (aEnc ℓ Pt) A R'.finish (.cons s (.cons b .nil))) ∧
        (∀ xIn, compQFit A Q_domWire R'.init (.cons xIn .nil)) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          compQFit A Q_domWire R'.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
          compQFit A Q_domWire R'.finish (.cons s (.cons b .nil))) := by
    rintro _ rfl
    exact ⟨Reach0, hXI0_le, hXS0_le, hXF0_le, hRtime0, hInitReach0,
      hFitsI0, hFitsS0, hFitsF0, hQOutI0, hQOutS0, hQOutF0⟩
  exact hTransR R hR_eq

/-- **Unconditional `bPrim`-parametric `SessAdv1Spec` for `(dynFsCompiledReds …).lWireRed`**
(`0` `Fits w (qep + 1)` binders), matching `SessionRedsPhaseSpecs.lWireRed` verbatim. -/
theorem dynFsCompiledReds_lWireRed_sessAdv1Spec_bPrim {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have h2w192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  let C_max := 2 ^ 27 + 2 ^ 14 * fsQ q
  have hC_max : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by dsimp only [C_max]; omega
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q C_max) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hBFits, hBBank⟩ := fsSlotTight_bank_and_fits hWin hℓ hW hC_max
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hcapW := fits_fsWireAnsCap hWin hℓ hW
  have hHB_le_B : fsHB ℓ n_red ≤ B := by dsimp only [B, Hmax]; omega
  have hFB_le_HB : fsFB ℓ n_red ≤ fsHB ℓ n_red := by dsimp only [fsFB, fsHB]; omega
  have hqR192 : fsQ q < 2 ^ 192 := by
    have : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    omega
  have hStatic := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hW hPtLe).2.2.2.2.2.2.1
  let hI := wireOtccaSurjR ℓ Pt w hw0
  let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
  let B_surj := fsPadSurj ℓ Pt C encT (WireG ℓ) I_R hI
  let e := WireIso.ofSurj B_surj
  let A := fsWirePadA ℓ Pt C encT w hw0 n_red
  let E := fsEMF0 ℓ Pt C encT w
  let sc := fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0
  let qc := wireOtccaQC ℓ Pt C encT w hw0 n_red
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
  let f := fsSampFn ℓ Pt w hw0
  let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ)
      (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR f (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  let restL := padRestL ℓ Pt (WireG ℓ) fsCov
  have hFinA : GsuppFiniteAll I_pad A :=
    gsuppFiniteAll_of_padA hLaw (fun _ _ _ h => h)
      (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n_red g₀, fun _ _ h => h⟩)
      (fun _ _ _ h => h)
  obtain ⟨⟨hcI, hcS, hcF⟩, hLI, hLS, hLF⟩ :=
    lWireRed_dyn_cost_and_layout (Pt := Pt) (n_red := n_red) (q := q) hWin hℓ C encT
  let XI := exactX A E EC R.init
  let XS := exactX A E EC R.handle
  let XF := exactX A E EC R.finish
  have hXI : CompXB A E EC R.init XI := compXB_exactX A E EC hFinA R.init
  have hXS : CompXB A E EC R.handle XS := compXB_exactX A E EC hFinA R.handle
  have hXF : CompXB A E EC R.finish XF := compXB_exactX A E EC hFinA R.finish
  let ansG_cap : (WireG ℓ).Domain → ℕ := fun wq =>
    match wq with
    | .inl _ => fsWireAnsCap ℓ n_red .enc
    | .inr _ => fsWireAnsCap ℓ n_red .dec
  let P_cap := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ)
  have hbPrim0 : ∀ pq : (sessPrimSpec ℓ Pt).Domain,
      bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm ▸ hbPrim pq
  have hGenHT := dynLWireRed_genHT (n := n_red) (q := q) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapW P_cap
    (fun o x r hr => shortAnsAt_fsPad_prim wireG_sigma_split hI hbPrim0 o x r hr)
    (fun g₀ x r hr => by
      have hpad := shortAnsAt_fsPad_game_pad wireG_sigma_split hI g₀ (fsWireAnsCap ℓ n_red g₀)
        x r (by cases g₀ <;> exact le_rfl) hr
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀) _) r).length ≤
        fsWireAnsCap ℓ n_red g₀
      rwa [wireOtcca_ans_layEnc g₀ x r])
  let P_out := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (wireAnsBudget ℓ) ∘ e.toQ)
  let Q_domWire : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
    g.isLeft = true ∧
      match g, x with
      | .inl (.inr (.inr g₀)), x₀ =>
          qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
            (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
      | _, _ => True
  let qBufStrong := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (WireG ℓ)
    (sessQueryMaxWire ℓ n_red) (qPredStrongWire ℓ n_red)
  have hExpr0 : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'),
      ExprOps fsOpB0 ex →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex := by
    intro _ _ ex hex
    rw [← sEnc_eq_aEnc]
    exact compileExpr_sumInl_okOn (compEMF ℓ Pt w)
      (compEMF_extOKOn_opB ℓ Pt w 35 hw64 (by omega) RAMMacros.none)
      (by decide) (by omega) ex hex
  have hscOK : SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]
    exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw64 A rfl
  have hqcCan := wireOtccaQC_canonAt (n := n_red) C encT hw0 hw64 hw192 hLaw hPtEq hcapP hcapW
    P_out Q_domWire qBufStrong
    (fun g x hL _ hQ =>
      stageQBufOKWhere_of_fsPad (WireG ℓ) hI (qPredStrongWire ℓ n_red) g x hL
        (by rcases g with ((_ | _ | _) | _) <;> exact hQ.2))
  have hLoopCan := concreteLoopCanonOK (O := atomicFsOps ℓ Pt C encT)
    (P := P_out) (Q := Q_domWire) (qBufOK := qBufStrong)
    (w := w) (enc := aEnc ℓ Pt) (A := A) sc qc (le_refl 35)
  have hSafe := dynFsLWireRedR_safeAt_isLeft (Pt := Pt) ℓ C encT hw0 (fsQ q) A
  have hO0 := dynFsLWireRedR_ops0 (Pt := Pt) (ℓ := ℓ) C encT hw0 (fsQ q)
  have hCanI := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode
    (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
    hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.1 hXI hO0.1
  have hCanS := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode
    (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
    hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.2.1 hXS hO0.2.1
  have hCanF := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode
    (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
    hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.2.2 hXF hO0.2.2
  let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessSlotAnsCap ℓ t ∧
    BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits
  obtain ⟨Reach, hXI_le, hXS_le, hXF_le, hRtime, hInitReach,
    hFitsI, hFitsS, hFitsF, hQOutI, hQOutS, hQOutF⟩ :=
    lWireRed_dyn_runtime_bundle (Pt := Pt) (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtF hℓ hq32 hW C encT
  have hQok : ∀ t, sessSlotQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧
      66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := by
    intro t ht
    have hlen := sessSlotQPred_encode_le ht
    have hNat := natFieldsFit_slot_of_natFit60 hw64 t ht.2.1
    exact ⟨inOK_fsHB_of_slot_le hWin hℓ hW hlen,
      valFitsW_slotQenc hWin hℓ hW t ht.1 hNat,
      by dsimp only [sessQueryMaxSlot, fsOtherTD] at hlen ⊢; omega⟩
  have hQLeft_all := redQueriesIn_liftRestRed_isLeft
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl I_R) restL
    (reSampR f (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.init ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.handle ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.finish :=
    ⟨hQLeft_all.init, hQLeft_all.handle, hQLeft_all.finish⟩
  have hQSmall_all := (fsLiftRest1_reSampR_small_and_ops f
    (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)) (dynFsLWireRed_fsPreSmall C encT)).1
  have hQSmall : QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.init ∧
      QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.handle ∧
      QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.finish :=
    ⟨hQSmall_all.init, hQSmall_all.handle, hQSmall_all.finish⟩
  obtain ⟨hNoPrimI, hNoPrimF, hQPI, hQGI, hQPS, hQGS, hQPF, hQGF⟩ :=
    lWireRed_queries_bounds (Pt := Pt) (q := q) hℓ hw0 C encT
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨2, 1, 512, fsSlotActualXS ℓ n_red q / 1536⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  obtain ⟨⟨hrEq, hTK, htI, htS, htF⟩, Inv, hPhases0⟩ :=
    dynFsSlot1_phases_closed (C_max := C_max) (B := B) (n := n_red) (q := q)
      (WireG ℓ) hWin hLaw (lawful_wireG_domain ℓ) hPtF C encT hI le_rfl hBFits hBBank
      A E qc R bPrim (wireAnsBudget ℓ) ansG_cap (sessQueryMaxWire ℓ n_red)
      (qPredStrongWire ℓ n_red) (fun _ => True) PostStep
      (shortAnsNonemptyAt_sum_wire hNE)
      (fun _ _ => trivial)
      (fun wq hq => by cases wq <;> exact wireAnsBudget_le_cap_of_strong _ hq)
      (mul_1536_wtStageExtra_le_wireOtccaQC_XQ C encT hw64 hw0 hbPrim0)
      hQSmall hQLeft hcI hcS hcF sc hLI hLS hLF
      (Reach := Reach) (Q_ok := sessSlotQPred ℓ n_red) hQok
      XI (compXBSum_of_compXB hXI) hXI_le
      XS (compXBSum_of_compXB hXS) hXS_le
      XF (compXBSum_of_compXB hXF) hXF_le
      (hGenHT.init hXI) (hGenHT.handle hXS) (hGenHT.finish hXF)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanI)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanS)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanF)
      (fun g x y hQ hSA =>
        shortAnsAt_to_fsWirePadA C encT hw0 hbPrim0
          (fun g' x' => g'.isLeft = true ∧
            match g', x' with
            | .inl (.inr (.inr g₀)), x₀ =>
                qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
                  (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
            | _, _ => True)
          (fun g₀ x₀ hQ₀ => by cases g₀ <;> exact wireAnsBudget_le_cap_of_strong _ hQ₀.2.1)
          g x y hQ.1 (by rcases g with ((_ | _ | _) | _) <;> exact hQ) hSA)
      hRtime hInitReach hFitsI hFitsS hFitsF
      (fun xIn => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutI xIn))
      (fun xIn k t s hk hQt hR =>
        compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutS xIn k t s hk hQt hR))
      (fun xIn k s b hk hR =>
        compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutF xIn k s b hk hR))
      Q_init Q_step Q_fin
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrimI),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQPI)
          (Nat.zero_le _),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQGI)
          (Nat.zero_le _)⟩
      ⟨rfl, Or.inl le_rfl,
        le_of_eq_of_le
          (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle) hQPS,
        le_of_eq_of_le
          (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle) hQGS⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrimF),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQPF)
          (Nat.zero_le _),
        le_of_eq_of_le
          ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQGF)
          (Nat.zero_le _)⟩
  have hTlWire_eq : Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)) =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed := rfl
  have hLWInitP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))).initP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.initP := rfl
  have hLWHdlP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))).handleP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.handleP := rfl
  have hLWFinP : (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
      (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))).finishP =
      (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.finishP := rfl
  rw [hTlWire_eq] at hrEq hTK htI htS htF
  rw [hLWInitP, hLWHdlP, hLWFinP] at hPhases0
  let rcTight := nativeRC E EC R (dynFsSlotCC ℓ Pt w hw0 n_red q)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
    (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
  let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) +
    rcTight.init.tSuf + 1
  let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) +
    rcTight.step.tSuf + 1
  let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) +
    rcTight.fin.tSuf + 1
  have hTimeEq : ∀ (R_any : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ)
        (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool),
      let rc := nativeRC E EC R_any (dynFsSlotCC ℓ Pt w hw0 n_red q)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
      (rc.init.tPre + (35 * R_any.init.cost + rc.init.xMax) + rc.init.tSuf + 1) +
        fsQ q * (rc.step.tPre + (35 * R_any.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) +
        (rc.fin.tPre + (35 * R_any.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1) =
      ((1 + (fsOtherTD ℓ n_red + 5)) + (35 * R_any.init.cost + fsSlotActualXI q) +
        (7 + (2 + fsOtherTS ℓ q)) + 1) +
        fsQ q * ((fsOtherTD ℓ n_red + 5) + (35 * R_any.handle.cost + fsSlotActualXS ℓ n_red q) +
          (7 + (2 + fsOtherTS ℓ q)) + 1) +
        ((fsOtherTD ℓ n_red + 5) + (35 * R_any.finish.cost + fsSlotActualXF) +
          (3 + (2 + fsOtherTS ℓ q)) + 1) :=
    fun _ => rfl
  have hTimeSum : tInitTight + fsQ q * tStepTight + tFinTight ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
    dsimp only [tInitTight, tStepTight, tFinTight, rcTight]
    rw [hTimeEq R]
    exact lWireRed_phaseTime_sum_le hℓ hcI hcS hcF
  have htS_fuel : ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
      (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
      tStepTight ≤ stepFuel w
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.tStep
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.tStepK
        (gameOf (SlotG Pt ℓ)) gq := by
    intro gq _ _
    rw [stepFuel_nil_of hTK]
    exact htS
  have hPhasesSem : ∀ x : (IdentityKey × IdentityKey) × Unit,
      (BitCodec.encode x).length ≤ 4096 →
      (MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + WireG ℓ) w
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.initP tInitTight Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim (wireAnsBudget ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => Inv x (fsQ q) snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
       Computational.Proofs.WordRAM.Link.BankedChainStages.StagePhaseQBound
        (sessPrimSpec ℓ Pt) (WireG ℓ) w bPrim (wireAnsBudget ℓ)
        (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.initP
        tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x (fuel + 1) snap →
        ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
          (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
          MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + WireG ℓ) w
            (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.handleP tStepTight Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim (wireAnsBudget ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ sessSlotAnsCap ℓ gq ∧
              BitCodec.encode (⟨gq, (gameOf (SlotG Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (SlotG Pt ℓ).Range q') =
                BitCodec.encode gq ++ outBits ∧
              True ∧
              Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          Computational.Proofs.WordRAM.Link.BankedChainStages.StagePhaseQBound
            (sessPrimSpec ℓ Pt) (WireG ℓ) w bPrim (wireAnsBudget ℓ)
            (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.handleP
            tStepTight Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x fuel snap → ∀ b : Bool,
        MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + WireG ℓ) w
          (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.finishP tFinTight Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim (wireAnsBudget ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        Computational.Proofs.WordRAM.Link.BankedChainStages.StagePhaseQBound
          (sessPrimSpec ℓ Pt) (WireG ℓ) w bPrim (wireAnsBudget ℓ)
          (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.finishP
          tFinTight Q_fin snap [b]) := by
    intro x _
    obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x
    refine ⟨⟨hPI.1, hPI.2.2⟩, fun fuel snap hInv gq hQt _ => ?_, fun fuel snap hInv b => ?_⟩
    · obtain ⟨hHS, _, hQS⟩ := hPS fuel snap hInv gq hQt
      exact ⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + WireG ℓ)
        (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, trivial, h3⟩) hHS, hQS⟩
    · obtain ⟨hHF, _, hQF⟩ := hPF fuel snap hInv b
      exact ⟨hHF, hQF⟩
  refine
    { hr_lo := by change 6 ≤ numRegs; decide
      hr_hi := by change numRegs ≤ 256; decide
      hProgBits := hStatic.1
      hProgLen := hStatic.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le
        (ansG_in := sessSlotAnsCap ℓ) (n_in := sessQueryMaxSlot ℓ n_red)
        (ansG_out := wireAnsBudget ℓ) (dA := ())
        (w := w) (qF := fsQ q) (qOut := fsQ q)
        (primImpl := primImpl)
        (R := (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed)
        (qPredIn := sessSlotQPred ℓ n_red) (ansPredIn := fun _ _ => True)
        (bPrim := bPrim) (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin)
        (Inv := Inv)
        htI htS_fuel htF
        (by dsimp only [Q_init, Q_step, Q_fin]; omega) hPhasesSem
      hPhases := ⟨tInitTight, tStepTight, tFinTight, Q_init, Q_step, Q_fin, Inv,
        htI, htS_fuel, htF, hTimeSum,
        by
          dsimp only [Q_init, Q_step, Q_fin, ratchetFsAdapterBudgetN]
          omega,
        by dsimp only [Q_init]; omega,
        by dsimp only [Q_step]; omega,
        by dsimp only [Q_fin]; omega,
        by dsimp only [Q_init]; omega,
        by dsimp only [Q_step]; omega,
        by dsimp only [Q_fin]; omega,
        by
          have hExtra := fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ
          dsimp only [Q_init, Q_step, Q_fin]
          omega,
        fun x hx => by
          obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x
          obtain ⟨hSI, hSS, hSF⟩ := hPhasesSem x hx
          exact ⟨⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
              _ (fun _ _ h => ⟨rfl, h⟩) hSI.1, hPI.2.1, hSI.2⟩,
            fun fuel snap hInv gq hQt hglen =>
              ⟨(hSS fuel snap hInv gq hQt hglen).1,
               (hPS fuel snap hInv gq hQt).2.1,
               (hSS fuel snap hInv gq hQt hglen).2⟩,
            fun fuel snap hInv b =>
              ⟨(hSF fuel snap hInv b).1,
               (hPF fuel snap hInv b).2.1,
               (hSF fuel snap hInv b).2⟩⟩⟩ }

/-- **Unconditional `SessAdv1Spec` for `(dynFsCompiledReds …).lWireRed` at `sessAllPrimCap`**
(`0` `Fits w (qep + 1)` binders). -/
theorem dynFsCompiledReds_lWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hEq⟩ := hPtF
  exact dynFsCompiledReds_lWireRed_sessAdv1Spec_bPrim hWin hLaw ⟨k, hk, hEq⟩ hℓ hq32 hW
    C encT primImpl (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap (fun p => (hEq p).trans_le hk))

/-- **Unconditional `SessAdv1Spec` for `(dynSessionRAMRedsTight …).fs.lWireRed`**
polymorphic over explicit `(hop2PrgParams, hop2PrfParams, xSFig8)`. -/
theorem dynSessionRAMRedsTight_lWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynFsCompiledReds_lWireRed_sessAdv1Spec hWin hLaw hPtF hℓ hq32 hW C encT primImpl

end LWireRedCloser

/-! ## §4. Closed `0`-Hypothesis Regime A (`w = 64`) & Wide-Word Regime B (`w = 192`) Witnesses -/

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire
