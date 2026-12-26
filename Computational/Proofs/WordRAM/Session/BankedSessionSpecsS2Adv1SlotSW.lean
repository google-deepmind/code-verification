/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, sessPhaseTimeSlot, sessQueryMaxSlot, sessSlotAnsCap, sessSlotQPred appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Unconditional `#22` Slice `s2` `slotSaltRed` & `slotWireRed` Banked Phase Specs (`BankedSessionSpecsS2Adv1SlotSW`)

**Not trusted.** Discharges the `SessionRedsPhaseSpecs.{slotSaltRed, slotWireRed}` fields
(`BankedSessionSpecs.lean:1298-1324`) for `(dynSessionRAMRedsTight …).fs.{slotSaltRed, slotWireRed}`
across all `m < 2 * (fsQ q + maxForwardJumps + 2)` with zero open obligations and zero
`Fits w (qep + 1)` hypothesis:

1. **`dynFsSlotSaltRed_sessAdv1Spec`**: proves `SessAdv1Spec` on `SlotG Pt ℓ → SlotG Pt ℓ` at
   `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.
2. **`dynFsSlotWireRed_sessAdv1Spec`**: proves `SessAdv1Spec` on `SlotG Pt ℓ → SlotG Pt ℓ` at
   `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.

LEAVES: `#22` (`TCH-2` Session `s2` `slotSaltRed` & `slotWireRed`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotSaltRedAtomic
  slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr lHeaderExpr
  lIdsExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr
  sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries TEmbed liftC
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes exprReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_inlR queriesIn_liftC
  queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC queries_reSampC reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_exactXSum
  compXBSum_of_compXB cost_liftC_elimDynComp_noLIds_le elimDynComp_liftStaticC exactXSum
  exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_liftC_elimDynComp_noLIds_le
  exactXSum_renameM_eq gsuppFiniteAll_unpad noLIdsC_liftStaticC noLIdsC_reSampC noLIdsE_liftStaticE
  swOpBExt swOpMacroExt_exprNodes_le swOpMacroExt_tightEN_le swOpNExt
  tightCN_elimDyn_compilePureComp_le)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (sessAdv1Spec_of_phases_closed)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core (compFitsW_dynFinishWrap
  compFitsW_dynHandleWrap compFitsW_dynInitWrap compOpWeight compOpWeight_compilePureComp_le
  compOpWeight_reSampC compQFit_dynFinishWrap compQFit_dynHandleWrap compQFit_dynInitWrap
  compQFit_mono compQFit_of_queriesIn_shared costedRed_heq_parts dynFinishWrap dynHandleWrap
  dynInitWrap dynWrap_cost_nodes_queries elimDynRed_fsLiftRest1_eqs exprOpWeight
  exprOpWeight_renameM fsSlot_total_time_le_shared liftC_noStbl_queries_inl_le
  liftC_queries_game_eq mem_gsupp_dynHandleWrap mem_gsupp_dynInitWrap
  natFieldsFit_slot_of_natFit60 noLIdsC_compilePureComp_of postStep_of_slotRespOK_shared
  queriesIn_isLeft_of_fsPadSmallTag queries_congr_wQ queries_renameM_eq ren2_env_eq ren3_env_eq
  sSup_image_le sessAllPrimCap_eq_local shortAnsNonemptyAt_sum_default srcCompOpB)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAllPrimCap
  sessPhaseTimeSlot sessQueryMaxFs sessQueryMaxSlot sessSlotAnsCap sessSlotAnsCap_pos sessSlotQPred
  shortAnsNonemptyAt_sessAllPrimCap slotPairFit)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsSlotSaltRed_fsPreSmall
  dynFsSlotWireRed_fsPreSmall fsLiftRest1_reSampR_small_and_ops fsPadSmallTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on
  shortAnsAt_to_fsSlotPadA slotOtccaQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsSlot1_phases_closed fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_slotOtccaQC_XQ)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey defaultIdOf
  dynExtOps dynIdKeyE dynInTy dynPartyIdKeyE elimDynComp elimDynRed instDynComp instDynRed
  liftC_elimDynComp_queries_eq noLIdsC noLIdsE pureOpLiftFs ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs
  dynFsSlotSaltRedR_ops dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs
  dynFsSlotWireRedR_ops liftStaticRed slotSwMacroBundleExt swOpMacroExt swOpsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff compNodes_inlR
  compNodes_renameM compQFit_inlR_iff cost_inlR gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compQFit_liftC_elimDynComp_iff
  liftE_of_qFree pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_ok35 fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum sampleIdealBlocksC)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn slotOtccaTargetIfaceR
  slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (inOK_of_len_le_slot nativeWire_decodeOut
  slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (slotLiftKit)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA padDomCodec padPairCodec
  slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadRDecExpr_ok)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len exactX_le_dynX_slot fsEMF_extR7 fsTbl_postE_nodes
  layoutOK_of_compReq_le sessOK_ite_max slotAdBound_of_enc_len slotE slotEC slotEC_extRC7 slotLiftC
  slotLiftE slotPadA_gsuppFinite slotPadI slotQueryFit_enc_bound slotRTSer_time_le slotSiteD
  valFitsW_bv256 valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (qFree_renameM sessOK_wkTop1
  slotLiftE_letE_eq slotLiftE_pair slotLiftE_ret_of_qFree)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (compNodes_liftC_le_tightCN exprNoOp
  slotSalt_handle_cost slotSalt_init_cost slotSwQB slotSwQueryMacro_tightCN_le slotSwSB
  slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN swOpB tightCN_reSampC tightCN_renameM)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (OstSlotOK SaltSlotOK SlotSaltReach
  SlotWireReach compile_eqSaltE_ok compile_isSlotChalSaltE_ok env_get_succ env_get_zero ostAT
  qFree_compile_eqChalSomeE qFree_compile_eqSaltE qFree_compile_isSlotChalSaltE
  qFree_compile_saltOfE saltSlotStAT sessOK_of_cm_eq sessOK_of_opq slotCompileC slotCompileE
  slotCompileE_bool slotCompileE_fst slotCompileE_ite slotCompileE_not slotCompileE_snd
  slotCompileE_var slotLiftC_bind_eq slotLiftC_caseSum_qFree slotLiftC_ite_qFree
  slotLiftC_ite_sessOK slotLiftC_otImplEncC_ok slotLiftC_querySlotDecC_ok slotLiftC_querySlotEncC_ok
  slotLiftC_ret_eq slotLiftC_slotKeyOfC_ok slotLiftC_slotSaltEncC_false_ok slotLiftC_slotSaltInitC_ok
  slotLiftE_compile_eqChalSomeE_ok slotLiftE_or_sessOK slotLiftE_wkTop1 slotSaltRed_handle_sessOK)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (slotWireHandlePre
  slotWireRed_handle_okSum_at slotWire_handle_cost)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (compileComp_fsEMF97_okHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (slotOtccaEC_extOKCHaltOn)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy slotOtccaIface wireOps)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (otccaOps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalInst.Costed (decKE decRE emptySaltSlotStE encKE encRE eqADE eqCE
  eqChalSomeE eqSaltE isSlotChalSaltE isSomeE leE orE ostTy otImplDecC otImplEncC querySlotDecC
  querySlotEncC saltOfE saltSlotStTy sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC
  slotRedDecC slotRedEncC slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN)
open _root_.CryptoVerification.E2E.Abstract (sessionWireMin)
open _root_.CryptoVerification.E2E.RAM (PtPrfG SlotG fsQ gameOf sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum)
open _root_.ReductionDsl (AtomicPureOp AtomicSymOp BV256 Comp CostedReduction Env Expr Iface OTCCATag Ops
  PlainT Sig Ty UniformSamplerTag atomicFsOps atomicSig derivedMsgKeysT extractPtPrfBaseIface
  liftRen slotAdOfV slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface wireSaltCtOfV wireSaltCtT
  wireSaltCtV)
open _root_.SessionPrim (sessPrimSpec)

/-! ## §0. Local Shorthands & Shared Context -/

local notation "cPSC" => clampedProtoSignalCodec

private structure SWRunCtx (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] where
  hWin : RAMWordWindow w
  hLaw : LawfulBitCodec Pt
  hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k
  hℓ : ℓ < 10 ^ 6
  hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red
  C : Crypto
  encT : Pt → PublicKey

private abbrev SWRunCtx.hw0 {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt) : 0 < w :=
  pos_of_ramWordWindow K.hWin

private theorem SWRunCtx.hPtLe {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt) : ptBitsOf Pt ≤ 512 :=
  (ptBitsOf_spec K.hPtFixed).1

private theorem SWRunCtx.hPtEq {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt) :
    ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt :=
  (ptBitsOf_spec K.hPtFixed).2

private abbrev SWEmb (ℓ : ℕ) (Pt : Type) := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
private abbrev SWTbl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) :=
  fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
private abbrev SWOpq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :=
  withOpQ (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)) (SWEmb ℓ Pt)
    (SWTbl ℓ Pt C encT) (noStbl (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)))
private abbrev SWRest (ℓ : ℕ) (Pt : Type) := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
private abbrev SWExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) :=
  CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
    (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool
private abbrev SWPadRed (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :=
  CostedReduction (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
    (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool
private abbrev SWQ (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] := (slotOtccaCodec ℓ Pt).Q
private abbrev SWR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] := (slotOtccaCodec ℓ Pt).R
private abbrev SWComp (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
    (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
private abbrev SWSOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :=
  SessOK (Γ := Γ) (t := t) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
    (slotSiteD ℓ Pt C encT w hw0 n)
private abbrev SWLiftCore {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t}
    (c : Comp (atomicFsOps ℓ Pt C encT)
      (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)) Γ t) :=
  liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
    (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) c
private abbrev SWLiftDynR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (R0 : SWExtRed ℓ Pt C encT) :=
  fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R0))
private abbrev SWWtPrim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ :=
  fun g =>
    match g with
    | .inl (.inl _) => 1
    | _ => 0
private abbrev SWWtGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ :=
  fun g =>
    match g with
    | .inl (.inr (.inr _)) => 1
    | _ => 0

private abbrev swTy {ℓ : ℕ} {Pt : Type} (t : Ty (saltWireSig Pt ℓ)) :=
  mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) t

private abbrev swCtx {ℓ : ℕ} {Pt : Type} (Γ : List (Ty (saltWireSig Pt ℓ))) :=
  mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ

private abbrev swStTy {ℓ : ℕ} {Pt : Type} (slTy srTy : Ty (saltWireSig Pt ℓ)) : Ty (atomicSig ℓ Pt) :=
  .prod (.tbl (swTy slTy)) (.tbl (swTy srTy))

private abbrev swCodecQ (Pt : Type) (ℓ : ℕ) := (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q

private abbrev SWEncArm (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (sTy : Ty (saltWireSig Pt ℓ)) :=
  ∀ {Γ}, SWComp ℓ Pt C encT idOf
    (sTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) sTy)

private abbrev SWDecArm (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (sTy : Ty (saltWireSig Pt ℓ)) :=
  ∀ {Γ}, SWComp ℓ Pt C encT idOf
    (sTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) sTy)

private noncomputable abbrev SWXSum {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t} :=
  exactXSum (Γ := Γ) (t := t) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
    (slotEC ℓ Pt C encT w hw0 n)

private abbrev SWLay {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t) :=
  LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) cm)

private abbrev SWFits {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t} :=
  compFitsW (O := atomicFsOps ℓ Pt C encT) (Γ := Γ) (t := t) w (aEnc ℓ Pt)
    (fsSlotPadA ℓ Pt C encT w hw0 n)

private abbrev swSrcCN {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {idOf} {Γ t} (c : SWComp ℓ Pt C encT idOf Γ t) :=
  srcTightCN swOpBExt swOpNExt slotSwSB slotSwQB c

private abbrev SWQOk (ℓ n : ℕ) (Pt : Type) [BitCodec Pt] (t : (SlotG Pt ℓ).Domain) : Prop :=
  sessSlotQPred ℓ n t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n

private abbrev SWPostStep (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (t : (SlotG Pt ℓ).Domain) (outBits : List Bool) : Prop :=
  outBits.length ≤ sessSlotAnsCap ℓ t ∧
  BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
    BitCodec.encode t ++ outBits

/-! ## §1. Structural Helpers: `noLIdsC`, `NoGameTag`, `exactXSum` Transfers, & Node/Query Bounds -/

section StructuralHelpers

private theorem fsTblAdv_pure_none (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) (p : AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := rfl

private def noIdsOfOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey} :
    (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → Bool
  | .inr (.inr .idsOf) => false
  | _ => true

private theorem noLIdsE_swOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) (ho : noIdsOfOp o = true) :
    noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  have hKE : noLIdsE (aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE]
    simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]
  have hKD : noLIdsE (aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE]
    simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]
  match o with
  | .inl .enc => exact hKE
  | .inl .dec => exact hKD
  | .inr (.inl .enc) =>
    dsimp only [swOpMacroExt, aeadREncExprExt, noLIdsE]
    erw [noLIdsE_liftStaticE]
    rfl
  | .inr (.inl .dec) =>
    dsimp only [swOpMacroExt, aeadRDecExprExt, noLIdsE]
    erw [noLIdsE_liftStaticE]
    rfl
  | .inr (.inr .idsOf) => exact Bool.noConfusion ho
  | .inl .saltOf | .inl .eqAD | .inl .eqM | .inl .eqC | .inl .eqSalt
  | .inr (.inl .saltOf) | .inr (.inl .eqAD) | .inr (.inl .eqM) | .inr (.inl .eqC)
  | .inr (.inl .eqSalt) | .inr (.inr .hdrOf) | .inr (.inr .eqHdr)
  | .inr (.inr .fitPlainOp) => exact noLIdsE_liftStaticE _

private def swNoIdsE {S : Sig} {O : Ops S} (p : O.Op → Bool) : ∀ {Γ t}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && swNoIdsE p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    swNoIdsE p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => swNoIdsE p a && swNoIdsE p b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => swNoIdsE p c && swNoIdsE p a && swNoIdsE p b

private def swNoIdsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) : ∀ {Γ t}, Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => swNoIdsE p e
  | _, _, .bind c k => swNoIdsC p c && swNoIdsC p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    swNoIdsE p b && swNoIdsC p c && swNoIdsC p d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    swNoIdsE p e && swNoIdsC p b
  | _, _, .consumeFirstM _ l c m => swNoIdsE p l && swNoIdsC p c && swNoIdsE p m
  | _, _, .foldM _ l z f => swNoIdsE p l && swNoIdsE p z && swNoIdsC p f

private theorem swNoIdsE_sound {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    ∀ {Γ t} (e : Expr O Γ t), swNoIdsE p e = true → ExprOps (fun o => p o = true) e := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih =>
    simp only [swNoIdsE, Bool.and_eq_true] at h
    exact ⟨h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3 =>
    simp only [swNoIdsE, Bool.and_eq_true] at h
    exact ⟨i1 h.1.1, i2 h.1.2, i3 h.2⟩
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | letE _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2
  | appendL _ _ _ i1 i2 | tget _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 =>
    simp only [swNoIdsE, Bool.and_eq_true] at h
    exact ⟨i1 h.1, i2 h.2⟩

private theorem swNoIdsC_sound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) :
    ∀ {Γ t} (c : Comp O I Γ t), swNoIdsC p c = true → CompOps (fun o => p o = true) c := by
  intro Γ t c h
  induction c with
  | ret e | sample _ e | query _ e => exact swNoIdsE_sound p e h
  | bind _ _ i1 i2 =>
    simp only [swNoIdsC, Bool.and_eq_true] at h
    exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    simp only [swNoIdsC, Bool.and_eq_true] at h
    exact ⟨swNoIdsE_sound p b h.1.1, i1 h.1.2, i2 h.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [swNoIdsC, Bool.and_eq_true] at h
    exact ⟨swNoIdsE_sound p e h.1, ih h.2⟩
  | consumeFirstM _ l _ m ih =>
    simp only [swNoIdsC, Bool.and_eq_true] at h
    exact ⟨swNoIdsE_sound p l h.1.1, ih h.1.2, swNoIdsE_sound p m h.2⟩
  | foldM _ l z _ ih =>
    simp only [swNoIdsC, Bool.and_eq_true] at h
    exact ⟨swNoIdsE_sound p l h.1.1, swNoIdsE_sound p z h.1.2, ih h.2⟩

private theorem noLIdsC_reSampC_slotSw_b {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t)
    (hc : swNoIdsC noIdsOfOp c = true := by rfl) :
    noLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) = true := by
  rw [noLIdsC_reSampC]
  exact noLIdsC_compilePureComp_of (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o => noIdsOfOp o = true) (noLIdsE_swOpMacroExt C encT)
    (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) c
    (swNoIdsC_sound noIdsOfOp c hc)

private def NoGameTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (slotPadI ℓ Pt C encT w hw0).Tag → Prop :=
  fun g =>
    g.isLeft = true ∧
    match g with
    | .inl (.inr (.inr _)) => False
    | _ => True

private theorem exprOps_true_local {S : Sig} {O : Ops S} {P : O.Op → Prop} (hP : ∀ o, P o) :
    ∀ {Γ t} (e : Expr O Γ t), ExprOps P e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hP o, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 => exact ⟨i1, i2, i3⟩
  | _ => exact ⟨‹_›, ‹_›⟩

private theorem compOps_true_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (hP : ∀ o, P o) :
    ∀ {Γ t} (c : Comp O I Γ t), CompOps P c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_true_local hP e
  | bind _ _ i1 i2 => exact ⟨i1, i2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    exact ⟨exprOps_true_local hP b, i1, i2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨exprOps_true_local hP e, ih⟩
  | consumeFirstM _ l _ m ih => exact ⟨exprOps_true_local hP l, ih, exprOps_true_local hP m⟩
  | foldM _ l z _ ih => exact ⟨exprOps_true_local hP l, exprOps_true_local hP z, ih⟩

private theorem queriesIn_noGame_slotLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    QueriesIn (NoGameTag ℓ Pt C encT w hw0) (slotLiftC hw0 C encT c) := by
  dsimp only [slotLiftC, slotOtccaTargetIfaceR]
  refine (queriesIn_inlR _ _ _).mpr ?_
  have hr : QueriesIn (I := reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw0) c) :=
    (queriesIn_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) _ c).mpr hc
  exact queriesIn_liftC (fun _ hs => Bool.noConfusion hs) _
    (compOps_true_local (fun _ _ => ⟨rfl, trivial⟩) _)
    (QueriesIn.mono (fun _ (h : False) => h.elim) _ hr)

private def compNoQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t}, Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compNoQueriesB c && compNoQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoQueriesB b

private theorem queriesIn_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ t} (c : Comp O I Γ t), compNoQueriesB c = true → QueriesIn (fun _ => False) c := by
  intro Γ t c h
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact Bool.noConfusion h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    simp only [compNoQueriesB, Bool.and_eq_true] at h
    exact ⟨i1 h.1, i2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem compQFit_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ t} (c : Comp O I Γ t) (hc : compNoQueriesB c = true := by rfl) (ρ : Env Γ) :
    compQFit A Q c ρ :=
  compQFit_of_queriesIn_shared A Q (fun _ => False) (fun _ _ h => h.elim) c ρ
    (queriesIn_of_noQueriesB c hc)

private def srcGameQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t}, Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query _ _ => 1
  | _, _, .bind c k => srcGameQ c + srcGameQ k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => max (srcGameQ c) (srcGameQ d)
  | _, _, .iter n _ b | _, _, .findM n _ b | _, _, .anyM n _ b | _, _, .mapM n _ b
  | _, _, .consumeFirstM n _ b _ | _, _, .foldM n _ _ b => n * srcGameQ b

private theorem srcGameQ_eq_zero_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : ∀ {Γ t} (c : Comp O I Γ t), compNoQueriesB c = true → srcGameQ c = 0 := by
  intro Γ t c h
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact Bool.noConfusion h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    simp only [compNoQueriesB, Bool.and_eq_true] at h
    simp only [srcGameQ, i1 h.1, i2 h.2, Nat.add_zero, Nat.max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [srcGameQ, ih h, Nat.mul_zero]

private theorem srcGameQ_slotRedHandleC_le {ℓ k : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)}
    (encL : SWEncArm ℓ Pt C encT idOf slTy) (decL : SWDecArm ℓ Pt C encT idOf slTy)
    (encR : SWEncArm ℓ Pt C encT idOf srTy) (decR : SWDecArm ℓ Pt C encT idOf srTy)
    (hEL : ∀ {Γ}, compNoQueriesB (encL (Γ := Γ)) = true)
    (hDL : ∀ {Γ}, compNoQueriesB (decL (Γ := Γ)) = true)
    (hER : ∀ {Γ}, compNoQueriesB (encR (Γ := Γ)) = true)
    (hDR : ∀ {Γ}, compNoQueriesB (decR (Γ := Γ)) = true) :
    srcGameQ (slotRedHandleC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT
      idOf 1 1 k encL decL encR decR) ≤ 1 := by
  dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, srcGameQ]
  rw [srcGameQ_eq_zero_of_noQueriesB _ hEL, srcGameQ_eq_zero_of_noQueriesB _ hDL,
    srcGameQ_eq_zero_of_noQueriesB _ hER, srcGameQ_eq_zero_of_noQueriesB _ hDR]
  decide

private theorem compilePureComp_queries_le_srcGameQ {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    (hqry : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) ≤ srcGameQ c := by
  intro Γ t c
  induction c with
  | ret _ => exact le_rfl
  | sample s _ =>
    dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
    rw [queries_renameM_eq, hsmp s]
  | query g _ =>
    dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
    rw [queries_renameM_eq, Nat.zero_add]
    exact hqry g
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    dsimp only [compilePureComp, srcGameQ, Comp.queries]
    clear * - i1 i2
    omega
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
    dsimp only [compilePureComp, srcGameQ, Comp.queries]
    exact Nat.mul_le_mul_left n ih

private def nonPureFsOpW (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def swOpQB :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .enc | .inl .dec | .inr (.inl .enc) | .inr (.inl .dec) => 4
  | .inl .eqAD | .inr (.inl .eqAD) => 2
  | .inr (.inr .hdrOf) => 1
  | _ => 0

private def slotSwSampQB : (Unit ⊕ UniformSamplerTag Bool) → ℕ
  | .inl () => 2
  | .inr _ => 0

private theorem swOpMacro_exprOpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ o, exprOpWeight (nonPureFsOpW ℓ Pt C encT)
      (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpQB o := by
  have hPure : ∀ {Γ} (p : AtomicPureOp) (e : Expr (atomicFsOps ℓ Pt C encT) Γ _),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (opPure ℓ Pt C encT p e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e := by
    intro Γ p e
    dsimp only [opPure, exprOpWeight, nonPureFsOpW]
    exact Nat.add_zero _
  have hSym : ∀ {Γ} (s : AtomicSymOp) (e : Expr (atomicFsOps ℓ Pt C encT) Γ _),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (opSym ℓ Pt C encT s e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e + 1 := fun _ _ => rfl
  have hPtEnc : ∀ {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ _),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (opPtEncPk ℓ Pt C encT e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e + 1 := fun _ => rfl
  have hSalt : ∀ {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ _),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (saltOfSlotAdExpr ℓ Pt C encT e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e := fun _ => rfl
  have hLIds : ∀ {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ .nat),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (lIdsExpr ℓ Pt C encT idOf e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e := by
    intro Γ e
    dsimp only [lIdsExpr, idKeyLitExpr, exprOpWeight]
    simp only [hPure, exprOpWeight, Nat.max_self, Nat.add_zero]
  have hLHdr : ∀ {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ _),
      exprOpWeight (nonPureFsOpW ℓ Pt C encT) (lHeaderExpr ℓ Pt C encT e) =
        exprOpWeight (nonPureFsOpW ℓ Pt C encT) e + 1 := by
    intro Γ e
    dsimp only [lHeaderExpr, pkLitExpr, exprOpWeight]
    simp only [hPure, hPtEnc, exprOpWeight, Nat.zero_add, Nat.add_zero]
    rfl
  intro o
  rcases o with (o | o | o)
  all_goals cases o
  all_goals
    dsimp only [swOpMacro, swOpQB, saltWireOps, Ops.sum, Sum.elim, aeadREncExpr, aeadRDecExpr,
      aeadKEncExpr, aeadKDecExpr, fitPlainExpr, eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr,
      eqLpubExpr, eqWireSaltCtExpr, eqSaltExpr, eqPlainExpr, pkLitExpr, idKeyLitExpr,
      eqWireSignalHdrExpr, optBytesEqExpr, exprOpWeight]
    simp only [hPure, hSym, hPtEnc, exprOpWeight_renameM, hSalt, hLIds, hLHdr, exprOpWeight,
      Nat.zero_add, Nat.add_zero]
    decide

private theorem slotSwSampMacro_compOpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      compOpWeight (nonPureFsOpW ℓ Pt C encT)
        ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ slotSwSampQB s
  | .inl () => by
    dsimp only [slotSwMacroBundle, slotSwSampQB, sampleIdealComp, sampleIdealBlocksC,
      sampleU64Comp, exprWkTop1, Expr.wkTop1]
    simp only [compOpWeight, exprOpWeight, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr,
      signalEncodeSerOnlyExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, nonPureFsOpW,
      Nat.add_zero, Nat.mul_zero]
    omega
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => le_rfl

private theorem slotSwSampMacro_queries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
        (fun _ => 1) (fun _ => 0) = 0
  | .inl () => by
    dsimp only [slotSwMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]
    simp only [Nat.mul_zero, Nat.add_zero]
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => rfl

private abbrev slotDynLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ r} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ r) :=
  Comp.inlR (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) (SWLiftCore hw0 C encT
    (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))

private theorem swCost_of_inst_le {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hno : noLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c₁) = true)
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂)
    (hc₂ : (slotLiftC hw0 C encT c₂).cost ≤ B) :
    (slotDynLiftC hw0 C encT c₁).cost ≤ B := by
  refine (le_of_eq (cost_inlR (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) _)).trans ?_
  refine (cost_liftC_elimDynComp_noLIds_le (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt)
    (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ))
    id0 id0 _ hno).trans ?_
  rw [← reSampC_instDynComp, hInst]
  exact (le_of_eq (cost_inlR (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) _).symm).trans hc₂

private theorem queries_swLiftDynR_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (wt : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ) (R0 : SWExtRed ℓ Pt C encT) :
    (SWLiftDynR hw0 C encT R0).init.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
        (reSampC (fsSampFn ℓ Pt w hw0) R0.init))).queries (fun g => wt (.inl g)) (fun _ => 0) ∧
    (SWLiftDynR hw0 C encT R0).handle.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
        (reSampC (fsSampFn ℓ Pt w hw0) R0.handle))).queries (fun g => wt (.inl g)) (fun _ => 0) ∧
    (SWLiftDynR hw0 C encT R0).finish.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
        (reSampC (fsSampFn ℓ Pt w hw0) R0.finish))).queries (fun g => wt (.inl g)) (fun _ => 0) := by
  have hp := elimDynRed_fsLiftRest1_eqs (W := SlotG Pt ℓ) C encT (fsSampFn ℓ Pt w hw0) R0
  have hq := (dynWrap_cost_nodes_queries wt (slotDynLiftC hw0 C encT R0.init)
    (slotDynLiftC hw0 C encT R0.handle) (slotDynLiftC hw0 C encT R0.finish)).2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.1).trans
      (hq.1.trans (Comp.inlR_queries _ _ _))
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.2.1).trans
      (hq.2.1.trans (Comp.inlR_queries _ _ _))
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.2.2).trans
      (hq.2.2.trans (Comp.inlR_queries _ _ _))

private theorem rDyn_queries_core_inl_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (wt : (SWOpq ℓ w Pt hw0 C encT).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 1) (hwt_inr : ∀ g, wt (.inr (.inr g)) = 0)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries wt (fun _ => 0) ≤
    compOpWeight (nonPureFsOpW ℓ Pt C encT) c₂ := by
  have hwPrim : ∀ o (h : (SWTbl ℓ Pt C encT o).isSome = true),
      wt (.inl ⟨o, h⟩) ≤ nonPureFsOpW ℓ Pt C encT o := by
    intro o h
    rw [hwt_inl]
    cases o with
    | inl _ => exact Bool.noConfusion h
    | inr _ => exact le_rfl
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT)
      (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) (fun _ => rfl) id0 id0 _ _
      (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  rw [← reSampC_instDynComp, hc]
  exact (liftC_noStbl_queries_inl_le _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
    (nonPureFsOpW ℓ Pt C encT) wt hwPrim hwt_inr _).trans_eq (compOpWeight_reSampC _ _ _)

private theorem rDyn_queries_core_game_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (wt : (SWOpq ℓ w Pt hw0 C encT).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 0) (hwt_game : ∀ g, wt (.inr (.inr g)) = 1)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries wt (fun _ => 0) =
    c₂.queries (fun _ => 1) (fun _ => 0) := by
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT)
      (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) (fun _ => rfl) id0 id0 _ _
      (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  rw [← reSampC_instDynComp, hc]
  refine (queries_congr_wQ ?_ _ _).trans
    ((liftC_queries_game_eq _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) _).trans
      (queries_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
        (fun _ => 1) (fun _ => 0) c₂))
  rintro (x | ⟨_, hs⟩ | g₀)
  · exact hwt_inl x
  · exact nomatch hs
  · exact hwt_game g₀

private theorem compNodes_elimDyn_slotSw_le {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1) Γ t) :
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤
    srcTightCN swOpBExt swOpNExt slotSwSB slotSwQB c := by
  let tbl := SWTbl ℓ Pt C encT
  refine (le_of_eq (compNodes_inlR (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) _)).trans ?_
  rw [← reSampC_elimDynComp]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  exact tightCN_elimDyn_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) tbl
    swOpBExt swOpNExt slotSwSB slotSwQB (swOpMacroExt_tightEN_le C encT (SlotG Pt ℓ))
    (swOpMacroExt_exprNodes_le C encT)
    (fun s => by
      dsimp only [slotSwMacroBundleExt]
      erw [elimDynComp_liftStaticC, tightCN_renameM tbl]
      exact slotSwSampMacro_tightCN_le C encT defaultIdOf s)
    (fun g => by
      dsimp only [slotSwMacroBundleExt]
      erw [elimDynComp_liftStaticC, tightCN_renameM tbl]
      exact slotSwQueryMacro_tightCN_le C encT defaultIdOf g) c

private theorem slotDynLift_slotRedHandleC_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : SWEncArm ℓ Pt C encT defaultIdOf slTy) (decL : SWDecArm ℓ Pt C encT defaultIdOf slTy)
    (encR : SWEncArm ℓ Pt C encT defaultIdOf srTy) (decR : SWDecArm ℓ Pt C encT defaultIdOf srTy) :
    slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedHandleC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT defaultIdOf
        1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedEncC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT defaultIdOf
          1 1 k encL encR (Γ := [swCodecQ Pt ℓ]))))
      (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT defaultIdOf
          1 1 k decL decR (Γ := [swCodecQ Pt ℓ])))) := rfl

private theorem srcTightCN_slotKeyOfC_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {Γ} :
    swSrcCN (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 q (Γ := Γ)) ≤ 460 := by
  dsimp only [swSrcCN, slotKeyOfC, sampleSlotMsgKeyC, eqSaltE, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpNExt, slotSwSB,
    Bool.and_self, ite_true]
  omega

private theorem srcTightCN_slotSaltEncC_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (b : Bool) {Γ} :
    swSrcCN (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 b q (Γ := Γ)) ≤ 1600 := by
  have hK := srcTightCN_slotKeyOfC_le (ℓ := ℓ) (q := q) (Pt := Pt) C encT
    (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ)
  dsimp only [swSrcCN, slotSaltEncC, sampleSlotIdealC, isSomeE, saltOfE, encKE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hK ⊢
  simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpNExt, swOpB, slotSwSB,
    Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  clear * - hK
  omega

private theorem srcTightCN_slotSaltDecC_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (nf b : Bool) {Γ} :
    swSrcCN (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf b q (Γ := Γ)) ≤
      if nf then 1800 else 1580 := by
  have hK := srcTightCN_slotKeyOfC_le (ℓ := ℓ) (q := q) (Pt := Pt) C encT
    (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)
  dsimp only [swSrcCN] at hK ⊢
  cases nf
  all_goals
    dsimp only [slotSaltDecC, isSlotChalSaltE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE,
      decKE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpB,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    clear * - hK
    omega

private theorem srcTightCN_otImplEncC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {Γ} :
    swSrcCN (otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ)) ≤ 1600 := by
  dsimp only [swSrcCN, otImplEncC, sampleSlotIdealC, isSomeE, encRE, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpNExt, swOpB, slotSwSB,
    Bool.and_self, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  omega

private theorem srcTightCN_otImplDecC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {Γ} :
    swSrcCN (otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ)) ≤ 1580 := by
  dsimp only [swSrcCN, otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpNExt, swOpB,
    Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  omega

private theorem srcTightCN_slotRedEncC_le {ℓ k : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {slTy srTy : Ty (saltWireSig Pt ℓ)}
    (encL : SWEncArm ℓ Pt C encT defaultIdOf slTy) (encR : SWEncArm ℓ Pt C encT defaultIdOf srTy) {Γ}
    (hL : swSrcCN (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)) ≤ 1600)
    (hR : swSrcCN (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)) ≤ 1600) :
    swSrcCN (slotRedEncC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT defaultIdOf
      1 1 k encL encR (Γ := Γ)) ≤ 3500 := by
  dsimp only [swSrcCN, slotRedEncC, querySlotEncC, leE, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hL hR ⊢
  simp only [Bool.and_self, ↓reduceIte, srcTightCN, srcTightEN, exprNoOp, srcExprN, slotSwQB]
  clear * - hL hR
  omega

private theorem srcTightCN_slotRedDecC_le {ℓ k bL bR : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {slTy srTy : Ty (saltWireSig Pt ℓ)}
    (decL : SWDecArm ℓ Pt C encT defaultIdOf slTy) (decR : SWDecArm ℓ Pt C encT defaultIdOf srTy) {Γ}
    (hL : swSrcCN (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)) ≤ bL)
    (hR : swSrcCN (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)) ≤ bR) (hSum : bL + bR ≤ 3390) :
    swSrcCN (slotRedDecC (slTy := slTy) (srTy := srTy) C clampedProtoSignalCodec ℓ encT defaultIdOf
      1 1 k decL decR (Γ := Γ)) ≤ 3500 := by
  dsimp only [swSrcCN, slotRedDecC, querySlotDecC, leE, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hL hR ⊢
  simp only [Bool.and_self, ↓reduceIte, srcTightCN, srcTightEN, exprNoOp, srcExprN, slotSwQB]
  clear * - hL hR hSum
  omega

private theorem exactXSum_bind_ret_zero_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ t u} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactXSum A E EC (.bind (.ret e) k) ρ ≤ exactXSum A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactXSum, wireEval]
  rw [he, Nat.zero_add]
  apply nat_sSup_le
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_gsupp_pure hx]

private theorem exactXSum_bind_ret_sfx_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (c : Comp O I Γ a) (e : Expr O (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (hc : exactXSum A E EC c ρ ≤ M) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactXSum A E EC (.bind c (.ret e)) ρ ≤ M :=
  (Nat.add_le_add hc (sSup_image_le _ 0 fun x _ => (he x).le)).trans (Nat.add_zero M).le

private theorem exactXSum_bind_const_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (hc : exactXSum A E EC c ρ ≤ M₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactXSum A E EC k (.cons x ρ) ≤ M₂) :
    exactXSum A E EC (.bind c k) ρ ≤ M₁ + M₂ :=
  Nat.add_le_add hc (sSup_image_le _ M₂ hk)

private theorem exactXSum_dynInitWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {rIn σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀)) (idA idB : IdentityKey) (x0 : rIn.denote) :
    exactXSum A E EC (dynInitWrap cI) (.cons ((idA, idB), x0) .nil) ≤
      exactXSum A E EC cI (appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil)) := by
  dsimp only [dynInitWrap]
  refine (exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_)
  refine exactXSum_bind_ret_sfx_le _ _ _ _ _ _ _ ?_ (fun _ => rfl)
  rw [exactXSum_renameM_eq _ _ _ _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
    (ren2_env_eq _)]

private theorem exactXSum_dynHandleWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey) :
    exactXSum A E EC (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)) ≤
      exactXSum A E EC cH (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynHandleWrap]
  refine (exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  refine exactXSum_bind_ret_sfx_le _ _ _ _ _ _ _ ?_ (fun _ => rfl)
  rw [exactXSum_renameM_eq _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]

private theorem exactXSum_dynFinishWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey) :
    exactXSum A E EC (dynFinishWrap cF) (.cons (st, (idA, idB)) (.cons b .nil)) ≤
      exactXSum A E EC cF (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynFinishWrap]
  refine (exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactXSum_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  rw [exactXSum_renameM_eq _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]

end StructuralHelpers

/-! ## §2. Tight `capFs` `.dec`, `slotSaltEncC true`, Unified `slotRedHandleC` `exactXSum`, & `compQFit` -/

section TightExactXAndQFit

private def capFs (ℓ n : ℕ) : ℕ := sessQueryMaxFs ℓ n + 2 ^ 16

private theorem capFs_le_sessQueryMaxSlot (ℓ n : ℕ) : capFs ℓ n ≤ sessQueryMaxSlot ℓ n := by
  dsimp only [capFs, sessQueryMaxFs, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot]
  omega

private theorem slotPairFit_dec_bounds {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart))
    (c : LibsignalCiphertextWithSalt32) (hqP : sessSlotQPred ℓ n (.inr (a, c))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
    WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) ∧
    (BitCodec.encode (slotAdOfV (slotAdV (ℓ := ℓ) (Pt := Pt) a),
      wireSaltCtOfV (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c))).length ≤ sessQueryMaxSlot ℓ n := by
  have hqf := hqP.1
  have hpf := hqP.2.2
  dsimp only [BankedSessionSpecs.slotQueryFit] at hqf
  dsimp only [slotPairFit] at hpf
  have hsum : (BitCodec.encode (Sum.inr (a, c) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, c)).length := encode_sum_inr_len _
  have had : SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV a) := by
    apply slotAdBound_of_enc_len
    rw [slotAdOfV_slotAdV]
    exact hpf.1
  have hct : WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV c) := by
    have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    rw [wireSaltCtOfV_wireSaltCtV] at hc
    have := hpf.2
    dsimp only [WireSaltCtBound, capFs]
    omega
  refine ⟨had, hct, ?_⟩
  rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
  omega

private theorem sessOK_exactXSum_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) {Γ t P cm Q B}
    (hOK : SWSOK (n := n) (Γ := Γ) (t := t) hw0 C encT P cm Q B)
    {ρ : Env Γ} (hf : EnvFitsW w (aEnc ℓ Pt) ρ) (hp : P ρ) :
    SWXSum (n := n) hw0 C encT cm ρ ≤ B :=
  (exactXSum_le_of_compXBSum (compXBSum_of_compXB
    (compXB_exactX _ _ _ (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hLaw C encT) cm)) ρ).trans
    ((exactX_le_dynX_slot (n := n) hw0 C encT cm ρ).trans (hOK.dyn ρ hp hf))

private theorem qFree_aeadKDecExpr_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (SWTbl ℓ Pt C encT) (aeadKDecExpr ℓ Pt C encT idOf) = false :=
  (show ∀ a b c d e f : Bool, c = false → ((a && b) && (((c && d) && e) && f)) = false by
    rintro _ _ c _ _ _ rfl
    simp) _ _ _ _ _ _ rfl

private theorem qFree_aeadRDecExpr_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (SWTbl ℓ Pt C encT) (aeadRDecExpr ℓ Pt C encT idOf) = false :=
  (show ∀ a b c d : Bool, b = false → ((a && (b && c)) && d) = false by
    rintro _ b _ _ rfl
    simp) _ _ _ _ rfl

private theorem slotLiftC_aeadDecPair_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {keyTy stAT : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {cap B : ℕ}
    {argE : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod keyTy (.prod slotAdT wireSaltCtT))}
    {decE : Expr (atomicFsOps ℓ Pt C encT) [.prod keyTy (.prod slotAdT wireSaltCtT)] (.opt PlainT)}
    {stE : Expr (atomicFsOps ℓ Pt C encT) Γ stAT}
    (hqArg : qFree (SWTbl ℓ Pt C encT) argE = true)
    (hqDec : qFree (SWTbl ℓ Pt C encT) decE = false)
    (hqSt : qFree (SWTbl ℓ Pt C encT) stE = true)
    (hArgFits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) argE ρ)
    (hArgPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      SlotAdBound cap (argE.eval ρ).2.1 ∧ WireSaltCtBound cap (argE.eval ρ).2.2)
    (hArgWork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (slotE ℓ Pt C encT w).opX argE ρ ≤ 0)
    (hStFits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) stE ρ)
    (hStWork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (slotE ℓ Pt C encT w).opX stE ρ ≤ 0)
    (hDecOK : SWSOK (n := n) (t := .opt PlainT) hw0 C encT
      (fun ρ : Env [.prod keyTy (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (slotLiftE hw0 C encT decE) (fun _ _ => True) B) :
    SWSOK (n := n) (t := .prod (.opt PlainT) stAT) hw0 C encT P
      (slotLiftC hw0 C encT (.ret (.pair (.letE argE (Expr.wkTop1 decE)) stE)))
      (fun _ _ => True) B := by
  have hqLet : qFree (SWTbl ℓ Pt C encT) (.letE argE (Expr.wkTop1 decE)) = false := by
    dsimp only [qFree]
    rw [qFree_renameM, hqDec]
    simp
  have hDec : SWSOK (n := n) (t := .opt PlainT) hw0 C encT P
      (slotLiftE hw0 C encT (.letE argE (Expr.wkTop1 decE))) (fun _ _ => True) B := by
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqLet, slotLiftE_wkTop1 hw0 C encT]
    have hArg := slotLiftE_ret_of_qFree (n := n) (P := P)
      (Q := fun _ p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2)
      hw0 C encT hqArg hArgFits hArgPost hArgWork
    have hWk := sessOK_wkTop1 (a := .prod keyTy (.prod slotAdT wireSaltCtT))
      (P := fun p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2)
      (Q := fun _ _ => True) (Γ := Γ) hDecOK
    exact (SessOK.bind (Qb := fun _ _ => True) hArg
      (hWk.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hSt : SWSOK (n := n) (t := stAT) hw0 C encT P
      (slotLiftE hw0 C encT stE) (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT hqSt hStFits (fun _ _ _ => trivial) hStWork
  exact (slotLiftE_pair hw0 C encT
    (show qFree (SWTbl ℓ Pt C encT) (.pair (.letE argE (Expr.wkTop1 decE)) stE) = false by
      change (qFree (SWTbl ℓ Pt C encT) (.letE argE (Expr.wkTop1 decE)) &&
        qFree (SWTbl ℓ Pt C encT) stE) = false
      rw [hqLet]
      rfl) hDec hSt).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem slotLiftE_eqChal_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red qep q : ℕ} (K : SWRunCtx ℓ w n_red qep q Pt) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n_red)
    {stTy : Ty (saltWireSig Pt ℓ)} {Γ : List (Ty (saltWireSig Pt ℓ))}
    {P0 : Env (swTy stTy :: .prod slotAdT wireSaltCtT :: swCtx Γ) → Prop}
    (chalE : Expr (saltWireOps K.C cPSC ℓ K.encT idOf 1)
      (stTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)
      (.opt (.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ))))
    (hqChal : qFree (SWTbl ℓ Pt K.C K.encT) (slotCompileE K.C ℓ K.encT idOf chalE) = true)
    (hChalOK : ∀ ρ, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (slotCompileE K.C ℓ K.encT idOf chalE) ρ ∧
      exprWork (slotE ℓ Pt K.C K.encT w).opX (slotCompileE K.C ℓ K.encT idOf chalE) ρ = 0 ∧
      ChalBound ((slotCompileE K.C ℓ K.encT idOf chalE).eval ρ))
    (hCapP : ∀ ρ, P0 ρ → SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2) :
    SWSOK (n := n_red) (t := .bool) K.hw0 K.C K.encT P0
      (slotLiftE K.hw0 K.C K.encT (slotCompileE K.C ℓ K.encT idOf
        (eqChalSomeE K.C cPSC ℓ K.encT idOf 1
          (Γ := stTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) chalE
          (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
  slotLiftE_compile_eqChalSomeE_ok K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ K.hWRAM K.C K.encT idOf
    (Γ := stTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) chalE _ _ hqChal rfl rfl hChalOK
    (fun ρ _ hp _ => by
      have ⟨had, hct⟩ := hCapP ρ hp
      simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval,
        env_get_succ, env_get_zero]
      exact ⟨trivial, rfl, ⟨had.1.trans hcap, fun ad had' => (had.2 ad had').trans hcap⟩,
        trivial, rfl, le_trans hct hcap⟩)

private theorem slotLiftE_orEqChal_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ_sw : List (Ty (saltWireSig Pt ℓ))} {P0 : Env (swCtx Γ_sw) → Prop} {Bleft : ℕ}
    (leftE : Expr (saltWireOps C cPSC ℓ encT idOf 1) Γ_sw .bool)
    (chalE : Expr (saltWireOps C cPSC ℓ encT idOf 1) Γ_sw
      (.opt (.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ))))
    (adE : Expr (saltWireOps C cPSC ℓ encT idOf 1)
      (.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ_sw) (slotAdTy Pt ℓ))
    (ctE : Expr (saltWireOps C cPSC ℓ encT idOf 1)
      (.prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ_sw) (lctTy Pt ℓ))
    (hqLeft : qFree (SWTbl ℓ Pt C encT) (slotCompileE C ℓ encT idOf leftE) = true)
    (hLeftOk : ∀ ρ, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf leftE) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf leftE) ρ ≤ Bleft)
    (hEqChal : SWSOK (n := n) (t := .bool) hw0 C encT P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf
        (eqChalSomeE C cPSC ℓ encT idOf 1 chalE adE ctE)))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26)) :
    let rejE := slotCompileE C ℓ encT idOf
      (orE C cPSC ℓ encT idOf 1 leftE (eqChalSomeE C cPSC ℓ encT idOf 1 chalE adE ctE))
    qFree (SWTbl ℓ Pt C encT) rejE = false ∧
    SWSOK (n := n) (t := .bool) hw0 C encT P0 (slotLiftE hw0 C encT rejE)
      (fun _ _ => True) (Bleft + (400 * ℓ + 2 ^ 26)) := by
  refine ⟨?_, slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT hqLeft
    (qFree_compile_eqChalSomeE C encT idOf chalE adE ctE) hLeftOk hEqChal⟩
  dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]
  rw [qFree_compile_eqChalSomeE C encT idOf]
  simp

private theorem slotLiftC_slotSaltDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red qep q : ℕ} (K : SWRunCtx ℓ w n_red qep q Pt) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n_red)
    (nf b : Bool) (qR bound : ℕ) (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SWSOK (n := n_red) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) K.hw0 K.C K.encT
      (fun ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: swCtx Γ) =>
        SaltSlotOK bound (envHd ρ) ∧
        SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 nf b qR (Γ := Γ))))
      (fun _ _ => True) (340 * cap + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ
  let Γ₀ := saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: swCtx Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    SaltSlotOK bound (envHd ρ) ∧
    SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2
  let eqSaltTerm := slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
    (.not (eqSaltE K.C cPSC ℓ K.encT idOf 1 (.snd (.snd (.var (.succ .zero))))
      (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ .zero))))))
  have hqSalt : qFree (SWTbl ℓ Pt K.C K.encT) eqSaltTerm = true := by
    dsimp only [eqSaltTerm, slotCompileE_not, qFree]
    exact qFree_compile_eqSaltE K.C K.encT idOf (Γ := Γ_sw) _ _ rfl
      (qFree_compile_saltOfE K.C K.encT idOf (Γ := Γ_sw) _ rfl)
  have hSaltCond : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) eqSaltTerm ρ ∧
      exprWork (slotE ℓ Pt K.C K.encT w).opX eqSaltTerm ρ ≤ 2 ^ 16 := fun ρ _ _ => by
    have h := compile_eqSaltE_ok K.hWin K.hℓ K.hWRAM K.C K.encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ .zero)))) ρ trivial ⟨trivial, trivial⟩
    have h2 := h.2
    have h0 : exprWork (slotE ℓ Pt K.C K.encT w).opX (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
      (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ .zero))))) ρ = 0 := rfl
    have h1 : exprWork (slotE ℓ Pt K.C K.encT w).opX (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero))))) ρ = 0 := rfl
    refine ⟨h.1, ?_⟩
    dsimp only [eqSaltTerm, slotCompileE_not, exprWork]
    rw [h0, h1] at h2
    omega
  have hRetNone : SWSOK (n := n_red) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) K.hw0 K.C K.encT P0
      (slotLiftC K.hw0 K.C K.encT (.ret (.pair .none (.var .zero)))) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hEqChal := slotLiftE_eqChal_cap_ok (stTy := saltSlotStTy (Pt := Pt) ℓ) (Γ := Γ) (P0 := P0)
    K idOf cap hcap (.fst (.var .zero)) rfl
    (fun ρ hp _ => ⟨trivial, rfl, by
      simp only [slotCompileE_fst, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
      exact hp.1.1⟩)
    (fun _ hp => hp.2)
  let Γ_dec := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw
  let bodyC : Comp (atomicFsOps ℓ Pt K.C K.encT) (slotOtccaTargetIface ℓ Pt) Γ₀
      (.prod (.opt PlainT) (saltSlotStAT ℓ Pt)) :=
    .bind (.ret (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
        (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ .zero))))))
      (.bind (slotCompileC K.C ℓ K.encT idOf
          (slotKeyOfC K.C cPSC ℓ K.encT idOf 1 1 qR (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)))
        (.ret (.pair (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_dec)
            (decKE K.C cPSC ℓ K.encT idOf 1 (.fst (.var .zero))
              (.fst (.var (.succ (.succ (.succ .zero)))))
              (.snd (.var (.succ (.succ (.succ .zero)))))))
          (.snd (.var .zero)))))
  have hBody : SWSOK (n := n_red) K.hw0 K.C K.encT P0 (slotLiftC K.hw0 K.C K.encT bodyC)
      (fun _ _ => True) (qR * 2 ^ 16 + 18 + (340 * cap + 2000 * ℓ + 2 ^ 26)) := by
    have hSalt : SWSOK (n := n_red) (t := BV256) K.hw0 K.C K.encT P0
        (slotLiftC K.hw0 K.C K.encT (.ret (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
          (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ .zero)))))))
        (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree K.hw0 K.C K.encT (qFree_compile_saltOfE K.C K.encT idOf (Γ := Γ_sw) _ rfl)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hKey := (slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n_red) K.hWin K.hw0 K.hℓ K.hWRAM
      K.C K.encT idOf qR bound hqR hbound (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)).conseq
      (P' := fun ρ' : Env (BV256 :: Γ₀) => P0 (envTl ρ') ∧ True)
      (Q' := fun _ _ => True) (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl
    let Γ₂ := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: BV256 :: Γ₀
    let P2 : Env Γ₂ → Prop := fun ρ'' => (P0 (envTl (envTl ρ'')) ∧ True) ∧ True
    let decArgE : Expr (atomicFsOps ℓ Pt K.C K.encT) Γ₂
        (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
      .pair (.fst (.var .zero))
        (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero))))))
    have hPair : SWSOK (n := n_red) K.hw0 K.C K.encT P2
        (slotLiftC K.hw0 K.C K.encT
          (.ret (.pair (.letE decArgE (Expr.wkTop1 (aeadKDecExpr ℓ Pt K.C K.encT idOf)))
            (.snd (.var .zero))))) (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) :=
      slotLiftC_aeadDecPair_ok (n := n_red) (P := P2) (argE := decArgE) (stE := .snd (.var .zero))
        K.hw0 K.C K.encT rfl (qFree_aeadKDecExpr_local K.C K.encT idOf) rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ'' hp _ => by
          simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]
          exact ⟨hp.1.1.2.1, hp.1.1.2.2⟩)
        (fun _ _ _ => le_refl 0) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
        (slotLiftE_aeadKDecExpr_ok K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ K.hWRAM K.C K.encT idOf cap hcap)
    refine sessOK_of_cm_eq K.hw0 K.C K.encT (slotLiftC_bind_eq K.hw0 K.C K.encT _ _) ?_
    exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hSalt
      (sessOK_of_cm_eq K.hw0 K.C K.encT (slotLiftC_bind_eq K.hw0 K.C K.encT _ _)
        (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hKey hPair))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hClose : ∀ (leftE : Expr (saltWireOps K.C cPSC ℓ K.encT idOf 1) Γ_sw .bool) (Bleft : ℕ),
      slotCompileC K.C ℓ K.encT idOf (slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 nf b qR (Γ := Γ)) =
        .ite eqSaltTerm (.ret (.pair .none (.var .zero)))
          (.ite (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw)
            (orE K.C cPSC ℓ K.encT idOf 1 leftE
              (eqChalSomeE K.C cPSC ℓ K.encT idOf 1 (.fst (.var .zero))
                (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))))
            (.ret (.pair .none (.var .zero))) bodyC) →
      qFree (SWTbl ℓ Pt K.C K.encT) (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw) leftE) = true →
      (∀ ρ, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw) leftE) ρ ∧
        exprWork (slotE ℓ Pt K.C K.encT w).opX (slotCompileE K.C ℓ K.encT idOf (Γ := Γ_sw) leftE) ρ ≤
          Bleft) →
      Bleft ≤ 2 ^ 16 →
      SWSOK (n := n_red) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) K.hw0 K.C K.encT P0
        (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
          (slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 nf b qR (Γ := Γ))))
        (fun _ _ => True) (340 * cap + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
    intro leftE Bleft hEq hqL hLOk hBl
    obtain ⟨hqR, hRej⟩ := slotLiftE_orEqChal_ok (Γ_sw := Γ_sw) (P0 := P0) (Bleft := Bleft) K.hw0 K.C K.encT idOf
      leftE _ _ _ hqL hLOk hEqChal
    refine sessOK_of_cm_eq K.hw0 K.C K.encT ((congrArg (slotLiftC K.hw0 K.C K.encT) hEq).trans
      (slotLiftC_ite_qFree K.hw0 K.C K.encT _ _ _ hqSalt)) ?_
    have hElse := slotLiftC_ite_sessOK K.hw0 K.C K.encT hqR hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt) (W := slotSiteD ℓ Pt K.C K.encT w K.hw0 n_red)
      (b := eqSaltTerm) hSaltCond (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  cases nf
  · exact hClose (.bool b) 0 rfl rfl (fun _ _ _ => ⟨trivial, le_refl 0⟩) (Nat.zero_le _)
  · let leftRaw := orE K.C cPSC ℓ K.encT idOf 1 (Γ := Γ_sw) (.bool b)
      (.not (isSlotChalSaltE K.C cPSC ℓ K.encT idOf 1 (.fst (.var .zero))
        (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ (.succ .zero)))))))
    refine hClose leftRaw (2 ^ 16) rfl (by
        dsimp only [leftRaw, orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not, qFree]
        rw [qFree_compile_isSlotChalSaltE K.C K.encT idOf (Γ := Γ_sw) _ _ rfl
          (qFree_compile_saltOfE K.C K.encT idOf _ rfl)]
        rfl)
      (fun ρ _ _ => by
        have his := compile_isSlotChalSaltE_ok K.hWin K.hℓ K.hWRAM K.C K.encT idOf (Γ := Γ_sw)
          (.fst (.var .zero))
          (saltOfE K.C cPSC ℓ K.encT idOf 1 (.fst (.var (.succ (.succ .zero)))))
          ρ trivial rfl (fun _ => ⟨⟨trivial, trivial⟩, rfl⟩)
        dsimp only [leftRaw, orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not]
        refine ⟨⟨trivial, ?_⟩, ?_⟩
        · cases b
          · exact his.1
          · exact trivial
        · change 0 + max 0 _ ≤ 2 ^ 16
          dsimp only [exprWork]
          have := his.2
          omega) le_rfl

private theorem slotLiftC_otImplDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red qep q : ℕ} (K : SWRunCtx ℓ w n_red qep q Pt) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n_red) {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SWSOK (n := n_red) (t := .prod (.opt PlainT) (ostAT ℓ Pt)) K.hw0 K.C K.encT
      (fun ρ : Env (ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: swCtx Γ) =>
        OstSlotOK (envHd ρ) ∧
        SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (otImplDecC K.C cPSC ℓ K.encT idOf 1 1 (Γ := Γ))))
      (fun _ _ => True) (340 * cap + 3000 * ℓ + 2 ^ 28) := by
  let Γ₀ := ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: swCtx Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    OstSlotOK (envHd ρ) ∧
    SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2
  have hEqChal := slotLiftE_eqChal_cap_ok (stTy := ostTy (Pt := Pt) ℓ) (Γ := Γ) (P0 := P0)
    K idOf cap hcap (.snd (.snd (.var .zero))) rfl
    (fun ρ hp _ => ⟨trivial, rfl, by
      simp only [slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
      exact hp.1.2⟩)
    (fun _ hp => hp.2)
  obtain ⟨hqRej, hRej⟩ := slotLiftE_orEqChal_ok
    (Γ_sw := ostTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (P0 := P0) (Bleft := 0)
    K.hw0 K.C K.encT idOf
    (.fst (.snd (.var .zero))) _ _ _ rfl
    (fun _ _ _ => ⟨by
      simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var]
      trivial, le_refl 0⟩) hEqChal
  have hThen : SWSOK (n := n_red) (t := .prod (.opt PlainT) (ostAT ℓ Pt)) K.hw0 K.C K.encT P0
      (slotLiftC K.hw0 K.C K.encT (.ret (.pair .none (.var .zero)))) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  let decArgE : Expr (atomicFsOps ℓ Pt K.C K.encT) Γ₀ (.prod BV256 (.prod slotAdT wireSaltCtT)) :=
    .pair (.fst (.var .zero)) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))
  have hElse := slotLiftC_aeadDecPair_ok (n := n_red) (P := P0) (argE := decArgE) (stE := .var .zero)
    K.hw0 K.C K.encT rfl (qFree_aeadRDecExpr_local K.C K.encT idOf) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ hp _ => by
      simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]
      exact hp.2)
    (fun _ _ _ => le_refl 0) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    (slotLiftE_aeadRDecExpr_ok K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ K.hWRAM K.C K.encT idOf cap hcap)
  exact (slotLiftC_ite_sessOK K.hw0 K.C K.encT hqRej hRej hThen hElse).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem slotLiftC_slotRedHandleC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : SWEncArm ℓ Pt C encT idOf slTy) (decL : SWDecArm ℓ Pt C encT idOf slTy)
    (encR : SWEncArm ℓ Pt C encT idOf srTy) (decR : SWDecArm ℓ Pt C encT idOf srTy) :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := [swCodecQ Pt ℓ]))))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := [swCodecQ Pt ℓ])))) :=
  slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl

private theorem slotLiftC_slotRedEncC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : SWEncArm ℓ Pt C encT idOf slTy) (encR : SWEncArm ℓ Pt C encT idOf srTy)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ))) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
  (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans (congrArg _ (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl))

private theorem slotLiftC_slotRedDecC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (decL : SWDecArm ℓ Pt C encT idOf slTy) (decR : SWDecArm ℓ Pt C encT idOf srTy)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ))) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero)))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
  (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans (congrArg _ (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl))

private theorem slotLiftC_slotSaltEncC_true_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w qR : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    let Γ_sw := saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ
    let Γ_mk := mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ))
      ((.prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) : Ty (saltWireSig Pt ℓ)) ::
        .base .salt :: Γ_sw)
    ∃ deadBr : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ_mk
        (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)),
      slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))) =
      .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
        (.ret (.pair .none (.var .zero)))
        (.bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
          (.bind (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
            (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
              (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ))))
            (.ite (.bool true)
              (.bind (.bind (.ret (.fst (.var (.succ (.succ (.succ .zero))))))
                  (slotLiftC hw0 C encT (compWkTop1 (Γ := Γ_mk) (sampleIdealComp ℓ Pt C encT
                    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
                      (UniformSamplerTag.base b) .unit)))))
                (.ret (.pair (.some (.var .zero))
                  (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
                    (.snd (.snd (.var (.succ .zero))))))))
              deadBr))) :=
  ⟨_, (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans
    (congrArg₂ (Comp.ite _) (slotLiftC_ret_eq hw0 C encT _)
      ((slotLiftC_bind_eq hw0 C encT _ _).trans
        (congrArg₂ Comp.bind (slotLiftC_ret_eq hw0 C encT _)
          ((slotLiftC_bind_eq hw0 C encT _ _).trans
            (congrArg (Comp.bind _)
              ((slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans
                (congrArg (fun x => Comp.ite (.bool true) x _)
                  ((slotLiftC_bind_eq hw0 C encT _ _).trans
                    (congrArg₂ Comp.bind
                      ((slotLiftC_bind_eq hw0 C encT _ _).trans
                        (congrArg (fun a => Comp.bind a _) (slotLiftC_ret_eq hw0 C encT _)))
                      (slotLiftC_ret_eq hw0 C encT _))))))))))⟩

/-- Tight `exactXSum` bound for `slotSaltEncC true` (ideal branch via
`slotLiftKit.compXBSum_compWkTop1_sampleIdealComp`, skipping the dead real branch). -/
private theorem slotLiftC_slotSaltEncC_true_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (idOf : Party → IdentityKey) (qR bound : ℕ) (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    {ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: swCtx Γ)}
    (hρFit : EnvFitsW w (aEnc ℓ Pt) ρ) (hsOK : SaltSlotOK bound (envHd ρ))
    (hadB : SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1) :
    SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
      (slotSaltEncC K.C cPSC ℓ K.encT idOf 1 1 true qR (Γ := Γ)))) ρ ≤
      qR * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30) := by
  let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
  let E := slotE ℓ Pt K.C K.encT w
  let EC := slotEC ℓ Pt K.C K.encT w K.hw0 n_red
  obtain ⟨deadBr, hEq⟩ := slotLiftC_slotSaltEncC_true_eq (qR := qR) (Γ := Γ) K.hw0 K.C K.encT idOf
  rw [hEq]
  dsimp only [SWXSum]
  rw [exactXSum]
  have hCond0 : exprExtra E
      (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true) : Expr _ _ .bool) ρ = 0 := by
    cases ρ with
    | cons sr _ =>
      dsimp only [exprExtra, Expr.eval]
      simp only [Env.get_cons_zero]
      cases sr.1
      · rfl
      · rfl
  rw [hCond0, Nat.zero_add]
  split_ifs
  · exact Nat.zero_le _
  · refine le_trans (exactXSum_bind_ret_zero_le A E EC _ _ ρ rfl) ?_
    let sVal := (slotCompileE K.C ℓ K.encT idOf
      (saltOfE K.C cPSC ℓ K.encT idOf 1
        (Γ := saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.fst (.var (.succ .zero))))).eval ρ
    have hKeyLe := sessOK_exactXSum_le (ρ := .cons sVal ρ) K.hw0 K.hLaw K.C K.encT
      (slotLiftC_slotKeyOfC_ok (n := n_red) K.hWin K.hw0 K.hℓ K.hWRAM K.C K.encT idOf
        qR bound hqR hbound (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ))
      ⟨valFitsW_bv256 K.hWin.1 _, hρFit⟩ hsOK
    refine exactXSum_bind_const_le A E EC _ _ _ _ _ hKeyLe fun kv _ => ?_
    rw [exactXSum]
    dsimp only [exprExtra, Expr.eval]
    simp only [↓reduceIte, Nat.zero_add]
    refine exactXSum_bind_ret_sfx_le A E EC _ _ _ _ ?_ (fun _ => rfl)
    refine le_trans (exactXSum_bind_ret_zero_le A E EC _ _ _ rfl) ?_
    obtain ⟨X_wk, hWkSum, hWkLe⟩ :=
      (slotLiftKit ℓ Pt K.C K.encT w K.hw0 n_red).compXBSum_compWkTop1_sampleIdealComp
        (qep := qep) (q := q) K.hWin K.hPtFixed K.hℓ K.hWRAM
    refine (exactXSum_le_of_compXBSum hWkSum _).trans (hWkLe _ ?_ ?_)
    · cases ρ with
      | cons _ r1 =>
        cases r1 with
        | cons _ _ => exact hadB
    · cases ρ with
      | cons _ r1 =>
        cases r1 with
        | cons _ _ => exact hρFit.2.1.1

private theorem exactXSum_slotArm_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ a b cTy}
    (e1 : Expr (atomicFsOps ℓ Pt C encT) Γ a)
    (body : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (a :: Γ) b)
    (e2 : Expr (atomicFsOps ℓ Pt C encT) (b :: a :: Γ) cTy) (ρ : Env Γ) (M : ℕ)
    (hq1 : qFree (SWTbl ℓ Pt C encT) e1 = true := by rfl)
    (hq2 : qFree (SWTbl ℓ Pt C encT) e2 = true := by rfl)
    (he1 : exprExtra (slotE ℓ Pt C encT w) e1 ρ = 0 := by rfl)
    (he2 : ∀ x, exprExtra (slotE ℓ Pt C encT w) e2 (.cons x (.cons (e1.eval ρ) ρ)) = 0 := by
      intro _
      rfl)
    (hb : SWXSum (n := n) hw0 C encT (slotLiftC hw0 C encT body) (.cons (e1.eval ρ) ρ) ≤ M) :
    SWXSum (n := n) hw0 C encT
      (slotLiftC hw0 C encT (.bind (.ret e1) (.bind body (.ret e2)))) ρ ≤ M := by
  have hret : ∀ {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u),
      qFree (SWTbl ℓ Pt C encT) e = true → slotLiftC hw0 C encT (.ret e) = .ret e := fun e hq => by
    rw [slotLiftC_ret_eq]
    exact congrArg (Comp.inlR _ _) (liftE_of_qFree _ _ _ _ _ hq)
  rw [slotLiftC_bind_eq, hret e1 hq1]
  refine (exactXSum_bind_ret_zero_le _ _ _ _ _ ρ he1).trans ?_
  rw [slotLiftC_bind_eq, hret e2 hq2]
  exact exactXSum_bind_ret_sfx_le _ _ _ _ _ _ M hb he2

/-- Unified tight `exactXSum` bound for `slotRedHandleC` (shared across `slotSaltRed` and
`slotWireRed`), combining the external enc/dec oracle query arms with the 4 branch bounds. -/
private theorem slotRedHandleC_tight_exactXSum {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (idOf : Party → IdentityKey) {slTy srTy : Ty (saltWireSig Pt ℓ)} (k_hop : ℕ)
    (encL : SWEncArm ℓ Pt K.C K.encT idOf slTy) (decL : SWDecArm ℓ Pt K.C K.encT idOf slTy)
    (encR : SWEncArm ℓ Pt K.C K.encT idOf srTy) (decR : SWDecArm ℓ Pt K.C K.encT idOf srTy)
    (t : (SlotG Pt ℓ).Domain) (ht : SWQOk ℓ n_red Pt t)
    (st : (swStTy slTy srTy).denote) (hstFit : ValFitsW w (aEnc ℓ Pt) (swStTy slTy srTy) st)
    (hEncL : ∀ a pm, SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV a) →
      let ρ : Env [swTy slTy, .prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] :=
        .cons (st.1 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil)))
      EnvFitsW w (aEnc ℓ Pt) ρ →
      SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (encL (Γ := [.prod (.tbl slTy) (.tbl srTy), swCodecQ Pt ℓ])))) ρ ≤ fsSlotActualXS ℓ n_red q)
    (hEncR : ∀ a pm, SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV a) →
      let ρ : Env [swTy srTy, .prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] :=
        .cons (st.2 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil)))
      EnvFitsW w (aEnc ℓ Pt) ρ →
      SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (encR (Γ := [.prod (.tbl slTy) (.tbl srTy), swCodecQ Pt ℓ])))) ρ ≤ fsSlotActualXS ℓ n_red q)
    (hDecL : ∀ a c, SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (slotAdV a) →
      WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (wireSaltCtV c) →
      let ρ : Env [swTy slTy, .prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] :=
        .cons (st.1 a.1) (.cons (slotAdV a, wireSaltCtV c)
          (.cons st (.cons (.inr (slotAdV a, wireSaltCtV c)) .nil)))
      EnvFitsW w (aEnc ℓ Pt) ρ →
      SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (decL (Γ := [.prod (.tbl slTy) (.tbl srTy), swCodecQ Pt ℓ])))) ρ ≤ fsSlotActualXS ℓ n_red q)
    (hDecR : ∀ a c, SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (slotAdV a) →
      WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (wireSaltCtV c) →
      let ρ : Env [swTy srTy, .prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] :=
        .cons (st.2 a.1) (.cons (slotAdV a, wireSaltCtV c)
          (.cons st (.cons (.inr (slotAdV a, wireSaltCtV c)) .nil)))
      EnvFitsW w (aEnc ℓ Pt) ρ →
      SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
        (decR (Γ := [.prod (.tbl slTy) (.tbl srTy), swCodecQ Pt ℓ])))) ρ ≤ fsSlotActualXS ℓ n_red q) :
    SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT idOf
      (slotRedHandleC K.C cPSC ℓ K.encT idOf 1 1 k_hop encL decL encR decR)))
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q := by
  let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
  let E := slotE ℓ Pt K.C K.encT w
  let EC := slotEC ℓ Pt K.C K.encT w K.hw0 n_red
  have hqvFit := valFitsW_slotQenc K.hWin K.hℓ K.hWRAM t ht.1.1
    (natFieldsFit_slot_of_natFit60 K.hWin.1 t ht.1.2.1)
  rw [slotLiftC_slotRedHandleC_eq K.hw0 K.C K.encT idOf k_hop encL decL encR decR]
  change exprExtra E _ _ + Sum.elim _ _ ((slotOtccaCodec ℓ Pt).qenc t) ≤ _
  rw [show exprExtra E _ _ = 0 from rfl, Nat.zero_add]
  rcases t with ⟨a, pm⟩ | ⟨a, c⟩
  · dsimp only [slotOtccaCodec]
    rw [Sum.elim_inl]
    refine (congrArg (fun c => exactXSum A E EC c _)
      (slotLiftC_slotRedEncC_eq K.hw0 K.C K.encT idOf k_hop encL encR (Γ := [swCodecQ Pt ℓ]))).trans_le ?_
    have hadB := slotQueryFit_enc_bound (n := n_red) a pm ht.1.1
    have hamLen : (BitCodec.encode (slotAdOfV (ℓ := ℓ) (slotAdV (ℓ := ℓ) a), pm)).length ≤
        sessSendMaxSlot ℓ := by
      rw [slotAdOfV_slotAdV]
      have h1 := encode_sum_inl_len
        (α := (ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ)
        (β := (ℕ × (Header Pt × LibsignalMsgPublicPart)) × LibsignalCiphertextWithSalt32) (a, pm)
      have hqf0 : slotQueryFit ℓ n_red (.inl (a, pm)) := ht.1.1
      dsimp only [slotQueryFit] at hqf0
      clear * - h1 hqf0
      omega
    let ρ_s : Env [.prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] :=
      .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil))
    have hρFit : EnvFitsW w (aEnc ℓ Pt) ρ_s := ⟨hqvFit, hstFit, hqvFit, trivial⟩
    change 0 + (if _ then _ else _) ≤ fsSlotActualXS ℓ n_red q
    rw [Nat.zero_add]
    split_ifs
    · rw [slotLiftC_bind_eq, slotLiftC_ret_eq]
      refine exactXSum_bind_ret_sfx_le A E EC _ _ ρ_s _ ?_ (fun _ => rfl)
      have hExtOK := slotLiftC_querySlotEncC_ok (n := n_red)
        (P := fun ρ : Env [.prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] =>
          (BitCodec.encode (slotAdOfV (ℓ := ℓ) (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ)
        K.hWin K.hw0 K.hℓ K.C K.encT (x := .var .zero) rfl (fun ρ hp _ => by
          cases ρ with
          | cons _ _ => exact ⟨trivial, rfl, hp⟩)
      exact (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT hExtOK hρFit hamLen).trans
        (by
          dsimp only [fsSlotActualXS]
          omega)
    · change 0 + (if _ then _ else _) ≤ fsSlotActualXS ℓ n_red q
      rw [Nat.zero_add]
      split_ifs
      · exact exactXSum_slotArm_le K.hw0 K.C K.encT _ _ _ ρ_s _
          (hb := hEncR a pm hadB ⟨hstFit.2 _ hqvFit.1.1, hρFit⟩)
      · exact exactXSum_slotArm_le K.hw0 K.C K.encT _ _ _ ρ_s _
          (hb := hEncL a pm hadB ⟨hstFit.1 _ hqvFit.1.1, hρFit⟩)
  · dsimp only [slotOtccaCodec]
    rw [Sum.elim_inr]
    refine (congrArg (fun c => exactXSum A E EC c _)
      (slotLiftC_slotRedDecC_eq K.hw0 K.C K.encT idOf k_hop decL decR (Γ := [swCodecQ Pt ℓ]))).trans_le ?_
    have hbd := slotPairFit_dec_bounds a c ht.1
    let ac := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    let ρ_d : Env [.prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] :=
      .cons ac (.cons st (.cons (.inr ac) .nil))
    have hρFit : EnvFitsW w (aEnc ℓ Pt) ρ_d := ⟨hqvFit, hstFit, hqvFit, trivial⟩
    change 0 + (if _ then _ else _) ≤ fsSlotActualXS ℓ n_red q
    rw [Nat.zero_add]
    split_ifs
    · rw [slotLiftC_bind_eq, slotLiftC_ret_eq]
      refine exactXSum_bind_ret_sfx_le A E EC _ _ ρ_d _ ?_ (fun _ => rfl)
      have hExtOK := slotLiftC_querySlotDecC_ok (n := n_red)
        (P := fun ρ : Env [.prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] =>
          (BitCodec.encode (slotAdOfV (ℓ := ℓ) (envHd ρ).1,
            wireSaltCtOfV (ℓ := ℓ) (envHd ρ).2)).length ≤ LinkSlices.sessQueryMaxSlot ℓ n_red)
        K.hWin K.hw0 K.hℓ K.C K.encT (x := .var .zero) rfl (fun ρ hp _ => by
          cases ρ with
          | cons _ _ => exact ⟨trivial, rfl, hp⟩)
      exact (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT hExtOK hρFit hbd.2.2).trans
        (by
          dsimp only [fsSlotActualXS, LinkSlices.sessQueryMaxSlot]
          omega)
    · change 0 + (if _ then _ else _) ≤ fsSlotActualXS ℓ n_red q
      rw [Nat.zero_add]
      split_ifs
      · exact exactXSum_slotArm_le K.hw0 K.C K.encT _ _ _ ρ_d _
          (hb := hDecR a c hbd.1 hbd.2.1 ⟨hstFit.2 _ hqvFit.1.1, hρFit⟩)
      · exact exactXSum_slotArm_le K.hw0 K.C K.encT _ _ _ ρ_d _
          (hb := hDecL a c hbd.1 hbd.2.1 ⟨hstFit.1 _ hqvFit.1.1, hρFit⟩)

private theorem queriesIn_compilePureComp_noQueries {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (compilePureComp M c) := by
  intro Γ t c h
  induction c with
  | ret _ => trivial
  | sample s _ => exact ⟨trivial, (queriesIn_renameM (M.sampMacro s) _).mpr (hSamp s)⟩
  | query _ _ => exact h.elim
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact ⟨i1 h.1, i2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem queriesIn_noQueries_slotCompileC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ t} (c : SWComp ℓ Pt C encT idOf Γ t) (hc : compNoQueriesB c = true := by rfl) :
    QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf c) :=
  queriesIn_compilePureComp_noQueries (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    (fun s =>
      match s with
      | .inl () | .inr (.base false) => queriesIn_of_noQueriesB _ rfl
      | .inr .bool | .inr (.index _) | .inr (.base true) => trivial)
    c (queriesIn_of_noQueriesB c hc)

@[reducible] private def slotQDom (ℓ w n : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag, ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop :=
  fun g x =>
    g.isLeft = true ∧
    match g, x with
    | .inl (.inr (.inr g₀)), x₀ => SWQOk ℓ n Pt ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x₀)
    | _, _ => True

private abbrev SWQFit {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t} :=
  compQFit (O := atomicFsOps ℓ Pt C encT) (Γ := Γ) (t := t)
    (fsSlotPadA ℓ Pt C encT w hw0 n) (slotQDom ℓ w n Pt hw0 C encT)

private theorem noGameTag_to_slotQDom {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g x, NoGameTag ℓ Pt C encT w hw0 g → slotQDom ℓ w n Pt hw0 C encT g x := by
  rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hN⟩
  · exact ⟨hL, trivial⟩
  · exact nomatch hs
  · exact hN.elim
  · exact Bool.noConfusion hL

private theorem compQFit_slotRedHandleC {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : SWEncArm ℓ Pt C encT idOf slTy) (decL : SWDecArm ℓ Pt C encT idOf slTy)
    (encR : SWEncArm ℓ Pt C encT idOf srTy) (decR : SWDecArm ℓ Pt C encT idOf srTy)
    (hNoEL : ∀ {Γ}, compNoQueriesB (encL (Γ := Γ)) = true := by
      intro _
      rfl)
    (hNoDL : ∀ {Γ}, compNoQueriesB (decL (Γ := Γ)) = true := by
      intro _
      rfl)
    (hNoER : ∀ {Γ}, compNoQueriesB (encR (Γ := Γ)) = true := by
      intro _
      rfl)
    (hNoDR : ∀ {Γ}, compNoQueriesB (decR (Γ := Γ)) = true := by
      intro _
      rfl)
    (t : (SlotG Pt ℓ).Domain) (ht : SWQOk ℓ n Pt t) (s : (swStTy slTy srTy).denote) :
    SWQFit (n := n) hw0 C encT (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := by
  have hNG : ∀ {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' t'),
      QueriesIn (fun _ => False) c → ∀ ρ : Env Γ', SWQFit (n := n) hw0 C encT (slotLiftC hw0 C encT c) ρ :=
    fun c hc ρ => compQFit_of_queriesIn_shared _ _ (NoGameTag ℓ Pt C encT w hw0)
      (noGameTag_to_slotQDom hw0 C encT) _ ρ (queriesIn_noGame_slotLiftC hw0 C encT c hc)
  rw [slotLiftC_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR]
  rcases t with ⟨a, pm⟩ | ⟨a, ct⟩
  · change SWQFit (n := n) hw0 C encT (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := [swCodecQ Pt ℓ])))) _
    rw [show slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := [swCodecQ Pt ℓ]))) = _ from
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl]
    dsimp only [SWQFit, compQFit]
    split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun _ hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0
      refine ⟨rfl, ?_⟩
      change SWQOk ℓ n Pt (.inl (slotAdOfV (slotAdV a), pm))
      rw [slotAdOfV_slotAdV]
      exact ht
    · refine hNG _ ?_ _
      exact ⟨⟨trivial, queriesIn_noQueries_slotCompileC C encT idOf _ hNoER, trivial⟩,
        ⟨trivial, queriesIn_noQueries_slotCompileC C encT idOf _ hNoEL, trivial⟩⟩
  · change SWQFit (n := n) hw0 C encT (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := [swCodecQ Pt ℓ])))) _
    rw [show slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := [swCodecQ Pt ℓ]))) = _ from
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl]
    dsimp only [SWQFit, compQFit]
    split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun _ hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0
      refine ⟨rfl, ?_⟩
      change SWQOk ℓ n Pt (.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV ct)))
      rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
      exact ht
    · refine hNG _ ?_ _
      exact ⟨⟨trivial, queriesIn_noQueries_slotCompileC C encT idOf _ hNoDR, trivial⟩,
        ⟨trivial, queriesIn_noQueries_slotCompileC C encT idOf _ hNoDL, trivial⟩⟩

end TightExactXAndQFit

/-! ## §3. Unified `exactXSum` Runtime Bundles for Fallback, Active `slotSaltRed`, & Active `slotWireRed` -/

section RuntimeBundles

attribute [local irreducible] gsupp defaultIdKey CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.HMAC.keyToBytes32

private def SlotRuntimeBundle (ℓ w n_red q : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R_dyn : SWPadRed ℓ w Pt hw0 C encT) : Prop :=
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
  (SWLay (n := n_red) hw0 C encT R_dyn.init ∧
   SWLay (n := n_red) hw0 C encT R_dyn.handle ∧
   SWLay (n := n_red) hw0 C encT R_dyn.finish) ∧
  (R_dyn.init.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.init.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.handle.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 32 ∧
   R_dyn.handle.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 1 ∧
   R_dyn.finish.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.finish.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0) ∧
  ∃ Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop,
    (∀ xIn, SWXSum (n := n_red) hw0 C encT R_dyn.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      SWXSum (n := n_red) hw0 C encT R_dyn.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      SWXSum (n := n_red) hw0 C encT R_dyn.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
    (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_dyn.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      ∀ v ∈ gsupp I_pad A (wireEval R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
        SWPostStep ℓ Pt t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2) ∧
    (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
      SWFits (n := n_red) hw0 C encT R_dyn.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      SWFits (n := n_red) hw0 C encT R_dyn.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      SWFits (n := n_red) hw0 C encT R_dyn.finish (.cons s (.cons b .nil))) ∧
    (∀ xIn, SWQFit (n := n_red) hw0 C encT R_dyn.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      SWQFit (n := n_red) hw0 C encT R_dyn.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      SWQFit (n := n_red) hw0 C encT R_dyn.finish (.cons s (.cons b .nil)))

private theorem mkSlotLayoutOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ' t'),
      compNodes cm ≤ 4680 → SWLay (n := n_red) hw0 C encT cm := fun cm hnd =>
  layoutOK_of_compReq_le
    ((compReq_le_nodes (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
      (by decide : 4 ≤ 7) (fsEMF_extR7 hWin.1 C encT)
      (slotEC_extRC7 (pos_of_ramWordWindow hWin) C encT) cm).trans (by omega))

private theorem mkSlotHandleLayoutOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {σ₀ : Ty (atomicSig ℓ Pt)}
      (cEnc : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT PlainT, σ₀, SWQ ℓ Pt, IdsT ℓ Pt] (.prod (SWR ℓ Pt) σ₀))
      (cDec : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT wireSaltCtT, σ₀, SWQ ℓ Pt, IdsT ℓ Pt] (.prod (SWR ℓ Pt) σ₀)),
      compNodes cEnc ≤ 3500 → compNodes cDec ≤ 3500 →
      SWLay (n := n_red) hw0 C encT (dynHandleWrap (.caseSum (.var (.succ .zero)) cEnc cDec)) := by
  intro hw0 σ₀ cEnc cDec hnE hnD
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hWin.1 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
  refine layoutOK_of_compReq_le ?_
  have hr1 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.snd .v0 : Expr _ [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr2 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.v2 : Expr _ [IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr3 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.fst .v2 : Expr _ [SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr4 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.pair (.fst .v0) (.pair (.snd .v0) .v3) :
      Expr _ [(SWR ℓ Pt).prod σ₀, σ₀, SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hrv := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.var (ren3 (a := σ₀) (b := SWQ ℓ Pt) (c := IdsT ℓ Pt)
      (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]) (.succ .zero)) :
      Expr _ [σ₀, SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  dsimp only [exprNodes, Expr.v0, Expr.v2, Expr.v3] at hr1 hr2 hr3 hr4 hrv
  have hrE := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC
    (cEnc.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]))))
  have hrD := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC
    (cDec.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]))))
  rw [compNodes_renameM] at hrE hrD
  dsimp only [dynHandleWrap, Expr.v0, Expr.v2, Expr.v3, Comp.renameM, Expr.renameM, compReq]
  change max 3 (max (exprReq E _ + 1) (max 3 (max (exprReq E _ + 1)
    (max 3 (max (exprReq E _ + 1) (max 3 (max (max 4 (max (exprReq E _ + 1)
      (max (compReq E EC _ + 3) (compReq E EC _ + 3))) + 1) (exprReq E _ + 2)) + 2)) + 2)) + 2)) ≤ 32764
  omega

private theorem exactXSum_slotDynLift_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hno : noLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = true)
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ) :
    SWXSum (n := n_red) hw0 C encT
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
    SWXSum (n := n_red) hw0 C encT (slotLiftC hw0 C encT c_at) ρ := by
  subst hInst
  let I_op := SWOpq ℓ w Pt hw0 C encT
  let Rt := SWRest ℓ Pt
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  refine (le_of_eq (exactXSum_inlR_eq I_op Rt A (slotE ℓ Pt C encT w)
    (slotEC ℓ Pt C encT w hw0 n_red) _ _)).trans ?_
  refine (exactXSum_liftC_elimDynComp_noLIds_le (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt)
    (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) _
    (gsuppFiniteAll_unpad (O := atomicFsOps ℓ Pt C encT) I_op Rt A
      (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT))
    _ _ idA idB _ hno ρ).trans ?_
  rw [← reSampC_instDynComp]
  exact le_of_eq (exactXSum_inlR_eq I_op Rt A (slotE ℓ Pt C encT w)
    (slotEC ℓ Pt C encT w hw0 n_red) _ ρ).symm

private theorem mem_gsupp_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (slotLiftC hw0 C encT c_at) ρ) := by
  subst hInst
  let I_op := SWOpq ℓ w Pt hw0 C encT
  let Rt := SWRest ℓ Pt
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  have hv1 : v0 ∈ gsupp I_op (fun g x y => A (.inl g) x y) (wireEval (SWLiftCore hw0 C encT
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))
      (appendEnv ρ (.cons (idA, idB) .nil))) :=
    (gsupp_inlR_eq I_op Rt A _ _) ▸ hv
  rw [wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
    (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) idA idB _ ρ,
    ← reSampC_instDynComp] at hv1
  exact (gsupp_inlR_eq I_op Rt A _ ρ).symm ▸ hv1

private theorem compFitsW_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ)
    (hStat : SWFits (n := n_red) hw0 C encT (slotLiftC hw0 C encT c_at) ρ) :
    SWFits (n := n_red) hw0 C encT
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  refine (compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) w (aEnc ℓ Pt) A _ _).mpr ?_
  refine compFitsW_liftC_elimDynComp (pureOpEmbFs ℓ Pt C encT) hWin _ (SWEmb ℓ Pt)
    (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ))
    (fun g x y => A (.inl g) x y) idA idB _ ρ ?_
  dsimp only [SWFits, slotLiftC, slotOtccaTargetIfaceR] at hStat
  rw [reSampC_instDynComp] at hStat
  exact (compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) w (aEnc ℓ Pt) A _ ρ).mp hStat

private theorem compQFit_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ)
    (hStat : SWQFit (n := n_red) hw0 C encT (slotLiftC hw0 C encT c_at) ρ) :
    SWQFit (n := n_red) hw0 C encT
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
  refine (compQFit_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) A Q_dom _ _).mpr
    ((compQFit_liftC_elimDynComp_iff (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
      (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) _ _ idA idB _ ρ).mpr ?_)
  dsimp only [SWQFit, slotLiftC, slotOtccaTargetIfaceR] at hStat
  rw [reSampC_instDynComp] at hStat
  exact (compQFit_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRest ℓ Pt) A Q_dom _ ρ).mp hStat

private theorem dynFsSlotFallback_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt) :
    let R_fb : CostedReduction (atomicFsOps ℓ Pt K.C K.encT) (slotOtccaTargetIface ℓ Pt)
        (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
      ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
    SlotRuntimeBundle ℓ w n_red q Pt K.hw0 K.C K.encT (SWLiftDynR K.hw0 K.C K.encT (liftStaticRed R_fb)) := by
  intro R_fb
  let R_dyn := SWLiftDynR K.hw0 K.C K.encT (liftStaticRed R_fb)
  let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
  let E := slotE ℓ Pt K.C K.encT w
  let EC := slotEC ℓ Pt K.C K.encT w K.hw0 n_red
  have hp := elimDynRed_fsLiftRest1_eqs (W := SlotG Pt ℓ) K.C K.encT (fsSampFn ℓ Pt w K.hw0)
    (liftStaticRed R_fb)
  have hW := dynWrap_cost_nodes_queries (fun _ => 0)
    (slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).init)
    (slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).handle)
    (slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).finish)
  have hI_eq : slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).init = .ret (.pair .unit .unit) := rfl
  have hH_eq : slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).handle =
      .ret (.pair (.inl .none) .unit) := rfl
  have hF_eq : slotDynLiftC K.hw0 K.C K.encT (liftStaticRed R_fb).finish = .ret (.bool false) := rfl
  have hI_u := hI_eq
  have hH_u := hH_eq
  have hF_u := hF_eq
  dsimp only [slotDynLiftC, SWOpq, SWRest, SWLiftCore, SWEmb, SWTbl] at hI_u hH_u hF_u
  have hCN : (R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q ∧
      R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q ∧
      R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) ∧
      (compNodes R_dyn.init ≤ 4680 ∧ compNodes R_dyn.handle ≤ 4680 ∧
      compNodes R_dyn.finish ≤ 4680) := by
    rw [hp.1, hp.2.1, hp.2.2]
    rw [hI_eq, hH_eq, hF_eq] at hW
    have hC0 : ∀ k, k ≤ 100 → k ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := fun _ h => by omega
    have hLe : ∀ {a b : ℕ}, a ≤ b → b ≤ 100 → a ≤ 100 := fun h1 h2 => h1.trans h2
    refine ⟨⟨hC0 _ (hLe hW.1.1 (by
          simp only [Comp.cost, Expr.cost]
          omega)),
        hC0 _ (hLe hW.1.2.1 (by
          simp only [Comp.cost, Expr.cost]
          omega)),
        hC0 _ (hLe hW.1.2.2 (by
          simp only [Comp.cost, Expr.cost]
          omega))⟩,
      ⟨hW.2.1.1.trans (by
          simp only [compNodes, exprNodes]
          omega),
        hW.2.1.2.1.trans (by
          simp only [compNodes, exprNodes]
          omega),
        hW.2.1.2.2.trans (by
          simp only [compNodes, exprNodes]
          omega)⟩⟩
  have hqFb : ∀ wt : (slotPadI ℓ Pt K.C K.encT w K.hw0).Tag → ℕ,
      R_dyn.init.queries wt (fun _ => 0) = 0 ∧
      R_dyn.handle.queries wt (fun _ => 0) = 0 ∧
      R_dyn.finish.queries wt (fun _ => 0) = 0 := fun wt =>
    queries_swLiftDynR_phases K.hw0 K.C K.encT wt (liftStaticRed R_fb)
  refine ⟨hCN.1,
    ⟨mkSlotLayoutOK K.hWin K.C K.encT _ hCN.2.1, mkSlotLayoutOK K.hWin K.C K.encT _ hCN.2.2.1,
      mkSlotLayoutOK K.hWin K.C K.encT _ hCN.2.2.2⟩,
    ⟨(hqFb _).1.le, (hqFb _).1.le, (hqFb _).2.1.le.trans (by decide),
      (hqFb _).2.1.le.trans (by decide), (hqFb _).2.2.le, (hqFb _).2.2.le⟩,
    fun xIn _ s => s = ((), xIn.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [hp.1, hI_u]
    exact (exactXSum_dynInitWrap_le (rIn := .unit) (σ₀ := .unit) A E EC _ idA idB ()).trans
      (Nat.zero_le _)
  · rintro _ _ t ⟨st, ids⟩ _ _ _
    rw [hp.2.1, hH_u]
    exact (exactXSum_dynHandleWrap_le (σ₀ := .unit) A E EC _ st
      ((slotOtccaCodec ℓ Pt).qenc t) ids.1 ids.2).trans (Nat.zero_le _)
  · rintro _ _ ⟨st, ids⟩ b _ _
    rw [hp.2.2, hF_u]
    exact (exactXSum_dynFinishWrap_le (σ₀ := .unit) A E EC _ st b ids.1 ids.2).trans
      (Nat.zero_le _)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv
    obtain ⟨_, _, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) (σ₀ := .unit) A _ idA idB () (hp.1 ▸ hv)
    rfl
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t _ _ _ hR v hv
    rcases hR with rfl
    rw [hp.2.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap (σ₀ := .unit) A _ ()
      ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
    rw [hH_u] at hv0
    cases mem_gsupp_pure hv0
    simp only [Expr.eval]
    have hbits := slotRTSer_bits_inl (ℓ := ℓ) (Pt := Pt) w none
    dsimp only [Option.map] at hbits
    refine ⟨slotRTSer_time_le
        (.inl ((0, (0, none), ⟨0#32, [], List.Vector.replicate 32 0#8, none⟩),
          List.Vector.replicate ℓ 0#8)) (.inl none)
        (by
          dsimp only [SlotRespOK, fsSlotAnsCap, Option.map]
          rw [encode_option_none_len]
          omega),
      ⟨by
        rw [hbits, encode_option_none_len]
        exact sessSlotAnsCap_pos ℓ t, ?_⟩, rfl⟩
    rw [hbits]
    rcases t with am | ac
    · have hd : (gameOf (SlotG Pt ℓ)).decR (.inl am)
          (BitCodec.encode (none : Option LibsignalCiphertextWithSalt32)) = none :=
        @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl am))
          (slotG_range_lawful K.hLaw (.inl am)) default none
      rw [hd]
      exact slotG_sigma_split (.inl am) none
    · have hd : (gameOf (SlotG Pt ℓ)).decR (.inr ac)
          (BitCodec.encode (none : Option (Plain ℓ))) = none :=
        @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr ac))
          (slotG_range_lawful K.hLaw (.inr ac)) default none
      change BitCodec.encode (⟨Sum.inr ac, (gameOf (SlotG Pt ℓ)).decR (.inr ac)
          (BitCodec.encode (none : Option (Plain ℓ)))⟩ : Σ q', (SlotG Pt ℓ).Range q') =
        BitCodec.encode (Sum.inr ac : (SlotG Pt ℓ).Domain) ++
          BitCodec.encode (none : Option (Plain ℓ))
      rw [hd]
      exact slotG_sigma_split (.inr ac) none
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ _
    rw [hp.1, hI_u]
    exact compFitsW_dynInitWrap (rIn := .unit) (σ₀ := .unit) K.hWin.1 A _ idA idB () trivial
      ⟨trivial, trivial⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t _ _ ht hR
    rcases hR with rfl
    rw [hp.2.1, hH_u]
    exact compFitsW_dynHandleWrap (σ₀ := .unit) K.hWin.1 A _ () ((slotOtccaCodec ℓ Pt).qenc t)
      idA idB trivial
      (valFitsW_slotQenc K.hWin K.hℓ K.hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 K.hWin.1 t ht.1.2.1))
      ⟨trivial, trivial⟩
  · intro _ _ _ b _ hR
    rcases hR with rfl
    rw [hp.2.2, hF_u]
    exact compFitsW_dynFinishWrap (σ₀ := .unit) K.hWin.1 A _ () b _ _ trivial trivial trivial
  · intro _
    rw [hp.1, hI_u]
    exact compQFit_of_noQueriesB A _ _ rfl _
  · intro _ _ _ _ _ _ _
    rw [hp.2.1, hH_u]
    exact compQFit_of_noQueriesB A _ _ rfl _
  · intro _ _ _ _ _ _
    rw [hp.2.2, hF_u]
    exact compQFit_of_noQueriesB A _ _ rfl _

/-- Unified active-bundle builder for `slotRedHandleC`-based active reductions (`slotSaltRed` and
`slotWireRed`), proving handle cost/`LayoutOK`/query bounds, `slotRedHandleC_tight_exactXSum`,
`compQFit_slotRedHandleC`, trivial-finish closure, and dynamic lifting in one place. -/
private theorem slotSw_red_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    {slTy srTy : Ty (saltWireSig Pt ℓ)}
    (init_ext : Comp (dynExtOps (atomicFsOps ℓ Pt K.C K.encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (swStTy slTy srTy)))
    (init_at : IdentityKey → IdentityKey →
      Comp (atomicFsOps ℓ Pt K.C K.encT) (slotOtccaTargetIface ℓ Pt)
        [.unit] (.prod .unit (swStTy slTy srTy)))
    (encL : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf slTy)
    (decL : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf slTy)
    (encR : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf srTy)
    (decR : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf srTy)
    (R_src : SWExtRed ℓ Pt K.C K.encT)
    (hSrcEq : R_src = ⟨swStTy slTy srTy, init_ext,
      compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ K.C K.encT)
        (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT defaultIdOf 1 1 (m / 2)
          (encL defaultIdOf) (decL defaultIdOf) (encR defaultIdOf) (decR defaultIdOf)),
      .ret (.var (.succ .zero))⟩)
    (hInstRed : ∀ idA idB, instDynRed (pureOpLiftFs ℓ Pt K.C K.encT) idA idB R_src =
      ⟨swStTy slTy srTy, init_at idA idB,
        slotCompileC K.C ℓ K.encT (idsOf idA idB)
          (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT (idsOf idA idB) 1 1 (m / 2)
            (encL (idsOf idA idB)) (decL (idsOf idA idB))
            (encR (idsOf idA idB)) (decR (idsOf idA idB))),
        .ret (.var (.succ .zero))⟩)
    (hNoI : noLIdsC (reSampC (fsSampFn ℓ Pt w K.hw0) init_ext) = true)
    (hNoH : noLIdsC (reSampC (fsSampFn ℓ Pt w K.hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ K.C K.encT)
        (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT defaultIdOf 1 1 (m / 2)
          (encL defaultIdOf) (decL defaultIdOf) (encR defaultIdOf) (decR defaultIdOf)))) = true)
    (hInitCost : (slotLiftC K.hw0 K.C K.encT (init_at defaultIdKey defaultIdKey)).cost + 20 ≤
      2 ^ 28 + 2 ^ 20 * fsQ q)
    (hInitNodes : compNodes (slotDynLiftC K.hw0 K.C K.encT init_ext) + 30 ≤ 4680)
    (hInitQP : compOpWeight (nonPureFsOpW ℓ Pt K.C K.encT) (init_at defaultIdKey defaultIdKey) ≤ 0)
    (hInitQG : (init_at defaultIdKey defaultIdKey).queries (fun _ => 1) (fun _ => 0) ≤ 0)
    (hHdlCost : (slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT (idsOf defaultIdKey defaultIdKey)
      (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT (idsOf defaultIdKey defaultIdKey)
        1 1 (m / 2) (encL (idsOf defaultIdKey defaultIdKey)) (decL (idsOf defaultIdKey defaultIdKey))
        (encR (idsOf defaultIdKey defaultIdKey)) (decR (idsOf defaultIdKey defaultIdKey))))).cost +
      20 ≤ 2 ^ 28 + 2 ^ 20 * fsQ q)
    (hNodeE : swSrcCN (slotRedEncC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT defaultIdOf
      1 1 (m / 2) (encL defaultIdOf) (encR defaultIdOf) (Γ := [swCodecQ Pt ℓ])) ≤ 3500)
    (hNodeD : swSrcCN (slotRedDecC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT defaultIdOf
      1 1 (m / 2) (decL defaultIdOf) (decR defaultIdOf) (Γ := [swCodecQ Pt ℓ])) ≤ 3500)
    (hOpB : srcCompOpB swOpQB slotSwSampQB (fun _ => 0)
      (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT (idsOf defaultIdKey defaultIdKey)
        1 1 (m / 2) (encL (idsOf defaultIdKey defaultIdKey)) (decL (idsOf defaultIdKey defaultIdKey))
        (encR (idsOf defaultIdKey defaultIdKey)) (decR (idsOf defaultIdKey defaultIdKey))) ≤ 32)
    (Reach0 : ℕ → (swStTy slTy srTy).denote → Prop)
    (hInitStat : ∀ idA idB : IdentityKey,
      let cI := slotLiftC K.hw0 K.C K.encT (init_at idA idB)
      SWXSum (n := n_red) K.hw0 K.C K.encT cI (.cons () .nil) ≤ fsSlotActualXI q ∧
      SWFits (n := n_red) K.hw0 K.C K.encT cI (.cons () .nil) ∧
      (∀ v0 ∈ gsupp (slotPadI ℓ Pt K.C K.encT w K.hw0) (fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red)
          (wireEval cI (.cons () .nil)),
        ValFitsW w (aEnc ℓ Pt) (swStTy slTy srTy) v0.2 ∧ Reach0 (fsQ q) v0.2) ∧
      SWQFit (n := n_red) K.hw0 K.C K.encT cI (.cons () .nil))
    (hHdlArms : ∀ (idA idB : IdentityKey) (k : ℕ) (st : (swStTy slTy srTy).denote),
      k < fsQ q → fsQ q < 2 ^ 32 → m / 2 + 1 < 2 ^ 32 → fsQ q - (k + 1) + 1 < 2 ^ 32 →
      Reach0 (k + 1) st →
      let Γ_h : List (Ty (saltWireSig Pt ℓ)) := [.prod (.tbl slTy) (.tbl srTy), swCodecQ Pt ℓ]
      (∀ a pm, SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV a) →
        let ρ : Env [swTy slTy, .prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] :=
          .cons (st.1 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil)))
        EnvFitsW w (aEnc ℓ Pt) ρ →
        SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT
          (slotCompileC K.C ℓ K.encT (idsOf idA idB) (encL (idsOf idA idB) (Γ := Γ_h)))) ρ ≤
          fsSlotActualXS ℓ n_red q) ∧
      (∀ a pm, SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV a) →
        let ρ : Env [swTy srTy, .prod slotAdT PlainT, swStTy slTy srTy, SWQ ℓ Pt] :=
          .cons (st.2 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil)))
        EnvFitsW w (aEnc ℓ Pt) ρ →
        SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT
          (slotCompileC K.C ℓ K.encT (idsOf idA idB) (encR (idsOf idA idB) (Γ := Γ_h)))) ρ ≤
          fsSlotActualXS ℓ n_red q) ∧
      (∀ a c, SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (slotAdV a) →
        WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (wireSaltCtV c) →
        let ρ : Env [swTy slTy, .prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] :=
          .cons (st.1 a.1) (.cons (slotAdV a, wireSaltCtV c)
            (.cons st (.cons (.inr (slotAdV a, wireSaltCtV c)) .nil)))
        EnvFitsW w (aEnc ℓ Pt) ρ →
        SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT
          (slotCompileC K.C ℓ K.encT (idsOf idA idB) (decL (idsOf idA idB) (Γ := Γ_h)))) ρ ≤
          fsSlotActualXS ℓ n_red q) ∧
      (∀ a c, SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (slotAdV a) →
        WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n_red) (wireSaltCtV c) →
        let ρ : Env [swTy srTy, .prod slotAdT wireSaltCtT, swStTy slTy srTy, SWQ ℓ Pt] :=
          .cons (st.2 a.1) (.cons (slotAdV a, wireSaltCtV c)
            (.cons st (.cons (.inr (slotAdV a, wireSaltCtV c)) .nil)))
        EnvFitsW w (aEnc ℓ Pt) ρ →
        SWXSum (n := n_red) K.hw0 K.C K.encT (slotLiftC K.hw0 K.C K.encT
          (slotCompileC K.C ℓ K.encT (idsOf idA idB) (decR (idsOf idA idB) (Γ := Γ_h)))) ρ ≤
          fsSlotActualXS ℓ n_red q))
    (hHdlFP : ∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain)
      (st : (swStTy slTy srTy).denote),
      k < fsQ q → fsQ q < 2 ^ 32 → m / 2 + 1 < 2 ^ 32 → fsQ q - (k + 1) + 1 < 2 ^ 32 →
      SWQOk ℓ n_red Pt t → ValFitsW w (aEnc ℓ Pt) (swStTy slTy srTy) st →
      ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) → Reach0 (k + 1) st →
      let ρ := Env.cons st (Env.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)
      let cH := slotLiftC K.hw0 K.C K.encT (slotCompileC K.C ℓ K.encT (idsOf idA idB)
        (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT (idsOf idA idB) 1 1 (m / 2)
          (encL (idsOf idA idB)) (decL (idsOf idA idB))
          (encR (idsOf idA idB)) (decR (idsOf idA idB))))
      SWFits (n := n_red) K.hw0 K.C K.encT cH ρ ∧
      (∀ v0 ∈ gsupp (slotPadI ℓ Pt K.C K.encT w K.hw0) (fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red)
          (wireEval cH ρ),
        ValFitsW w (aEnc ℓ Pt) (swStTy slTy srTy) v0.2 ∧ Reach0 k v0.2 ∧ SlotRespOK ℓ t v0.1))
    (hNoEL : ∀ idOf {Γ}, compNoQueriesB (encL idOf (Γ := Γ)) = true := by
      intro _ _
      rfl)
    (hNoDL : ∀ idOf {Γ}, compNoQueriesB (decL idOf (Γ := Γ)) = true := by
      intro _ _
      rfl)
    (hNoER : ∀ idOf {Γ}, compNoQueriesB (encR idOf (Γ := Γ)) = true := by
      intro _ _
      rfl)
    (hNoDR : ∀ idOf {Γ}, compNoQueriesB (decR idOf (Γ := Γ)) = true := by
      intro _ _
      rfl) :
    SlotRuntimeBundle ℓ w n_red q Pt K.hw0 K.C K.encT (SWLiftDynR K.hw0 K.C K.encT R_src) := by
  subst hSrcEq
  let hdl_ext := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ K.C K.encT)
    (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT defaultIdOf 1 1 (m / 2)
      (encL defaultIdOf) (decL defaultIdOf) (encR defaultIdOf) (decR defaultIdOf))
  let R_ext : SWExtRed ℓ Pt K.C K.encT := ⟨swStTy slTy srTy, init_ext, hdl_ext, .ret (.var (.succ .zero))⟩
  let R_dyn := SWLiftDynR K.hw0 K.C K.encT R_ext
  let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
  let E := slotE ℓ Pt K.C K.encT w
  let EC := slotEC ℓ Pt K.C K.encT w K.hw0 n_red
  let id0 : IdentityKey := defaultIdKey
  have hInstParts : ∀ idA idB,
      instDynComp (pureOpLiftFs ℓ Pt K.C K.encT) idA idB init_ext = init_at idA idB ∧
      instDynComp (pureOpLiftFs ℓ Pt K.C K.encT) idA idB hdl_ext =
        slotCompileC K.C ℓ K.encT (idsOf idA idB)
          (slotRedHandleC (slTy := slTy) (srTy := srTy) K.C cPSC ℓ K.encT (idsOf idA idB) 1 1 (m / 2)
            (encL (idsOf idA idB)) (decL (idsOf idA idB))
            (encR (idsOf idA idB)) (decR (idsOf idA idB))) := fun idA idB =>
    let hp := costedRed_heq_parts (hInstRed idA idB)
    ⟨eq_of_heq hp.1, eq_of_heq hp.2.1⟩
  have hPh := elimDynRed_fsLiftRest1_eqs (W := SlotG Pt ℓ) K.C K.encT (fsSampFn ℓ Pt w K.hw0) R_ext
  have hW := dynWrap_cost_nodes_queries (fun _ => 0)
    (slotDynLiftC K.hw0 K.C K.encT init_ext) (slotDynLiftC K.hw0 K.C K.encT hdl_ext)
    (slotDynLiftC K.hw0 K.C K.encT (.ret (.var (.succ .zero)) :
      Comp (dynExtOps (atomicFsOps ℓ Pt K.C K.encT)) (slotOtccaTargetIface ℓ Pt)
        [swStTy slTy srTy, .bool] .bool))
  have hFinLift : slotDynLiftC K.hw0 K.C K.encT
      (.ret (.var (.succ .zero)) : Comp (dynExtOps (atomicFsOps ℓ Pt K.C K.encT))
        (slotOtccaTargetIface ℓ Pt) [swStTy slTy srTy, .bool] .bool) =
      .ret (.var (.succ .zero)) := rfl
  have hFinU := hFinLift
  dsimp only [slotDynLiftC, SWOpq, SWRest, SWLiftCore, SWEmb, SWTbl] at hFinU
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := by
    clear * - hfsQ_le hq32
    omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by
    clear * - hm_le hfsQ_le hq32 hmfj
    omega
  have hcI : R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.1]
    exact hW.1.1.trans ((Nat.add_le_add_right (swCost_of_inst_le K.hw0 K.C K.encT id0 init_ext hNoI
      (hInstParts id0 id0).1 le_rfl) 20).trans hInitCost)
  have hcS : R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.2.1]
    exact hW.1.2.1.trans ((Nat.add_le_add_right (swCost_of_inst_le K.hw0 K.C K.encT id0 hdl_ext hNoH
      (hInstParts id0 id0).2 le_rfl) 20).trans hHdlCost)
  have hcF : R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.2.2]
    refine hW.1.2.2.trans ?_
    rw [hFinLift]
    exact (Nat.le_of_ble_eq_true rfl : _ ≤ 2 ^ 28).trans (Nat.le_add_right _ _)
  have hLayI : SWLay (n := n_red) K.hw0 K.C K.encT R_dyn.init := by
    refine mkSlotLayoutOK K.hWin K.C K.encT _ ?_
    rw [hPh.1]
    exact hW.2.1.1.trans hInitNodes
  have hLayH : SWLay (n := n_red) K.hw0 K.C K.encT R_dyn.handle := by
    rw [hPh.2.1]
    change SWLay (n := n_red) K.hw0 K.C K.encT (dynHandleWrap (slotDynLiftC K.hw0 K.C K.encT hdl_ext))
    rw [slotDynLift_slotRedHandleC_eq K.hw0 K.C K.encT (m / 2) _ _ _ _]
    exact mkSlotHandleLayoutOK K.hWin K.C K.encT _ _
      ((compNodes_elimDyn_slotSw_le K.hw0 K.C K.encT _).trans hNodeE)
      ((compNodes_elimDyn_slotSw_le K.hw0 K.C K.encT _).trans hNodeD)
  have hLayF : SWLay (n := n_red) K.hw0 K.C K.encT R_dyn.finish := by
    refine mkSlotLayoutOK K.hWin K.C K.encT _ ?_
    rw [hPh.2.2]
    refine hW.2.1.2.2.trans ?_
    rw [hFinLift]
    exact Nat.le_of_ble_eq_true rfl
  have hqPI : R_dyn.init.queries (SWWtPrim K.hw0 K.C K.encT) (fun _ => 0) ≤ 0 := by
    rw [(queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtPrim K.hw0 K.C K.encT) R_ext).1]
    exact (rDyn_queries_core_inl_le K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _
      (hInstParts id0 id0).1).trans hInitQP
  have hqGI : R_dyn.init.queries (SWWtGame K.hw0 K.C K.encT) (fun _ => 0) ≤ 0 := by
    rw [(queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtGame K.hw0 K.C K.encT) R_ext).1,
      rDyn_queries_core_game_eq K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _
        (hInstParts id0 id0).1]
    exact hInitQG
  have hqPS : R_dyn.handle.queries (SWWtPrim K.hw0 K.C K.encT) (fun _ => 0) ≤ 32 := by
    rw [(queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtPrim K.hw0 K.C K.encT) R_ext).2.1]
    refine (rDyn_queries_core_inl_le K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _
      (hInstParts id0 id0).2).trans
      ((compOpWeight_compilePureComp_le (slotSwMacroBundle (Pt := Pt) K.C ℓ K.encT (idsOf id0 id0))
        (nonPureFsOpW ℓ Pt K.C K.encT) swOpQB slotSwSampQB (fun _ => 0)
        (swOpMacro_exprOpWeight_le K.C K.encT _) (slotSwSampMacro_compOpWeight_le K.C K.encT _)
        (fun g => by
          cases g
          · rfl
          · rfl) _).trans hOpB)
  have hqGS : R_dyn.handle.queries (SWWtGame K.hw0 K.C K.encT) (fun _ => 0) ≤ 1 := by
    refine (queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtGame K.hw0 K.C K.encT) R_ext).2.1.trans_le ?_
    refine (rDyn_queries_core_game_eq K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _
      (hInstParts id0 id0).2).trans_le ?_
    exact (compilePureComp_queries_le_srcGameQ (slotSwMacroBundle (Pt := Pt) K.C ℓ K.encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero K.C K.encT _) (fun g => by
        cases g
        · exact le_rfl
        · exact le_rfl) _).trans
      (srcGameQ_slotRedHandleC_le K.C K.encT (idsOf id0 id0) _ _ _ _
        (hNoEL _) (hNoDL _) (hNoER _) (hNoDR _))
  have hqPF : R_dyn.finish.queries (SWWtPrim K.hw0 K.C K.encT) (fun _ => 0) ≤ 0 := by
    rw [(queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtPrim K.hw0 K.C K.encT) R_ext).2.2]
    exact (rDyn_queries_core_inl_le K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ rfl).trans
      le_rfl
  have hqGF : R_dyn.finish.queries (SWWtGame K.hw0 K.C K.encT) (fun _ => 0) ≤ 0 := by
    rw [(queries_swLiftDynR_phases K.hw0 K.C K.encT (SWWtGame K.hw0 K.C K.encT) R_ext).2.2,
      rDyn_queries_core_game_eq K.hw0 K.C K.encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ rfl]
    exact le_rfl
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn k s => s.2 = xIn.1 ∧ k ≤ fsQ q ∧ ValFitsW w (aEnc ℓ Pt) (swStTy slTy srTy) s.1 ∧ Reach0 k s.1
  refine ⟨⟨hcI, hcS, hcF⟩, ⟨hLayI, hLayH, hLayF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩, DynReach,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [hPh.1]
    exact (exactXSum_dynInitWrap_le (rIn := .unit) A E EC _ idA idB ()).trans
      ((exactXSum_slotDynLift_le (n_red := n_red) K.hw0 K.hLaw K.C K.encT idA idB init_ext hNoI
        (hInstParts idA idB).1 _).trans (hInitStat idA idB).1)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨rfl, _, hstF, hR0⟩
    rw [hPh.2.1]
    obtain ⟨hEL, hER, hDL, hDR⟩ := hHdlArms idA idB k st hk hqR32 hk32 (by omega) hR0
    exact (exactXSum_dynHandleWrap_le A E EC _ st _ idA idB).trans
      ((exactXSum_slotDynLift_le (n_red := n_red) K.hw0 K.hLaw K.C K.encT idA idB hdl_ext hNoH
        (hInstParts idA idB).2 _).trans
        (slotRedHandleC_tight_exactXSum K (idsOf idA idB) (m / 2)
          (encL _) (decL _) (encR _) (decR _) t ht st hstF hEL hER hDL hDR))
  · rintro _ _ ⟨st, ids⟩ b _ _
    rw [hPh.2.2, hFinU]
    exact (exactXSum_dynFinishWrap_le A E EC (.ret (.var (.succ .zero))) st b ids.1 ids.2).trans
      (Nat.zero_le _)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv
    rw [hPh.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) A _ idA idB () hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) K.hw0 K.C K.encT idA idB init_ext
      (hInstParts idA idB).1 _ v0 hv0
    obtain ⟨hvF, hR0⟩ := (hInitStat idA idB).2.2.1 v0 hv0'
    exact ⟨rfl, le_rfl, hvF, hR0⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨rfl, _, hstF, hR0⟩ v hv
    rw [hPh.2.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap A _ st _ idA idB hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) K.hw0 K.C K.encT idA idB hdl_ext
      (hInstParts idA idB).2 _ v0 hv0
    have hqvF := valFitsW_slotQenc K.hWin K.hℓ K.hWRAM t ht.1.1
      (natFieldsFit_slot_of_natFit60 K.hWin.1 t ht.1.2.1)
    obtain ⟨hvF, hR0', hResp⟩ := (hHdlFP idA idB k t st hk hqR32 hk32 (by omega) ht hstF hqvF hR0).2
      v0 hv0'
    exact ⟨slotRTSer_time_le t v0.1 hResp, postStep_of_slotRespOK_shared K.hLaw t v0.1 hResp,
      ⟨rfl, Nat.le_of_lt hk, hvF, hR0'⟩⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ _
    rw [hPh.1]
    exact compFitsW_dynInitWrap (rIn := .unit) K.hWin.1 A _ idA idB () trivial
      (compFitsW_slotDynLift K.hWin K.hw0 K.C K.encT idA idB init_ext
        (hInstParts idA idB).1 _ (hInitStat idA idB).2.1)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨rfl, _, hstF, hR0⟩
    have hqvF := valFitsW_slotQenc K.hWin K.hℓ K.hWRAM t ht.1.1
      (natFieldsFit_slot_of_natFit60 K.hWin.1 t ht.1.2.1)
    rw [hPh.2.1]
    exact compFitsW_dynHandleWrap K.hWin.1 A _ st _ idA idB hstF hqvF
      (compFitsW_slotDynLift K.hWin K.hw0 K.C K.encT idA idB hdl_ext (hInstParts idA idB).2 _
        (hHdlFP idA idB k t st hk hqR32 hk32 (by omega) ht hstF hqvF hR0).1)
  · rintro _ _ ⟨st, ids⟩ b _ ⟨_, _, hstF, _⟩
    rw [hPh.2.2, hFinU]
    exact compFitsW_dynFinishWrap K.hWin.1 A _ st b ids.1 ids.2 hstF trivial trivial
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [hPh.1]
    exact compQFit_dynInitWrap (rIn := .unit) A _ idA idB ()
      (compQFit_slotDynLift (n_red := n_red) K.hw0 K.C K.encT idA idB init_ext
        (hInstParts idA idB).1 _ (hInitStat idA idB).2.2.2)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨rfl, _, _, _⟩
    rw [hPh.2.1]
    exact compQFit_dynHandleWrap A _ st _ idA idB
      (compQFit_slotDynLift (n_red := n_red) K.hw0 K.C K.encT idA idB hdl_ext (hInstParts idA idB).2 _
        (compQFit_slotRedHandleC K.hw0 K.C K.encT (idsOf idA idB) (m / 2)
          (encL _) (decL _) (encR _) (decR _) (hNoEL _) (hNoDL _) (hNoER _) (hNoDR _) t ht st))
  · rintro _ _ ⟨st, ids⟩ b _ _
    rw [hPh.2.2, hFinU]
    exact compQFit_dynFinishWrap A (.ret (.var (.succ .zero))) st b ids.1 ids.2
      (compQFit_of_noQueriesB A _ _ rfl _)

private theorem dynFsSlotSaltRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    SlotRuntimeBundle ℓ w n_red q Pt K.hw0 K.C K.encT
      (SWLiftDynR K.hw0 K.C K.encT (dynFsSlotSaltRedExt (Pt := Pt) ℓ K.C K.encT (fsQ q) m)) := by
  let id0 : IdentityKey := defaultIdKey
  let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
  let encL : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf (ostTy (Pt := Pt) ℓ) :=
    fun idOf {_} => otImplEncC K.C cPSC ℓ K.encT idOf 1 1
  let decL : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf (ostTy (Pt := Pt) ℓ) :=
    fun idOf {_} => otImplDecC K.C cPSC ℓ K.encT idOf 1 1
  let encR : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltEncC K.C cPSC ℓ K.encT idOf 1 1 false (fsQ q)
  let decR : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 false false (fsQ q)
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN_le : N_init ≤ fsQ q + 25001 := by
    dsimp only [N_init]
    split_ifs
    · omega
    · omega
  refine slotSw_red_active_bundle K hq32 hm_le
    (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ K.C K.encT)
      (slotSaltInitC K.C cPSC ℓ K.encT defaultIdOf 1 1 N_init (Γ := [.unit])))
    (fun idA idB => (fsSlotSaltRedAtomic (Pt := Pt) K.C ℓ K.encT (idsOf idA idB) (fsQ q) m).init)
    encL decL encR decR (dynFsSlotSaltRedExt (Pt := Pt) ℓ K.C K.encT (fsQ q) m)
    (by
      simp only [dynFsSlotSaltRedExt, K.hℓ, hm_le, and_self, ↓reduceIte]
      rfl)
    (fun idA idB => by
      rw [dynFsSlotSaltRedExt_inst_fs (Pt := Pt) ℓ K.C K.encT idA idB (fsQ q) m]
      simp only [fsCostedRedsInst, K.hℓ, hm_le, and_self, ↓reduceIte]
      rfl)
    (noLIdsC_reSampC_slotSw_b K.hw0 K.C K.encT _)
    (noLIdsC_reSampC_slotSw_b K.hw0 K.C K.encT _)
    ((Nat.add_le_add_right (slotSalt_init_cost K.hw0 K.hℓ K.C K.encT (idsOf id0 id0) (fsQ q) m) 20).trans
      (by omega))
    ((Nat.add_le_add_right (compNodes_elimDyn_slotSw_le K.hw0 K.C K.encT _) 30).trans (by
      dsimp only [slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, Expr.v0, Expr.v1]
      simp only [srcTightCN, srcTightEN, exprNoOp, srcExprN, slotSwSB, Bool.and_self, ite_true]
      omega))
    ((compOpWeight_compilePureComp_le (slotSwMacroBundle (Pt := Pt) K.C ℓ K.encT (idsOf id0 id0))
      (nonPureFsOpW ℓ Pt K.C K.encT) swOpQB slotSwSampQB (fun _ => 0)
      (swOpMacro_exprOpWeight_le K.C K.encT _) (slotSwSampMacro_compOpWeight_le K.C K.encT _)
      (fun g => by
        cases g
        · rfl
        · rfl) _).trans (by
      dsimp only [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, srcCompOpB,
        exprOpWeight, slotSwSampQB, Expr.v0, Expr.v1]
      simp only [Nat.add_zero]
      exact le_rfl))
    ((compilePureComp_queries_le_srcGameQ (slotSwMacroBundle (Pt := Pt) K.C ℓ K.encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero K.C K.encT _) (fun g => by
        cases g
        · exact le_rfl
        · exact le_rfl) _).trans (by
      dsimp only [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, srcGameQ]
      simp only [Nat.add_zero, Nat.mul_zero]
      exact le_rfl))
    ((Nat.add_le_add_right (slotSalt_handle_cost K.hw0 K.hℓ K.C K.encT (idsOf id0 id0) (fsQ q) m hm_le) 20).trans
      (by omega))
    (srcTightCN_slotRedEncC_le K.C K.encT _ _ (srcTightCN_otImplEncC_le K.C K.encT)
      (srcTightCN_slotSaltEncC_le K.C K.encT false))
    (srcTightCN_slotRedDecC_le K.C K.encT _ _ (srcTightCN_otImplDecC_le K.C K.encT)
      (srcTightCN_slotSaltDecC_le K.C K.encT false false) (by decide))
    (by
      dsimp only [encL, decL, encR, decR, slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
        querySlotDecC, leE, isSlotChalSaltE, otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC,
        slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE,
        eqSaltE, saltOfE, encKE, decKE, encRE, decRE, saltWireOps, Ops.sum,
        otccaOps, wireOps, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, Expr.v4, srcCompOpB, exprOpWeight, swOpQB, slotSwSampQB]
      simp only [Bool.false_eq_true, ↓reduceIte, exprOpWeight, swOpQB, Nat.add_zero, Nat.mul_zero]
      omega)
    (SlotSaltReach (fsQ q)) ?_ ?_ ?_
  · intro idA idB
    have hN64 : N_init + 2 < 2 ^ 64 := by
      clear * - hN_le hfsQ_le hq32
      omega
    have hInitOK := slotLiftC_slotSaltInitC_ok (ℓ := ℓ) (n := n_red) K.hWin K.hw0 K.C K.encT
      (idsOf idA idB) N_init (fsQ q) hN64 (Γ := [.unit]) (P := fun ρ : Env [.unit] => ρ = .cons () .nil)
    refine ⟨(sessOK_exactXSum_le (ρ := .cons () .nil) K.hw0 K.hLaw K.C K.encT hInitOK
          ⟨trivial, trivial⟩ rfl).trans (by
        dsimp only [fsSlotActualXI]
        clear * - hN_le
        omega),
      hInitOK.fits _ rfl ⟨trivial, trivial⟩,
      fun v0 hv0 => ⟨(hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv0).2,
        hInitOK.post _ rfl ⟨trivial, trivial⟩ v0 hv0⟩,
      compQFit_of_queriesIn_shared _ _ (NoGameTag ℓ Pt K.C K.encT w K.hw0)
        (noGameTag_to_slotQDom K.hw0 K.C K.encT) _ _
        (queriesIn_noGame_slotLiftC K.hw0 K.C K.encT _
          (queriesIn_noQueries_slotCompileC K.C K.encT (idsOf idA idB) _ rfl))⟩
  · intro idA idB k st _ hqR32 _ hb32 hSR
    let Γ_h : List (Ty (saltWireSig Pt ℓ)) :=
      [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)), swCodecQ Pt ℓ]
    refine ⟨fun a _ hadB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_otImplEncC_ok (n := n_red) (Γ := Γ_h) K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ K.hWRAM
          K.C K.encT (idsOf idA idB)) hρ ⟨hSR.1 a.1, hadB⟩).trans (by
        dsimp only [fsSlotActualXS]
        omega),
      fun a _ hadB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_slotSaltEncC_false_ok (n := n_red) (Γ := Γ_h) K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ
          K.hWRAM K.C K.encT (idsOf idA idB) (fsQ q) (fsQ q - (k + 1)) hqR32 hb32)
        hρ ⟨hSR.2 a.1, hadB⟩).trans (by
        dsimp only [fsSlotActualXS]
        omega),
      fun a _ hadB hctB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_otImplDecC_cap_ok (Γ := Γ_h) K (idsOf idA idB) (capFs ℓ n_red)
          (capFs_le_sessQueryMaxSlot ℓ n_red)) hρ ⟨hSR.1 a.1, hadB, hctB⟩).trans (by
        dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs]
        omega),
      fun a _ hadB hctB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_slotSaltDecC_cap_ok (Γ := Γ_h) K (idsOf idA idB) (capFs ℓ n_red)
          (capFs_le_sessQueryMaxSlot ℓ n_red) false false (fsQ q) (fsQ q - (k + 1)) hqR32 hb32)
        hρ ⟨hSR.2 a.1, hadB, hctB⟩).trans (by
        dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs]
        omega)⟩
  · intro idA idB k t st hk hqR32 hk32 _ ht hstF hqvF hSR
    have hStepOK := sessOK_of_opq K.hw0 K.C K.encT
      (slotSaltRed_handle_sessOK (n := n_red) (qep := qep) (q := q)
        K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ K.hWRAM K.C K.encT (idsOf idA idB) (m / 2) (fsQ q) k
        hk32 hqR32 hk t ht.1.1 st hSR)
    exact ⟨hStepOK.fits _ rfl ⟨hstF, hqvF, trivial⟩,
      fun v0 hv0 =>
        let ⟨hSR', hResp⟩ := hStepOK.post _ rfl ⟨hstF, hqvF, trivial⟩ v0 hv0
        ⟨(hStepOK.valFitsW rfl ⟨hstF, hqvF, trivial⟩ hv0).2, hSR', hResp⟩⟩

private theorem dynFsSlotWireRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    SlotRuntimeBundle ℓ w n_red q Pt K.hw0 K.C K.encT
      (SWLiftDynR K.hw0 K.C K.encT (dynFsSlotWireRedExt (Pt := Pt) ℓ K.C K.encT (fsQ q) m)) := by
  let id0 : IdentityKey := defaultIdKey
  let encL : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltEncC K.C cPSC ℓ K.encT idOf 1 1 false (fsQ q)
  let decL : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 true false (fsQ q)
  let encR : ∀ idOf, SWEncArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltEncC K.C cPSC ℓ K.encT idOf 1 1 true (fsQ q)
  let decR : ∀ idOf, SWDecArm ℓ Pt K.C K.encT idOf (saltSlotStTy (Pt := Pt) ℓ) :=
    fun idOf {_} => slotSaltDecC K.C cPSC ℓ K.encT idOf 1 1 false true (fsQ q)
  refine slotSw_red_active_bundle K hq32 hm_le
    (.ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))))
    (fun _ _ => .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))))
    encL decL encR decR (dynFsSlotWireRedExt (Pt := Pt) ℓ K.C K.encT (fsQ q) m)
    (by
      simp only [dynFsSlotWireRedExt, K.hℓ, hm_le, and_self, ↓reduceIte]
      rfl)
    (fun idA idB => by
      rw [dynFsSlotWireRedExt_inst_fs (Pt := Pt) ℓ K.C K.encT idA idB (fsQ q) m]
      simp only [fsCostedRedsInst, K.hℓ, hm_le, and_self, ↓reduceIte]
      rfl)
    rfl (noLIdsC_reSampC_slotSw_b K.hw0 K.C K.encT _)
    ((Nat.le_of_ble_eq_true rfl : _ ≤ 2 ^ 28).trans (Nat.le_add_right _ _))
    (Nat.le_of_ble_eq_true rfl) le_rfl le_rfl
    ((Nat.add_le_add_right (slotWire_handle_cost K.hw0 K.hℓ K.C K.encT (idsOf id0 id0) (fsQ q) m hm_le) 20).trans
      (by omega))
    (srcTightCN_slotRedEncC_le K.C K.encT _ _ (srcTightCN_slotSaltEncC_le K.C K.encT false)
      (srcTightCN_slotSaltEncC_le K.C K.encT true))
    (srcTightCN_slotRedDecC_le K.C K.encT _ _ (srcTightCN_slotSaltDecC_le K.C K.encT true false)
      (srcTightCN_slotSaltDecC_le K.C K.encT false true) (by decide))
    (by
      dsimp only [encL, decL, encR, decR, slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
        querySlotDecC, leE, isSlotChalSaltE, slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC,
        sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE, encKE, decKE,
        saltWireOps, Ops.sum, otccaOps, wireOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, srcCompOpB, exprOpWeight, swOpQB, slotSwSampQB]
      simp only [Bool.false_eq_true, ↓reduceIte, exprOpWeight, swOpQB, Nat.add_zero, Nat.mul_zero]
      omega)
    (SlotWireReach (fsQ q)) ?_ ?_ ?_
  · intro _ _
    refine ⟨Nat.zero_le _, ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩,
      fun v0 hv0 => by
        cases mem_gsupp_pure hv0
        exact ⟨⟨fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩,
            fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩⟩,
          ⟨fun _ => ⟨trivial, Nat.zero_le _⟩, fun _ => ⟨trivial, Nat.zero_le _⟩⟩⟩,
      compQFit_of_noQueriesB _ _ _ rfl _⟩
  · intro idA idB k st _ hqR32 _ hb32 hWR
    let Γ_h : List (Ty (saltWireSig Pt ℓ)) :=
      [.prod (.tbl (saltSlotStTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)), swCodecQ Pt ℓ]
    refine ⟨fun a _ hadB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_slotSaltEncC_false_ok (n := n_red) (Γ := Γ_h) K.hWin K.hw0 K.hPtLe K.hPtEq K.hℓ
          K.hWRAM K.C K.encT (idsOf idA idB) (fsQ q) (fsQ q - (k + 1)) hqR32 hb32)
        hρ ⟨hWR.1 a.1, hadB⟩).trans (by
        dsimp only [fsSlotActualXS]
        omega),
      fun a _ hadB hρ => (slotLiftC_slotSaltEncC_true_exactXSum_le (Γ := Γ_h) K (idsOf idA idB)
        (fsQ q) (fsQ q - (k + 1)) hqR32 hb32 hρ (hWR.2 a.1) hadB).trans (by
        dsimp only [fsSlotActualXS]
        omega),
      fun a _ hadB hctB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_slotSaltDecC_cap_ok (Γ := Γ_h) K (idsOf idA idB) (capFs ℓ n_red)
          (capFs_le_sessQueryMaxSlot ℓ n_red) true false (fsQ q) (fsQ q - (k + 1)) hqR32 hb32)
        hρ ⟨hWR.1 a.1, hadB, hctB⟩).trans (by
        dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs]
        omega),
      fun a _ hadB hctB hρ => (sessOK_exactXSum_le K.hw0 K.hLaw K.C K.encT
        (slotLiftC_slotSaltDecC_cap_ok (Γ := Γ_h) K (idsOf idA idB) (capFs ℓ n_red)
          (capFs_le_sessQueryMaxSlot ℓ n_red) false true (fsQ q) (fsQ q - (k + 1)) hqR32 hb32)
        hρ ⟨hWR.2 a.1, hadB, hctB⟩).trans (by
        dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs]
        omega)⟩
  · intro idA idB k t st hk hqR32 hk32 hb32 ht hstF hqvF hWR
    let b0 := fsQ q - (k + 1)
    have hbEq : b0 + 1 = fsQ q - k := by
      dsimp only [b0]
      omega
    have hSumOK := slotWireRed_handle_okSum_at (n := n_red) (qep := qep) (q := q)
      K.hWin K.hw0 K.hLaw K.hPtLe K.hPtEq K.hℓ K.hWRAM K.C K.encT (idsOf idA idB)
      (m / 2) b0 hk32 hqR32 hb32
    have hPre : slotWireHandlePre ℓ n_red b0 (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
      ⟨hWR.1, hWR.2, t, ht.1.1, rfl⟩
    exact ⟨hSumOK.fits _ hPre ⟨hstF, hqvF, trivial⟩,
      fun v0 hv0 =>
        let ⟨hL, hR, hRespFn⟩ := hSumOK.post _ hPre ⟨hstF, hqvF, trivial⟩ v0 hv0
        ⟨(hSumOK.valFitsW K.hw0 K.C K.encT hPre ⟨hstF, hqvF, trivial⟩ hv0).2,
          ⟨hbEq ▸ hL, hbEq ▸ hR⟩, hRespFn t ht.1.1 rfl⟩⟩

end RuntimeBundles

/-! ## §4. Unified `SlotG → SlotG` Closer & Exported `SessAdv1Spec` Theorems -/

section MainSpecs

private theorem slot_genCanonC_of {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) :
    let hI := slotOtccaWireSurjR ℓ Pt w K.hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w K.hw0
    let _ := padDomCodec ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI)
    let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
    let E := slotE ℓ Pt K.C K.encT w
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt K.C K.encT)
      (fsAdvSampCode (J := I_R) ℓ Pt K.C K.encT (SlotG Pt ℓ) w K.hw0)
      (slotOtccaQC ℓ Pt K.C K.encT w K.hw0 n_red) concreteCompMapCfmCode
    let P_short := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ)
    let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
      (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    ∀ {Q_tgt : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop}
      (_hQTgt : ∀ g₀ x₀, Q_tgt (.inl (.inr (.inr g₀))) x₀ → SWQOk ℓ n_red Pt (hI.toQ g₀ x₀))
      {Γ' t'} {cm : Comp (atomicFsOps ℓ Pt K.C K.encT) I_pad Γ' t'} {X' : Env Γ' → ℕ},
      CompXBSum A E EC cm X' → CompOps fsOpB cm →
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) cm →
      GenCanonC P_short Q_tgt qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC cm)
        (compLen E EC cm) (compReq E EC cm) X' cm := by
  intro hI I_R _ _ I_pad e A E EC P_short qBuf Q_tgt hQTgt Γ' t' cm X' hXSum hOps hQL
  let _ := EC
  exact asmCompileComp_canonSum_on E (fsAdvSampCode (J := I_R) ℓ Pt K.C K.encT (SlotG Pt ℓ) w K.hw0)
    (slotOtccaQC ℓ Pt K.C K.encT w K.hw0 n_red)
    (fun ex hex => (compileExpr_fsEMF97_okT (B := 35) K.hWin.1 (by decide : 28 ≤ 35)
      (by
        have := K.hWin.2
        omega) ex hex).toGenOK)
    (by
      rw [← sEnc_eq_aEnc]
      exact fsAdvSampCode_ok35 ℓ Pt K.C K.encT (SlotG Pt ℓ) K.hWin.1 A rfl)
    (slotOtccaQC_canonOn (n := n_red) K.C K.encT K.hw0 K.hWin.1 K.hWin.2 K.hLaw K.hPtEq
      (fits_fsPrimAnsCap K.hWin K.hℓ K.hWRAM) (fits_fsSlotAnsCap K.hWin K.hℓ K.hWRAM) P_short Q_tgt qBuf
      (fun g x hL hQ => stageQBufOKWhere_of_fsPad (C := K.C) (encT := K.encT)
        (n_out := sessQueryMaxSlot ℓ n_red) (SlotG Pt ℓ) hI (sessSlotQPred ℓ n_red) g x hL
        (by
          rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
          · exact trivial
          · exact nomatch hs
          · exact hQTgt g₀ x hQ
          · exact trivial)))
    le_rfl hXSum hOps hQL

private theorem slot_qOk_props {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (t : (SlotG Pt ℓ).Domain) (ht : SWQOk ℓ n_red Pt t) :
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) ∧
    66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red :=
  ⟨inOK_of_len_le_slot K.hWin K.hℓ K.hWRAM (BitCodec.encode t) ht.2,
   valFitsW_slotQenc K.hWin K.hℓ K.hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 K.hWin.1 t ht.1.2.1),
   by
     have := ht.2
     have := K.hWin.2
     dsimp only [fsOtherTD, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot] at *
     omega⟩

private theorem dynFsSlotToSlot_sessAdv1Spec_of_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (K : SWRunCtx ℓ w n_red qep q Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R_dyn : SWPadRed ℓ w Pt K.hw0 K.C K.encT)
    (hStat : SessStaticOK (compileRedB 35 w (slotE ℓ Pt K.C K.encT w)
      (slotEC ℓ Pt K.C K.encT w K.hw0 n_red) R_dyn
      (nativeRC (slotE ℓ Pt K.C K.encT w) (slotEC ℓ Pt K.C K.encT w K.hw0 n_red) R_dyn
        (dynFsSlotCC ℓ Pt w K.hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))))
    (hQSmall : QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.init ∧
      QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.handle ∧
      QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.finish)
    (hROps : RedOps fsOpB R_dyn)
    (hBundle : SlotRuntimeBundle ℓ w n_red q Pt K.hw0 K.C K.encT R_dyn) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit ()
      .unitAIn w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      (compileRedB 35 w (slotE ℓ Pt K.C K.encT w) (slotEC ℓ Pt K.C K.encT w K.hw0 n_red) R_dyn
        (nativeRC (slotE ℓ Pt K.C K.encT w) (slotEC ℓ Pt K.C K.encT w K.hw0 n_red) R_dyn
          (dynFsSlotCC ℓ Pt w K.hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)))
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨kPt, hkPt, hkEq⟩ := K.hPtFixed
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q C_max) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hWH, hBank⟩ := fsSlotTight_bank_and_fits (C_max := C_max) K.hWin K.hℓ K.hWRAM le_rfl
  let hI := slotOtccaWireSurjR ℓ Pt w K.hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w K.hw0
  let _ := padDomCodec ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI
  let I_pad := fsPadIface ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt K.C K.encT (SlotG Pt ℓ) I_R hI)
  let A := fsSlotPadA ℓ Pt K.C K.encT w K.hw0 n_red
  let E := slotE ℓ Pt K.C K.encT w
  let EC := slotEC ℓ Pt K.C K.encT w K.hw0 n_red
  let sc := fsAdvSampCode (J := I_R) ℓ Pt K.C K.encT (SlotG Pt ℓ) w K.hw0
  let qc := slotOtccaQC ℓ Pt K.C K.encT w K.hw0 n_red
  let P_short := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ)
  have hfin : GsuppFiniteAll I_pad A :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) K.hw0 K.hLaw K.C K.encT
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩,
    Reach, hXI_le, hXS_le, hXF_le, hInitReach, hRtime, hFitsI, hFitsS, hFitsF,
    hQOutI, hQOutS, hQOutF⟩ := hBundle
  have hXISum := compXBSum_exactXSum hfin E EC R_dyn.init
  have hXSSum := compXBSum_exactXSum hfin E EC R_dyn.handle
  have hXFSum := compXBSum_exactXSum hfin E EC R_dyn.finish
  have hQLeft : QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.init ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.handle ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.finish :=
    ⟨queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.1,
     queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.2.1,
     queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.2.2⟩
  have hbPrim' : ∀ pq, bPrim pq ≤ SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm.le
  have hPA_out := shortAnsAt_to_fsSlotPadA (n := n_red) K.C K.encT K.hw0 (ansG_out := sessSlotAnsCap ℓ)
    hbPrim' (fun g₀ _ => by
      cases g₀
      · exact le_rfl
      · exact le_rfl)
  have hEC := slotOtccaEC_extOKCHaltOn K.C K.encT K.hw0 K.hWin.1 K.hWin.2 K.hLaw K.hPtEq
    (fits_fsPrimAnsCap K.hWin K.hℓ K.hWRAM) (fits_fsSlotAnsCap K.hWin K.hℓ K.hWRAM) E P_short
    (fun o x r h => hPA_out (.inl (.inl o)) x r rfl h)
    (fun g₀ x r h => hPA_out (.inl (.inr (.inr g₀))) x r rfl h)
  have hNEAll : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) :=
    shortAnsNonemptyAt_sum_default (SlotG Pt ℓ)
      (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkEq p).le.trans hkPt)
      slotG_sigma_split (fun gq => by
        rcases gq with _ | _
        all_goals
          change (BitCodec.encode (none : Option _)).length ≤ _
          rw [encode_option_none_len]
          exact sessSlotAnsCap_pos ℓ _)
  have hW1 : 64 ≤ w := K.hWin.1
  have hW2 : w ≤ 192 := K.hWin.2
  have castQ : ∀ {w₁ w₂ : I_pad.Tag → ℕ} {Γ t} {cm : Comp (atomicFsOps ℓ Pt K.C K.encT) I_pad Γ t} {k},
      (∀ g, w₁ g = w₂ g) → cm.queries w₁ (fun _ => 0) ≤ k → cm.queries w₂ (fun _ => 0) ≤ k :=
    fun {_ _ _ _ cm _} hw h => (queries_congr_wQ hw (fun _ => 0) cm).symm.trans_le h
  let qBI : PhaseQSpec :=
    { qPrim := 0
      qGame := 0
      bPrimWords := 512
      wPrimExtra := fsSlotActualXI q / 1536 }
  let qBS : PhaseQSpec :=
    { qPrim := 32
      qGame := 1
      bPrimWords := 512
      wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
  let qBF : PhaseQSpec :=
    { qPrim := 0
      qGame := 0
      bPrimWords := 512
      wPrimExtra := fsSlotActualXF / 1536 }
  obtain ⟨⟨hr, htStepK, htI, htS0, htF⟩, Inv, hPhAll⟩ :=
    dynFsSlot1_phases_closed (ℓ := ℓ) (w := w) (n := n_red) (q := q) (C_max := C_max) (B := B)
      (SlotG Pt ℓ) K.hWin K.hLaw (lawful_slotG_domain Pt ℓ K.hLaw) ⟨kPt, hkPt, hkEq⟩ K.C K.encT
      hI le_rfl hWH hBank A E qc R_dyn bPrim (sessSlotAnsCap ℓ) (sessSlotAnsCap ℓ)
      (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (SWPostStep ℓ Pt)
      hNEAll (fun _ h => h) (fun _ _ => le_rfl)
      (mul_1536_wtStageExtra_le_slotOtccaQC_XQ (n := n_red) K.C K.encT hW1 K.hw0 hbPrim')
      hQSmall hQLeft hcI hcS hcF sc hLI hLS hLF (Reach := Reach) (Q_ok := SWQOk ℓ n_red Pt)
      (slot_qOk_props K)
      (exactXSum A E EC R_dyn.init) hXISum hXI_le
      (exactXSum A E EC R_dyn.handle) hXSSum hXS_le
      (exactXSum A E EC R_dyn.finish) hXFSum hXF_le
      (compileComp_fsEMF97_okHTSum P_short hW1 (by omega) (by omega) _ _ hEC hXISum hROps.1 hQLeft.1)
      (compileComp_fsEMF97_okHTSum P_short hW1 (by omega) (by omega) _ _ hEC hXSSum hROps.2.1 hQLeft.2.1)
      (compileComp_fsEMF97_okHTSum P_short hW1 (by omega) (by omega) _ _ hEC hXFSum hROps.2.2 hQLeft.2.2)
      (slot_genCanonC_of K bPrim (fun _ _ h => h.2) hXISum hROps.1 hQLeft.1)
      (slot_genCanonC_of K bPrim (fun _ _ h => h.2) hXSSum hROps.2.1 hQLeft.2.1)
      (slot_genCanonC_of K bPrim (fun _ _ h => h.2) hXFSum hROps.2.2 hQLeft.2.2)
      (fun g x y h hsa => hPA_out g x y h.1 hsa) hRtime hInitReach hFitsI hFitsS hFitsF
      (fun xIn => compQFit_mono A (fun g _ hx => by
        rcases g with ((_ | _ | _) | _)
        all_goals exact hx) _ _ (hQOutI xIn))
      (fun xIn k t s hk ht hR => compQFit_mono A (fun g _ hx => by
        rcases g with ((_ | _ | _) | _)
        all_goals exact hx) _ _ (hQOutS xIn k t s hk ht hR))
      (fun xIn k s b hk hR => compQFit_mono A (fun g _ hx => by
        rcases g with ((_ | _ | _) | _)
        all_goals exact hx) _ _ (hQOutF xIn k s b hk hR))
      qBI qBS qBF
      ⟨rfl, Or.inl le_rfl,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqPI,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqGI⟩
      ⟨rfl, Or.inl le_rfl,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqPS,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqGS⟩
      ⟨rfl, Or.inl le_rfl,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqPF,
        castQ (by
          rintro ((_ | _ | _) | _)
          all_goals rfl) hqGF⟩
  exact sessAdv1Spec_of_phases_closed (SlotG Pt ℓ) (SlotG Pt ℓ) primImpl _
    (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim _ _ _
    qBI qBS qBF Inv
    (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
      (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
    (by
      funext _ bs
      rcases bs with _ | ⟨b, _⟩
      · rfl
      · cases b
        · rfl
        · rfl)
    (hr ▸ show 6 ≤ numRegs by decide) (hr ▸ show numRegs ≤ 256 by decide)
    hStat.1 hStat.2 htStepK htI htS0 htF
    (fsSlot_total_time_le_shared (Pt := Pt) K.hWin K.hℓ hcI hcS hcF)
    (by
      change 0 + fsQ q * 1 + 0 ≤ fsQ q
      omega)
    (by
      change 0 + fsQ q * 32 + 0 ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
      unfold ratchetFsAdapterBudgetN
      omega)
    (Nat.zero_le 4) (Nat.le_succ 1) (Nat.zero_le 4) le_rfl le_rfl le_rfl
    (fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) K.hℓ)
    (fun x =>
      let ⟨hPI, hPS, hPF⟩ := hPhAll x
      ⟨hPI, fun f s h g hp hl => hPS f s h g ⟨hp, hl⟩, hPF⟩)

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotSaltRed`**
(matching `SessionRedsPhaseSpecs.slotSaltRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotSaltRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotSaltRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  have _ := hnMin
  intro m hm
  let ctx : SWRunCtx ℓ w n_red qep q Pt := ⟨hWin, hLaw, hPtFixed, hℓ, hWRAM, C, encT⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w ctx.hw0) _
    (dynFsSlotSaltRed_fsPreSmall (Pt := Pt) C encT)
  refine dynFsSlotToSlot_sessAdv1Spec_of_bundle ctx primImpl _
    ((dynFsCompiledReds_static C encT w ctx.hw0 n_red qep q hWin hℓ hWRAM ctx.hPtLe).2.2.2.1 m hm)
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT ctx.hw0 (fsQ q) m) ?_
  by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
  · exact dynFsSlotSaltRed_active_bundle ctx hq32 hm_le
  · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
    have hEq : dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m =
        elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
          ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
      dsimp only [dynFsSlotSaltRed, dynFsSlotSaltRedExt]
      simp only [hcond, ↓reduceIte]
      rfl
    rw [hEq]
    exact dynFsSlotFallback_runtime_bundle ctx

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotWireRed`**
(matching `SessionRedsPhaseSpecs.slotWireRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotWireRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  have _ := hnMin
  intro m hm
  let ctx : SWRunCtx ℓ w n_red qep q Pt := ⟨hWin, hLaw, hPtFixed, hℓ, hWRAM, C, encT⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w ctx.hw0) _
    (dynFsSlotWireRed_fsPreSmall (Pt := Pt) C encT)
  refine dynFsSlotToSlot_sessAdv1Spec_of_bundle ctx primImpl _
    ((dynFsCompiledReds_static C encT w ctx.hw0 n_red qep q hWin hℓ hWRAM ctx.hPtLe).2.2.2.2.2.1 m hm)
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotWireRedR_ops (Pt := Pt) ℓ C encT ctx.hw0 (fsQ q) m) ?_
  by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
  · exact dynFsSlotWireRed_active_bundle ctx hq32 hm_le
  · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
    have hEq : dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m =
        elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
          ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
      dsimp only [dynFsSlotWireRed, dynFsSlotWireRedExt]
      simp only [hcond, ↓reduceIte]
      rfl
    rw [hEq]
    exact dynFsSlotFallback_runtime_bundle ctx

end MainSpecs

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW
