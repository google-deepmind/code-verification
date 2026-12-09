/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessCoin2Spec, sessAllPrimCap, sessPhaseTimePrg2, sessPubAnsCap, sessPubQPred, sessQueryMaxPub appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage -- proof-setup: allow-public-import s2TwoStage_CoinPhaseHyps appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec -- proof-setup: allow-public-import fsRatchetRTSer appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSim2Base -- proof-setup: allow-public-import RatchetSizeOK and RatchetTagMatch appear in exported theorem signatures
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import X25519Pt, realPEParams, and x25519EncT appear in ground witness signatures
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unconditional `#22` Slice `s2` Two-Stage Coin Phase Specs (`BankedSessionSpecsS2TwoStageCoinClose`)

**Not trusted.** Discharges `BankedSessionSpecsS2TwoStage.s2TwoStage_CoinPhaseHyps` unconditionally
for `(dynFsCompiledReds …).prgRedZero m` and `(dynFsCompiledReds …).prgRedAuth m`, exporting
`s2TwoStage_prgRedZero_closed` and `s2TwoStage_prgRedAuth_closed`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE challengeBody
  chainFromBody chainFromC challsContainsBody corruptReceiverDBody corruptReceiverResumeBody
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsWin hybChDoneC
  hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE prependNewSkippedBody prgGenE
  prgRedAuthProg prgRedZeroProg recAd recCt recIdx recMatchesE recMsg receiveBody
  removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers)
open CryptoGames.PRG.Costed (prgIface)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (FsPubG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt)
open ReductionDsl (B BV256 Comp Env Expr GameCodec Iface Ops Sig TwoStageCostedReduction Ty U64
  UniformSamplerTag Var atomicFsOps atomicSig bits coinOnlyBaseIface fig8PubAdOfV fig8PubAdV
  fsaeadRatchetCodec lctV slotAdT unifSamplers)
open SessionPrim (instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (exprCostBoundUB exprWkTop1_size
  hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybResumeC_cost_le lHeaderExpr_size prgSC
  prgSampMacro_cost_le saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsPrgRedAuthAtomic
  fsPrgRedZeroAtomic hybBaseTy prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound
  compilePureComp compilePureExpr compilePureTwoStageRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec exprWkTop1
  idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr sampleIdealComp
  sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftC
  liftC_cost_le_add liftE ovC ovE ovG qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW
  gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC
  tblPostOps_of_some)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (primCallWords)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodIn)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q
  primQWithin_restrictAnsAt_iff_wCost2 wCost_evalRAMPhase_wireIso)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessCoin2Spec
  sessAllPrimCap sessAllPrimCap_ge_1024 sessPhaseTimePrg2 sessPubAnsCap
  sessPubQPred sessPubQPred_encode_le sessQueryMaxPub shortAnsNonemptyAt_sessPrim_of_ge_1024)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage (s2TwoStage_CoinPhaseHyps
  s2TwoStage_coinQBufOK s2TwoStage_compileComp_fsEMF_canonSum s2TwoStage_fsCoinQC_canonOn
  s2TwoStage_prgRedAuth s2TwoStage_prgRedZero s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynExpr elimDynRed2 instDynComp instDynRed2 liftC_elimDynComp_queries_eq
  liftStaticC noLIdsC pureOpLiftFs ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsPrgRedAuthExt
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZeroExt
  dynFsPrgRedZeroExt_inst_fs dynFsPrgRedZeroR_ops fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt
  prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff
  compFitsW_renameM_iff cost_inlR gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (emb_qFree_pure liftE_of_qFree
  pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsPrimAnsCap nativeRC2)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC
  fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0_extR fsOpB fsPreOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5
  ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (fsRatchetQL fsRatchetQLOfQ
  fsRatchetQL_adm fsRatchetQL_layEnc singlePhaseCodecCode)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinBijR
  fsCoinPadIfaceR fsLiftCoin2R fsSampFn liftC_reSampC_cost)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  cBranches cDepth cDepth_compilePureComp_le_branches cDepth_inlR cDepth_liftC_le cDepth_reSampC
  cDepth_renameM compReq_asm_le_cDepth compXB_le_dynX_of_fsOpB eBranches eDepth eDepth_pos
  fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok
  fsRatchetRTSer_tS_ok fsTbl_postE_eDepth_le inOK_fsHB_of_le)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1
  HybReach2 HybReachP HybSlotOK HybStT challengeBody_compXBSum coinSampleIdeal_ok
  coinSampleIdeal_sum corruptReceiverResumeBody_ok corruptSenderBody_ok deliverBody_ok hybCompOK
  hybHandlePreC_ok hyb_reachOK2QYT injectBody_ok liftC_ite_hyb_ok liftC_ret_noOpE_hyb_ok
  liftE_noOpE_hyb_ok mkHybMacroBundle prgQueryM prgQueryOps prgSampL prgSampOps
  transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fs2LiftKit coinLiftKit liftC_noStbl_renameM
  pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR flatDesConst
  fsCoinPadA redQueriesIn2_liftRestRed2_isLeft)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (dynPrgRedAuth_genHTSum
  dynPrgRedZero_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchetCCC fsRatchetCCF
  fsRatchetCCI fsRatchetCCO fsRatchetCCP fsRatchetCCR)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageCoinClose
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (add_max_right_local
  cDepth_elimDynComp_le_two_mul_inst compXBSum_exactXSum comp_queries_one_le_cost
  cost_liftC_elimDynComp_noLIds_le exactXSum exactXSum_inlR_eq exactXSum_le_of_compXBSum
  exactXSum_liftC_elimDynComp_noLIds_le exactXSum_renameM_eq gsuppFiniteAll_unpad
  hybOpMacro_eDepth_le_local hybOpMacro_lift_le_local max_add_right_local noLIdsC_compilePureComp
  noLIdsC_liftStaticC noLIdsC_reSampC noLIdsE_hybOpMacroExt wCost_of_compXBSum_div
  wCost_wireEval_queries_tag wCost_zero_of_one_zero)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (compileRed2B_nativeRC2_eq_mk
  exprFitsW_anyUncompInTransitE exprOps_hybOpMacro_local flatDesConst_fsRatchetQL_le
  fs2Kit_compOps_liftC_hyb fs2Kit_cost_elimDyn_le fs2Kit_elimDynRed2_phase_eqs
  fs2Kit_elimDynRed2_wrappers fs2Kit_elimDyn_transfer fs2Kit_hyb_callPair_exactXSum_le
  fs2Kit_hyb_caseStep_exactXSum_eq fs2Kit_hyb_cr_hybCompOK fs2Kit_hyb_hOK_le
  fs2Kit_layoutOK_of_elimDyn2 fs2Kit_lift_twoStage_phases fs2Kit_queries_elimDyn_eq
  fsRatchetDelta_four_lt_bankSz fsRatchetQL_flat fsRatchetRTSer_bits_len_le_sessPubAnsCap
  fsRatchetRTSer_encode_sigma_eq hybHandlePreC_cDepth_cBranches_le hybResumeC_cDepth_cBranches_le
  ite_neg_local ite_pos_local mul_1024_wtExtra_le_fsCoinQC_XQ natLeavesFit_fsRatchetQLOfQ
  nativeRC2_compilePhase_and_fuel ovE_sampleIdeal_ret_le_2500 sessPubQPred_to_pubQIn ts2_hQok
  ts2_phase_cd ts2_phase_fin ts2_phase_init ts2_phase_post ts2_phase_pre ts2_phase_res
  twoStageRed_mk_eq_phases valFitsW_of_layEnc_flat wrap2_chDone wrap2_finish wrap2_handlePost
  wrap2_handlePre wrap2_init wrap2_resume)

/-! ## §1. Local Shorthands & Structural Depth / Cost Helpers -/

private abbrev C2I0 (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp (prgIface (HSig0 Pt ℓ))
    (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev C2I (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (C2I0 ℓ Pt C encT).withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev C2ExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
    (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool

private abbrev C2RIn (ℓ : ℕ) (Pt : Type) := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)

private abbrev C2LiftAtom {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) :=
  Comp.inlR _ (padRestC ℓ Pt fsCov)
    (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
      (reSampC (fsSampFn ℓ Pt w hw0) c))

private abbrev C2RL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R_ext : C2ExtRed ℓ Pt C encT) :=
  fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))

private abbrev C2E (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev C2EC (ℓ w n_red : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode

private abbrev C2TrQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
private abbrev C2ChQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
private abbrev C2DlQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
private abbrev C2R4 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum C2DlQ C2DlQ
private abbrev C2R3 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit C2R4
private abbrev C2R2 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit C2R3
private abbrev C2R1 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum C2ChQ C2R2
private abbrev C2PreOut {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))

private def coinXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * sessQueryMaxPub ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private theorem ite_pos_c {α : Sort _} {P : Prop} [Decidable P] (hp : P) {a b : α} :
    (if P then a else b) = a := ite_pos_local hp a b

private theorem ite_neg_c {α : Sort _} {P : Prop} [Decidable P] (hnp : ¬ P) {a b : α} :
    (if P then a else b) = b := ite_neg_local hnp a b

private theorem wCost_wireEval_queries_one {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval c ρ)
      (c.queries (fun _ => 1) (fun _ => 0)) :=
  wCost_wireEval_queries_tag A (fun _ => 1) c ρ

private theorem prgSampMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with (e | ⟨⟨⟩⟩) | (_ | _ | b)
  · exact nomatch e
  · dsimp only [prgZeroMacroBundle, sampleIdealComp, sampleU64Comp, signalEncodeSerOnlyExpr,
      exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
      opPure, opPtEncPk, opSym, cDepth, eDepth]; decide
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide
  · cases b <;> (dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide)

private theorem static_prgRed_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR m : ℕ) :
    let Rz := fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qR m
    let Ra := fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR m
    cDepth Rz.init ≤ 320 ∧ cDepth Rz.handlePre ≤ 320 ∧ cDepth Rz.chDone ≤ 320 ∧
    cDepth Rz.resume ≤ 320 ∧ cDepth Rz.handlePost ≤ 320 ∧ cDepth Rz.finish ≤ 320 ∧
    cDepth Ra.finish ≤ 320 := by
  intro Rz Ra
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t), cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf)
      (prgSampMacro_cDepth_le_local C encT idOf) (fun g => nomatch g)
  let I₀' := Iface.withSamp (prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let la := isLookaheadHop m
  let sampId : ∀ {Δ}, Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        Δ (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun ia => Comp.sample
      (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' (Pt := Pt) C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' (Pt := Pt) C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia
  have hPreDB := hybHandlePreC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la sampId none none
    (dE := 25) (bE := 1) (dD := 25) (bD := 1) le_rfl le_rfl
    (fun {Δ} => by
      change cDepth (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 sampId none (Γ := Δ)) ≤ 25 ∧
        cBranches (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 sampId none (Γ := Δ)) ≤ 1
      dsimp only [encIdxBody, sampId, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE,
        callE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
      exact ⟨by omega, by omega⟩)
    (fun {Δ} => by
      dsimp only [decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE, callE,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
      exact ⟨by omega, by omega⟩)
  have hResDB := hybResumeC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR la
  dsimp only [Rz, Ra, fsPrgRedZeroAtomic, fsPrgRedAuthAtomic, compilePureTwoStageRed]
  refine ⟨(hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_,
    (hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_⟩
  · dsimp only [prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedZeroProg]; exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hPreDB.1) (Nat.mul_le_mul_left 35 hPreDB.2)).trans (by omega)
  · dsimp only [prgRedZeroProg, hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedZeroProg]; exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hResDB.1) (Nat.mul_le_mul_left 35 hResDB.2)).trans (by omega)
  · dsimp only [prgRedZeroProg, hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedZeroProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedAuthProg, hybFinishAuthC, cDepth, eDepth, cBranches, eBranches]; omega

private def ExtCoin2Structural {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (R_ext : C2ExtRed ℓ Pt C encT) : Prop :=
  let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
  (noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧
   noLIdsC R_ext.chDone = true ∧ noLIdsC R_ext.resume = true ∧
   noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true) ∧
  (cDepth R0.init ≤ 320 ∧ cDepth R0.handlePre ≤ 320 ∧
   cDepth R0.chDone ≤ 320 ∧ cDepth R0.resume ≤ 320 ∧
   cDepth R0.handlePost ≤ 320 ∧ cDepth R0.finish ≤ 320)

private theorem extCoin2Structural_prgRed {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR m : ℕ) (isAuth : Bool) :
    ExtCoin2Structural (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (fun _ => noLIdsC_liftStaticC _) (fun g => nomatch g)
  have hSt := static_prgRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR m
  by_cases hG : ℓ < 10 ^ 6 ∧ m ≤ 2 * (qR + maxForwardJumps + 1)
  · cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold ExtCoin2Structural
      rw [dynFsPrgRedZeroExt_inst_fs]
      have h1 : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m = fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT qR m := ite_pos_c hG
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).prgRedZero m =
          fsPrgRedZeroAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m := ite_pos_c hG
      rw [h1, h2]
      dsimp only [fsPrgRedZeroAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
        ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩⟩
    · simp only [↓reduceIte]; unfold ExtCoin2Structural
      rw [dynFsPrgRedAuthExt_inst_fs]
      have h1 : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m = fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT qR m := ite_pos_c hG
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).prgRedAuth m =
          fsPrgRedAuthAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m := ite_pos_c hG
      rw [h1, h2]
      dsimp only [fsPrgRedAuthAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
        ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩⟩
  · cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold ExtCoin2Structural
      rw [dynFsPrgRedZeroExt_inst_fs]
      have h1 : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_c hG
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).prgRedZero m =
          dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_c hG
      rw [h1, h2]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide
    · simp only [↓reduceIte]; unfold ExtCoin2Structural
      rw [dynFsPrgRedAuthExt_inst_fs]
      have h1 : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_c hG
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).prgRedAuth m =
          dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_c hG
      rw [h1, h2]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide

private theorem layoutOK_of_extCoin2Structural {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (R_ext : C2ExtRed ℓ Pt C encT) (hStr : ExtCoin2Structural R_ext) :
    let E := C2E ℓ w Pt C encT
    let EC := C2EC ℓ w n_red Pt C encT hw0
    let RL := C2RL C encT hw0 R_ext
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) := by
  have hExtR : ExtR 7 (C2E ℓ w Pt C encT) := by
    dsimp only [C2E]; rw [fsEMF_eq_fsEMF0 C encT]; exact fsEMF0_extR ℓ Pt C encT w hw64
  have hqcR : ∀ g, (fsCoinQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | g₀) | _)
    · exact show 1 ≤ 5 by decide
    · exact nomatch hs
    · exact nomatch g₀
    · exact show 1 ≤ 5 by decide
  exact fs2Kit_layoutOK_of_elimDyn2 (coinLiftKit ℓ Pt C encT w hw0 n_red) (C2E ℓ w Pt C encT)
    (compReq_asm_le_cDepth _ hExtR (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n_red)
      (fun _ => show 1 ≤ 5 by decide) hqcR) R_ext hStr.1
    ⟨hStr.2.1.trans (by decide), hStr.2.2.1.trans (by decide), hStr.2.2.2.1.trans (by decide),
      hStr.2.2.2.2.1.trans (by decide), hStr.2.2.2.2.2.1.trans (by decide), hStr.2.2.2.2.2.2.trans (by decide)⟩

/-! ## §2. Tight `handlePre` `exactXSum` Bound & Static Costs / Lift Lemmas -/

private theorem coinShortAns_to_fsCoinPadA {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ (g : I_coin.Tag) (x : (I_coin.dom g).denote) (y : (I_coin.cod g).denote),
      g.isLeft = true → ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ) ⟨g, x⟩ y →
      fsCoinPadA ℓ Pt C encT w hw0 n_red g x y := by
  intro _ _ I_coin e g x y hU hS
  let B := fsCoinBijR ℓ Pt C encT w hw0
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp; unfold ShortAnsAt at hS
      change (BitCodec.encode (B.toQ (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) x) ++
        (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
        (BitCodec.encode (B.toQ (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) x)).length + bPrim ⟨.ptEnc, x⟩ at hS
      rw [List.length_append] at hS
      exact (show _ ≤ bPrim ⟨.ptEnc, x⟩ by omega).trans (hbCap .ptEnc x rfl)
    · let gTag : I_coin.Tag := .inl (.inl ⟨.inr (.inr symOp), ho⟩)
      unfold ShortAnsAt at hS
      have hsp : BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_coin.Tag, (I_coin.dom g).denote), (wireSpec I_coin).Range q) =
          BitCodec.encode (B.toQ gTag x) ++ (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
        cases symOp <;> rfl
      have hBeq : e.toQ ⟨gTag, x⟩ = ⟨.sym symOp, (B.toQ gTag x).2⟩ := by cases symOp <;> rfl
      rw [hsp, show BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_coin).Domain) = BitCodec.encode (B.toQ gTag x) from rfl,
        List.length_append] at hS
      dsimp only [Function.comp_apply] at hS; rw [hBeq] at hS
      exact (show _ ≤ bPrim ⟨.sym symOp, (B.toQ gTag x).2⟩ by omega).trans (hbCap (.sym symOp) (B.toQ gTag x).2 rfl)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

private theorem compOps_liftC_hyb_local {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)} (c : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) Γ t) :
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (K.liftC (compilePureComp MB c)) :=
  fs2Kit_compOps_liftC_hyb idOf (coinLiftKit ℓ Pt C encT w hw0 n_red)
    (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    (prgSampOps (n := n_red) hw0) (prgQueryOps (n := n_red) hw0) c

section Coin2HandlePreX

variable {ℓ w n_red qep q m : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)

omit [Inhabited Pt] in
private theorem coin2_hOK_le
    {Δ u P Q B} (c : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) Δ u)
    (hok : hybCompOK (idsOf idA idB) (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
      (prgSampL (n := n_red) (pos_of_ramWordWindow hWin)) (prgQueryM (n := n_red) (pos_of_ramWordWindow hWin)) P c Q B)
    (ρ) (hP : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB c)) ρ ≤ B :=
  fs2Kit_hyb_hOK_le (idsOf idA idB) hWin (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    (prgSampL (n := n_red) _) (prgQueryM (n := n_red) _) (prgSampOps (n := n_red) _) (prgQueryOps (n := n_red) _) c hok ρ hP hρ

omit [Inhabited Pt] in
private theorem coin2_callPair_exactXSum_le
    {Δ u v} (arg : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ u)
    (body : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (u :: Δ) v)
    (retE : Expr (HOps0 C ℓ encT (idsOf idA idB)) (v :: Δ) C2PreOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let E := C2E ℓ w Pt C encT
    qFree K.tbl (compilePureExpr MB arg) = true → (∀ ρ, exprExtra E (compilePureExpr MB arg) ρ = 0) →
    qFree K.tbl (compilePureExpr MB retE) = true → (∀ ρ, exprExtra E (compilePureExpr MB retE) ρ = 0) →
    ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_arm : ℕ},
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB body)) (.cons ((compilePureExpr MB arg).eval ρ) ρ) ≤ B_arm →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.bind (callC arg body) (.ret retE)))) ρ ≤ B_arm :=
  fs2Kit_hyb_callPair_exactXSum_le (idsOf idA idB) (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    (C2E ℓ w Pt C encT) (prgSampL (n := n_red) _) (prgQueryM (n := n_red) _) arg body retE

omit [Inhabited Pt] in
private theorem coin2_caseStep_exactXSum_eq
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
      Sum.elim (fun x => exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB l)) (.cons x ρ))
        (fun y => exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB r)) (.cons y ρ))
        (ρ.get (mapPureVar _ v)) :=
  fs2Kit_hyb_caseStep_exactXSum_eq (idsOf idA idB) (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    (C2E ℓ w Pt C encT) (prgSampL (n := n_red) _) (prgQueryM (n := n_red) _) v l r ρ

omit [Inhabited Pt] in
private theorem coin2_caseStep_inl_exactXSum_eq
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inl x) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
      exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB l)) (.cons x ρ) :=
  (coin2_caseStep_exactXSum_eq (n_red := n_red) hWin C encT idA idB v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inl _ _ x))

omit [Inhabited Pt] in
private theorem coin2_caseStep_inr_exactXSum_eq
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (C2I ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {y : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inr y) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
      exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB r)) (.cons y ρ) :=
  (coin2_caseStep_exactXSum_eq (n_red := n_red) hWin C encT idA idB v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inr _ _ y))

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm0_exactXSum_le
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (k : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (m_pt : CryptoGames.CBC.Plain ℓ) (s : (HybStT ℓ Pt).denote)
    (ht : PubQIn Pt ℓ w n_red (.inl (.inl (.inl (.inl (.inl (a, m_pt)))))))
    (hk : k < fsQ q) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (a, m_pt))))))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (a, m_pt))))))) :=
    valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  obtain ⟨Xtr, hTrSum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (prgSampOps hw0) (prgQueryOps hw0) maxForwardJumps (fsQ q) (m / 2) 0 le_rfl hqR32 hm60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT) (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none (fun ia hno P hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia) (fun _ h => by cases h) (Γ := [C2TrQ, stTy, ratchetQ])
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [C2TrQ, stTy, ratchetQ]) :=
    .cons (fig8PubAdV a, m_pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (a, m_pt))))))) .nil))
  let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod C2TrQ stTy, C2TrQ, stTy, ratchetQ]) := .cons ((fig8PubAdV a, m_pt), s) ρ0
  have h1 := (exactXSum_le_of_compXBSum hTrSum ρ1).trans
    (hTrLe ρ1 ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hs.1, hq0_fit, trivial⟩)
  exact (coin2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v1) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm1_exactXSum_le
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (k : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (m0 m1 : CryptoGames.CBC.Plain ℓ) (s : (HybStT ℓ Pt).denote)
    (ht : PubQIn Pt ℓ w n_red (.inl (.inl (.inl (.inl (.inr (a, m0, m1)))))))
    (hk : k < fsQ q) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (a, m0, m1))))))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (a, m0, m1))))))) :=
    valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  obtain ⟨Xch, hChSum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (prgSampOps hw0) (prgQueryOps hw0) maxForwardJumps (fsQ q) (m / 2) 0 le_rfl hqR32 hm60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT) (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none (fun ia hno P hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia) (fun _ h => by cases h) (Γ := [C2ChQ, C2R1, stTy, ratchetQ])
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [C2ChQ, C2R1, stTy, ratchetQ]) :=
    .cons (fig8PubAdV a, (m0, m1)) (.cons (.inl (fig8PubAdV a, (m0, m1))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (a, m0, m1))))))) .nil)))
  let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod C2ChQ stTy, C2ChQ, C2R1, stTy, ratchetQ]) := .cons ((fig8PubAdV a, (m0, m1)), s) ρ0
  have h1 := (exactXSum_le_of_compXBSum hChSum ρ1).trans
    (hChLe ρ1 ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩)
  exact (coin2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v2) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm2_exactXSum_le
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (k : ℕ) (s : (HybStT ℓ Pt).denote)
    (hk : k < fsQ q) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inr ()))))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  have hCsOK := corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (isLookaheadHop m) hu hqR32 (Γ := [.unit, C2R2, C2R1, stTy, ratchetQ])
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, C2R2, C2R1, stTy, ratchetQ]) :=
    .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inr ()))))) .nil))))
  have h1 := coin2_hOK_le (n_red := n_red) hWin C encT idA idB _ hCsOK (.cons s ρ0)
    ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩
  exact (coin2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB .v3 _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm3_exactXSum_le
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (k : ℕ) (s : (HybStT ℓ Pt).denote)
    (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inr ())))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, C2R3, C2R2, C2R1, stTy, ratchetQ]) :=
    .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons (.inr (.inr (.inl ()))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inr ())))) .nil)))))
  exact (coin2_hOK_le (n_red := n_red) hWin C encT idA idB _
    (fs2Kit_hyb_cr_hybCompOK idOf hWin K sampL queryM hq32) ρ0 trivial ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm4_exactXSum_le
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (k : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) (s : (HybStT ℓ Pt).denote)
    (ht : PubQIn Pt ℓ w n_red (.inl (.inr (a, c))))
    (hk : k < fsQ q) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inr (a, c)))) :=
    valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  have hDlOK := deliverBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hPtF hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (m / 2) 0 (isLookaheadHop m)
    le_rfl hu hqR32 hm60 (by decide) none (fun _ h => by cases h) (Γ := [C2DlQ, C2R4, C2R3, C2R2, C2R1, stTy, ratchetQ])
  have hq := pubQIn_deliver ht
  let vDl := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [C2DlQ, C2R4, C2R3, C2R2, C2R1, stTy, ratchetQ]) :=
    .cons vDl (.cons (.inl vDl) (.cons (.inr (.inl vDl)) (.cons (.inr (.inr (.inl vDl))) (.cons (.inr (.inr (.inr (.inl vDl)))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil))))))
  have h1 := coin2_hOK_le (n_red := n_red) hWin C encT idA idB _ hDlOK (.cons (vDl, s) ρ0)
    ⟨hq.1, by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; have := hq.2.2.1; omega,
      by change 9 * (lctV c).2.1.1.length + 1 ≤ _; have := hq.2.2.1; omega, hs.2.1, hs.2.2⟩
    ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩
  exact (coin2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v5) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
private theorem coin2_handlePre_arm5_exactXSum_le
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (k : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) (s : (HybStT ℓ Pt).denote)
    (ht : PubQIn Pt ℓ w n_red (.inr (a, c)))
    (hk : k < fsQ q) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inr (a, c))) .nil)) ≤
      coinXP_tight ℓ n_red q := by
  intro hw0 idOf K MB P0
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ ((fsaeadRatchetCodec ℓ Pt).qenc (.inr (a, c))) :=
    valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  refine (coin2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
  have hIjOK := injectBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hPtF hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (m / 2) 0 (isLookaheadHop m)
    le_rfl hu hqR32 hm60 (by decide) none (fun _ h => by cases h) (Γ := [C2DlQ, C2R4, C2R3, C2R2, C2R1, stTy, ratchetQ])
  have hq := pubQIn_inject ht
  let vIj := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
  let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [C2DlQ, C2R4, C2R3, C2R2, C2R1, stTy, ratchetQ]) :=
    .cons vIj (.cons (.inr vIj) (.cons (.inr (.inr vIj)) (.cons (.inr (.inr (.inr vIj))) (.cons (.inr (.inr (.inr (.inr vIj)))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inr (a, c))) .nil))))))
  have h1 := coin2_hOK_le (n_red := n_red) hWin C encT idA idB _ hIjOK (.cons (vIj, s) ρ0)
    ⟨hq.1, by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; have := hq.2.2.1; omega,
      by change 9 * (lctV c).2.1.1.length + 1 ≤ _; have := hq.2.2.1; omega, hs.2.1, hs.2.2⟩
    ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩
  exact (coin2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v5) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
    (by clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega)

omit [Inhabited Pt] in
/-- Static `exactXSum ≤ coinXP_tight ℓ n_red q` on `RL_st.handlePre` across all 6 `FsPubG` arms. -/
private theorem coin2_static_handlePre_exactXSum_le
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    ∀ k t s, PubQIn Pt ℓ w n_red t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A (C2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB P0.handlePre))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ coinXP_tight ℓ n_red q := by
  intro _ _ _ _ _ k t s ht hk hs
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · exact coin2_handlePre_arm0_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW hm k a m_pt s ht hk hs
  · exact coin2_handlePre_arm1_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW hm k a m0 m1 s ht hk hs
  · exact coin2_handlePre_arm2_exactXSum_le hWin C encT idA idB hℓ hq32 hW k s hk hs
  · exact coin2_handlePre_arm3_exactXSum_le hWin C encT idA idB hℓ hq32 k s hs
  · exact coin2_handlePre_arm4_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW hm k a c s ht hk hs
  · exact coin2_handlePre_arm5_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW hm k a c s ht hk hs

end Coin2HandlePreX

private theorem prgSampMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl (coinOnlyBaseIface ℓ Pt)) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl (coinOnlyBaseIface ℓ Pt))
    ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch e
  · have hov : ovC (fsTblCoin ℓ Pt C encT) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inl (.inr ()))) ≤ 2500 := by
      dsimp only [prgZeroMacroBundle, fsTblCoin, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact ovE_sampleIdeal_ret_le_2500 C encT (primEmbR (sessPrimSpec ℓ Pt))
    have hl' := hl.trans (Nat.add_le_add_left hov _); dsimp only [prgSC] at hc ⊢; omega
  all_goals (change _ ≤ _ + 0 at hl; omega)

private theorem coin2_static_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RLz := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    let RLa := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    (RLz.init.cost ≤ 5 * (500 + fsQ q) ∧ RLz.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLz.chDone.cost ≤ 50 ∧ RLz.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLz.handlePost.cost ≤ 100 ∧ RLz.finish.cost ≤ 500) ∧
    (RLa.init.cost ≤ 5 * (500 + fsQ q) ∧ RLa.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLa.chDone.cost ≤ 50 ∧ RLa.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLa.handlePost.cost ≤ 100 ∧ RLa.finish.cost ≤ 500) := by
  intro RLz RLa
  have hm2 : m / 2 ≤ fsQ q + 25002 := by have : maxForwardJumps = 25000 := rfl; omega
  have hpowJ : ∀ k : ℕ, k + 25002 < 2 ^ (k + 15) := fun k => by
    induction k with
    | zero => decide
    | succ k ih => rw [show k + 1 + 15 = (k + 15) + 1 by omega, Nat.pow_succ]; omega
  have hbJ : bits (m / 2) ≤ fsQ q + 15 := by
    rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
    · rw [h0]; change 1 ≤ _; omega
    · have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hm2 (hpowJ (fsQ q))); change Nat.log 2 (m / 2) + 1 ≤ _; omega
  let I₀' := Iface.withSamp (prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0) hm2 (Nat.zero_le _) (isLookaheadHop m)
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT) (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none (fun ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega) trivial trivial
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := prgSC) (qC := Empty.elim) (by dsimp [prgSC]; omega) (fsQ q) (isLookaheadHop m)
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIface ℓ Pt))
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤ 5 * compCostBound hybOpCU prgSC Empty.elim c :=
    fun c hc => liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (primEmbR (sessPrimSpec ℓ Pt)) hℓ) (prgSampMacro_lift_le_local C encT idOf hℓ) (fun e => nomatch e) hc
  have hRsEq : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      (Comp.inlR _ (padRestC ℓ Pt fsCov) (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) c))).cost =
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) c).cost :=
    fun c => (cost_inlR _ _ _).trans (liftC_reSampC_cost (fsSampFn ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) c)
  have hcI : RLz.init.cost ≤ 5 * (500 + fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 (by
      dsimp only [prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, compCostBound, exprCostBound, prgSC]
      have hb0 : bits 0 = 1 := rfl; simp only [hb0]; omega))
  have hcP : RLz.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)
  have hcC : RLz.chDone.cost ≤ 50 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [prgRedZeroProg, hybChDoneC, compCostBound, exprCostBound]; omega)
  have hcR : RLz.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)
  have hcO : RLz.handlePost.cost ≤ 100 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [prgRedZeroProg, hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega)
  have hcFz : RLz.finish.cost ≤ 500 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [prgRedZeroProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1, compCostBound, exprCostBound]; omega)
  have hcFa : RLa.finish.cost ≤ 500 := by
    dsimp only [RLa, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedAuthAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [prgRedAuthProg, hybFinishAuthC, compCostBound, exprCostBound]; omega)
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFz⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

private theorem coin2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [.prod (.base FSort.ss) (.base FSort.rs)] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [stTy, ratchetQ] C2PreOut)
    (pCD : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf) (C2I ℓ Pt C encT) [stTy, .bool, .unit] .bool) :
    let K := coinLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _ (prgSampL (n := n) hw) (prgQueryM (n := n) hw)
    let RL := fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw)
      (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .prod (.base FSort.ss) (.base FSort.rs))
        (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        { σ := stTy, π := .unit, init := pInit, handlePre := pPre, chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧ RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧ RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧ RL.finish = K.liftC (compilePureComp MB pFin) :=
  fs2Kit_lift_twoStage_phases idOf (coinLiftKit ℓ Pt C encT w hw n)
    (prgSampL (n := n) hw) (prgQueryM (n := n) hw)
    (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
    (fun s => by
      rcases s with (e | ⟨⟩) | (_ | _ | ⟨_ | _⟩)
      · exact nomatch e
      all_goals rfl)
    (fun g => nomatch g) pInit pPre pCD pRes pPost pFin

private theorem coin2_core_dyn_costs_and_zeroQ {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) (isAuth : Bool)
    (R_ext : C2ExtRed ℓ Pt C encT) (hStr : ExtCoin2Structural R_ext)
    (hR_ext_dyn : R_ext = if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) :
    let RL := C2RL C encT hw0 R_ext
    (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
     RL.chDone.cost ≤ 100 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550) ∧
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) := by
  intro RL
  let K := coinLiftKit ℓ Pt C encT w hw0 n_red
  have hWrapAll := fs2Kit_elimDynRed2_wrappers K R_ext
  have hCostPh := fun {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t) (hno : noLIdsC c = true) =>
    fs2Kit_cost_elimDyn_le K defaultIdKey defaultIdKey ren c hno
  have hPh0 := fun {Γ' Δ' t'} (ren : ∀ ⦃v⦄, Var (Γ' ++ [IdsT ℓ Pt]) v → Var Δ' v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ' t') =>
    fs2Kit_queries_elimDyn_eq K defaultIdKey defaultIdKey (fun _ => 1) ren c
  have hStCosts0 := coin2_static_phase_costs (Pt := Pt) C encT (idsOf defaultIdKey defaultIdKey) hw0 hℓ hm_le
  have hZRet : ∀ {Γ' t'} (e0 : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), qFree K.tbl e0 = true →
      (K.liftC (.ret e0)).queries (fun _ => 1) (fun _ => 0) = 0 := fun e0 hq => by
    dsimp only [Fs2LiftKit.liftC, reSampC, liftC]; rw [liftE_of_qFree _ _ _ _ _ hq]; rfl
  have finish_core : ∀ (R_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool),
      instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext = R_st →
      (let RL_s := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R_st)
       RL_s.init.cost ≤ 5 * (500 + fsQ q) ∧ RL_s.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
       RL_s.chDone.cost ≤ 50 ∧ RL_s.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
       RL_s.handlePost.cost ≤ 100 ∧ RL_s.finish.cost ≤ 500) →
      ((K.liftC R_st.init).queries (fun _ => 1) (fun _ => 0) = 0 ∧
       (K.liftC R_st.chDone).queries (fun _ => 1) (fun _ => 0) = 0 ∧
       (K.liftC R_st.handlePost).queries (fun _ => 1) (fun _ => 0) = 0 ∧
       (K.liftC R_st.finish).queries (fun _ => 1) (fun _ => 0) = 0) →
      (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
       RL.chDone.cost ≤ 100 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
       RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550) ∧
      (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) := fun R_st hInst hStC hStZ =>
    ⟨⟨hWrapAll.1.1.trans (Nat.add_le_add_right ((hCostPh _ R_ext.init hStr.1.1).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).init.cost) hInst).trans_le hStC.1)) 50),
      hWrapAll.1.2.1.trans (Nat.add_le_add_right ((hCostPh _ R_ext.handlePre hStr.1.2.1).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).handlePre.cost) hInst).trans_le hStC.2.1)) 50),
      hWrapAll.1.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ R_ext.chDone hStr.1.2.2.1).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).chDone.cost) hInst).trans_le hStC.2.2.1)) 50),
      hWrapAll.1.2.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ R_ext.resume hStr.1.2.2.2.1).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).resume.cost) hInst).trans_le hStC.2.2.2.1)) 50),
      hWrapAll.1.2.2.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ R_ext.handlePost hStr.1.2.2.2.2.1).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).handlePost.cost) hInst).trans_le hStC.2.2.2.2.1)) 50),
      hWrapAll.1.2.2.2.2.2.trans (Nat.add_le_add_right ((hCostPh _ R_ext.finish hStr.1.2.2.2.2.2).trans ((congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)).finish.cost) hInst).trans_le hStC.2.2.2.2.2)) 50)⟩,
     ⟨(hWrapAll.2 (fun _ => 1)).1.trans ((hPh0 _ R_ext.init).trans ((congrArg (fun R => (K.liftC R.init).queries (fun _ => 1) (fun _ => 0)) hInst).trans hStZ.1)),
      (hWrapAll.2 (fun _ => 1)).2.2.1.trans ((hPh0 _ R_ext.chDone).trans ((congrArg (fun R => (K.liftC R.chDone).queries (fun _ => 1) (fun _ => 0)) hInst).trans hStZ.2.1)),
      (hWrapAll.2 (fun _ => 1)).2.2.2.2.1.trans ((hPh0 _ R_ext.handlePost).trans ((congrArg (fun R => (K.liftC R.handlePost).queries (fun _ => 1) (fun _ => 0)) hInst).trans hStZ.2.2.1)),
      (hWrapAll.2 (fun _ => 1)).2.2.2.2.2.trans ((hPh0 _ R_ext.finish).trans ((congrArg (fun R => (K.liftC R.finish).queries (fun _ => 1) (fun _ => 0)) hInst).trans hStZ.2.2.2))⟩⟩
  have hZInit : (K.liftC (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) m).init).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [Fs2LiftKit.liftC, fsPrgRedZeroAtomic, compilePureTwoStageRed, prgRedZeroProg, initHSE, mkHS,
      compilePureComp, prgZeroMacroBundle, reSampC, liftC, noStbl, guardQ, qFree, ↓reduceIte, Comp.inlR, Comp.queries]; rfl
  cases isAuth
  · exact finish_core _ ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey) hR_ext_dyn).trans
      ((dynFsPrgRedZeroExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey (fsQ q) m).trans (ite_pos_c ⟨hℓ, hm_le⟩)))
      hStCosts0.1 ⟨hZInit, hZRet _ rfl, hZRet _ rfl, by
        dsimp only [fsPrgRedZeroAtomic, compilePureTwoStageRed, prgRedZeroProg, hybFinishC]
        cases isLookaheadHop m <;> exact hZRet _ rfl⟩
  · exact finish_core _ ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey) hR_ext_dyn).trans
      ((dynFsPrgRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey (fsQ q) m).trans (ite_pos_c ⟨hℓ, hm_le⟩)))
      hStCosts0.2 ⟨hZInit, hZRet _ rfl, hZRet _ rfl, hZRet _ rfl⟩

/-! ## §3. Unified 6-Phase `s2TwoStage_CoinPhaseHyps` Engine (Shared by `dummy` & `core`) -/

private def coinCompiledAt (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R_ext : C2ExtRed ℓ Pt C encT) :
    MainSecurity.TwoStageRAMTransducer :=
  let E := C2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
  let rIn := C2RIn ℓ Pt; let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
  let RL := C2RL C encT hw0 R_ext; let xM := fsOtherXMax ℓ n_red q
  compileRed2B 35 w E EC RL
    (nativeRC2 E EC RL (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
      (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
      (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM)

private theorem coin2_val_rIn {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (hx_len : (BitCodec.encode ((idA, idB), rc)).length ≤ 4096) :
    let rIn := C2RIn ℓ Pt
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧ ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc ∧
    ValFitsW w (aEnc ℓ Pt) rIn ((idA, idB), rc) ∧
    BitCodec.encode ((idA, idB), rc) = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), rc) ∧
    66 * (BitCodec.encode ((idA, idB), rc)).length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4 ∧
    InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), rc)) := by
  intro rIn
  have hw192 := hWin.2
  have hrc_fit : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc := ⟨valFitsW_bv256 hWin rc.1, valFitsW_bv256 hWin rc.2⟩
  have hlay_x : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), rc) = BitCodec.encode ((idA, idB), rc) :=
    (sLayPt_layEnc_eq_sLay rIn (adm_noTbl rIn rfl) _).trans (sLay_layEnc rIn (adm_noTbl rIn rfl) _)
  have hin_x := inOK_fsHB_of_le hWin hℓ hW (hx_len.trans (by dsimp only [sessQueryMaxPub, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega))
  have hlen_split : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤ 4096 := by
    change ((BitCodec.encode idA ++ BitCodec.encode idB) ++ (BitCodec.encode rc.1 ++ BitCodec.encode rc.2)).length ≤ 4096 at hx_len
    rw [List.length_append, List.length_append] at hx_len; omega
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    ⟨fits_of_lt_2pow64 hWin (by change (BitCodec.encode idA).length < 2 ^ 64; omega),
     fits_of_lt_2pow64 hWin (by change (BitCodec.encode idB).length < 2 ^ 64; omega)⟩
  have hdc_x : flatDesConst rIn ≤ 1024 := Nat.le_of_ble_eq_true rfl
  exact ⟨hvIds, hrc_fit, ⟨hvIds, hrc_fit⟩, hlay_x.symm, by omega, hin_x⟩

private theorem coin2_mkQBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ t) (ρ : Env Γ)
      (mapOut : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (qs : CoinPhaseQSpec),
      qs.bPrimWords = 512 → QueriesIn (fun (g : I_coin.Tag) => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mapOut Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (wireEval cm ρ) qs.wPrimExtra →
      CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p fuel qs snap bs := by
  intro _ _ I_coin A e _ _ _ p fuel snap bs cm ρ mapOut Rel qs hbw hU hOKG hW1 hWEx
  let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  unfold CoinPhaseQBound; rw [hbw]
  change Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ.PrimQWithin w bPrim 512 _ _ _
  rw [primQWithin_restrictAnsAt_iff_wCost2]
  have hQfit := compQFit_of_queriesIn (A := A) I_coin cm ρ hU
  exact ⟨wCost_evalRAMPhase_wireIso e bPrim (fun _ => 1) w p fuel snap bs (fun _ => 1) (fun _ _ => le_rfl) qs.qPrim
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mapOut Rel hOKG P_short hPA_left hQfit (fun _ => 1) qs.qPrim hW1),
    wCost_evalRAMPhase_wireIso e bPrim (fun pq => primCallWords w bPrim pq - 512) w p fuel snap bs
      (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (fun _ _ => le_rfl) qs.wPrimExtra
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mapOut Rel hOKG P_short hPA_left hQfit _ qs.wPrimExtra hWEx)⟩

private theorem coin2_wireTrue {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ' t') (ρ : Env Γ') :
    WireQDom (fsCoinPadIfaceR ℓ Pt C encT w hw0) (fsCoinPadA ℓ Pt C encT w hw0 n_red) (fun _ _ => True) (wireEval cm ρ) :=
  wireQDom_of_compQFit _ cm ρ (compQFit_of_queriesIn _ cm ρ (Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true cm))

private theorem coin2_genHT_and_ops {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (isAuth : Bool) (R_ext : C2ExtRed ℓ Pt C encT)
    (hR_ext_dyn : R_ext = if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red; let E := C2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
    let RL := C2RL C encT hw0 R_ext; let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL ∧
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL ∧
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2 (fun g : I_coin.Tag => g.isLeft = true) RL := by
  intro hw0 _ _ I_coin e A E EC RL P_short
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_prim : ∀ o x' y', P_short ⟨.inl (.inl o), x'⟩ y' → A (.inl (.inl o)) x' y' :=
    fun o x' y' hp => coinShortAns_to_fsCoinPadA C encT hw0 hbCap (.inl (.inl o)) x' y' rfl hp
  have hU_RL := redQueriesIn2_liftRestRed2_isLeft (I := coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
    (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) (padRestC ℓ Pt fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  refine ⟨?_, ?_, hU_RL⟩
  · cases isAuth
    · rw [show RL = C2RL C encT hw0 (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) from congrArg (C2RL C encT hw0) hR_ext_dyn]
      exact dynPrgRedZero_genHTSum (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP m P_short hPA_prim
    · rw [show RL = C2RL C encT hw0 (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m) from congrArg (C2RL C encT hw0) hR_ext_dyn]
      exact dynPrgRedAuth_genHTSum (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP m P_short hPA_prim
  · cases isAuth
    · rw [show RL = C2RL C encT hw0 (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) from congrArg (C2RL C encT hw0) hR_ext_dyn]
      exact dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
    · rw [show RL = C2RL C encT hw0 (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m) from congrArg (C2RL C encT hw0) hR_ext_dyn]
      exact dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m

private theorem coin2_fuel_tot_le {ℓ n_red qep q tI tP tC tR tO tF cI cP cC cR cO cF x0 xP : ℕ}
    (htI : tI ≤ 2 ^ 20 + 35 * cI + x0 + 2 ^ 16 + 64)
    (htP : tP ≤ fsOtherTD ℓ n_red + 35 * cP + xP + fsOtherTS ℓ q + 64)
    (htC : tC ≤ 2 ^ 20 + 35 * cC + 0 + 2 ^ 16 + 64)
    (htR : tR ≤ 2 ^ 20 + 35 * cR + x0 + fsOtherTS ℓ q + 64)
    (htO : tO ≤ fsOtherTD ℓ n_red + 35 * cO + 0 + fsOtherTS ℓ q + 64)
    (htF : tF ≤ 2 ^ 20 + 35 * cF + 0 + 2 ^ 16 + 64)
    (hcI : cI ≤ 5 * (500 + fsQ q) + 50) (hcP : cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hcC : cC ≤ 100) (hcR : cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50) (hcO : cO ≤ 150) (hcF : cF ≤ 550)
    (hx0 : x0 ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q) :
    tI + fsQ q * tP + tR + fsQ q * tO + tC + tF ≤
      sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hI : tI ≤ 2 ^ 20 + 35 * (5 * (500 + fsQ q) + 50) + fsOtherXMax ℓ 0 q + 2 ^ 16 + 64 := by omega
  have hP : tP ≤ fsOtherTD ℓ n_red + 35 * (5 * (60000000 + 2000 * fsQ q) + 50) + coinXP_tight ℓ n_red q + fsOtherTS ℓ q + 64 := by omega
  have hC : tC ≤ 2 ^ 20 + 35 * 100 + 2 ^ 16 + 64 := by omega
  have hR : tR ≤ 2 ^ 20 + 35 * (5 * (20000 + 12000000 * fsQ q) + 50) + fsOtherXMax ℓ 0 q + fsOtherTS ℓ q + 64 := by omega
  have hO : tO ≤ fsOtherTD ℓ n_red + 35 * 150 + fsOtherTS ℓ q + 64 := by omega
  have hF : tF ≤ 2 ^ 20 + 35 * 550 + 2 ^ 16 + 64 := by omega
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hI (Nat.mul_le_mul_left (fsQ q) hP)) hR)
    (Nat.mul_le_mul_left (fsQ q) hO)) hC) hF).trans ?_
  dsimp only [coinXP_tight, fsOtherTD, fsOtherTS, fsOtherXMax, sessQueryMaxPub, sessPhaseTimePrg2]
  generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm_val
  generalize fsQ q = qF0 at hfsQ ⊢
  have hq2 : qF0 ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hq1 : qF0 + 1 ≤ (q + 3) ^ 2 := by clear * - hfsQ; nlinarith
  have hql : qF0 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ hfsQ
  have h2l : 2 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  clear * - hfsQ hq2 hq1 hql h2l; nlinarith

/-- Unified 6-phase `s2TwoStage_CoinPhaseHyps` closer for any opaque `RL` with `RL.σ = .prod σ₀ (IdsT ℓ Pt)`
and `RL.π = .unit` (covers BOTH the `dummyTwoStageRed` and `prgRed{Zero,Auth}` regimes without duplication). -/
private theorem s2TwoStage_coinPhaseHyps_unified {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (σ₀ : Ty (atomicSig ℓ Pt)) (x0 xP_t : ℕ)
    (hx0_le : x0 ≤ fsOtherXMax ℓ 0 q) (hxP_le : xP_t ≤ coinXP_tight ℓ n_red q)
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [C2RIn ℓ Pt] (.prod .unit (.prod σ₀ (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod σ₀ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod σ₀ (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod σ₀ (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod σ₀ (IdsT ℓ Pt), .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod σ₀ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod σ₀ (IdsT ℓ Pt), .bool, .unit] .bool)
    (Q_pre Q_res : CoinPhaseQSpec)
    (Reach1 Reach2 : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → σ₀.denote → Prop)
    (ReachP : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → (FsPubG Pt ℓ).Domain → Unit → σ₀.denote → Prop)
    (ReachFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → σ₀.denote → Prop) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red; let E := C2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
    let rIn := C2RIn ℓ Pt; let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
        rIn .unit .bool .unit .unit .bool :=
      { σ := .prod σ₀ (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP, chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    let qF := fsQ q
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish)) →
    (RL.init.cost ≤ 5 * (500 + qF) + 50 ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * qF) + 50 ∧
     RL.chDone.cost ≤ 100 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * qF) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550) →
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) →
    (RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ Q_pre.qPrim ∧ Q_pre.bPrimWords = 512 ∧ xP_t / 1024 ≤ Q_pre.wPrimExtra ∧
     (qF ≠ 0 → RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ Q_res.qPrim ∧ Q_res.bPrimWords = 512 ∧ x0 / 1024 ≤ Q_res.wPrimExtra) ∧
     Q_res.bPrimWords ≤ 512 ∧
     qF * Q_pre.qPrim + Q_res.qPrim ≤ fsRatchetCostBudgetN qF (qep + 1) ∧
     qF * Q_pre.wPrimExtra + Q_res.wPrimExtra ≤ 64 * fsRatchetCostBudgetN qF (qep + 1) + 4 * (qF + 1) * (n_red + 1)) →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2 (fun g : I_coin.Tag => g.isLeft = true) RL →
    (∀ x k s, Reach1 x k s → ReachFin x s) →
    (∀ x k s, Reach2 x k s → ReachFin x s) →
    (∀ idA idB rc, (BitCodec.encode ((idA, idB), rc)).length ≤ 4096 →
      let x := ((idA, idB), rc)
      (compFitsW w (aEnc ℓ Pt) A RL.init (.cons x .nil) ∧ exactXSum A E EC RL.init (.cons x .nil) ≤ x0 ∧
        ∀ z ∈ gsupp I_coin A (wireEval RL.init (.cons x .nil)), ∃ s', z.2 = (s', (idA, idB)) ∧ Reach1 x qF s') ∧
      (∀ fuel₁' s gq, fuel₁' < qF → Reach1 x (fuel₁' + 1) s → sessPubQPred ℓ n_red gq →
        let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
        compFitsW w (aEnc ℓ Pt) A RL.handlePre ρ_P ∧ exactXSum A E EC RL.handlePre ρ_P ≤ xP_t ∧
        (∀ r sd', .inl (r, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) →
          RatchetTagMatch gq r ∧ RatchetSizeOK ℓ qF r ∧ ∃ s', sd' = (s', (idA, idB)) ∧ Reach1 x fuel₁' s') ∧
        (∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) →
          ∃ s', sd' = (s', (idA, idB)) ∧ ReachP x gq pv s')) ∧
      (∀ gq pv s', PubQIn Pt ℓ w n_red gq → qF ≠ 0 → ReachP x gq pv s' →
        let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
        compFitsW w (aEnc ℓ Pt) A RL.resume ρ_R ∧ exactXSum A E EC RL.resume ρ_R ≤ x0 ∧
        ∀ z ∈ gsupp I_coin A (wireEval RL.resume ρ_R),
          RatchetTagMatch gq z.1 ∧ RatchetSizeOK ℓ qF z.1 ∧ ∃ s₁, z.2 = (s₁, (idA, idB)) ∧ Reach2 x qF s₁) ∧
      (∀ fuel₂' s gq, fuel₂' < qF → Reach2 x (fuel₂' + 1) s → sessPubQPred ℓ n_red gq →
        let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
        compFitsW w (aEnc ℓ Pt) A RL.handlePost ρ_O ∧ exactXSum A E EC RL.handlePost ρ_O ≤ 0 ∧
        ∀ z ∈ gsupp I_coin A (wireEval RL.handlePost ρ_O),
          z.1 = .inl none ∧ ∃ s', z.2 = (s', (idA, idB)) ∧ Reach2 x fuel₂' s') ∧
      (∀ fuel₁ s b, fuel₁ ≤ qF → Reach1 x fuel₁ s →
        let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
        compFitsW w (aEnc ℓ Pt) A RL.chDone ρ_C ∧ exactXSum A E EC RL.chDone ρ_C ≤ 0) ∧
      (∀ s b, ReachFin x s →
        let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
        compFitsW w (aEnc ℓ Pt) A RL.finish ρ_F ∧ exactXSum A E EC RL.finish ρ_F ≤ 0)) →
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (compileRed2B 35 w E EC RL (nativeRC2 E EC RL (fsRatchetCCI ℓ Pt rIn hrIn w hw0)
        (fsRatchetCCP ℓ Pt w hw0 n_red q) (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
        (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))) bPrim := by
  intro hw0 _ _ I_coin e A E EC rIn hrIn RL P_short qF
  rintro ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩ hDynCost hZeroQ ⟨hqPre, hbwPre, hwExPre, hResQ, hbwResLe, hQPrimSum, hWExSum⟩
    hGenHT hOpsRL hU_RL hR1_fin hR2_fin hSteps
  have hw64 := hWin.1; have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0; let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
  let ccC := fsRatchetCCC ℓ Pt w hw0; let ccR := fsRatchetCCR ℓ Pt w hw0 q
  let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q; let ccF := fsRatchetCCF ℓ Pt w hw0
  let xM := fsOtherXMax ℓ n_red q
  have hx0M : x0 ≤ xM := hx0_le.trans (by dsimp only [xM, fsOtherXMax]; omega)
  have hxPM : xP_t ≤ xM := hxP_le.trans (by dsimp only [xM, coinXP_tight, fsOtherXMax, sessQueryMaxPub]; omega)
  let rc_orig := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM
  let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0
  let R_tight := compileRed2B 35 w E EC RL rc_tight
  have hRC_all := nativeRC2_compilePhase_and_fuel (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0 xM xM xM xM xM xM hx0M hxPM (Nat.zero_le _) hx0M (Nat.zero_le _) (Nat.zero_le _)
  have hR_orig_eq := compileRed2B_nativeRC2_eq_mk w E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM x0 xP_t 0 x0 0 0
  rw [hR_orig_eq]
  let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
  let Δ := fsRatchetDelta ℓ n_red q; let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let InvPre : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₁ sn => fuel₁ ≤ qF ∧ ∃ s : σ₀.denote, InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) sn (s, x.1) ∧ Reach1 x fuel₁ s ∧ ∀ a ∈ sn.touched, a < B_rc2
  let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₂ sn => fuel₂ ≤ qF ∧ ∃ s : σ₀.denote, InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ sn (s, x.1) ∧ Reach2 x fuel₂ s ∧ ∀ a ∈ sn.touched, a < B_rc2
  let InvFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → RAMSnapshot numRegs → Prop :=
    fun x sn => ∃ (k : ℕ) (s : σ₀.denote), k ≤ qF ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k sn (s, x.1) ∧ ReachFin x s ∧ ∀ a ∈ sn.touched, a < B_rc2
  dsimp only [s2TwoStage_CoinPhaseHyps]
  refine ⟨R_tight.tInit, R_tight.tPre, R_tight.tRes, R_tight.tPost, R_tight.tCD, R_tight.tFin,
    Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero, InvPre, InvPost, InvFin,
    hRC_all.2.1.1, fun gq _ _ => hRC_all.2.1.2.1 gq, hRC_all.2.1.2.2.1,
    fun gq _ _ => hRC_all.2.1.2.2.2.1 gq, hRC_all.2.1.2.2.2.2.1, hRC_all.2.1.2.2.2.2.2,
    ?_, by dsimp only [Q_zero, qF] at hQPrimSum ⊢; clear * - hQPrimSum; omega, le_rfl, hbwPre.le, hbwResLe, le_rfl, le_rfl, le_rfl,
    by dsimp only [Q_zero, qF] at hWExSum ⊢; clear * - hWExSum; omega, ?_⟩
  · obtain ⟨htI0, htP0, htC0, htR0, htO0, htF0⟩ := hRC_all.2.2
    exact coin2_fuel_tot_le htI0 htP0 htC0 htR0 htO0 htF0
      hDynCost.1 hDynCost.2.1 hDynCost.2.2.1 hDynCost.2.2.2.1 hDynCost.2.2.2.2.1 hDynCost.2.2.2.2.2 hx0_le hxP_le
  · change ∀ x : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256), (BitCodec.encode x).length ≤ 4096 → _
    rintro ⟨⟨idA, idB⟩, rc⟩ hx_len
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    obtain ⟨_, _, hvf_x, hlay_x, htd_x, hin_x⟩ := coin2_val_rIn (Pt := Pt) hWin hℓ hW idA idB rc hx_len
    obtain ⟨hStI, hStP, hStR, hStO, hStC, hStF⟩ := hSteps idA idB rc hx_len
    have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK (O := atomicFsOps ℓ Pt C encT)
        w RAMMacros.none (aEnc ℓ Pt) A 35 (fsCoinSampCode ℓ Pt C encT w hw0) := by
      rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
    have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
    have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024 (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
    have hQok := ts2_hQok (Pt := Pt) hWin hℓ hW
    have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
    have hXQ1024 := mul_1024_wtExtra_le_fsCoinQC_XQ C encT hw0 hw64 hbCap
    have hΔI : ccI.tD + (35 * RL.init.cost + x0) ≤ Δ := by have := hDynCost.1; dsimp only [ccI, fsRatchetCCI, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔP : ccP.tD + (35 * RL.handlePre.cost + xP_t) + 2 ≤ Δ := by have := hDynCost.2.1; dsimp only [ccP, fsRatchetCCP, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔC : ccC.tD + (35 * RL.chDone.cost + 0) ≤ Δ := by have := hDynCost.2.2.1; dsimp only [ccC, fsRatchetCCC, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔR : ccR.tD + (35 * RL.resume.cost + x0) ≤ Δ := by have := hDynCost.2.2.2.1; dsimp only [ccR, fsRatchetCCR, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔO : ccO.tD + (35 * RL.handlePost.cost + 0) ≤ Δ := by have := hDynCost.2.2.2.2.1; dsimp only [ccO, fsRatchetCCO, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔF : ccF.tD + (35 * RL.finish.cost + 0) ≤ Δ := by have := hDynCost.2.2.2.2.2; dsimp only [ccF, fsRatchetCCF, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hXISum := compXBSum_exactXSum K.hfin E EC RL.init; have hXPSum := compXBSum_exactXSum K.hfin E EC RL.handlePre
    have hXCSum := compXBSum_exactXSum K.hfin E EC RL.chDone; have hXRSum := compXBSum_exactXSum K.hfin E EC RL.resume
    have hXOSum := compXBSum_exactXSum K.hfin E EC RL.handlePost; have hXFSum := compXBSum_exactXSum K.hfin E EC RL.finish
    refine ⟨?_, ?_, ?_, ?_, fun k _ h => by rcases h with ⟨hf, s, hi, hr, ht⟩; exact ⟨k, s, hf, hi, hR2_fin _ k s hr, ht⟩, ?_⟩
    · -- init
      obtain ⟨hFitsI, hXILe, hGsuppI⟩ := hStI
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_init hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC (rIn := rIn) rfl rfl RL x0 xP_t x0
        Q_zero.qPrim (BitCodec.encode ((idA, idB), rc)) ((idA, idB), rc) (fun _ snap₀ => InvPre ((idA, idB), rc) qF snap₀) hNE
        (fun g => g.isLeft = true) hPA_left hU_RL.init (by rw [hZeroQ.1]) hLI hΔI (hGenHT.init hXISum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXISum hOpsRL.1 hU_RL.init)
        hin_x hlay_x hvf_x htd_x hFitsI hXILe (coin2_wireTrue C encT hw0 _ _)
        (fun _ snap₀ z hz hinv₀ htch₀ => by obtain ⟨s', hz2, hr1⟩ := hGsuppI z hz; exact ⟨le_rfl, s', hz2 ▸ hinv₀, hr1, htch₀⟩)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.init (.cons ((idA, idB), rc) .nil)) 0 :=
        hZeroQ.1 ▸ wCost_wireEval_queries_one A RL.init _
      exact ⟨hH, hC, mkQB R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), rc))
        RL.init _ _ _ Q_zero rfl hU_RL.init hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · -- handlePre (+ inline resume)
      rintro fuel₁' snap ⟨_, s, hinv, hR1, htch⟩ gq htQ _
      have hk_lt : fuel₁' < qF := by omega
      have hqF_ne : qF ≠ 0 := by omega
      have htP := sessPubQPred_to_pubQIn hWin htQ
      let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
      obtain ⟨hFitsP, hXPLe, hGsuppPL, hGsuppPR⟩ := hStP fuel₁' s gq hk_lt hR1 htQ
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_pre.qPrim
        fuel₁' hk_lt snap (s, (idA, idB)) gq htQ
        (fun outBits snap' => match outBits with
          | true :: _ =>
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.resumeP R_tight.tRes Q_res.qPrim
                (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
                (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                  BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
                  InvPost ((idA, idB), rc) qF snap₁) snap' [] ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w (s2TwoStage_coinQBufOK ℓ Pt) R_tight.resumeP R_tight.tRes bPrim snap' [] ∧
              CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim R_tight.resumeP R_tight.tRes Q_res snap' []
          | false :: respBits =>
              respBits.length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
              InvPre ((idA, idB), rc) fuel₁' snap'
          | [] =>
              ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ∧
              InvPre ((idA, idB), rc) fuel₁' snap')
        hNE (fun g => g.isLeft = true) hPA_left hU_RL.handlePre hqPre hLP hΔP (hGenHT.handlePre hXPSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXPSum hOpsRL.2.1 hU_RL.handlePre)
        hQok hinv htch hFitsP hXPLe (coin2_wireTrue C encT hw0 _ _)
        (fun r sd' hz => fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hGsuppPL r sd' hz).2.1)
        (fun resp r sd' snap' hz hresp hinv' htch' => by
          obtain ⟨htag, hsz, s', rfl, hr1'⟩ := hGsuppPL r sd' hz; rw [hresp]
          exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [true] gq r htag hsz,
            fsRatchetRTSer_encode_sigma_eq w [true] gq r htag, by omega, s', hinv', hr1', htch'⟩)
        (fun _ c pv sd' snap' hz hinvR htchR => by
          obtain ⟨s', rfl, hRP⟩ := hGsuppPR c pv sd' hz
          obtain ⟨hqR, hbwR, hwExR⟩ := hResQ hqF_ne
          let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
          obtain ⟨hFitsR, hXRLe, hGsuppR⟩ := hStR gq pv s' htP hqF_ne hRP
          obtain ⟨hHR, hCR, _, _, _, hOKGR⟩ := ts2_phase_res hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
            e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_res.qPrim
            (Nat.pos_of_ne_zero hqF_ne) snap' pv (s', (idA, idB))
            (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
              InvPost ((idA, idB), rc) qF snap₁)
            hNE (fun g => g.isLeft = true) hPA_left hU_RL.resume hqR hLR hΔR (hGenHT.resume hXRSum)
            (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXRSum hOpsRL.2.2.2.1 hU_RL.resume)
            hinvR htchR hFitsR hXRLe (coin2_wireTrue C encT hw0 _ _)
            (fun z hz => fsRatchetRTSer_tS_ok (hGsuppR z hz).2.1)
            (fun respBits snap₁ z hz hrb hinv₁ htch₁ => by
              obtain ⟨htag, hsz, s₁, hz2, hr2⟩ := hGsuppR z hz; rw [hrb]
              exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [] gq z.1 htag hsz,
                fsRatchetRTSer_encode_sigma_eq w [] gq z.1 htag, le_rfl, s₁, hz2 ▸ hinv₁, hr2, htch₁⟩)
          exact ⟨hHR, hCR, mkQB R_tight.resumeP R_tight.tRes snap' [] RL.resume ρ_R _ _ Q_res hbwR hU_RL.resume hOKGR
            (wCost_mono (wCost_wireEval_queries_one A RL.resume ρ_R) hqR)
            (wCost_mono (wCost_of_compXBSum_div (I := I_coin) (A := A) (E := E) (sc := fsCoinSampCode ℓ Pt C encT w hw0)
              (qc := fsCoinQC ℓ Pt C encT w hw0 n_red) (mc := concreteCompMapCfmCode) (Uq := fun g => g.isLeft = true)
              (wt := fun qy => primCallWords w bPrim (e.toQ qy) - 512) (by decide : 0 < 1024) hXQ1024 hXRSum hU_RL.resume ρ_R)
              ((Nat.div_le_div_right hXRLe).trans hwExR))⟩)
      exact ⟨hH, hC, mkQB R_tight.handlePreP R_tight.tPre snap (BitCodec.encode gq) RL.handlePre ρ_P _ _ Q_pre hbwPre hU_RL.handlePre hOKG
        (wCost_mono (wCost_wireEval_queries_one A RL.handlePre ρ_P) hqPre)
        (wCost_mono (wCost_of_compXBSum_div (I := I_coin) (A := A) (E := E) (sc := fsCoinSampCode ℓ Pt C encT w hw0)
          (qc := fsCoinQC ℓ Pt C encT w hw0 n_red) (mc := concreteCompMapCfmCode) (Uq := fun g => g.isLeft = true)
          (wt := fun qy => primCallWords w bPrim (e.toQ qy) - 512) (by decide : 0 < 1024) hXQ1024 hXPSum hU_RL.handlePre ρ_P)
          ((Nat.div_le_div_right hXPLe).trans hwExPre))⟩
    · -- handlePost
      rintro fuel₂' snap ⟨_, s, hinv, hR2, htch⟩ gq htQ _
      have hk_lt : fuel₂' < qF := by omega
      let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
      obtain ⟨hFitsO, hXOLe, hGsuppO⟩ := hStO fuel₂' s gq hk_lt hR2 htQ
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_post hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
        fuel₂' hk_lt snap (s, (idA, idB)) gq htQ
        (fun outBits snap' => outBits.length ≤ sessPubAnsCap ℓ q gq ∧
          BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
          InvPost ((idA, idB), rc) fuel₂' snap')
        hNE (fun g => g.isLeft = true) hPA_left hU_RL.handlePost (by rw [hZeroQ.2.2.1]) hLO hΔO (hGenHT.handlePost hXOSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXOSum hOpsRL.2.2.2.2.1 hU_RL.handlePost)
        hQok hinv htch hFitsO hXOLe (coin2_wireTrue C encT hw0 _ _)
        (fun z hz => by rw [(hGsuppO z hz).1]; exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
        (fun outBits snap' z hz hob hinv' htch' => by
          obtain ⟨hz1, s', hz2, hr2'⟩ := hGsuppO z hz; rw [hob, hz1]
          exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
            fsRatchetRTSer_encode_sigma_eq w [] gq (.inl none) (Or.inl rfl), by omega, s', hz2 ▸ hinv', hr2', htch'⟩)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.handlePost ρ_O) 0 := hZeroQ.2.2.1 ▸ wCost_wireEval_queries_one A RL.handlePost ρ_O
      exact ⟨hH, hC, mkQB R_tight.handlePostP R_tight.tPost snap (BitCodec.encode gq) RL.handlePost ρ_O _ _ Q_zero rfl hU_RL.handlePost hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · -- chDone
      rintro fuel₁ snap ⟨hfuel1, s, hinv, hR1, htch⟩ b
      let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
      obtain ⟨hFitsC, hXCLe⟩ := hStC fuel₁ s b hfuel1 hR1
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
        fuel₁ hfuel1 snap (s, (idA, idB)) b (fun _ snap' => InvFin ((idA, idB), rc) snap') hNE
        (fun g => g.isLeft = true) hPA_left hU_RL.chDone (by rw [hZeroQ.2.1]) hLC hΔC (hGenHT.chDone hXCSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXCSum hOpsRL.2.2.1 hU_RL.chDone)
        hinv htch hFitsC hXCLe (coin2_wireTrue C encT hw0 _ _)
        (fun _ snap' hinv' htch' => ⟨qF, s, le_rfl, hinv', hR1_fin _ fuel₁ s hR1, htch'⟩)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.chDone ρ_C) 0 := hZeroQ.2.1 ▸ wCost_wireEval_queries_one A RL.chDone ρ_C
      exact ⟨hH, hC, mkQB R_tight.chDoneP R_tight.tCD snap [b] RL.chDone ρ_C _ _ Q_zero rfl hU_RL.chDone hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · -- finish
      rintro snap ⟨k, s, hk, hinv, hRF, htch⟩ b
      let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
      obtain ⟨hFitsF, hXFLe⟩ := hStF s b hRF
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
        k hk snap (s, (idA, idB)) b hNE (fun g => g.isLeft = true) hPA_left hU_RL.finish (by rw [hZeroQ.2.2.2]) hLF hΔF (hGenHT.finish hXFSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXFSum hOpsRL.2.2.2.2.2 hU_RL.finish)
        hinv htch hFitsF hXFLe (coin2_wireTrue C encT hw0 _ _)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.finish ρ_F) 0 := hZeroQ.2.2.2 ▸ wCost_wireEval_queries_one A RL.finish ρ_F
      exact ⟨hH, hC, mkQB R_tight.finishP R_tight.tFin snap [b] RL.finish ρ_F _ _ Q_zero rfl hU_RL.finish hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩

/-! ## §4. Dummy & Core Instantiations of `s2TwoStage_coinPhaseHyps_unified` -/

private theorem s2TwoStage_dummy_coinPhaseHyps {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq) (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hm_gt : ¬ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) (isAuth : Bool) :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (coinCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin) (dummyTwoStageRed .unit (.inl .none) .unit (.bool false))) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  let R_ext : C2ExtRed ℓ Pt C encT := dummyTwoStageRed .unit (.inl .none) .unit (.bool false)
  have hR_ext_dyn : R_ext = if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m := by
    cases isAuth <;> exact (ite_neg_c (fun hc => hm_gt hc.2)).symm
  let RL := C2RL C encT hw0 R_ext
  have hStr : ExtCoin2Structural R_ext := hR_ext_dyn ▸ extCoin2Structural_prgRed C encT (fsQ q) m isAuth
  have hLay := layoutOK_of_extCoin2Structural (n_red := n_red) C encT hw0 hWin.1 R_ext hStr
  obtain ⟨hGenHT, hOpsRL, hU_RL⟩ := coin2_genHT_and_ops (qep := qep) hWin hLaw hPtF hℓ hW C encT bPrim hbCap isAuth R_ext hR_ext_dyn
  have hPh := fs2Kit_elimDynRed2_phase_eqs (coinLiftKit ℓ Pt C encT w hw0 n_red) R_ext
  have hDummyRet : ∀ {Γ t} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t), qFree (fsTblCoin ℓ Pt C encT) e = true →
      (coinLiftKit ℓ Pt C encT w hw0 n_red).liftC (.ret e) = .ret e := fun e hq => by
    dsimp only [Fs2LiftKit.liftC, reSampC, liftC]; rw [liftE_of_qFree _ _ _ _ _ hq]; rfl
  have hRL_I : RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (.bind (.ret (.pair .unit .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) :=
    hPh.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hRL_P : RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.bind (.ret (.inl (.pair (.inl .none) .unit)))
      (.caseSum (.var .zero) (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4)))) (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) :=
    hPh.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hRL_C : RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.ret .unit))) :=
    hPh.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hRL_O : RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.bind (.ret (.pair (.inl .none) .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) :=
    hPh.2.2.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hRL_F : RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) (.ret (.bool false))))) :=
    hPh.2.2.2.2.2.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hRL_R : RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) (.bind (.ret (.pair (.inl .none) .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) :=
    hPh.2.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDummyRet _ rfl]; rfl)
  have hQ0 : RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.resume.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    rw [hRL_I, hRL_P, hRL_C, hRL_R, hRL_O, hRL_F]; simp [Comp.queries]
  have hC60 : RL.init.cost ≤ 60 ∧ RL.handlePre.cost ≤ 60 ∧ RL.chDone.cost ≤ 60 ∧ RL.resume.cost ≤ 60 ∧ RL.handlePost.cost ≤ 60 ∧ RL.finish.cost ≤ 60 := by
    rw [hRL_I, hRL_P, hRL_C, hRL_R, hRL_O, hRL_F]
    exact ⟨Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl,
      Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl⟩
  exact s2TwoStage_coinPhaseHyps_unified hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap
    .unit 0 0 (Nat.zero_le _) (Nat.zero_le _) RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
    ⟨0, 512, 0⟩ ⟨0, 512, 0⟩ (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ => False) (fun _ _ => True)
    hLay ⟨hC60.1.trans (by clear * -; omega), hC60.2.1.trans (by clear * -; omega), hC60.2.2.1.trans (by clear * -; omega),
      hC60.2.2.2.1.trans (by clear * -; omega), hC60.2.2.2.2.1.trans (by clear * -; omega), hC60.2.2.2.2.2.trans (by clear * -; omega)⟩
    ⟨hQ0.1, hQ0.2.2.1, hQ0.2.2.2.2.1, hQ0.2.2.2.2.2⟩
    ⟨hQ0.2.1.le, rfl, Nat.zero_le _, fun _ => ⟨hQ0.2.2.2.1.le, rfl, Nat.zero_le _⟩, le_rfl, by simp, by simp⟩
    hGenHT hOpsRL hU_RL (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun idA idB rc hx_len => by
      obtain ⟨hvIds, hrc_fit, _, _, _, _⟩ := coin2_val_rIn (Pt := Pt) hWin hℓ hW idA idB rc hx_len
      refine ⟨?_, ?_, fun _ _ _ _ _ h => False.elim h, ?_, ?_, ?_⟩
      · have hw := wrap2_init (w := w) (A := fsCoinPadA ℓ Pt C encT w hw0 n_red) (E := C2E ℓ w Pt C encT) (EC := C2EC ℓ w n_red Pt C encT hw0)
          (inTy := .prod BV256 BV256) (stTy := .unit) (.ret (.pair .unit .unit)) idA idB rc hvIds hrc_fit ⟨trivial, trivial⟩
        rw [hRL_I]; exact ⟨hw.1, hw.2.1.le, fun z hz => by obtain ⟨v, hv, rfl⟩ := hw.2.2 z hz; rw [mem_gsupp_pure hv]; exact ⟨(), rfl, trivial⟩⟩
      · intro fuel₁' _ gq _ _ htQ
        have hw := wrap2_handlePre (w := w) (A := fsCoinPadA ℓ Pt C encT w hw0 n_red) (E := C2E ℓ w Pt C encT) (EC := C2EC ℓ w n_red Pt C encT hw0)
          (stTy := .unit) (.ret (.inl (.pair (.inl .none) .unit))) idA idB () _ hvIds trivial (valFitsW_qenc_of_pubQIn hWin hℓ hW (sessPubQPred_to_pubQIn hWin htQ)) ⟨trivial, trivial⟩
        rw [hRL_P]; exact ⟨hw.1, hw.2.1.le,
          fun r sd' hz => by
            obtain ⟨s', rfl, hv⟩ := hw.2.2.1 r sd' hz
            have hr : r = .inl none := congrArg Prod.fst (Sum.inl.inj (mem_gsupp_pure hv))
            exact ⟨Or.inl hr, by rw [hr]; trivial, s', rfl, trivial⟩,
          fun c pv sd' hz => by obtain ⟨_, _, hv⟩ := hw.2.2.2 c pv sd' hz; exact nomatch mem_gsupp_pure hv⟩
      · intro fuel₂' _ gq _ _ htQ
        have hw := wrap2_handlePost (w := w) (A := fsCoinPadA ℓ Pt C encT w hw0 n_red) (E := C2E ℓ w Pt C encT) (EC := C2EC ℓ w n_red Pt C encT hw0)
          (stTy := .unit) (.ret (.pair (.inl .none) .unit)) idA idB () _ hvIds trivial (valFitsW_qenc_of_pubQIn hWin hℓ hW (sessPubQPred_to_pubQIn hWin htQ)) ⟨trivial, trivial⟩
        rw [hRL_O]; exact ⟨hw.1, hw.2.1.le, fun z hz => by obtain ⟨v, hv, rfl⟩ := hw.2.2 z hz; rw [mem_gsupp_pure hv]; exact ⟨rfl, (), rfl, trivial⟩⟩
      · intro _ _ b _ _
        have hw := wrap2_chDone (w := w) (A := fsCoinPadA ℓ Pt C encT w hw0 n_red) (E := C2E ℓ w Pt C encT) (EC := C2EC ℓ w n_red Pt C encT hw0)
          (stTy := .unit) (.ret .unit) idA idB () b hvIds trivial trivial
        rw [hRL_C]; exact ⟨hw.1, hw.2.le⟩
      · intro _ b _
        have hw := wrap2_finish (w := w) (A := fsCoinPadA ℓ Pt C encT w hw0 n_red) (E := C2E ℓ w Pt C encT) (EC := C2EC ℓ w n_red Pt C encT hw0)
          (stTy := .unit) (.ret (.bool false)) idA idB () b hvIds trivial trivial
        rw [hRL_F]; exact ⟨hw.1, hw.2.le⟩)

/-- Existentially-abstracted static `K.ok` & `exactXSum` bridge for `prgRedZero` and `prgRedAuth`,
hiding `prgRedZeroProg` / `prgRedAuthProg` behind opaque `sI..sF` witnesses. -/
private theorem s2TwoStage_coin_static_bridge {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256) (isAuth : Bool)
    (cI cP cC cR cO cF)
    (hR_ext_dyn : ({ σ := HybStT ℓ Pt, π := .unit, init := cI, handlePre := cP, chDone := cC, resume := cR, handlePost := cO, finish := cF } :
      C2ExtRed ℓ Pt C encT) = if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) :
    let hw0 := pos_of_ramWordWindow hWin; let qF := fsQ q; let x0 := fsOtherXMax ℓ 0 q
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := C2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
    ∃ (sI : Comp (atomicFsOps ℓ Pt C encT) K.padI [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
      (sP : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
        (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
      (sC : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool] .unit)
      (sR : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sO : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sF : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool, .unit] .bool),
      (C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cI) = sI ∧
       C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cP) = sP ∧
       C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC) = sC ∧
       C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR) = sR ∧
       C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO) = sO ∧
       C2LiftAtom C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF) = sF) ∧
      (CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sI ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sC ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sR ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sO ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sF) ∧
      K.ok (fun ρ => ρ = .cons rc .nil) sI (fun _ y => HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) x0 ∧
      (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
        K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sP
          (fun _ y => HybPrePost maxForwardJumps qF k t y) (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) ∧
      (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n_red t → HybReachP ℓ w maxForwardJumps qF Pt t pv s →
        K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) sR (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) x0) ∧
      (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sO (fun _ v => v.1 = .inl none) 0) ∧
      (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) ∧
      (∀ k gq s, PubQIn Pt ℓ w n_red gq → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
        exactXSum A E EC sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ coinXP_tight ℓ n_red q) := by
  intro hw0 qF x0 K A E EC
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by dsimp only [qF] at hqR32; omega
  let idOf := idsOf idA idB
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps m
  let Pa := prgRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps m
  refine ⟨K.liftC (compilePureComp MB P0.init), K.liftC (compilePureComp MB P0.handlePre),
    K.liftC (compilePureComp MB P0.chDone), K.liftC (compilePureComp MB P0.resume),
    K.liftC (compilePureComp MB P0.handlePost), K.liftC (compilePureComp MB (if isAuth then Pa.finish else P0.finish)),
    ?_, ⟨compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.init,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.chDone,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.resume,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.handlePost,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 _⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, fun k gq s htP hk_lt hR1 => coin2_static_handlePre_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW hm_le k gq s htP hk_lt hR1⟩
  · cases isAuth
    · have ⟨hI, hP, hC, hR, hO, hF⟩ := twoStageRed_mk_eq_phases ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hR_ext_dyn).trans
        ((dynFsPrgRedZeroExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF m).trans (ite_pos_c ⟨hℓ, hm_le⟩)))
      have hPh0 := coin2_lift_phases (w := w) (n := n_red) C encT idOf hw0 P0.init P0.handlePre P0.chDone P0.resume P0.handlePost P0.finish
      exact ⟨(congrArg (C2LiftAtom C encT hw0) hI).trans hPh0.1, (congrArg (C2LiftAtom C encT hw0) hP).trans hPh0.2.1,
        (congrArg (C2LiftAtom C encT hw0) hC).trans hPh0.2.2.1, (congrArg (C2LiftAtom C encT hw0) hR).trans hPh0.2.2.2.1,
        (congrArg (C2LiftAtom C encT hw0) hO).trans hPh0.2.2.2.2.1, (congrArg (C2LiftAtom C encT hw0) hF).trans hPh0.2.2.2.2.2⟩
    · have ⟨hI, hP, hC, hR, hO, hF⟩ := twoStageRed_mk_eq_phases ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hR_ext_dyn).trans
        ((dynFsPrgRedAuthExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF m).trans (ite_pos_c ⟨hℓ, hm_le⟩)))
      have hPh1 := coin2_lift_phases (w := w) (n := n_red) C encT idOf hw0 Pa.init Pa.handlePre Pa.chDone Pa.resume Pa.handlePost Pa.finish
      exact ⟨(congrArg (C2LiftAtom C encT hw0) hI).trans hPh1.1, (congrArg (C2LiftAtom C encT hw0) hP).trans hPh1.2.1,
        (congrArg (C2LiftAtom C encT hw0) hC).trans hPh1.2.2.1, (congrArg (C2LiftAtom C encT hw0) hR).trans hPh1.2.2.2.1,
        (congrArg (C2LiftAtom C encT hw0) hO).trans hPh1.2.2.2.2.1, (congrArg (C2LiftAtom C encT hw0) hF).trans hPh1.2.2.2.2.2⟩
  · have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
    have hFitJ : Fits w (m / 2) := fits_of_lt_2pow64 hWin (by omega)
    change hybCompOK (Γ := [.prod (.base FSort.ss) (.base FSort.rs)]) (t := .prod .unit stTy) idOf K sampL queryM _
      (.bind (Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT) (Sum.inr .bool) .unit)
        (.ret (.pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (m / 2)) .v1))))))) _ x0
    exact hybCompOK.weaken_B
      (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_sampleBool_hyb_ok idOf K sampL queryM _)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (e := .pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (m / 2)) .v1))))) rfl
          (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, ⟨hFitJ, trivial⟩⟩⟩)
          (fun ρ1 _ _ => by
            cases ρ1 with | cons b ρ0 => cases ρ0 with | cons mt _ =>
              dsimp only [HybHsOK, HybSlotOK, initHSE, mkHS, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]
              refine ⟨⟨le_rfl, (fun _ h => by cases h), le_rfl, le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => Bool.noConfusion h)⟩,
                fun pm hpm => by injection hpm with h1; injection h1 with h2; subst h2; exact hm60⟩)))
      (by dsimp only [x0, fsOtherXMax]; omega)
  · intro k t s ht hk hs
    exact hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW maxForwardJumps qF k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT) (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      none none (fun ia hno _ hia => coinSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia) (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩
  · intro s b; change hybCompOK (Γ := [stTy, .bool]) (t := .unit) idOf K sampL queryM _ (.ret .unit) _ 0
    exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · intro t pv s y _ hp
    obtain ⟨⟨_, rfl⟩, _, hHs, hSl⟩ := hp
    have hHsQ : HybHsOK ℓ maxForwardJumps qF qF s.1 := by simpa using hHs
    change hybCompOK idOf K sampL queryM _ (corruptReceiverResumeBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I₀ := C2I0 ℓ Pt C encT) (Γ := [.unit, .unit]) maxForwardJumps qF (isLookaheadHop m)) _ x0
    exact (corruptReceiverResumeBody_ok (qep := qep) (q := q) idOf K sampL queryM hWin hℓ hW maxForwardJumps qF (isLookaheadHop m) le_rfl hqR32 (Γ := [.unit, .unit])).conseq
      (fun ρ hρ => by subst hρ; exact ⟨hHsQ, hSl⟩)
      (fun _ v _ hv => by
        obtain ⟨⟨o, ho⟩, hsz⟩ := hv
        refine ⟨Or.inr ⟨o, ho⟩, ?_⟩
        rw [ho]; rcases h : o with _ | ⟨⟨wA, ls⟩, ⟨wB, ⟨rv, sk⟩⟩⟩
        · trivial
        · exact hsz _ (ho.trans (by rw [h])))
      (by rw [hmfj]; dsimp only [x0, fsOtherXMax, qF]; omega)
  · intro s t; change hybCompOK (Γ := [stTy, ratchetQ]) (t := .prod ratchetR stTy) idOf K sampL queryM _ (.ret (.pair (.inl .none) .v0)) _ 0
    exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  · intro s b y; cases isAuth
    · change hybCompOK (Γ := [stTy, .bool, .unit]) (t := .bool) idOf K sampL queryM _ (.ret (.ite (.bool (isLookaheadHop m)) (hsLf (.fst .v0)) (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))))) _ 0
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => by dsimp only [orE, beqBoolE, hsLf, hsB, hsWin, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW]; repeat' first | exact trivial | refine ⟨?_, ?_⟩ | split)
        (fun _ _ _ => trivial)
    · change hybCompOK (Γ := [stTy, .bool, .unit]) (t := .bool) idOf K sampL queryM _ (.ret (.var (.succ .zero))) _ 0
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)

private theorem coin2_core_q_budgets {ℓ n_red qep q qP qR : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hqP_le : qP ≤ 5 * (60000000 + 2000 * fsQ q) + 50) (hqR_le : qR ≤ 5 * (20000 + 12000000 * fsQ q) + 50) :
    let qF := fsQ q; let x0 := fsOtherXMax ℓ 0 q; let xP_t := coinXP_tight ℓ n_red q
    let Q_pre : CoinPhaseQSpec := ⟨qP, 512, xP_t / 1024⟩
    let Q_res : CoinPhaseQSpec := if qF = 0 then ⟨0, 512, 0⟩ else ⟨qR, 512, x0 / 1024⟩
    qF * Q_pre.qPrim + Q_res.qPrim ≤ fsRatchetCostBudgetN qF (qep + 1) ∧
    qF * Q_pre.wPrimExtra + Q_res.wPrimExtra ≤ 64 * fsRatchetCostBudgetN qF (qep + 1) + 4 * (qF + 1) * (n_red + 1) := by
  intro qF x0 xP_t Q_pre Q_res
  have hmfj : maxForwardJumps = 25000 := rfl; have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
  rcases Nat.eq_zero_or_pos (fsQ q) with hq0 | hqPos
  · refine ⟨by dsimp only [Q_pre, Q_res, qF]; simp only [hq0, ↓reduceIte]; omega,
      by dsimp only [Q_pre, Q_res, qF]; simp only [hq0, ↓reduceIte]; omega⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [Q_pre, Q_res, qF, fsRatchetCostBudgetN, ratchetCostBudgetN]
      simp only [Nat.ne_of_gt hqPos, ↓reduceIte]; rw [hmfj]
      generalize fsQ q = qF0 at hqPos hqP_le hqR_le ⊢; generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
      have hmulP := Nat.mul_le_mul_left qF0 hqP_le; clear * - hqPos hqP_le hqR_le hlog hmulP
      refine le_min ?_ ?_
      · have : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤ 2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
      · have : 2 ^ 15 * (qF0 + 1) * 25001 ≤ 2 ^ 15 * (qF0 + 1) * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
    · dsimp only [Q_pre, Q_res, qF]; simp only [Nat.ne_of_gt hqPos, ↓reduceIte]
      have hxP_div : xP_t / 1024 ≤ fsQ q * 2 ^ 20 + 2 * n_red + 1350000000 := by
        dsimp only [xP_t, coinXP_tight, sessQueryMaxPub, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega
      have hx0_div : x0 / 1024 ≤ 2 ^ 27 * (fsQ q + 1) + 2100000000 := by dsimp only [x0, fsOtherXMax]; omega
      have hmulP := Nat.mul_le_mul_left (fsQ q) hxP_div
      have h64 : 2 ^ 20 * (fsQ q + 1) ^ 2 + 2000000000 * (fsQ q + 1) ≤ 64 * fsRatchetCostBudgetN (fsQ q) (qep + 1) := by
        dsimp only [fsRatchetCostBudgetN, ratchetCostBudgetN]; rw [hmfj]
        generalize fsQ q = qF0; generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢; clear * - hlog
        have hsq : qF0 + 1 ≤ (qF0 + 1) ^ 2 := by nlinarith
        rcases le_total (2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg)) (2 ^ 14 * (qF0 + 1) ^ 2 + 2 ^ 15 * (qF0 + 1) * (25000 + lg)) with hm1 | hm2
        · rw [min_eq_left hm1]; have : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤ 2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
        · rw [min_eq_right hm2]; have : 2 ^ 15 * (qF0 + 1) * 25001 ≤ 2 ^ 15 * (qF0 + 1) * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
      generalize xP_t / 1024 = xPd at hxP_div hmulP ⊢; generalize x0 / 1024 = x0d at hx0_div ⊢
      generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm_val at h64 ⊢; generalize fsQ q = qF0 at hqPos hxP_div hx0_div hmulP h64 ⊢
      clear * - hqPos hxP_div hx0_div hmulP h64; nlinarith

private theorem s2TwoStage_coinPhaseHyps_core {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq) (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) (isAuth : Bool)
    (cI cP cC cR cO cF)
    (hR_ext_dyn : ({ σ := HybStT ℓ Pt, π := .unit, init := cI, handlePre := cP, chDone := cC, resume := cR, handlePost := cO, finish := cF } :
      C2ExtRed ℓ Pt C encT) = if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (coinCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)
        { σ := HybStT ℓ Pt, π := .unit, init := cI, handlePre := cP, chDone := cC, resume := cR, handlePost := cO, finish := cF }) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
  let E := C2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
  let R_ext : C2ExtRed ℓ Pt C encT := { σ := HybStT ℓ Pt, π := .unit, init := cI, handlePre := cP, chDone := cC, resume := cR, handlePost := cO, finish := cF }
  let RL := C2RL C encT hw0 R_ext
  have hStr : ExtCoin2Structural R_ext := by
    have hEq : R_ext = _ := hR_ext_dyn
    rw [hEq]; exact extCoin2Structural_prgRed C encT (fsQ q) m isAuth
  have hLay := layoutOK_of_extCoin2Structural (n_red := n_red) C encT hw0 hWin.1 R_ext hStr
  obtain ⟨hDynCost, hZeroQ⟩ := coin2_core_dyn_costs_and_zeroQ (n_red := n_red) C encT hw0 hℓ hm_le isAuth R_ext hStr hR_ext_dyn
  have hWrapP := fs2Kit_elimDynRed2_phase_eqs (coinLiftKit ℓ Pt C encT w hw0 n_red) R_ext
  obtain ⟨hGenHT, hOpsRL, hU_RL⟩ := coin2_genHT_and_ops (qep := qep) hWin hLaw hPtF hℓ hW C encT bPrim hbCap isAuth R_ext hR_ext_dyn
  let qF := fsQ q; let x0 := fsOtherXMax ℓ 0 q; let xP_t := coinXP_tight ℓ n_red q
  let Q_pre : CoinPhaseQSpec := ⟨RL.handlePre.queries (fun _ => 1) (fun _ => 0), 512, xP_t / 1024⟩
  let Q_res : CoinPhaseQSpec := if qF = 0 then ⟨0, 512, 0⟩ else ⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, x0 / 1024⟩
  have hBud := coin2_core_q_budgets (ℓ := ℓ) (n_red := n_red) (qep := qep) (q := q) hℓ
    ((comp_queries_one_le_cost RL.handlePre).trans hDynCost.2.1) ((comp_queries_one_le_cost RL.resume).trans hDynCost.2.2.2.1)
  exact s2TwoStage_coinPhaseHyps_unified hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap
    (HybStT ℓ Pt) x0 xP_t le_rfl le_rfl RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
    Q_pre Q_res (fun _ k s => HybReach1 ℓ w maxForwardJumps qF Pt k s) (fun _ k s => HybReach2 ℓ w Pt k s)
    (fun _ t pv s => HybReachP ℓ w maxForwardJumps qF Pt t pv s) (fun _ s => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s)
    hLay hDynCost hZeroQ
    ⟨le_rfl, rfl, le_rfl, fun hne => by dsimp only [Q_res]; rw [ite_neg_c hne]; exact ⟨le_rfl, rfl, le_rfl⟩,
      by dsimp only [Q_res]; split_ifs <;> exact le_rfl, hBud.1, hBud.2⟩
    hGenHT hOpsRL hU_RL (fun _ _ _ h => h.1) (fun _ _ _ h => h)
    (fun idA idB rc hx_len => by
      let K := coinLiftKit ℓ Pt C encT w hw0 n_red
      obtain ⟨hvIds, hrc_fit, _, _, _, _⟩ := coin2_val_rIn (Pt := Pt) hWin hℓ hW idA idB rc hx_len
      obtain ⟨sI, sP, sC, sR, sO, sF, ⟨hStI, hStP, hStC, hStR, hStO, hStF⟩, hOps_st,
        hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK0, hStXP⟩ :=
        s2TwoStage_coin_static_bridge hWin hPtF hℓ hq32 hW hm_le C encT idA idB rc isAuth cI cP cC cR cO cF hR_ext_dyn
      have hReach := hyb_reachOK2QYT (qep := qep) (q := q) K hWin hℓ hW hrc_fit sI sP sC sR sO sF _ hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t)
      have hOK_x : ∀ {Γ' t' P' Q' B'} (cm : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ' t'),
          CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm → K.ok P' cm Q' B' →
          ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exactXSum A E EC cm ρ ≤ B' := fun cm hOps hok ρ hP hρ => by
        obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC cm hOps
        exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans (hok.dyn ρ hP hρ))
      have hKLift : ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ' t'),
          K.liftC cm = C2LiftAtom C encT hw0 cm := fun _ => rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- init
        let ρ_I : Env [C2RIn ℓ Pt] := .cons ((idA, idB), rc) .nil
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren2 cI hStr.1.1 (.cons rc .nil) (Env.cons rc (.cons (idA, idB) ρ_I)) (fun _ v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStI] at hTr
        have hWr := wrap2_init (w := w) (A := A) (E := E) (EC := EC) _ idA idB rc hvIds hrc_fit (hTr.1 (hInitOK.fits _ rfl ⟨hrc_fit, trivial⟩))
        rw [hWrapP.1]; exact ⟨hWr.1, hWr.2.1.trans_le (hTr.2.2.trans (hOK_x sI hOps_st.1 hInitOK _ rfl ⟨hrc_fit, trivial⟩)),
          fun z hz => by obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; erw [hTr.2.1] at hv; exact ⟨v.2, rfl, hReach.rInit v hv⟩⟩
      · -- handlePre
        intro fuel₁' s gq hk_lt hR1 htQ
        have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
        have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP; have hPreAt := hPreOK fuel₁' gq s htP hk_lt hR1
        let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 cP hStr.1.2.1 (.cons s (.cons qv .nil)) (Env.cons s (.cons qv (.cons (idA, idB) ρ_P))) (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStP] at hTr
        have hWr := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC) _ idA idB s qv hvIds hR1.1 hqv_fit (hTr.1 (hPreAt.fits _ rfl ⟨hR1.1, hqv_fit, trivial⟩))
        rw [hWrapP.2.1]; exact ⟨hWr.1, hWr.2.1.trans_le (hTr.2.2.trans (hStXP fuel₁' gq s htP hk_lt hR1)),
          fun r sd' hz => by obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz; erw [hTr.2.1] at hv
                             have hp := hPreAt.post _ rfl ⟨hR1.1, hqv_fit, trivial⟩ (.inl (r, s')) hv
                             exact ⟨hp.1.1, hp.1.2, s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) hv⟩,
          fun c pv sd' hz => by obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' hz; erw [hTr.2.1] at hv
                                exact ⟨s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) hv⟩⟩
      · -- resume
        intro gq pv s' htP _ hRP
        have hResAt := hResOK gq pv s' () htP hRP
        let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren4 cR hStr.1.2.2.2.1 (.cons s' (.cons pv (.cons () .nil))) (Env.cons s' (.cons pv (.cons () (.cons (idA, idB) ρ_R)))) (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStR] at hTr
        have hWr := wrap2_resume (w := w) (A := A) (E := E) (EC := EC) _ idA idB s' pv hvIds hRP.2.1 (hTr.1 (hResAt.fits _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩))
        rw [hWrapP.2.2.2.1]; exact ⟨hWr.1, hWr.2.1.trans_le (hTr.2.2.trans (hOK_x sR hOps_st.2.2.1 hResAt _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩)),
          fun z hz => by obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; erw [hTr.2.1] at hv
                         have hp := hResAt.post _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩ v hv
                         exact ⟨hp.1, hp.2, v.2, rfl, hReach.rRes gq pv s' htP hRP () trivial v hv⟩⟩
      · -- handlePost
        intro fuel₂' s gq hk_lt hR2 htQ
        have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
        have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP; have hPostAt := hPostOK s gq
        let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 cO hStr.1.2.2.2.2.1 (.cons s (.cons qv .nil)) (Env.cons s (.cons qv (.cons (idA, idB) ρ_O))) (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStO] at hTr
        have hWr := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC) _ idA idB s qv hvIds hR2 hqv_fit (hTr.1 (hPostAt.fits _ rfl ⟨hR2, hqv_fit, trivial⟩))
        rw [hWrapP.2.2.2.2.1]; exact ⟨hWr.1, hWr.2.1.trans_le (hTr.2.2.trans (hOK_x sO hOps_st.2.2.2.1 hPostAt _ rfl ⟨hR2, hqv_fit, trivial⟩)),
          fun z hz => by obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; erw [hTr.2.1] at hv
                         exact ⟨hPostAt.post _ rfl ⟨hR2, hqv_fit, trivial⟩ v hv, v.2, rfl, hReach.rPost fuel₂' s hk_lt hR2 gq htP v hv⟩⟩
      · -- chDone
        intro _ s b _ hR1
        let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 cC hStr.1.2.2.1 (.cons s (.cons b .nil)) (Env.cons s (.cons b (.cons (idA, idB) ρ_C))) (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStC] at hTr
        have hWr := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC) _ idA idB s b hvIds hR1.1 (hTr.1 ((hCDOK s b).fits _ rfl ⟨hR1.1, trivial, trivial⟩))
        rw [hWrapP.2.2.1]; exact ⟨hWr.1, hWr.2.trans_le (hTr.2.2.trans (hOK_x sC hOps_st.2.1 (hCDOK s b) _ rfl ⟨hR1.1, trivial, trivial⟩))⟩
      · -- finish
        intro s b hs_fit
        let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
        have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren4 cF hStr.1.2.2.2.2.2 (.cons s (.cons b (.cons () .nil))) (Env.cons s (.cons b (.cons () (.cons (idA, idB) ρ_F)))) (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
        dsimp only at hTr; rw [hKLift, hStF] at hTr
        have hWr := wrap2_finish (w := w) (A := A) (E := E) (EC := EC) _ idA idB s b hvIds hs_fit (hTr.1 ((hFinOK0 s b ()).fits _ rfl ⟨hs_fit, trivial, trivial, trivial⟩))
        rw [hWrapP.2.2.2.2.2]; exact ⟨hWr.1, hWr.2.trans_le (hTr.2.2.trans (hOK_x sF hOps_st.2.2.2.2 (hFinOK0 s b ()) _ rfl ⟨hs_fit, trivial, trivial, trivial⟩))⟩)

private theorem s2TwoStage_prgRed_coinPhaseHyps {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool) {m : ℕ} :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  have hbMin : ∀ pq, 1024 ≤ bPrim pq := fun pq => sessAllPrimCap_ge_1024 ℓ pq.1
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
    fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  have hAt : ∀ (R_ext : C2ExtRed ℓ Pt C encT),
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = R_ext →
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m) =
        coinCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin) R_ext := fun R_ext hR => by
    cases isAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hR ⊢; cases hR; rfl)
  cases isAuth
  · by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · let R0 := fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
      have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m = R0 := ite_pos_c ⟨hℓ, hm_le⟩
      rw [hAt R0 hEq]
      exact s2TwoStage_coinPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT bPrim hbMin hbCap hm_le false
        R0.init R0.handlePre R0.chDone R0.resume R0.handlePost R0.finish hEq.symm
    · have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) :=
        ite_neg_c fun hc => hm_le hc.2
      rw [hAt _ hEq]
      exact s2TwoStage_dummy_coinPhaseHyps hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap hm_le false
  · by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · let R1 := fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
      have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m = R1 := ite_pos_c ⟨hℓ, hm_le⟩
      rw [hAt R1 hEq]
      exact s2TwoStage_coinPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT bPrim hbMin hbCap hm_le true
        R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish hEq.symm
    · have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) :=
        ite_neg_c fun hc => hm_le hc.2
      rw [hAt _ hEq]
      exact s2TwoStage_dummy_coinPhaseHyps hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap hm_le true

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
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedZero hWin hℓ hW hPtF C encT hm
    (s2TwoStage_prgRed_coinPhaseHyps hWin hLaw hPtF hℓ hq32 hW C encT false)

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
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedAuth hWin hℓ hW hPtF C encT hm
    (s2TwoStage_prgRed_coinPhaseHyps hWin hLaw hPtF hℓ hq32 hW C encT true)

end

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageCoinClose
