/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted -- proof-setup: allow-public-import HSig, HSamp, hybOps, hybHandlePreC, hybResumeC, encIdxBody, decIdxBody, orE, hsEnded, hsChalls, anyUncompInTransitE, stTy
public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import hybBaseTy, hybOpMacro, hybToDen
public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase -- proof-setup: allow-public-import PureMacroBundle, compilePureComp, compilePureExpr, compilePureTwoStageRed, mapPureCtx, mapPureVar
public import Computational.Proofs.ReductionDsl.FsAtomicOps -- proof-setup: allow-public-import aeadKDecExpr, aeadKEncExpr, aeadRDecExpr, aeadREncExpr, chainGenExpr, eqFig8PubAdExpr, eqLpubExpr, eqPlainExpr, eqWireSaltCtExpr, eqWireSignalHdrExpr, exprWkTop1, idKeyLitExpr, lHeaderExpr, opPtEncPk, opPure, opSym, optBytesEqExpr, optPtEqExpr, pkLitExpr, saltOfSlotAdExpr, signalEncodeSerOnlyExpr
public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import TEmbed, noStbl, qFree, withOpQ
public import Computational.Proofs.ReductionDsl.OpQueryCost -- proof-setup: allow-public-import ovE
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import GenCanonC, WireQDom
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import CompOps, ExprOps
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import GenOKC, ExtCodeC, compLen, compReq, compileComp
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn
public import Computational.Proofs.WordRAM.Compile.CompileCodec -- proof-setup: allow-public-import CodecCode
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import compilePhase, phaseProg
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode, exprExtra
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse -- proof-setup: allow-public-import atomicSignalMsgParseTbl
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, ValFitsW, gsupp, numRegs, wireEval, wireSpec
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InOK, InvN, LayoutOK
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2
public import Computational.Proofs.WordRAM.Compile.Spec
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt -- proof-setup: allow-public-import GenOKCHT
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, stageQBufOKWhere
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt
public import Computational.Proofs.WordRAM.Native.Layout -- proof-setup: allow-public-import layEnc
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc
public import Computational.Proofs.WordRAM.Native.SessLayPt -- proof-setup: allow-public-import ptBitsOf, sLayPt
public import Computational.Proofs.WordRAM.Native.SessQuerySer -- proof-setup: allow-public-import tyFlat
public import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core -- proof-setup: allow-public-import exactXSum
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, sessPubQPred
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.FsAssembly -- proof-setup: allow-public-import fsTbl
public import Computational.Proofs.WordRAM.Session.FsCodeDefs
public import Computational.Proofs.WordRAM.Session.FsExtCode -- proof-setup: allow-public-import fsEMF, fsOpB, fsPreOpB
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec -- proof-setup: allow-public-import fsRatchetQL, fsRatchetQLOfQ, fsRatchetRTSer
public import Computational.Proofs.WordRAM.Session.FsReSamp -- proof-setup: allow-public-import fsSampFn
public import Computational.Proofs.WordRAM.Session.FsSim2Base
public import Computational.Proofs.WordRAM.Session.FsSim2Inst -- proof-setup: allow-public-import HSig0, hybCompOK
public import Computational.Proofs.WordRAM.Session.FsSim2Ops -- proof-setup: allow-public-import Fs2LiftKit
public import Computational.Proofs.WordRAM.Session.FsSimBase
public import Computational.Proofs.WordRAM.Session.LiftCompileJ -- proof-setup: allow-public-import liftRestRed2
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase -- proof-setup: allow-public-import fsRatchetCCC, fsRatchetCCF, fsRatchetCCI, fsRatchetCCO, fsRatchetCCP, fsRatchetCCR
public import Computational.Proofs.WordRAM.Session.WireTransport -- proof-setup: allow-public-import WireIso
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire

/-!
# Shared Slice `s2` Two-Stage Execution Engine & FsRatchet Helpers (`AutoSessBankedS2TwoStage`)

**Not trusted.** Deduplicates shared FsRatchet codec/op/layout helpers, the 6 `elimDyn` phase-wrapper
unwrappers (`wrap2_*`), and the 6 interface-agnostic banked-RAM two-stage phase execution closers
(`ts2_phase_{init,pre,res,post,cd,fin}`) across `BankedSessionSpecsS2TwoStage{Adv,Coin}Close`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (exprWkTop1_size lHeaderExpr_size saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybOpMacro hybToDen)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp compilePureExpr compilePureTwoStageRed mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr aeadREncExpr chainGenExpr eqFig8PubAdExpr eqLpubExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl TEmbed guardQ liftC liftE ovE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC WireQDom compQFit_of_queriesIn ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG desSerOKG_of_desSerOK phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW exprFitsW gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC exprOps_renameM tblPostOps_of_some)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK regSt stStoreCode)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le encode_vector_const_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_lct_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode_length sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13 sessDomIn sessDomSer sessDomSer_bits_add sessDomTy sessOpFlat tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (sessDomSer_bits_32_le_pre)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (add_max_right_local bind_caseSum_epi bind_ret_epi bind_ret_pro cDepth_elimDynComp_le_two_mul_inst cost_liftC_elimDynComp_noLIds_le exactXSum exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_liftC_elimDynComp_noLIds_le exactXSum_renameM_eq gsuppFiniteAll_unpad max_add_right_local noLIdsC_reSampC queries_inlR_zero_samp queries_renameM_eq)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (primCallWords_le_div wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec pubNatFit60 sessAdv1Spec_hQOutSem_of_qGame_le sessPubAnsCap sessPubAnsCap_pos sessPubQPred sessPubQPred_encode_le sessQueryMaxPub sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage (s2TwoStage_bank_headroom)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps dynInTy elimDynComp elimDynRed2 instDynComp instDynRed2 liftC_elimDynComp_queries_eq noLIdsC pureOpLiftFs ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff compFitsW_renameM_iff cost_inlR gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (emb_qFree_pure liftE_of_qFree pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr nativeRC2 prePCN resPCN slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC fsEMF fsEMF0_extR fsOpB fsPreOpB fsPreOpB0 fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0)
open Computational.Proofs.WordRAM.Session.FsLiftCost (ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assocSumCode_length fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen singlePhaseCodecCode sumL6)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinBijR fsCoinPadIfaceR fsSampFn slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch cBranches cDepth cDepth_inlR cDepth_liftC_le cDepth_reSampC cDepth_renameM compXB_le_dynX_of_fsOpB eBranches eBranches_pos eDepth eDepth_pos fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok fsRatchetRTSer_decR_eq fsTbl_postE_eDepth_le inOK_fsHB_of_le)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 hybCompOK liftC_ite_hyb_ok liftC_ret_noOpE_hyb_ok liftE_noOpE_hyb_ok mkHybMacroBundle)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fs2LiftKit liftC_noStbl_renameM)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser blockAt_rc2_res_des blockAt_rc2_res_ser desSerOKG_cdN desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsPubG_sigma_split)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_flat)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchetCCC fsRatchetCCC_desOKT fsRatchetCCC_serNatOKPT fsRatchetCCF fsRatchetCCF_desOKT fsRatchetCCF_serNatOKPT fsRatchetCCI fsRatchetCCI_serNatOKPT fsRatchetCCO fsRatchetCCO_serNatOKPT fsRatchetCCP fsRatchetCCP_serNatOKPT fsRatchetCCR fsRatchetCCR_desOKT fsRatchetCCR_serNatOKPT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desSerOKG_handleN desSerOK_initN handlePCN initPCN)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assocSumVal inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open CryptoGames (AEADScheme Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort bt fsSig fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.OTCCA.Costed (otccaOps)
open CryptoGames.PRG.Costed (prgOps)
open CryptoGames.FSAEAD.Thm5.Costed (anyInTransitBody anyInTransitE anyUncompInTransitBody
  anyUncompInTransitE appendKcE callC callE challengeBody chainFromBody chainFromC
  challsContainsBody corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody
  deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody findInTransitE genStepKcBody
  genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent
  hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybHandlePreC hybResumeC injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE prependNewSkippedBody prgGenE recAd
  recCt recIdx recMatchesE recMsg receiveBody removeFromTransitBody removeFromTransitE revealBody
  senderKeyBody skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withKcE
  withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ gameOf sessionRAMTimeMax)
open MainSecurity (BitCodec Fits OracleRAMTransducer OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum ramProgramBits ramRunPhase stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (B BV256 Comp Env Expr GameCodec Iface Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 Var atomicFsOps atomicSig bits fig8HdrT fig8PubAdT fig8PubAdV fsaeadRatchetCodec lctOfV lctT lctV lpubT slotAdT unifSamplers wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage

/-! ## §1. Shared FsRatchet Codec, Layout, Op, & `nativeRC2` Helpers -/

theorem bitvec_encode_len {k : ℕ} (v : BitVec k) : (BitCodec.encode v).length = k := List.length_ofFn

theorem bytes_bv8_encode_len : ∀ x : List (BitVec 8), (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: l => by
    have ih := bytes_bv8_encode_len l; have ha := bitvec_encode_len a
    change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
    rw [List.length_cons, List.length_append, ha, ih, List.length_cons]; omega

theorem plain_encode_len (ℓ : ℕ) (m : Plain ℓ) : (BitCodec.encode m).length = 8 * ℓ :=
  (encode_vector_const_length 8 bitvec_encode_len ℓ m).trans (Nat.mul_comm ℓ 8)

theorem nat_encode_len_le_130 {k : ℕ} (hk : k < 2 ^ 64) : (BitCodec.encode k).length ≤ 130 := by
  have h1 := encode_nat_length_le k
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · change _ ≤ _; have : ReductionDsl.bits 0 = 1 := rfl; omega
  · have := Nat.log_lt_of_lt_pow (by omega) hk
    have : ReductionDsl.bits k = Nat.log 2 k + 1 := rfl; omega

theorem sk_list_encode_len_le : ∀ sk : List (ℕ × BitVec 256), (∀ p ∈ sk, p.1 < 2 ^ 64) → (BitCodec.encode sk).length ≤ 387 * sk.length + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | (idx, kv) :: sk, hsk => by
    have ih := sk_list_encode_len_le sk fun p hp => hsk p (List.mem_cons_of_mem _ hp)
    have hidx := nat_encode_len_le_130 (hsk (idx, kv) List.mem_cons_self); dsimp only at hidx
    have hkv := bitvec_encode_len kv
    change (true :: ((BitCodec.encode idx ++ BitCodec.encode kv) ++ BitCodec.encode sk)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append, hkv, List.length_cons]; omega

theorem fsRatchetRTSer_encode_sigma_eq_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] (w : ℕ) (π : List Bool) (gq : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) (hm : RatchetTagMatch gq r) :
    let respBits := (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r
    BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits := by
  intro respBits
  rw [fsRatchetRTSer_decR_eq w π gq r hm, fsPubG_sigma_split]
  refine congrArg (BitCodec.encode gq ++ ·) ?_; dsimp only [respBits]
  rcases hm with rfl | hm
  · rw [fsRatchetRTSer_bits_inl_none]; rcases gq with (((((_ | _) | _) | _) | _) | _) <;> rfl
  · rcases gq with (((((_ | _) | _) | _) | _) | _) <;>
      (obtain ⟨_, rfl⟩ := hm; first | rw [fsRatchetRTSer_bits_arm0] | rw [fsRatchetRTSer_bits_arm1] | rw [fsRatchetRTSer_bits_arm2] | rw [fsRatchetRTSer_bits_arm3])

theorem fsRatchetRTSer_bits_len_le_sessPubAnsCap_local {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6) (w : ℕ) (π : List Bool) (gq : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) (hm : RatchetTagMatch gq r) (hsz : RatchetSizeOK ℓ (fsQ q) r) :
    ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r).length ≤ sessPubAnsCap ℓ q gq := by
  rcases hm with rfl | hm
  · rw [fsRatchetRTSer_bits_inl_none]; simpa using sessPubAnsCap_pos ℓ q gq
  · have hArm0 : ∀ (o : (lctT (ℓ := ℓ) (Pt := Pt)).opt.denote),
        RatchetSizeOK ℓ (fsQ q) (.inl o) →
        ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl o)).length ≤ 54 * ℓ + 9 * 2 ^ 20 + 700 := by
      intro o ho; rw [fsRatchetRTSer_bits_arm0]
      rcases o with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at ho
        change (true :: BitCodec.encode (lctOfV (idx, ((ser, tag), salt)))).length ≤ _
        rw [List.length_cons, ← sLay_lct_layEnc (tyFlat_noTbl lctT rfl) (idx, ((ser, tag), salt)), sLay_layEnc]
        change ((BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length + 1 ≤ _
        rw [List.length_append, List.length_append, List.length_append, bytes_bv8_encode_len ser, bitvec_encode_len tag, bitvec_encode_len salt]
        have := nat_encode_len_le_130 ho.1; have := ho.2; omega
    have hArm3 : ∀ (o : (ReductionDsl.fsRrT (PlainT (ℓ := ℓ) (Pt := Pt))).opt.denote),
        RatchetSizeOK ℓ (fsQ q) (.inr (.inr (.inr o))) →
        ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inr (.inr (.inr o)))).length ≤ 8 * ℓ + 256 := by
      intro o ho; rw [fsRatchetRTSer_bits_arm3]
      rcases o with _ | (_ | ⟨idx, _ | m⟩)
      · change ([false] : List Bool).length ≤ _; dsimp only [List.length_cons, List.length_nil]; omega
      · change ([true, false] : List Bool).length ≤ _; dsimp only [List.length_cons, List.length_nil]; omega
      · dsimp only [RatchetSizeOK] at ho; have := nat_encode_len_le_130 ho
        change (true :: (true :: (BitCodec.encode idx ++ [false]))).length ≤ _
        rw [List.length_cons, List.length_cons, List.length_append]; simp only [List.length_singleton]; omega
      · dsimp only [RatchetSizeOK] at ho; have := nat_encode_len_le_130 ho
        change (true :: (true :: (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        rw [List.length_cons, List.length_cons, List.length_append, List.length_cons, plain_encode_len ℓ m]; omega
    rcases gq with (((((_ | _) | _) | _) | _) | _)
    · obtain ⟨o, rfl⟩ := hm; exact (hArm0 o hsz).trans (by dsimp only [sessPubAnsCap]; omega)
    · obtain ⟨o, rfl⟩ := hm; exact (hArm0 o hsz).trans (by dsimp only [sessPubAnsCap]; omega)
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm1]; dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨ck, sIdx⟩
      · change ([false] : List Bool).length ≤ _; simp
      · change (true :: (BitCodec.encode ck ++ BitCodec.encode sIdx)).length ≤ _
        rw [List.length_cons, List.length_append, bitvec_encode_len ck]; have := nat_encode_len_le_130 hsz; omega
    · obtain ⟨o, rfl⟩ := hm; rw [fsRatchetRTSer_bits_arm2]; dsimp only [sessPubAnsCap]
      rcases o with _ | ⟨⟨sCk, sIdx⟩, ⟨rCk, ⟨rIdx, sk⟩⟩⟩
      · change ([false] : List Bool).length ≤ _; dsimp only [List.length_cons, List.length_nil]; omega
      · obtain ⟨hsIdx, hrIdx, hskL, hskP⟩ := hsz
        change (true :: ((BitCodec.encode sCk ++ BitCodec.encode sIdx) ++ (BitCodec.encode rCk ++ (BitCodec.encode rIdx ++ BitCodec.encode sk)))).length ≤ _
        rw [List.length_cons, List.length_append, List.length_append, List.length_append, List.length_append, bitvec_encode_len sCk, bitvec_encode_len rCk]
        have := nat_encode_len_le_130 hsIdx; have := nat_encode_len_le_130 hrIdx
        have := sk_list_encode_len_le sk hskP; have := Nat.mul_le_mul_left 387 hskL; omega
    · obtain ⟨o, rfl⟩ := hm; exact (hArm3 o hsz).trans (by dsimp only [sessPubAnsCap]; omega)
    · obtain ⟨o, rfl⟩ := hm; exact (hArm3 o hsz).trans (by dsimp only [sessPubAnsCap]; omega)

alias fsRatchetRTSer_encode_sigma_eq := fsRatchetRTSer_encode_sigma_eq_local
alias fsRatchetRTSer_bits_len_le_sessPubAnsCap := fsRatchetRTSer_bits_len_le_sessPubAnsCap_local

theorem fsRatchetDelta_four_lt_bankSz {ℓ w n_red qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) : Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q ≤
    bankSz w := by
  have hbank := s2TwoStage_bank_headroom hWin hW; clear hWin hW
  generalize bankSz w = B_sz at hbank ⊢
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hrat : 2 ^ 12 * (q + 3) ^ 2 * 25001 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    clear hbank hℓ hfsQ; unfold ratchetCostBudgetN
    have hmfj : maxForwardJumps = 25000 := rfl; rw [hmfj, show q + 2 + 1 = q + 3 by omega]
    exact Nat.mul_le_mul_left _ (by omega)
  have hrt : 65536 * (2 ^ 12 * (q + 3) ^ 2 * 25001) + 1024 * ((q + 3) * (n_red + 1)) ≤
      sessionRAMTimeMax ℓ qep q n_red := by
    clear hbank hℓ hfsQ; unfold sessionRAMTimeMax
    have hC65 := Nat.mul_le_mul_left 65536 (hrat.trans (by omega : ratchetCostBudgetN (q + 2) (qep + 1) ≤
      ratchetCostBudgetN (q + 2) (qep + 1) + ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
      fsRatchetCostBudgetN (q + 2) (qep + 1) + spkHopBudgetN q qep ℓ + spkLeakRedUBudgetN q))
    clear hrat; unfold ramTime ramTimeK ramQueryIOK ramTime0; rw [show q + 2 + 1 = q + 3 by omega]
    generalize (q + 3) * (n_red + 1) = QN; generalize (q + 3) ^ 2 = Q2 at hC65 ⊢; omega
  generalize sessionRAMTimeMax ℓ qep q n_red = T_sess at hbank hrt; clear hrat
  refine Nat.le_of_lt (lt_of_le_of_lt ?_ hbank)
  have hDelta : fsRatchetDelta ℓ n_red q ≤ 2328 * n_red + 2162688 * ℓ + 2 ^ 38 * (q + 3) + 2 ^ 33 := by
    clear hbank hrt; dsimp only [fsRatchetDelta, fsOtherTD, fsOtherXMax]; generalize fsQ q = qF0 at hfsQ ⊢; omega
  have hMul : (fsQ q + fsQ q + 1 + 2) * fsRatchetDelta ℓ n_red q ≤
      6984 * ((q + 3) * n_red) + 6488064 * ((q + 3) * ℓ) + 3 * 2 ^ 38 * (q + 3) ^ 2 + 3 * 2 ^ 33 * (q + 3) :=
    (Nat.mul_le_mul (show fsQ q + fsQ q + 1 + 2 ≤ 3 * (q + 3) by omega) hDelta).trans_eq (by ring)
  have hql : (q + 3) * ℓ ≤ (q + 3) * 1000000 := Nat.mul_le_mul_left (q + 3) hℓ.le
  have hn3 : 3 * n_red ≤ (q + 3) * n_red := Nat.mul_le_mul_right n_red (by omega)
  have hsq : q + 3 ≤ (q + 3) ^ 2 := by clear * -; nlinarith
  have h9 : 9 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (show 3 ≤ q + 3 by omega) 2
  dsimp only [Hmax, fsHB, fsFB, sessQueryMaxSlot, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot, fsOtherTS]
  rw [Nat.mul_add_one (q + 3) n_red] at hrt
  generalize (fsQ q + fsQ q + 1 + 2) * fsRatchetDelta ℓ n_red q = MD at hMul ⊢
  generalize fsQ q = qF_val at hfsQ ⊢; generalize (q + 3) * n_red = QN0 at hrt hMul hn3 ⊢
  generalize (q + 3) * ℓ = QL0 at hMul hql ⊢; generalize (q + 3) ^ 2 = Q2 at hrt hMul hsq h9 ⊢
  clear hDelta; linarith

theorem fsFB_add_dst_lt {ℓ n Δ qFuel B : ℕ} (hB : Hmax (fsHB ℓ n) Δ qFuel ≤ B) : fsFB ℓ n + fsDst < B := by
  have : fsFB ℓ n + fsDst < fsHB ℓ n := by unfold fsHB fsDst; omega
  have : fsHB ℓ n ≤ Hmax (fsHB ℓ n) Δ qFuel := Nat.le_add_right _ _; omega

theorem valFitsW_of_layEnc_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true → ∀ v : t.denote,
    Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length → Ty.NatLeavesFit w t v → ValFitsW w (aEnc ℓ Pt) t v
  | .base _, _, _, _, hfit, _ => by simpa [sLayPt, layEnc, ValFitsW] using hfit
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .opt _, _, _, none, _, _ => trivial
  | .nat, _, _, _, _, hnat => hnat
  | .opt t, h, hf, some a, hfit, hnat => valFitsW_of_layEnc_flat t h hf a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .prod t u, h, hf, (a, b), hfit, hnat =>
      ⟨valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.1,
       valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.2⟩
  | .sum t _, h, hf, .inl a, hfit, hnat =>
      valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .sum _ u, h, hf, .inr b, hfit, hnat =>
      valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .list _, _, hf, _, _, _ | .tbl _, _, hf, _, _, _ => Bool.noConfusion hf

theorem natLeavesFit_fsRatchetQLOfQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (t : (FsPubG Pt ℓ).Domain)
    (h : natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t) : Ty.NatLeavesFit w (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact h

theorem fsRatchetQL_flat {ℓ : ℕ} {Pt : Type} : tyFlat (fsRatchetQL ℓ Pt) = true := rfl

theorem flatDesConst_fsRatchetQL_le {ℓ : ℕ} {Pt : Type} : flatDesConst (fsRatchetQL ℓ Pt) ≤ 4096 := by
  dsimp only [fsRatchetQL, sumL6, fig8PubAdT, fig8HdrT, lpubT, lctT, wireSaltCtT, PlainT, B, BV256, U32, U64, PtT, flatDesConst]; omega

theorem sessPubQPred_to_pubQIn {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w) {gq : (FsPubG Pt ℓ).Domain} (hP : sessPubQPred ℓ n_red gq) :
    PubQIn Pt ℓ w n_red gq := by
  have hOptBase : ∀ (v0 : ℕ) (b : (atomicSig ℓ Pt).Base) (o : Option ((atomicSig ℓ Pt).den b)), Ty.NatLeavesFit v0 (.opt (.base b)) o :=
    fun _ _ o => by cases o <;> trivial
  have hAd : ∀ (v0 : ℕ) (a : _), a.1.1 < 2 ^ v0 → Ty.NatLeavesFit v0 (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a) :=
    fun v0 _ ha => ⟨⟨ha, hOptBase v0 _ _⟩, trivial, trivial, trivial, hOptBase v0 _ _⟩
  have hCt : ∀ (v0 : ℕ) (c : _), c.1 < 2 ^ v0 → Ty.NatLeavesFit v0 (lctT (ℓ := ℓ) (Pt := Pt)) (lctV (ℓ := ℓ) (Pt := Pt) c) :=
    fun _ _ hc => ⟨hc, ⟨trivial, trivial⟩, trivial⟩
  have hFit : ∀ v0, 60 ≤ v0 → natFieldsFit v0 (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc gq := fun v0 hv0 => by
    have hpow : 2 ^ 60 ≤ 2 ^ v0 := Nat.pow_le_pow_right (by decide) hv0
    have h60 := hP.2.1
    rcases gq with (((((⟨a, _⟩ | ⟨a, _, _⟩) | _) | _) | ⟨a, c⟩) | ⟨a, c⟩) <;> dsimp only [pubNatFit60] at h60
    · exact ⟨hAd v0 a (lt_of_lt_of_le h60 hpow), trivial⟩
    · exact ⟨hAd v0 a (lt_of_lt_of_le h60 hpow), trivial, trivial⟩
    · trivial
    · trivial
    · exact ⟨hAd v0 a (lt_of_lt_of_le h60.1 hpow), hCt v0 c (lt_of_lt_of_le h60.2 hpow)⟩
    · exact ⟨hAd v0 a (lt_of_lt_of_le h60.1 hpow), hCt v0 c (lt_of_lt_of_le h60.2 hpow)⟩
  exact ⟨hP.1, hFit 60 le_rfl, hFit w (by have := hWin.1; omega)⟩

theorem fsPreOpB0_imp_fsPreOpB_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _ | _
  · cases o₁ <;> first | rfl | exact h
  · trivial
  · trivial

theorem exprOps_pkLit_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) :=
  ⟨rfl, by show compMFOpB (.pbytesLit 32 _) = true; simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length], trivial⟩

theorem exprOps_idKeyLit_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) :=
  ⟨rfl, by show compMFOpB (.pbytesLit 32 _) = true; simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length], trivial⟩

theorem exprOps_optBytesEq_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} (hp : P (.inl (.bytesEq 32 32))) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps P x) (hy : ExprOps P y) : ExprOps P (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨hp, trivial, trivial⟩⟩⟩

theorem exprOps_optPtEq_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt))) (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

theorem exprOps_eqLpub_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT) (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq_local C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

theorem exprOps_eqFig8PubAd_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ fig8PubAdT) (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_optPtEq_local C encT _ _ trivial trivial, exprOps_eqLpub_local C encT _ _ trivial trivial⟩

theorem exprOps_eqWireSaltCt_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

theorem exprOps_chainGen_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (hck : ExprOps (fsPreOpB0 C encT) ck) : ExprOps (fsPreOpB0 C encT) (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, opPure, opSym, ExprOps]; refine ⟨hck, ?_⟩; repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_lHeader_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) (ha : ExprOps (fsPreOpB0 C encT) aE) : ExprOps (fsPreOpB0 C encT) (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]; refine ⟨ha, ?_⟩
  repeat' first | exact exprOps_pkLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_eqWireSignalHdr_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, exprOps_optBytesEq_local C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

theorem exprOps_aeadKEnc_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first | exact exprOps_pkLit_local C encT _ | exact exprOps_idKeyLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_aeadKDec_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ (exprOps_idKeyLit_local C encT _)
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ (exprOps_eqWireSignalHdr_local C encT _ _ ⟨trivial, trivial⟩ (exprOps_lHeader_local C encT _ trivial))
    | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_aeadREnc_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, opPure, opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKEnc_local C encT idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_aeadRDec_local {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, opPure, opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKDec_local C encT idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

theorem exprOps_hybOpMacro_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  have hm := @ExprOps.mono _ _ _ _ (@fsPreOpB0_imp_fsPreOpB_local ℓ Pt C encT)
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact hm _ (exprOps_chainGen_local C encT _ trivial)
  · exact hm _ (exprOps_aeadREnc_local C encT idOf)
  · exact exprOps_aeadRDec_local C encT idOf
  · trivial
  · exact hm _ (exprOps_eqFig8PubAd_local C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact hm _ (exprOps_eqWireSaltCt_local C encT _ _ trivial trivial)
  · trivial

theorem exprFitsW_isCompromisedE_local {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w} (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀ [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))) (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)] (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))) {Γ : List (Ty (HSig0 Pt ℓ))}
    {st : Expr (HOps0 C ℓ encT idOf) Γ hsTy} {i : Expr (HOps0 C ℓ encT idOf) Γ .nat} {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (hst : exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) st) ρ) (hi : exprFitsW w (aEnc ℓ Pt)
    (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) i) ρ) : exprFitsW w (aEnc ℓ Pt)
    (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) (isCompromisedE st i)) ρ := by
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
  have heq : compilePureExpr MB (isCompromisedE st i) =
      .letE (.pair (compilePureExpr MB st) (compilePureExpr MB i))
        (.caseOpt (.fst (.snd (.fst (.fst (.fst (.var .zero))))))
          (.bool false) (.lt (.var .zero) (.snd (.var (.succ .zero))))) := rfl
  rw [heq]; dsimp only [exprFitsW]; refine ⟨⟨hst, hi⟩, trivial, ?_⟩
  generalize ((Expr.fst (Expr.snd (Expr.fst (Expr.fst (Expr.fst (.var .zero)))))).eval _) = o
  cases o <;> [exact trivial; exact ⟨trivial, trivial⟩]

theorem exprFitsW_anyUncompInTransitE {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w} (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀ [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))) (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)] (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64) {Γ : List (Ty (HSig0 Pt ℓ))} {st : Expr (HOps0 C ℓ encT idOf) Γ hsTy}
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)} (hst : exprFitsW w (aEnc ℓ Pt)
    (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) st) ρ) : exprFitsW w (aEnc ℓ Pt)
    (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) (anyUncompInTransitE qR st)) ρ :=
  ⟨hst, fits_of_lt_2pow64 hWin hqR, trivial, fun _ _ =>
    exprFitsW_isCompromisedE_local idOf K sampL queryM (st := .var (.succ .zero)) (i := recIdx (.var .zero)) trivial trivial⟩

theorem fsRatchetCCI_desOKT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (rIn : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt rIn = true) (hfl : tyFlat rIn = true) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → rIn.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn ha)) v ∧ ValFitsW w (aEnc ℓ Pt) rIn v ∧
    66 * bs.length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4) (hc : BlockAt p o ((fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).des rIn o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).desLen rIn) hb
    (fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn ha) w hw).tD rIn In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app (hc : BlockAt p o (phaseDesCode w hw rIn (adm_noTbl rIn ha) o)) (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN := sLayPt_desFOKNT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt rIn ha hfl M p (o + 4) hb
    (· = regSt) (fun i hi => keep_fp_st_ok i (Or.inr hi)) (fun _ => 2 ^ 20 - 4) In hIn hdes
  have hOut := desOKT_of_desFOKT (spec := spec) (T := 2 ^ 20) hpro (desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)) rfl (by decide) (fun _ _ _ => by decide)
  simpa [fsRatchetCCI, singlePhaseCodecCode, phaseDesLen, show 3 + (1 + sLayPtDesLen w hw rIn (adm_noTbl rIn ha)) = 4 + sLayPtDesLen w hw rIn (adm_noTbl rIn ha) by omega] using hOut

theorem fsRatchetCCP_desOKT_flat {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (fsaeadRatchetCodec ℓ Pt).Q.denote → Prop) (hIn : ∀ bs vR, In bs vR → ∃ t : (FsPubG Pt ℓ).Domain,
    vR = (fsaeadRatchetCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧ ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
    66 * bs.length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤ fsOtherTD ℓ n - 108)
    (hc : BlockAt p o ((fsRatchetCCP ℓ Pt w hw n q).des (fsaeadRatchetCodec ℓ Pt).Q o)) : DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
    ((fsRatchetCCP ℓ Pt w hw n q).desLen (fsaeadRatchetCodec ℓ Pt).Q) hb (fsRatchetCCP ℓ Pt w hw n q).tD (fsaeadRatchetCodec ℓ Pt).Q In := by
  let tL := fsRatchetQL ℓ Pt; let ha := fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt)
  let hnt := adm_noTbl tL ha; let lD := sLayPtDesLen w hw tL hnt
  obtain ⟨hpro, hrest1⟩ := blockAt_app (hc : BlockAt p o (phaseDesAssoc6Code w hw _ _ _ _ _ _ hnt o)) (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw tL hnt (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  let In0 : List Bool → tL.denote → Prop := fun bs vL =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tL hnt) vL ∧ ValFitsW w (aEnc ℓ Pt) tL vL ∧
    66 * bs.length + flatDesConst tL + w + 16 ≤ fsOtherTD ℓ n - 108
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0
    (sLayPt_desFOKNT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt tL ha (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) M p (o + 4) hb
      (· = regSt) (fun i hi => keep_fp_st_ok i (Or.inr hi)) (fun _ => fsOtherTD ℓ n - 108) In0 (fun _ _ h => h) hdes) (by decide)
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1) (by simp only [List.length_cons, List.length_nil]; omega) rfl hF0 ha1 (fun _ _ h => h)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := fun bs v2 => ∃ v1, (∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1) ∧ assocSumVal v1 = v2) (by simp only [List.length_cons, List.length_nil]; omega) rfl hF1 ha2 (fun _ _ h => h)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := fun bs v3 => ∃ v2, (∃ v1, (∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1) ∧ assocSumVal v1 = v2) ∧ assocSumVal v2 = v3) (by simp only [List.length_cons, List.length_nil]; omega) rfl hF2 ha3 (fun _ _ h => h)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104) (In' := In) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) hF3 ha4 fun bs vR hvR => by
    obtain ⟨t, rfl, hbs, hvf, hbd⟩ := hIn bs vR hvR
    refine ⟨_, ⟨_, ⟨_, ⟨fsRatchetQLOfQ t, ⟨hbs.trans (fsRatchetQL_layEnc t).symm, hvf, hbd⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl
  have hTge : 108 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hOut := desOKT_of_desFOKT (spec := spec) (T := fsOtherTD ℓ n) hpro hF4 rfl (by omega) (fun _ _ _ => by omega)
  rwa [show 3 + (1 + lD + 104) = (fsRatchetCCP ℓ Pt w hw n q).desLen (fsaeadRatchetCodec ℓ Pt).Q by
    dsimp only [fsRatchetCCP, singlePhaseCodecCode, phaseDesAssoc6Len, phaseDesLen, lD, tL, fsRatchetQL]; omega] at hOut

theorem ite_pos_local {α : Sort _} {P : Prop} [h : Decidable P] (hp : P) (a b : α) : (if P then a else b) = a := by simp [hp]

theorem ite_neg_local {α : Sort _} {P : Prop} [h : Decidable P] (hnp : ¬ P) (a b : α) : (if P then a else b) = b := by simp [hnp]

theorem nativeRC2_compilePhase_and_fuel {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁ xI₂ xP₂ xC₂ xR₂ xO₂ xF₂ : ℕ) (hxI : xI₁ ≤ xI₂) (hxP : xP₁ ≤ xP₂) (hxC : xC₁ ≤ xC₂)
    (hxR : xR₁ ≤ xR₂) (hxO : xO₁ ≤ xO₂) (hxF : xF₁ ≤ xF₂) :
    let rc₁ := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁
    let rc₂ := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₂ xP₂ xC₂ xR₂ xO₂ xF₂
    let R₁ := compileRed2B 35 w E EC RL rc₁
    let R₂ := compileRed2B 35 w E EC RL rc₂
    (compilePhase w E EC rc₁.init RL.init = phaseProg (initPCN ccI FB HB dst (compReq E EC RL.init) xI₁ (compLen E EC RL.init) rIn .unit)
    (compileComp w E EC RL.init [1] dst (1 + ccI.desLen rIn + 5)) ∧ compilePhase w E EC rc₁.pre RL.handlePre =
    phaseProg (prePCN ccP FB dst (compReq E EC RL.handlePre) xP₁ (compLen E EC RL.handlePre) (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R .unit)
    (compileComp w E EC RL.handlePre [0, 1] dst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) ∧ compilePhase w E EC rc₁.cd RL.chDone =
    phaseProg (cdPCN ccC FB dst (compReq E EC RL.chDone) xC₁ (compLen E EC RL.chDone) .bool .unit) (compileComp w E EC RL.chDone [0, 1] dst (ccC.desLen .bool + 5)) ∧
    compilePhase w E EC rc₁.res RL.resume = phaseProg (resPCN ccR FB dst (compReq E EC RL.resume) xR₁ (compLen E EC RL.resume) .unit (fsaeadRatchetCodec ℓ Pt).R)
    (compileComp w E EC RL.resume [0, 1, 2] dst (ccR.desLen .unit + 11)) ∧ compilePhase w E EC rc₁.post RL.handlePost =
    phaseProg (handlePCN ccO FB dst (compReq E EC RL.handlePost) xO₁ (compLen E EC RL.handlePost) (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R)
    (compileComp w E EC RL.handlePost [0, 1] dst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) ∧ compilePhase w E EC rc₁.fin RL.finish =
    phaseProg (fin2PCN ccF FB dst (compReq E EC RL.finish) xF₁ (compLen E EC RL.finish) .bool .unit .bool)
    (compileComp w E EC RL.finish [0, 1, 2] dst (ccF.desLen (.prod .bool .unit) + 11))) ∧ (R₁.tInit ≤ R₂.tInit ∧
    (∀ gq : (FsPubG Pt ℓ).Domain, R₁.tPre ≤ stepFuel w R₂.tPre R₂.tPreK (gameOf (FsPubG Pt ℓ)) gq) ∧ R₁.tRes ≤ R₂.tRes ∧
    (∀ gq : (FsPubG Pt ℓ).Domain, R₁.tPost ≤ stepFuel w R₂.tPost R₂.tPostK (gameOf (FsPubG Pt ℓ)) gq) ∧ R₁.tCD ≤ R₂.tCD ∧ R₁.tFin ≤ R₂.tFin) ∧
    (R₁.tInit ≤ ccI.tD + 35 * RL.init.cost + xI₁ + ccI.tS + 64 ∧ R₁.tPre ≤ ccP.tD + 35 * RL.handlePre.cost + xP₁ + ccP.tS + 64 ∧
    R₁.tCD ≤ ccC.tD + 35 * RL.chDone.cost + xC₁ + ccC.tS + 64 ∧ R₁.tRes ≤ ccR.tD + 35 * RL.resume.cost + xR₁ + ccR.tS + 64 ∧
    R₁.tPost ≤ ccO.tD + 35 * RL.handlePost.cost + xO₁ + ccO.tS + 64 ∧ R₁.tFin ≤ ccF.tD + 35 * RL.finish.cost + xF₁ + ccF.tS + 64) := by
  intro rc₁ rc₂ R₁ R₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [compilePhase, rc₁, nativeRC2, initPCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.init [1] dst) (by simp [ccI.des_length, stStoreCode]; omega))
  · dsimp only [compilePhase, rc₁, nativeRC2, prePCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePre [0, 1] dst) (by simp [ccP.des_length, stStoreCode]))
  · dsimp only [compilePhase, rc₁, nativeRC2, cdPCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.chDone [0, 1] dst) (by simp [ccC.des_length, stStoreCode]))
  · dsimp only [compilePhase, rc₁, nativeRC2, resPCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.resume [0, 1, 2] dst) (by simp [ccR.des_length]; rfl))
  · dsimp only [compilePhase, rc₁, nativeRC2, handlePCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.handlePost [0, 1] dst) (by simp [ccO.des_length, stStoreCode]))
  · dsimp only [compilePhase, rc₁, nativeRC2, fin2PCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC RL.finish [0, 1, 2] dst) (by simp [ccF.des_length]; rfl))
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      ((try intro _); dsimp only [R₁, R₂, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage,
        Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel, rc₁, rc₂, nativeRC2, initPCN, prePCN, cdPCN, resPCN, handlePCN, fin2PCN, stepFuel]; omega)

theorem nativeRC2_compilePhase_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init RL.init =
    phaseProg (initPCN ccI FB HB dst (compReq E EC RL.init) xI (compLen E EC RL.init) rIn .unit) (compileComp w E EC RL.init [1] dst (1 + ccI.desLen rIn + 5)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.1

theorem nativeRC2_compilePhase_pre {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre RL.handlePre =
    phaseProg (prePCN ccP FB dst (compReq E EC RL.handlePre) xP (compLen E EC RL.handlePre) (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R .unit)
    (compileComp w E EC RL.handlePre [0, 1] dst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.2.1

theorem nativeRC2_compilePhase_cd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd RL.chDone =
    phaseProg (cdPCN ccC FB dst (compReq E EC RL.chDone) xC (compLen E EC RL.chDone) .bool .unit) (compileComp w E EC RL.chDone [0, 1] dst (ccC.desLen .bool + 5)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.2.2.1

theorem nativeRC2_compilePhase_res {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res RL.resume =
    phaseProg (resPCN ccR FB dst (compReq E EC RL.resume) xR (compLen E EC RL.resume) .unit (fsaeadRatchetCodec ℓ Pt).R)
    (compileComp w E EC RL.resume [0, 1, 2] dst (ccR.desLen .unit + 11)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.2.2.2.1

theorem nativeRC2_compilePhase_post {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post RL.handlePost =
    phaseProg (handlePCN ccO FB dst (compReq E EC RL.handlePost) xO (compLen E EC RL.handlePost) (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).R)
    (compileComp w E EC RL.handlePost [0, 1] dst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.2.2.2.2.1

theorem nativeRC2_compilePhase_fin {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xP xC xR xO xF : ℕ) :
    compilePhase w E EC (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin RL.finish =
    phaseProg (fin2PCN ccF FB dst (compReq E EC RL.finish) xF (compLen E EC RL.finish) .bool .unit .bool)
    (compileComp w E EC RL.finish [0, 1, 2] dst (ccF.desLen (.prod .bool .unit) + 11)) :=
  (nativeRC2_compilePhase_and_fuel E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF xI xP xC xR xO xF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).1.2.2.2.2.2

theorem guardQ_queries_zero {S : Sig} {O : Ops S} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀}
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T') (wQ : I'.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : c.queries wQ (fun _ => 0) = 0) : (guardQ tbl e c).queries wQ (fun _ => 0) = 0 := by
  dsimp only [guardQ]; split_ifs <;> [rfl; exact hc]

theorem adv2_hmax_bounds {ℓ w n_red qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    let qF := fsQ q
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    B_rc2 ≤ bankSz w ∧ Fits w B_rc2 ∧ Fits w (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16) ∧ Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by
  intro qF Δ B_rc2
  have hWH : Fits w B_rc2 :=
    fits_mono (fits_hmax_fsRatchetDelta hWin hℓ hW (le_rfl : fsOtherTS ℓ q ≤ fsOtherTS ℓ q))
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by omega)) (fsHB ℓ n_red)) (fsOtherTS ℓ q))
  have hB_16 : Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by dsimp only [B_rc2, fsOtherTS]; omega
  exact ⟨fsRatchetDelta_four_lt_bankSz hWin hℓ hW, hWH, fits_mono hWH hB_16, hB_16⟩

theorem compileRed2B_nativeRC2_eq_mk {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I) (RL : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode S) (FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁ xI₂ xP₂ xC₂ xR₂ xO₂ xF₂ : ℕ) :
    let R₁ := compileRed2B 35 w E EC RL (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₁ xP₁ xC₁ xR₁ xO₁ xF₁)
    let R₂ := compileRed2B 35 w E EC RL (nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF FB HB dst xI₂ xP₂ xC₂ xR₂ xO₂ xF₂)
    R₁ =
      { r := numRegs, initP := R₂.initP, handlePreP := R₂.handlePreP, chDoneP := R₂.chDoneP,
        resumeP := R₂.resumeP, handlePostP := R₂.handlePostP, finishP := R₂.finishP,
        tInit := R₁.tInit, tPre := R₁.tPre, tCD := R₁.tCD, tRes := R₁.tRes, tPost := R₁.tPost, tFin := R₁.tFin,
        tPreK := R₁.tPreK, tPostK := R₁.tPostK } := rfl

private theorem mul_1024_prim_xq_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw64 : 64 ≤ w) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (o : SessOp) (ho : sessOpFlat o = true) (pre : List Bool) (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain) (qbs : List Bool)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).bits x = qbs) (hlen : (BitCodec.encode pq).length ≤ qbs.length)
    (hbP : bPrim pq ≤ fsPrimAnsCap ℓ n_red o) : 1024 * (primCallWords w bPrim pq - 512) ≤
    2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).time x + 5) +
    (qbs.length + fsPrimAnsCap ℓ n_red o) + 4 + (66 * fsPrimAnsCap ℓ n_red o + 2 ^ 16) + 12 := by
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · rw [Nat.sub_eq_zero_of_le hle]; simp
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) pre o ho x; rw [hbits] at hser
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length := Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    omega

/-- Universal `1024`-divisor bound on `wtStageExtra w bPrim 512` against `slotOtccaQC.XQ`. -/
theorem mul_1024_wtExtra_le_slotOtccaQC_XQ {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    ∀ (g : I_slot.Tag), g.isLeft = true → ∀ (x : (I_slot.dom g).denote), 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ g x) ≤
    (slotOtccaQC ℓ Pt C encT w hw0 n_red).XQ g x := by
  intro hI I_slot B g hU x
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      have hbits := sessDomSer_bits_add (SlotG Pt ℓ) w regQ_ge13 .ptEnc rfl x
      have htoQ : B.toQ (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) x = .inl ⟨.ptEnc, x⟩ := rfl
      have h := mul_1024_prim_xq_le (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hw64 bPrim .ptEnc rfl [false] x ⟨.ptEnc, x⟩ _ rfl
        (by rw [hbits]; exact Nat.le_succ _) (hbCap .ptEnc x rfl)
      change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) x) ≤ _
      rw [htoQ]; exact h
    · let pq : (sessPrimSpec ℓ Pt).Domain := ⟨.sym symOp, sessDomIn ℓ Pt (.sym symOp) x⟩
      have hbits := sessDomSer_bits_add (SlotG Pt ℓ) w regQ_ge13 (.sym symOp) rfl x
      have htoQ : B.toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x = .inl pq := by cases symOp <;> rfl
      have h := mul_1024_prim_xq_le (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hw64 bPrim (.sym symOp) rfl [false] x pq _ rfl
        (by rw [hbits]; exact Nat.le_succ _) (hbCap (.sym symOp) _ rfl)
      change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x) ≤ _
      rw [htoQ]; exact h
  · exact nomatch hs
  · change 1024 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (.inr _) ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hU

/-- Universal `1024`-divisor bound on `primCallWords w bPrim pq - 512` against `fsCoinQC.XQ`. -/
theorem mul_1024_wtExtra_le_fsCoinQC_XQ {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    ∀ (g : I_coin.Tag), g.isLeft = true → ∀ (x : (I_coin.dom g).denote), 1024 * (primCallWords w bPrim (B.toQ g x) - 512) ≤
    (fsCoinQC ℓ Pt C encT w hw0 n_red).XQ g x := by
  intro I_coin B g hU x
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      have hbits := Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer_bits_coin (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptEnc rfl x
      exact mul_1024_prim_xq_le (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hw64 bPrim .ptEnc rfl [] x _ _ rfl
        (by rw [hbits]; exact le_rfl) (hbCap .ptEnc x rfl)
    · have hbits := Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer_bits_coin (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.sym symOp) rfl x
      exact mul_1024_prim_xq_le (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hw64 bPrim (.sym symOp) rfl [] x _ _ rfl
        (by rw [hbits]; exact le_rfl) (hbCap (.sym symOp) _ rfl)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

/-! ## §2. Generic `elimDyn` Phase-Wrapper Unwrappers (`wrap2_*`) -/

private theorem wrap_pro3_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} {stTy idTy qTy outTy : Ty S}
    (body : Comp O I (stTy :: qTy :: idTy :: [.prod stTy idTy, qTy]) outTy) (s : stTy.denote) (ids : idTy.denote) (q : qTy.denote)
    (hvS : ValFitsW w enc stTy s) (hvIds : ValFitsW w enc idTy ids) (hvQ : ValFitsW w enc qTy q)
    (hBody : compFitsW w enc A body (.cons s (.cons q (.cons ids (.cons (s, ids) (.cons q .nil)))))) :
    let ρ₀ : Env [.prod stTy idTy, qTy] := .cons (s, ids) (.cons q .nil)
    let ρd := Env.cons s (.cons q (.cons ids ρ₀))
    let wrapped : Comp O I [.prod stTy idTy, qTy] outTy :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) body))
    compFitsW w enc A wrapped ρ₀ ∧
    gsupp I A (wireEval wrapped ρ₀) = gsupp I A (wireEval body ρd) ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC body ρd := by
  intro ρ₀ ρd wrapped
  have hE0 : EnvFitsW w enc ρ₀ := ⟨⟨hvS, hvIds⟩, hvQ, trivial⟩
  have hE1 : EnvFitsW w enc (.cons (t := idTy) ids ρ₀) := ⟨hvIds, hE0⟩
  have hE2 : EnvFitsW w enc (.cons (t := qTy) q (.cons (t := idTy) ids ρ₀)) := ⟨hvQ, hE1⟩
  have hP3 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) (.fst .v2) body _ hE2 trivial rfl
  have hP2 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) .v2 (.bind (.ret (.fst .v2)) body) _ hE1 trivial rfl
  have hP1 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) (.snd .v0) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) body)) ρ₀ hE0 trivial rfl
  exact ⟨hP1.1 (hP2.1 (hP3.1 hBody)), hP1.2.1.trans (hP2.2.1.trans hP3.2.1), hP1.2.2.trans (hP2.2.2.trans hP3.2.2)⟩

private theorem wrap_pro4_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} {stTy idTy aTy bTy outTy : Ty S}
    (body : Comp O I (stTy :: aTy :: bTy :: idTy :: [.prod stTy idTy, aTy, bTy]) outTy) (s : stTy.denote) (ids : idTy.denote) (a : aTy.denote) (b : bTy.denote)
    (hvS : ValFitsW w enc stTy s) (hvIds : ValFitsW w enc idTy ids) (hvA : ValFitsW w enc aTy a) (hvB : ValFitsW w enc bTy b)
    (hBody : compFitsW w enc A body (.cons s (.cons a (.cons b (.cons ids (.cons (s, ids) (.cons a (.cons b .nil)))))))) :
    let ρ₀ : Env [.prod stTy idTy, aTy, bTy] := .cons (s, ids) (.cons a (.cons b .nil))
    let ρd := Env.cons s (.cons a (.cons b (.cons ids ρ₀)))
    let wrapped : Comp O I [.prod stTy idTy, aTy, bTy] outTy :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) body)))
    compFitsW w enc A wrapped ρ₀ ∧
    gsupp I A (wireEval wrapped ρ₀) = gsupp I A (wireEval body ρd) ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC body ρd := by
  intro ρ₀ ρd wrapped
  have hE0 : EnvFitsW w enc ρ₀ := ⟨⟨hvS, hvIds⟩, hvA, hvB, trivial⟩
  have hE1 : EnvFitsW w enc (.cons (t := idTy) ids ρ₀) := ⟨hvIds, hE0⟩
  have hE2 : EnvFitsW w enc (.cons (t := bTy) b (.cons (t := idTy) ids ρ₀)) := ⟨hvB, hE1⟩
  have hE3 : EnvFitsW w enc (.cons (t := aTy) a (.cons (t := bTy) b (.cons (t := idTy) ids ρ₀))) := ⟨hvA, hE2⟩
  have hP4 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) (.fst .v3) body _ hE3 trivial rfl
  have hP3 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) .v3 (.bind (.ret (.fst .v3)) body) _ hE2 trivial rfl
  have hP2 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) .v3 (.bind (.ret .v3) (.bind (.ret (.fst .v3)) body)) _ hE1 trivial rfl
  have hP1 := bind_ret_pro (w := w) (enc := enc) (A := A) (E := E) (EC := EC) (.snd .v0) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) body))) ρ₀ hE0 trivial rfl
  exact ⟨hP1.1 (hP2.1 (hP3.1 (hP4.1 hBody))), hP1.2.1.trans (hP2.2.1.trans (hP3.2.1.trans hP4.2.1)), hP1.2.2.trans (hP2.2.2.trans (hP3.2.2.trans hP4.2.2))⟩

theorem wrap2_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {inTy stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (inTy :: IdsT ℓ Pt :: [dynInTy (ℓ := ℓ) (Pt := Pt) inTy]) (.prod .unit stTy))
    (idA idB : IdentityKey) (vIn : inTy.denote) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) (hvIn : ValFitsW w (aEnc ℓ Pt) inTy vIn)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core (Env.cons vIn (.cons (idA, idB) (.cons ((idA, idB), vIn) .nil)))) :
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
  have hE0 : EnvFitsW w (aEnc ℓ Pt) ρ₀ := ⟨⟨hvIds, hvIn⟩, trivial⟩
  have hE1 : EnvFitsW w (aEnc ℓ Pt) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) := ⟨hvIds, hE0⟩
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core
    (.pair (.fst .v0) (.pair (.snd .v0) .v2)) ρd ⟨hvIn, hE1⟩ hCoreFits (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hP2 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) (.snd .v1)
    (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))) (.cons (t := IdsT ℓ Pt) (idA, idB) ρ₀) hE1 trivial rfl
  have hP1 := bind_ret_pro (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) (.fst .v0)
    (.bind (.ret (.snd .v1)) (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ρ₀ hE0 trivial rfl
  exact ⟨hP1.1 (hP2.1 hEpi.1), hP1.2.2.trans (hP2.2.2.trans hEpi.2.2),
    fun z hz => hEpi.2.1 z ((hP1.2.1.trans hP2.2.1) ▸ hz)⟩

theorem wrap2_handlePre {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q])
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R stTy) (.prod .unit (.prod .unit stTy))))
    (idA idB : IdentityKey) (s : stTy.denote) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s) (hvQ : ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q qv) (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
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
  have hEpi := bind_caseSum_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core
    (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4)))
    (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))
    ρd ⟨hvS, hvQ, hvIds, ⟨hvS, hvIds⟩, hvQ, trivial⟩ hCoreFits
    (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => ⟨trivial, trivial, trivial, trivial⟩) (fun _ => rfl) (fun _ => rfl)
  have hPro := wrap_pro3_gen (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.bind core (.caseSum (.var .zero)
      (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))
    s (idA, idB) qv hvS hvIds hvQ hEpi.1
  refine ⟨hPro.1, hPro.2.2.trans hEpi.2.2, fun r sd' hz => ?_, fun c pv sd' hz => ?_⟩
  · rw [hPro.2.1] at hz
    rcases hEpi.2.1 _ hz with ⟨⟨r0, s'⟩, hv, heq⟩ | ⟨_, _, heq⟩
    · dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v4, ρd] at heq
      cases Sum.inl.inj heq; exact ⟨s', rfl, hv⟩
    · exact nomatch heq
  · rw [hPro.2.1] at hz
    rcases hEpi.2.1 _ hz with ⟨_, _, heq⟩ | ⟨⟨c0, pv0, s'⟩, hv, heq⟩
    · exact nomatch heq
    · dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v4, ρd] at heq
      cases Sum.inr.inj heq; exact ⟨s', rfl, hv⟩

theorem wrap2_resume {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (stTy :: .unit :: .unit :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .unit, .unit])
    (.prod (fsaeadRatchetCodec ℓ Pt).R stTy)) (idA idB : IdentityKey) (s : stTy.denote) (pv : Unit) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hvS : ValFitsW w (aEnc ℓ Pt) stTy s) (hCoreFits : compFitsW w (aEnc ℓ Pt) A core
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
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core
    (.pair (.fst .v0) (.pair (.snd .v0) .v4)) ρd ⟨hvS, trivial, trivial, hvIds, ⟨hvS, hvIds⟩, trivial, trivial, trivial⟩
    hCoreFits (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hPro := wrap_pro4_gen (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
    s (idA, idB) pv () hvS hvIds trivial trivial hEpi.1
  exact ⟨hPro.1, hPro.2.2.trans hEpi.2.2, fun z hz => hEpi.2.1 z (by rwa [hPro.2.1] at hz)⟩

theorem wrap2_handlePost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (stTy :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q])
    (.prod (fsaeadRatchetCodec ℓ Pt).R stTy)) (idA idB : IdentityKey) (s : stTy.denote) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) (hvS : ValFitsW w (aEnc ℓ Pt) stTy s) (hvQ : ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q qv)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core (Env.cons s (.cons qv (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons qv .nil)))))) :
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
  have hEpi := bind_ret_epi (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core
    (.pair (.fst .v0) (.pair (.snd .v0) .v3)) ρd ⟨hvS, hvQ, hvIds, ⟨hvS, hvIds⟩, hvQ, trivial⟩
    hCoreFits (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => rfl)
  have hPro := wrap_pro3_gen (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC)
    (.bind core (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))
    s (idA, idB) qv hvS hvIds hvQ hEpi.1
  exact ⟨hPro.1, hPro.2.2.trans hEpi.2.2, fun z hz => hEpi.2.1 z (by rwa [hPro.2.1] at hz)⟩

theorem wrap2_chDone {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (stTy :: .bool :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .bool]) .unit)
    (idA idB : IdentityKey) (s : stTy.denote) (b : Bool) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core (Env.cons s (.cons b (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons b .nil)))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
    let ρd : Env (stTy :: .bool :: IdsT ℓ Pt :: [σ, .bool]) := Env.cons s (.cons b (.cons (idA, idB) ρ₀))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, .bool] .unit :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) core))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd :=
  let h := wrap_pro3_gen (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core s (idA, idB) b hvS hvIds trivial hCoreFits
  ⟨h.1, h.2.2⟩

theorem wrap2_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode (atomicFsOps ℓ Pt C encT)} {EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I} {stTy : Ty (atomicSig ℓ Pt)}
    (core : Comp (atomicFsOps ℓ Pt C encT) I (stTy :: .bool :: .unit :: IdsT ℓ Pt :: [.prod stTy (IdsT ℓ Pt), .bool, .unit]) .bool)
    (idA idB : IdentityKey) (s : stTy.denote) (b : Bool) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) (hvS : ValFitsW w (aEnc ℓ Pt) stTy s)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A core (Env.cons s (.cons b (.cons () (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons b (.cons () .nil)))))))) :
    let σ := Ty.prod stTy (IdsT ℓ Pt)
    let ρ₀ : Env [σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    let ρd : Env (stTy :: .bool :: .unit :: IdsT ℓ Pt :: [σ, .bool, .unit]) :=
      Env.cons s (.cons b (.cons () (.cons (idA, idB) ρ₀)))
    let wrapped : Comp (atomicFsOps ℓ Pt C encT) I [σ, .bool, .unit] .bool :=
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3)) core)))
    compFitsW w (aEnc ℓ Pt) A wrapped ρ₀ ∧
    exactXSum A E EC wrapped ρ₀ = exactXSum A E EC core ρd :=
  let h := wrap_pro4_gen (w := w) (enc := aEnc ℓ Pt) (A := A) (E := E) (EC := EC) core s (idA, idB) b () hvS hvIds trivial trivial hCoreFits
  ⟨h.1, h.2.2⟩

/-! ## §3. Interface-Agnostic 6-Phase Banked-RAM Execution Combinators (`ts2_phase_*`) -/

theorem ts2_toGenOKC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] {P_short : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {g : List ℕ → ℕ → ℕ → RAMProgram numRegs}
    {lB req : ℕ} {X : Env Γ → ℕ} {cm : Comp O I Γ t} (h : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P_short w M enc A B g lB req X cm) :
    Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w M enc A B g lB req X cm :=
  ⟨h.1, let ⟨tm, htm, hok⟩ := h.2; ⟨tm, htm, fun p offs dst room o hr hb => (hok p offs dst room o hr hb).1⟩⟩

private theorem ts2_inOK_small {ℓ w n_red : ℕ} (hWin : RAMWordWindow w) {bs : List Bool} (hlen : bs.length ≤ 1) : InOK w (fsHB ℓ n_red) bs :=
  inOK_of_len_le (n := 1) (pos_of_ramWordWindow hWin) hlen (fits_of_lt_2pow64 hWin (by decide)) (by unfold fsHB fsFB; omega)

private theorem ts2_desOKT_Q {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q' : spec.Domain, spec.Range q')] (p : RAMProgram numRegs)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t →
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧ ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
    66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤ fsOtherTD ℓ n_red - 108)
    (hc : BlockAt p 0 ((fsRatchetCCP ℓ Pt w hw0 n_red q).des (fsaeadRatchetCodec ℓ Pt).Q 0)) :
    DesOKT (spec := spec) w RAMMacros.none (aEnc ℓ Pt) p 0 ((fsRatchetCCP ℓ Pt w hw0 n_red q).desLen (fsaeadRatchetCodec ℓ Pt).Q)
    (fsHB ℓ n_red) (fsRatchetCCP ℓ Pt w hw0 n_red q).tD (fsaeadRatchetCodec ℓ Pt).Q
    (fun bs' vR => ∃ t' : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t' ∧ bs' = BitCodec.encode t' ∧ vR = (fsaeadRatchetCodec ℓ Pt).qenc t') :=
  fsRatchetCCP_desOKT_flat (spec := spec) (n := n_red) (q := q) hw0 hPtEq RAMMacros.none p 0 (fsHB ℓ n_red) _
    (fun _ _ ⟨t', ht', hbs', hvR⟩ => let ⟨_, hvf', htD'⟩ := hQok t' ht'; ⟨t', hvR, hbs', hvf', hbs' ▸ htD'⟩) hc

private theorem ts2_desOKT_QO {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q' : spec.Domain, spec.Range q')] (p : RAMProgram numRegs)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t →
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧ ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
    66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤ fsOtherTD ℓ n_red - 108)
    (hc : BlockAt p 0 ((fsRatchetCCO ℓ Pt w hw0 n_red q).des (fsaeadRatchetCodec ℓ Pt).Q 0)) :
    DesOKT (spec := spec) w RAMMacros.none (aEnc ℓ Pt) p 0 ((fsRatchetCCO ℓ Pt w hw0 n_red q).desLen (fsaeadRatchetCodec ℓ Pt).Q)
    (fsHB ℓ n_red) (fsRatchetCCO ℓ Pt w hw0 n_red q).tD (fsaeadRatchetCodec ℓ Pt).Q
    (fun bs' vR => ∃ t' : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t' ∧ bs' = BitCodec.encode t' ∧ vR = (fsaeadRatchetCodec ℓ Pt).qenc t') := by
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  have hdO : (fsRatchetCCO ℓ Pt w hw0 n_red q).des (fsaeadRatchetCodec ℓ Pt).Q 0 =
      phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ 0 := rfl
  have hdP : (fsRatchetCCP ℓ Pt w hw0 n_red q).des (fsaeadRatchetCodec ℓ Pt).Q 0 =
      phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ 0 := rfl
  have hlO : (fsRatchetCCO ℓ Pt w hw0 n_red q).desLen (fsaeadRatchetCodec ℓ Pt).Q =
      phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ := rfl
  have hlP : (fsRatchetCCP ℓ Pt w hw0 n_red q).desLen (fsaeadRatchetCodec ℓ Pt).Q =
      phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ := rfl
  have htO : (fsRatchetCCO ℓ Pt w hw0 n_red q).tD = fsOtherTD ℓ n_red := rfl
  have htP : (fsRatchetCCP ℓ Pt w hw0 n_red q).tD = fsOtherTD ℓ n_red := rfl
  rw [hlO, ← hlP, htO, ← htP]
  rw [hdO, ← hdP] at hc
  exact ts2_desOKT_Q (spec := spec) (q := q) hw0 hPtEq p hQok hc

private theorem ts2_close_phase {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')] {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)] [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (hw0 : 0 < w) (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ) (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop) (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (pc : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (cm : Comp (atomicFsOps ℓ Pt C encT) I_ext Γ t) (xB qTot B_rc2 : ℕ) (hBank : B_rc2 ≤ bankSz w) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    {β : Type} (mapOut : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (MidPost Post : List Bool → RAMSnapshot numRegs → Prop)
    (hNE : ShortAnsNonemptyAt W_ext bAns) (Uq : I_ext.Tag → Prop) (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU : QueriesIn Uq cm) (hQ1 : cm.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hGen : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
    (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) (exactXSum A E EC cm) cm)
    (hCanon : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) (exactXSum A E EC cm) cm)
    (hXLe : exactXSum A E EC cm ρ ≤ xB) (hFits : compFitsW w (aEnc ℓ Pt) A cm ρ) (hWire : WireQDom I_ext A Q_dom (wireEval cm ρ))
    (hDS : Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG I_ext w RAMMacros.none (aEnc ℓ Pt) A
    pc (compilePhase w E EC pc cm) (compLen E EC cm) (35 * cm.cost + xB) snap bs cm ρ mapOut Rel)
    (hMid : ∀ out s z, z ∈ gsupp I_ext A (wireEval cm ρ) → Rel (out, s) (mapOut z) → MidPost out s) (hTch : ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
    some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_ext bAns) (ramRunPhase (spec := W_ext) w RAMMacros.none (compilePhase w E EC pc cm)
    (Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 pc cm) snap bs) → ∀ a ∈ c_end.touched, a < B_rc2)
    (hPost : ∀ out s, MidPost out s → (∀ a ∈ s.touched, a < B_rc2) → Post out s)
    (hroom : compReq E EC cm ≤ pc.room := by exact le_rfl) (hxM : xB = pc.xMax := by rfl) :
    let P := compilePhase w E EC pc cm
    let T := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 pc cm
    RAMPhaseHaltsStepAt W_ext w P T qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap bs ∧ RAMPhaseCanonQueriesWhere W_ext w qBufOK P T bAns snap bs ∧
    ∃ (β' : Type) (mapOut' : t.denote → β') (Rel' : List Bool × RAMSnapshot numRegs → β' → Prop),
    PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A P T snap bs cm ρ mapOut' Rel' := by
  intro P T; subst hxM
  have hOKG := phaseOKG_of_genOKC (ts2_toGenOKC hGen) pc hroom snap bs ρ hXLe mapOut Rel hDS hFits
  have hRaw := ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none (aEnc ℓ Pt) A
    (fun g _ => Uq g) P T qTot bAns snap bs cm ρ mapOut Rel MidPost hOKG
    (compQFit_of_queriesIn I_ext cm ρ hU) hPA_left hQ1 (fun out s z _ hz hr => hMid out s z hz hr)
  have hCan := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e bAns w (aEnc ℓ Pt) A Q_dom qBufOK pc cm
    hCanon hroom (35 * cm.cost + pc.xMax) T snap bs ρ (Nat.add_le_add_left hXLe _) mapOut Rel hFits hWire hDS
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess W_ext (fun out s ⟨hm, ht⟩ => hPost out s hm ht)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_ext hw0 hNE hBank hRaw hTch),
    hCan, ⟨β, mapOut, Rel, hOKG⟩⟩

theorem ts2_phase_init {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn : Ty (atomicSig ℓ Pt)} (hInAdm : adm ℓ Pt rIn = true) (hInFlat : tyFlat rIn = true)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot : ℕ) (xBits : List Bool) (xVal : rIn.denote) (Post : List Bool → RAMSnapshot numRegs → Prop) (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop) (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_init : QueriesIn Uq RL.init)
    (hQ1 : RL.init.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLI : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init))
    (hΔI : (fsRatchetCCI ℓ Pt rIn (adm_noTbl rIn hInAdm) w (pos_of_ramWordWindow hWin)).tD + (35 * RL.init.cost + xI_t) ≤ fsRatchetDelta ℓ n_red q)
    (hGenI : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.init) (compLen E EC RL.init) (compReq E EC RL.init) (exactXSum A E EC RL.init) RL.init)
    (hCanonI : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.init) (compLen E EC RL.init) (compReq E EC RL.init) (exactXSum A E EC RL.init) RL.init) (hInX : InOK w (fsHB ℓ n_red) xBits)
    (hLayX : xBits = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn hInAdm)) xVal) (hVfX : ValFitsW w (aEnc ℓ Pt) rIn xVal)
    (hTdX : 66 * xBits.length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4) (hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init (.cons xVal .nil))
    (hXILe : exactXSum A E EC RL.init (.cons xVal .nil) ≤ xI_t) (hWireI : WireQDom I_ext A Q_dom (wireEval RL.init (.cons xVal .nil)))
    (hPost : ∀ outBits snap₀ (z : (Ty.prod .unit RL.σ).denote), z ∈ gsupp I_ext A (wireEval RL.init (.cons xVal .nil)) →
    InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ (fsQ q + fsQ q + 1) snap₀ z.2 →
    (∀ a ∈ snap₀.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) → Post outBits snap₀) :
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
    RAMPhaseHaltsStepAt W_ext w R_tight.initP R_tight.tInit qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post (RAMSnapshot.empty numRegs) xBits ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.initP R_tight.tInit bAns (RAMSnapshot.empty numRegs) xBits ∧
    ∃ (β : Type) (mapOut : (Ty.prod .unit RL.σ).denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
    PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs) xBits RL.init (.cons xVal .nil) mapOut Rel := by
  intro hw0 hrIn ccI ccP ccC ccR ccO ccF rc_tight R_tight
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hPinit := nativeRC2_compilePhase_init (w := w) E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  let In_I : List Bool → rIn.denote → Prop := fun bs' v' => bs' = xBits ∧ v' = xVal
  have hDesI := fsRatchetCCI_desOKT_flat (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq rIn hInAdm hInFlat RAMMacros.none _ 1 (fsHB ℓ n_red) In_I
    (fun _ _ ⟨hbs', hv'⟩ => by subst hbs' hv'; exact ⟨hLayX, hVfX, hTdX⟩)
    (blockAt_rc2_init_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0)
  have hlI := (ts2_toGenOKC hGenI).1 [1] fsDst (1 + ccI.desLen rIn + 5)
  have hblkSI := blockAt_rc2_init_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlI
  have hSerI0 := fsRatchetCCI_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 rIn hrIn RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSI
  have hSerIHB := fsRatchetCCI_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 rIn hrIn RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSI
  have hDI := hDesI.1; have hSI := hSerIHB.toSerNatOKP; rw [hPinit] at hDI hSI
  have hDSI0 := desSerOK_initN w hw0 RAMMacros.none (aEnc ℓ Pt) ccI (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) Δ (qF + qF + 1) xI_t (compLen E EC RL.init)
    (35 * RL.init.cost + xI_t) (σ := RL.σ) (compileComp w E EC RL.init [1] fsDst (1 + ccI.desLen rIn + 5)) hlI
    In_I (fun _ => ()) (fun bs' _ => bs' = []) hWH_16 hLI hΔI hDI hSI (fun _ _ _ => rfl) xBits xVal hInX ⟨rfl, rfl⟩
  rw [← hPinit] at hDSI0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.init RL.init xI_t qTot B_rc2 hBank
    (RAMSnapshot.empty numRegs) xBits (.cons xVal .nil) _ _
    (fun _ snap₀ => ∃ z ∈ gsupp I_ext A (wireEval RL.init (.cons xVal .nil)), InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (qF + qF + 1) snap₀ z.2)
    Post hNE Uq hPA_left hU_init hQ1 hGenI hCanonI hXILe hFitsI hWireI (desSerOKG_of_desSerOK hDSI0)
    (fun _ _ z hz hrel => ⟨z, hz, hrel.2⟩)
    (fun {outBits c_end} => nativeRC2_init_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLI hΔI hDSI0 hInX ⟨rfl, rfl⟩ hDesI (fun _ _ => trivial) hSerI0 hXILe hGenI hFitsI R_tight.tInit hdstB (outBits := outBits) (c_end := c_end))
    (fun outBits snap₀ ⟨z, hz, hinv₀⟩ htch₀ => hPost outBits snap₀ z hz hinv₀ htch₀)

theorem ts2_phase_pre {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₁' : ℕ) (hk_lt : fuel₁' < fsQ q) (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (gq : (FsPubG Pt ℓ).Domain)
    (htQ : sessPubQPred ℓ n_red gq) (Post : List Bool → RAMSnapshot numRegs → Prop) (hNE : ShortAnsNonemptyAt W_ext bAns) (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_pre : QueriesIn Uq RL.handlePre)
    (hQ1 : RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLP : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre))
    (hΔP : (fsRatchetCCP ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * RL.handlePre.cost + xP_t) + 2 ≤ fsRatchetDelta ℓ n_red q)
    (hGenP : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.handlePre) (compLen E EC RL.handlePre) (compReq E EC RL.handlePre) (exactXSum A E EC RL.handlePre) RL.handlePre)
    (hCanonP : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.handlePre) (compLen E EC RL.handlePre) (compReq E EC RL.handlePre) (exactXSum A E EC RL.handlePre) RL.handlePre)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t → InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧ 66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
    fsOtherTD ℓ n_red - 108) (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ ((fuel₁' + 1) + fsQ q + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))
    (hXPLe : exactXSum A E EC RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ xP_t)
    (hWireP : WireQDom I_ext A Q_dom (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))))
    (hPoutL : ∀ r sd', .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
    2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl r) + 5) ≤ fsOtherTS ℓ q) (hPostL : ∀ resp r sd' snap',
    .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
    resp = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r → InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
    (fuel₁' + fsQ q + 1) snap' sd' → (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) →
    Post (false :: resp) snap') (hPostR : ∀ chBits c pv sd' snap',
    .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
    InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) (.prod RL.π RL.σ) (fsQ q + 1) snap' (pv, sd') →
    (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) → Post (true :: chBits) snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.handlePreP R_tight.tPre qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.handlePreP R_tight.tPre bAns snap (BitCodec.encode gq) ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop), PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.handlePreP R_tight.tPre snap
    (BitCodec.encode gq) RL.handlePre (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, hWH, _, _⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons st (.cons qv .nil)
  have hInP := (hQok gq htQ).1
  have hPpre := nativeRC2_compilePhase_pre (w := w) E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesP := ts2_desOKT_Q (spec := wireSpec I_ext) (q := q) hw0 hPtEq _ hQok
    (blockAt_rc2_pre_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0)
  have hlP := (ts2_toGenOKC hGenP).1 [0, 1] fsDst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)
  have hblkSP := blockAt_rc2_pre_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlP
  let P_outP : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote → Prop := fun v => 2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q
  have hPoutPR : ∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) → P_outP (.inr c) := fun c _ _ _ => by cases c; exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inr ()) trivial
  have hSerP0 := fsRatchetCCP_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0 RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outP) (Extra := fun _ => True) (fun _ hv => hv) hblkSP
  have hSerPHB := fsRatchetCCP_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0 RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outP) (Extra := fun _ => True) (fun _ hv => hv) hblkSP
  have hDP := hDesP.1; have hSP := hSerPHB.toSerNatOKP; rw [hPpre] at hDP hSP
  have hDSP0 := desSerOKG_preN w RAMMacros.none (aEnc ℓ Pt) A ccP (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) Δ (qF + qF + 1) xP_t (compLen E EC RL.handlePre)
    (35 * RL.handlePre.cost + xP_t) RL.handlePre (compileComp w E EC RL.handlePre [0, 1] fsDst (ccP.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) hlP
    _ (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits id (fun _ => ()) P_outP (fun bs' v => bs' = (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits v)
    hWH hLP hΔP hDP ((fuel₁' + 1) + qF + 1) (fuel₁' + qF + 1) (qF + 1) (by omega) (by omega) (by omega) snap st hinv (BitCodec.encode gq) qv hInP ⟨gq, htQ, rfl, rfl⟩ hPoutL hPoutPR hSP
    (fun _ r _ _ hbs' => ⟨_, hbs'.trans (fsRatchetPreBitTSer_bits_inl w r), rfl⟩)
    (fun _ c _ _ _ hbs' => by cases c; exact ⟨[], hbs'.trans (fsRatchetPreBitTSer_bits_inr w), rfl⟩)
  rw [← hPpre] at hDSP0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.pre RL.handlePre xP_t qTot B_rc2 hBank snap (BitCodec.encode gq) ρ_P _ _
    (fun outBits snap' =>
      (∃ resp r sd', outBits = false :: resp ∧ .inl (r, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) ∧
        resp = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁' + qF + 1) snap' sd') ∨
      (∃ chBits c pv sd', outBits = true :: chBits ∧ .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval RL.handlePre ρ_P) ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) (.prod RL.π RL.σ) (qF + 1) snap' (pv, sd')))
    Post hNE Uq hPA_left hU_pre hQ1 hGenP hCanonP hXPLe hFitsP hWireP hDSP0
    (fun _ _ z hz hrel => match z, hz, hrel with
      | .inl (r, sd'), hz, ⟨resp, hout, hre, hi⟩ => Or.inl ⟨resp, r, sd', hout, hz, hre, hi⟩
      | .inr (c, pv, sd'), hz, ⟨ch, hout, _, hi⟩ => Or.inr ⟨ch, c, pv, sd', hout, hz, hi⟩)
    (fun {outBits c_end} => nativeRC2_pre_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLP hΔP hk_lt ⟨hinv, htch⟩ hDSP0 hInP ⟨gq, htQ, rfl, rfl⟩ hDesP hPoutL hPoutPR hSerP0 hXPLe hGenP hFitsP R_tight.tPre (outBits := outBits) (c_end := c_end))
    (fun outBits snap' hres htch' => match outBits, hres with
      | _, .inl ⟨resp, r, sd', rfl, hz, hr, hi⟩ => hPostL resp r sd' snap' hz hr hi htch'
      | _, .inr ⟨ch, c, pv, sd', rfl, hz, hi⟩ => hPostR ch c pv sd' snap' hz hi htch')

theorem ts2_phase_res {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot : ℕ) (hqF_ne : 0 < fsQ q) (snap' : RAMSnapshot numRegs) (pv : RL.π.denote) (st : RL.σ.denote)
    (Post : List Bool → RAMSnapshot numRegs → Prop) (hNE : ShortAnsNonemptyAt W_ext bAns) (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_res : QueriesIn Uq RL.resume)
    (hQ1 : RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLR : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume))
    (hΔR : (fsRatchetCCR ℓ Pt w (pos_of_ramWordWindow hWin) q).tD + (35 * RL.resume.cost + xR_t) ≤ fsRatchetDelta ℓ n_red q)
    (hGenR : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.resume) (compLen E EC RL.resume) (compReq E EC RL.resume) (exactXSum A E EC RL.resume) RL.resume)
    (hCanonR : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.resume) (compLen E EC RL.resume) (compReq E EC RL.resume) (exactXSum A E EC RL.resume) RL.resume)
    (hinvR : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) (.prod RL.π RL.σ) (fsQ q + 1) snap' (pv, st))
    (htchR : ∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsR : compFitsW w (aEnc ℓ Pt) A RL.resume (.cons st (.cons pv (.cons () .nil))))
    (hXRLe : exactXSum A E EC RL.resume (.cons st (.cons pv (.cons () .nil))) ≤ xR_t)
    (hWireR : WireQDom I_ext A Q_dom (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))))
    (hPoutR : ∀ z ∈ gsupp I_ext A (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))),
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time z.1 + 5) ≤ fsOtherTS ℓ q)
    (hPost : ∀ respBits snap₁ (z : (Ty.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ).denote), z ∈ gsupp I_ext A (wireEval RL.resume (.cons st (.cons pv (.cons () .nil)))) →
    respBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 → InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
    (fsQ q) snap₁ z.2 → (∀ a ∈ snap₁.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) → Post respBits snap₁) :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.resumeP R_tight.tRes qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap' [] ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.resumeP R_tight.tRes bAns snap' [] ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop), PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.resumeP R_tight.tRes snap' []
    RL.resume (.cons st (.cons pv (.cons () .nil))) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  have hw192 : w ≤ 192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, hWH, _, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hdst2 : 2 < fsDst := by decide
  have hIn0 : InOK w (fsHB ℓ n_red) [] := ts2_inOK_small hWin (by decide)
  let ρ_R : Env [RL.σ, RL.π, .unit] := .cons st (.cons pv (.cons () .nil))
  have hPres := nativeRC2_compilePhase_res (w := w) E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesR := fsRatchetCCR_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) (q := q) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n_red) (fun bs' _ => bs' = [])
    (fun bs' _ hbs' => ⟨hbs', by subst hbs'; dsimp only [List.length_nil, sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_res_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0)
  have hlR := (ts2_toGenOKC hGenR).1 [0, 1, 2] fsDst (ccR.desLen .unit + 11)
  have hblkSR := blockAt_rc2_res_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlR
  let P_outR : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop := fun v => 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q
  have hSerR0 := fsRatchetCCR_serNatOKPT (spec := wireSpec I_ext) (q := q) hw0 RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outR) (Extra := fun _ => True) (fun _ hv => hv) hblkSR
  have hSerRHB := fsRatchetCCR_serNatOKPT (spec := wireSpec I_ext) (q := q) hw0 RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outR) (Extra := fun _ => True) (fun _ hv => hv) hblkSR
  have hDR := hDesR.1; have hSR := hSerRHB.toSerNatOKP; rw [hPres] at hDR hSR
  have hDSR0 := desSerOKG_resN w RAMMacros.none (aEnc ℓ Pt) A ccR (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) Δ (qF + qF + 1) xR_t (compLen E EC RL.resume)
    (35 * RL.resume.cost + xR_t) RL.resume (compileComp w E EC RL.resume [0, 1, 2] fsDst (ccR.desLen .unit + 11)) hlR
    (fun bs' _ => bs' = []) (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits id P_outR (fun bs' v => bs' = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v)
    hWH hLR hdst2 hΔR hDR (qF + 1) qF (by omega) (by omega) snap' pv st hinvR [] () hIn0 rfl hPoutR hSR (fun _ _ _ hbs' => hbs')
  rw [← hPres] at hDSR0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.res RL.resume xR_t qTot B_rc2 hBank snap' [] ρ_R
    (fun v => ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1, v.2)) _
    (fun respBits snap₁ => ∃ z ∈ gsupp I_ext A (wireEval RL.resume ρ_R), respBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ qF snap₁ z.2)
    Post hNE Uq hPA_left hU_res hQ1 hGenR hCanonR hXRLe hFitsR hWireR hDSR0
    (fun _ _ z hz hrel => ⟨z, hz, hrel.1, hrel.2⟩)
    (fun {outBits c_end} => nativeRC2_res_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLR hdst2 hΔR ⟨hinvR, htchR⟩ hDSR0 hIn0 rfl hDesR hPoutR hSerR0 hXRLe hGenR hFitsR R_tight.tRes hdstB (outBits := outBits) (c_end := c_end))
    (fun respBits snap₁ ⟨z, hz, hrb, hinv₁⟩ htch₁ => hPost respBits snap₁ z hz hrb hinv₁ htch₁)

theorem ts2_phase_post {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₂' : ℕ) (hk_lt : fuel₂' < fsQ q) (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (gq : (FsPubG Pt ℓ).Domain)
    (htQ : sessPubQPred ℓ n_red gq) (Post : List Bool → RAMSnapshot numRegs → Prop) (hNE : ShortAnsNonemptyAt W_ext bAns) (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_post : QueriesIn Uq RL.handlePost)
    (hQ1 : RL.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLO : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost))
    (hΔO : (fsRatchetCCO ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * RL.handlePost.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenO : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.handlePost) (compLen E EC RL.handlePost) (compReq E EC RL.handlePost) (exactXSum A E EC RL.handlePost) RL.handlePost)
    (hCanonO : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.handlePost) (compLen E EC RL.handlePost) (compReq E EC RL.handlePost) (exactXSum A E EC RL.handlePost) RL.handlePost)
    (hQok : ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t → InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧ 66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
    fsOtherTD ℓ n_red - 108) (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ (fuel₂' + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))
    (hXOLe : exactXSum A E EC RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ 0)
    (hWireO : WireQDom I_ext A Q_dom (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))))
    (hPoutO : ∀ z ∈ gsupp I_ext A (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))),
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time z.1 + 5) ≤ fsOtherTS ℓ q)
    (hPost : ∀ outBits snap' (z : (Ty.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ).denote),
    z ∈ gsupp I_ext A (wireEval RL.handlePost (.cons st (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) →
    outBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 → InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ
    fuel₂' snap' z.2 → (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) → Post outBits snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.handlePostP R_tight.tPost qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.handlePostP R_tight.tPost bAns snap (BitCodec.encode gq) ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop), PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.handlePostP R_tight.tPost snap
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
  have hPpost := nativeRC2_compilePhase_post (w := w) E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesO :=
    ts2_desOKT_QO (spec := wireSpec I_ext) (q := q) hw0 hPtEq _ hQok
      (blockAt_rc2_post_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0)
  have hlO := (ts2_toGenOKC hGenO).1 [0, 1] fsDst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)
  have hblkSO := blockAt_rc2_post_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlO
  let P_outO : (fsaeadRatchetCodec ℓ Pt).R.denote → Prop := fun v => 2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsOtherTS ℓ q
  have hSerO0 := fsRatchetCCO_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0 RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outO) (Extra := fun _ => True) (fun _ hv => hv) hblkSO
  have hSerOHB := fsRatchetCCO_serNatOKPT (spec := wireSpec I_ext) (n := n_red) (q := q) hw0 RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (P := P_outO)
    (Extra := fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n_red) (c.data.regs regHp) c.data.mem (fsaeadRatchetCodec ℓ Pt).Q qv (c.data.mem (fsFB ℓ n_red + 1))) (fun _ hv => hv) hblkSO
  have hDO := hDesO.1; have hSO := hSerOHB.toSerNatOKP; rw [hPpost] at hDO hSO
  have hDSO0 := desSerOKG_handleN w RAMMacros.none (aEnc ℓ Pt) A ccO (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) Δ (qF + qF + 1) 0 (compLen E EC RL.handlePost)
    (35 * RL.handlePost.cost + 0) RL.handlePost (compileComp w E EC RL.handlePost [0, 1] fsDst (ccO.desLen (fsaeadRatchetCodec ℓ Pt).Q + 5)) hlO
    _ (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits id P_outO (fun bs' v => bs' = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v)
    hWH hLO hΔO hDO fuel₂' (Nat.add_le_add_right ((Nat.le_of_lt hk_lt).trans (Nat.le_add_right _ _)) 1) snap st hinv (BitCodec.encode gq) qv hInO ⟨gq, htQ, rfl, rfl⟩ hPoutO hSO (fun _ _ _ hbs' => hbs')
  rw [← hPpost] at hDSO0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.post RL.handlePost 0 qTot B_rc2 hBank snap (BitCodec.encode gq) ρ_O id _
    (fun outBits snap' => ∃ z ∈ gsupp I_ext A (wireEval RL.handlePost ρ_O), outBits = (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).bits z.1 ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂' snap' z.2)
    Post hNE Uq hPA_left hU_post hQ1 hGenO hCanonO hXOLe hFitsO hWireO hDSO0
    (fun _ _ z hz hrel => ⟨z, hz, hrel.1, hrel.2⟩)
    (fun {outBits c_end} => nativeRC2_post_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF le_rfl hWH hLO hΔO hk_lt ⟨hinv, htch⟩ hDSO0 hInO ⟨gq, htQ, rfl, rfl⟩ hDesO (fun _ _ => trivial) (fun _ _ _ => trivial) hPoutO hSerO0 hXOLe hGenO hFitsO R_tight.tPost hdstB (outBits := outBits) (c_end := c_end))
    (fun outBits snap' ⟨z, hz, hob, hinv'⟩ htch' => hPost outBits snap' z hz hob hinv' htch')

theorem ts2_phase_cd {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot fuel₁ : ℕ) (hfuel1 : fuel₁ ≤ fsQ q) (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (b : Bool)
    (Post : List Bool → RAMSnapshot numRegs → Prop) (hNE : ShortAnsNonemptyAt W_ext bAns) (Uq : I_ext.Tag → Prop)
    (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_cd : QueriesIn Uq RL.chDone)
    (hQ1 : RL.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLC : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone))
    (hΔC : (fsRatchetCCC ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * RL.chDone.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenC : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.chDone) (compLen E EC RL.chDone) (compReq E EC RL.chDone) (exactXSum A E EC RL.chDone) RL.chDone)
    (hCanonC : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.chDone) (compLen E EC RL.chDone) (compReq E EC RL.chDone) (exactXSum A E EC RL.chDone) RL.chDone)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ (fuel₁ + fsQ q + 1) snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone (.cons st (.cons b .nil))) (hXCLe : exactXSum A E EC RL.chDone (.cons st (.cons b .nil)) ≤ 0)
    (hWireC : WireQDom I_ext A Q_dom (wireEval RL.chDone (.cons st (.cons b .nil)))) (hPost : ∀ outBits snap',
    InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ (fsQ q) snap' st →
    (∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) → Post outBits snap') :
    let hw0 := pos_of_ramWordWindow hWin
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    RAMPhaseHaltsStepAt W_ext w R_tight.chDoneP R_tight.tCD qTot (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap [b] ∧
    RAMPhaseCanonQueriesWhere W_ext w qBufOK R_tight.chDoneP R_tight.tCD bAns snap [b] ∧
    ∃ (β : Type) (mapOut : _ → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop), PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A R_tight.chDoneP R_tight.tCD snap [b]
    RL.chDone (.cons st (.cons b .nil)) mapOut Rel := by
  intro hw0 ccI ccP ccC ccR ccO ccF rc_tight R_tight
  have hw192 : w ≤ 192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hb_enc : BitCodec.encode b = [b] := by cases b <;> rfl
  have hInC : InOK w (fsHB ℓ n_red) [b] := ts2_inOK_small hWin (by simp)
  let ρ_C : Env [RL.σ, .bool] := .cons st (.cons b .nil)
  have hPcd := nativeRC2_compilePhase_cd (w := w) E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesC := fsRatchetCCC_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n_red) (fun bs' b' => bs' = BitCodec.encode b')
    (fun bs' b' hb' => ⟨hb', by rw [show bs'.length = 1 by rw [hb', encode_bool_length]]; dsimp only [sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_cd_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0)
  have hlC := (ts2_toGenOKC hGenC).1 [0, 1] fsDst (ccC.desLen .bool + 5)
  have hblkSC := blockAt_rc2_cd_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlC
  have hSerC0 := fsRatchetCCC_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSC
  have hSerCHB := fsRatchetCCC_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none _ _ (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSC
  have hDC := hDesC.1; have hSC := hSerCHB.toSerNatOKP; rw [hPcd] at hDC hSC
  have hDSC0 := desSerOKG_cdN w RAMMacros.none (aEnc ℓ Pt) A ccC (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) Δ (qF + qF + 1) 0 (compLen E EC RL.chDone)
    (35 * RL.chDone.cost + 0) RL.chDone (compileComp w E EC RL.chDone [0, 1] fsDst (ccC.desLen .bool + 5)) hlC
    (fun bs' b' => bs' = BitCodec.encode b') (fun _ => ()) (fun _ => True) (fun bs' _ => bs' = [])
    hWH_16 hLC hΔC hDC (fuel₁ + qF + 1) qF (by omega) (by omega) snap st hinv [b] b hInC hb_enc.symm (fun _ _ => trivial) hSC (fun _ _ _ _ => rfl)
  rw [← hPcd] at hDSC0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.cd RL.chDone 0 qTot B_rc2 hBank snap [b] ρ_C _ _
    (fun _ snap' => InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ qF snap' st)
    Post hNE Uq hPA_left hU_cd hQ1 hGenC hCanonC hXCLe hFitsC hWireC hDSC0 (fun _ _ _ _ h => h.2)
    (fun {outBits c_end} => nativeRC2_cd_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLC hΔC hfuel1 ⟨hinv, htch⟩ hDSC0 hInC hb_enc.symm hDesC (fun _ _ => trivial) hSerC0 hXCLe hGenC hFitsC R_tight.tCD hdstB (outBits := outBits) (c_end := c_end))
    hPost

theorem ts2_phase_fin {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {ιE : Type} (W_ext : OracleSpec ιE) [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)} [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')] (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {rIn : Ty (atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI_t xP_t xR_t qTot k : ℕ) (hk : k ≤ fsQ q) (snap : RAMSnapshot numRegs) (st : RL.σ.denote) (b : Bool) (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Prop) (hPA_left : ∀ g x' y', Uq g → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y') (hU_fin : QueriesIn Uq RL.finish)
    (hQ1 : RL.finish.queries (fun _ => 1) (fun _ => 0) ≤ qTot) (hLF : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish))
    (hΔF : (fsRatchetCCF ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * RL.finish.cost + 0) ≤ fsRatchetDelta ℓ n_red q)
    (hGenF : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.finish) (compLen E EC RL.finish) (compReq E EC RL.finish) (exactXSum A E EC RL.finish) RL.finish)
    (hCanonF : GenCanonC (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) A 35
    (compileComp w E EC RL.finish) (compLen E EC RL.finish) (compReq E EC RL.finish) (exactXSum A E EC RL.finish) RL.finish)
    (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) RL.σ k snap st)
    (htch : ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q)
    (hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b (.cons () .nil)))) (hXFLe : exactXSum A E EC RL.finish (.cons st (.cons b (.cons () .nil))) ≤ 0)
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
  have hw192 : w ≤ 192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  obtain ⟨hBank, _, hWH_16, hB_16⟩ := adv2_hmax_bounds hWin hℓ hW
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hdstB : fsFB ℓ n_red + fsDst < B_rc2 :=
    fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB_16)
  have hdst2 : 2 < fsDst := by decide
  have hb_enc : BitCodec.encode b = [b] := by cases b <;> rfl
  have hInF : InOK w (fsHB ℓ n_red) [b] := ts2_inOK_small hWin (by simp)
  let ρ_F : Env [RL.σ, .bool, .unit] := .cons st (.cons b (.cons () .nil))
  have hPfin := nativeRC2_compilePhase_fin (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  have hDesF := fsRatchetCCF_desOKT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 hPtEq RAMMacros.none _ 0
    (fsHB ℓ n_red) (fun bs' bu => bs' = BitCodec.encode bu.1)
    (fun bs' ⟨b', _⟩ hb' => ⟨hb', by
      rw [show bs'.length = 1 by rw [hb', encode_bool_length]]
      dsimp only [sLayPt, ndesTD, layK]; omega⟩)
    (blockAt_rc2_fin_des w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      xI_t xP_t 0 xR_t 0 0)
  have hlF := (ts2_toGenOKC hGenF).1 [0, 1, 2] fsDst (ccF.desLen (.prod .bool .unit) + 11)
  have hblkSF := blockAt_rc2_fin_ser w E EC RL ccI ccP ccC ccR ccO ccF (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 hlF
  have hSerF0 := fsRatchetCCF_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none _ _ 0
    (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSF
  have hSerFHB := fsRatchetCCF_serNatOKPT (ℓ := ℓ) (spec := wireSpec I_ext) hw0 RAMMacros.none _ _
    (fsHB ℓ n_red) (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1)) (Extra := fun _ => True) hblkSF
  have hDF := hDesF.1; have hSF := hSerFHB.toSerNatOKP; rw [hPfin] at hDF hSF
  have hDSF0 := desSerOKG_fin2N w RAMMacros.none (aEnc ℓ Pt) A ccF (fsFB ℓ n_red) (fsHB ℓ n_red)
    fsDst (compReq E EC RL.finish) Δ (qF + qF + 1) 0 (compLen E EC RL.finish)
    (35 * RL.finish.cost + 0) RL.finish
    (compileComp w E EC RL.finish [0, 1, 2] fsDst (ccF.desLen (.prod .bool .unit) + 11)) hlF
    (fun bs' bu => bs' = BitCodec.encode bu.1) (nativeWire false).decodeOut (fun _ => True)
    (fun bs' v => bs' = BitCodec.encode v)
    hWH_16 hLF hdst2 hΔF hDF k (by omega) snap st hinv [b] b () hInF hb_enc.symm
    (fun _ _ => trivial) hSF
    (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  rw [← hPfin] at hDSF0
  exact ts2_close_phase W_ext hw0 e bAns A Q_dom qBufOK E EC rc_tight.fin RL.finish 0 qTot B_rc2
    hBank snap [b] ρ_F _ _ (fun _ _ => True) (fun _ _ => True) hNE Uq hPA_left hU_fin hQ1 hGenF
    hCanonF hXFLe hFitsF hWireF hDSF0 (fun _ _ _ _ _ => trivial)
    (fun {outBits c_end} => nativeRC2_fin_touched_lt e bAns E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0 Δ qF qF hB_16 hWH_16 hLF hdst2 hΔF
      hk ⟨hinv, htch⟩ hDSF0 hInF hb_enc.symm hDesF (fun _ _ => trivial) hSerF0 hXFLe hGenF hFitsF
      R_tight.tFin hdstB (outBits := outBits) (c_end := c_end))
    (fun _ _ _ _ => trivial)

/-! ## §3. Shared Two-Stage Depth, Lift, `elimDyn` Transfer, & `exactXSum` Helpers -/

theorem twoStageRed_mk_eq_phases {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ} {I : Iface S T} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ)}
    {p₁ p₂ : Comp O I [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ)))}
    {cd₁ cd₂ : Comp O I [σ, aOut] ch} {r₁ r₂ : Comp O I [σ, π, rIn2] (.prod Cd.R σ)}
    {po₁ po₂ : Comp O I [σ, Cd.Q] (.prod Cd.R σ)} {f₁ f₂ : Comp O I [σ, aOut, rIn2] out}
    (h : ({ σ := σ, π := π, init := i₁, handlePre := p₁, chDone := cd₁, resume := r₁, handlePost := po₁, finish := f₁ } :
        TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
      { σ := σ, π := π, init := i₂, handlePre := p₂, chDone := cd₂, resume := r₂, handlePost := po₂, finish := f₂ }) :
    i₁ = i₂ ∧ p₁ = p₂ ∧ cd₁ = cd₂ ∧ r₁ = r₂ ∧ po₁ = po₂ ∧ f₁ = f₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ts2_hQok {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (t : (FsPubG Pt ℓ).Domain) (htQ : sessPubQPred ℓ n_red t) :
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
    66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤ fsOtherTD ℓ n_red - 108 := by
  have hw192 : w ≤ 192 := hWin.2; have htP := sessPubQPred_to_pubQIn hWin htQ
  have hbs := sessPubQPred_encode_le htQ; have hin := inOK_fsHB_of_le hWin hℓ hW hbs
  have hvf := valFitsW_of_layEnc_flat (fsRatchetQL ℓ Pt) _ (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt))
    (fsRatchetQLOfQ t) (by rw [fsRatchetQL_layEnc]; exact hin.1) (natLeavesFit_fsRatchetQLOfQ t htP.2.2)
  have hdc := flatDesConst_fsRatchetQL_le (ℓ := ℓ) (Pt := Pt)
  exact ⟨hin, hvf, by dsimp only [sessQueryMaxPub, fsOtherTD] at hbs ⊢; omega⟩

theorem ovE_sampleIdeal_ret_le_2500 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
       .pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT a) (.var (.succ .zero)))
         (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))) (.var .zero))
         (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
  refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
  have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
  have hser := signalEncodeSerOnlyExpr_size C ℓ encT
  have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
  simp only [Expr.size] at hhdr hsalt; simp only [Expr.size, exprWkTop1_size]; omega

local macro "ts2_db_close" : tactic =>
  `(tactic| exact ⟨by dsimp only [cDepth, eDepth]
                      simp only [max_add_right_local, add_max_right_local,
                        Nat.add_assoc, Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
                      omega,
    by dsimp only [cBranches, eBranches]
       simp only [add_max_right_local,
         Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
       omega⟩)

local notation "HSig" CK:arg MK:arg AD:arg M:arg C:arg => fsSig CK MK AD Unit M C

local notation "HSamp" CK:arg MK:arg AD:arg M:arg C:arg =>
  unifSamplers (S := fsSig CK MK AD Unit M C) fsStateSampleSort (fun _ => 1)

local notation "hybOps" CK:arg MK:arg AD:arg M:arg C:arg ae:arg G:arg kPRG:arg kAEAD:arg =>
  Ops.sum
    (prgOps (S := fsSig CK MK AD Unit M C)
      (Ty.prod Ty.nat (bt FSort.ss)) (Ty.prod (bt FSort.ss) (bt FSort.rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) kPRG)
    (otccaOps (S := fsSig CK MK AD Unit M C)
      (bt FSort.rs) (Ty.prod Ty.nat (bt FSort.ad)) (bt FSort.ad)
      (bt FSort.msg) (bt FSort.ct) ae kAEAD Ty.unit (fun _ => ()))

theorem hybHandlePreC_cDepth_cBranches_le {CK MK AD M C' : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C']
    (ae : AEADScheme MK (ℕ × AD) M C') (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig CK MK AD M C') T}
    (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (sampId : ∀ {Δ}, Expr (hybOps CK MK AD M C' ae G kPRG kAEAD) Δ (.prod .nat (.base .ad)) →
      Comp (hybOps CK MK AD M C' ae G kPRG kAEAD) (I₀.withSamp (HSamp CK MK AD M C')) Δ (.base .ct))
    (sEncOpt : Option (∀ {Δ}, Expr (hybOps CK MK AD M C' ae G kPRG kAEAD) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (hybOps CK MK AD M C' ae G kPRG kAEAD) (I₀.withSamp (HSamp CK MK AD M C')) Δ (.base .ct)))
    (sDecOpt : Option (∀ {Δ}, Expr (hybOps CK MK AD M C' ae G kPRG kAEAD) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (hybOps CK MK AD M C' ae G kPRG kAEAD) (I₀.withSamp (HSamp CK MK AD M C')) Δ (.opt (.base .msg))))
    {dE bE dD bD : ℕ} (hdE : 25 ≤ dE) (hdD : 25 ≤ dD)
    (hEncIdx : ∀ {Δ}, cDepth (encIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sampId sEncOpt (Γ := Δ)) ≤ dE ∧
      cBranches (encIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sampId sEncOpt (Γ := Δ)) ≤ bE)
    (hDecIdx : ∀ {Δ}, cDepth (decIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sDecOpt (Γ := Δ)) ≤ dD ∧
      cBranches (decIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sDecOpt (Γ := Δ)) ≤ bD) :
    cDepth (hybHandlePreC (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sampId sEncOpt sDecOpt) ≤ max dE dD + 45 ∧
    cBranches (hybHandlePreC (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sampId sEncOpt sDecOpt) ≤ max (max bE bD) 5 := by
  have hGenStep : ∀ {Δ}, cDepth (genStepKcBody (I₀ := I₀) ae G kPRG kAEAD (Γ := Δ)) ≤ 20 ∧
      cBranches (genStepKcBody (I₀ := I₀) ae G kPRG kAEAD (Γ := Δ)) ≤ 1 := fun {Δ} => by
    dsimp only [genStepKcBody, appendKcE, prgGenE, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Expr.v4, Expr.v5, Expr.v6, Expr.v7, cDepth, eDepth, cBranches, eBranches]; exact ⟨by decide, by decide⟩
  have hGenUp : ∀ (jp : ℕ) {Δ} (i : Expr (hybOps CK MK AD M C' ae G kPRG kAEAD) Δ .nat)
      (s : Expr (hybOps CK MK AD M C' ae G kPRG kAEAD) Δ stTy),
      cDepth (genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip jp i s) ≤ max (eDepth i) (eDepth s) + 25 ∧
      cBranches (genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip jp i s) ≤ max (eBranches i) (eBranches s) := by
    intro jp Δ i s; have := eDepth_pos s; have := eBranches_pos s
    dsimp only [genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
    generalize hbs : genStepKcBody (I₀ := I₀) ae G kPRG kAEAD (Γ := _) = bs
    have hbs_b : cDepth bs ≤ 20 ∧ cBranches bs ≤ 1 := hbs ▸ hGenStep
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hPrep : ∀ {Δ}, cDepth (prependNewSkippedBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD maxSkip (Γ := Δ)) ≤ 15 ∧
      cBranches (prependNewSkippedBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD maxSkip (Γ := Δ)) ≤ 1 := fun {Δ} => by
    dsimp only [prependNewSkippedBody, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]; exact ⟨by decide, by decide⟩
  have hRecv : ∀ {Δ}, cDepth (receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot la sDecOpt (Γ := Δ)) ≤ dD + 20 ∧
      cBranches (receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot la sDecOpt (Γ := Δ)) ≤ max bD 2 := fun {Δ} => by
    unfold receiveBody
    dsimp only [skippedContainsE, skippedRemoveE, skippedRemoveBody, withSkippedE,
      hsSkipped, hsRecvIdx, hsLastSent, isCompromisedE, isCompromisedBody, hsCorrAt, orE, callE, callC]
    generalize hg0 : genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) = g0
    generalize hd0 : decIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sDecOpt (Γ := _) = d0
    generalize hd0' : decIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sDecOpt (Γ := _) = d0'
    generalize hp0 : prependNewSkippedBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD maxSkip (Γ := _) = p0
    have hg0_b : cDepth g0 ≤ 31 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]; exact ⟨(hGenUp jPos _ _).1.trans (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp jPos _ _).2.trans (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have hd0_b : cDepth d0 ≤ dD ∧ cBranches d0 ≤ bD := hd0 ▸ hDecIdx
    have hd0'_b : cDepth d0' ≤ dD ∧ cBranches d0' ≤ bD := hd0' ▸ hDecIdx
    have hp0_b : cDepth p0 ≤ 15 ∧ cBranches p0 ≤ 1 := hp0 ▸ hPrep
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; ts2_db_close
  have hSk : ∀ {Δ}, cDepth (senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := Δ)) ≤ 25 ∧
      cBranches (senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := Δ)) ≤ 1 := fun {Δ} => by
    dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
      hsLastSent, prgGenE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]; exact ⟨by decide, by decide⟩
  have hCs : ∀ {Δ}, cDepth (corruptSenderBody (I₀ := I₀) ae G kPRG kAEAD qR la (Γ := Δ)) ≤ 35 ∧
      cBranches (corruptSenderBody (I₀ := I₀) ae G kPRG kAEAD qR la (Γ := Δ)) ≤ 2 := fun {Δ} => by
    unfold corruptSenderBody
    generalize hsk0 : senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := _) = sk0
    have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := hsk0 ▸ hSk
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit,
      hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    ts2_db_close
  have hTr : ∀ {Δ}, cDepth (transmitBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := Δ)) ≤ dE + 20 ∧
      cBranches (transmitBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := Δ)) ≤ max bE 2 := fun {Δ} => by
    unfold transmitBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit,
      hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
    generalize hg0 : genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos _ _ = g0
    generalize he0 : encIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sampId sEncOpt (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]; exact ⟨(hGenUp jPos _ _).1.trans (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp jPos _ _).2.trans (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ dE ∧ cBranches e0 ≤ bE := he0 ▸ hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; ts2_db_close
  have hCh : ∀ {Δ}, cDepth (challengeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := Δ)) ≤ dE + 20 ∧
      cBranches (challengeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := Δ)) ≤ max bE 2 := fun {Δ} => by
    unfold challengeBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit,
      hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, isSomeE, callC]
    generalize hg0 : genUpToC (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos _ _ = g0
    generalize he0 : encIdxBody (I := I₀.withSamp (HSamp CK MK AD M C')) ae G kPRG kAEAD mSlot sampId sEncOpt (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]; exact ⟨(hGenUp jPos _ _).1.trans (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp jPos _ _).2.trans (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ dE ∧ cBranches e0 ≤ bE := he0 ▸ hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; ts2_db_close
  have hDl : ∀ {Δ}, cDepth (deliverBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := Δ)) ≤ dD + 35 ∧
      cBranches (deliverBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := Δ)) ≤ max bD 5 := fun {Δ} => by
    unfold deliverBody
    dsimp only [findInTransitE, findInTransitBody, recMatchesE, eqAdE, eqCE, eqME, recIdx, recAd,
      recMsg, recCt, isCompromisedE, isCompromisedBody, challsContainsBody, removeFromTransitE,
      removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
      hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot la sDecOpt (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ dD + 20 ∧ cBranches r0 ≤ max bD 2 := hr0 ▸ hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; ts2_db_close
  have hIj : ∀ {Δ}, cDepth (injectBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := Δ)) ≤ dD + 35 ∧
      cBranches (injectBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := Δ)) ≤ max bD 5 := fun {Δ} => by
    unfold injectBody
    dsimp only [anyInTransitE, anyInTransitBody, recMatchesE, eqAdE, eqCE, recIdx, recAd, recCt,
      isCompromisedE, isCompromisedBody, removeFromTransitE, removeFromTransitBody, maxNatE, orE,
      mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls,
      hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot la sDecOpt (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ dD + 20 ∧ cBranches r0 ≤ max bD 2 := hr0 ▸ hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; ts2_db_close
  unfold hybHandlePreC
  dsimp only [anyUncompInTransitE, anyUncompInTransitBody, isCompromisedE, isCompromisedBody,
    recIdx, hsEnded, hsChalls, hsInTransit, hsCorrAt, orE, callE, callC]
  generalize htr0 : transmitBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := _) = tr0
  generalize hch0 : challengeBody (I₀ := I₀) ae G kPRG kAEAD maxSkip jPos mSlot sampId sEncOpt (Γ := _) = ch0
  generalize hcs0 : corruptSenderBody (I₀ := I₀) ae G kPRG kAEAD qR la (Γ := _) = cs0
  generalize hdl0 : deliverBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := _) = dl0
  generalize hij0 : injectBody (I₀ := I₀) ae G kPRG kAEAD maxSkip qR jPos mSlot la sDecOpt (Γ := _) = ij0
  have htr0_b : cDepth tr0 ≤ dE + 20 ∧ cBranches tr0 ≤ max bE 2 := htr0 ▸ hTr
  have hch0_b : cDepth ch0 ≤ dE + 20 ∧ cBranches ch0 ≤ max bE 2 := hch0 ▸ hCh
  have hcs0_b : cDepth cs0 ≤ 35 ∧ cBranches cs0 ≤ 2 := hcs0 ▸ hCs
  have hdl0_b : cDepth dl0 ≤ dD + 35 ∧ cBranches dl0 ≤ max bD 5 := hdl0 ▸ hDl
  have hij0_b : cDepth ij0 ≤ dD + 35 ∧ cBranches ij0 ≤ max bD 5 := hij0 ▸ hIj
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]; ts2_db_close

theorem hybResumeC_cDepth_cBranches_le {CK MK AD M C' : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C']
    (ae : AEADScheme MK (ℕ × AD) M C') (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig CK MK AD M C') T}
    (maxSkip qR : ℕ) (la : Bool) :
    cDepth (hybResumeC (I₀ := I₀) ae G kPRG kAEAD maxSkip qR la) ≤ 45 ∧
    cBranches (hybResumeC (I₀ := I₀) ae G kPRG kAEAD maxSkip qR la) ≤ 3 := by
  have hSk : ∀ {Δ}, cDepth (senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := Δ)) ≤ 25 ∧
      cBranches (senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := Δ)) ≤ 1 := fun {Δ} => by
    dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
      hsLastSent, prgGenE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]; exact ⟨by decide, by decide⟩
  unfold hybResumeC corruptReceiverResumeBody
  dsimp only [corruptReceiverDBody, chainFromC, chainFromBody, prgGenE,
    mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
  generalize hsk0 : senderKeyBody (I₀ := I₀) ae G kPRG kAEAD qR (Γ := _) = sk0
  have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := hsk0 ▸ hSk
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]; ts2_db_close


theorem fs2Kit_compOps_liftC_hyb {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t) :
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c)) := by
  have hPost : ∀ (o : (atomicFsOps ℓ Pt C encT).Op) (io), K.tbl o = some io →
      ExprOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) io.post := by
    intro o io h; rcases o with _ | (⟨⟩ | symOp)
    · exact nomatch h
    · dsimp only [Fs2LiftKit.tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, Option.map] at h; injection h with h'; subst h'; trivial
    · cases symOp <;> (dsimp only [Fs2LiftKit.tbl, fsTbl, OpQTbl.sum, OpQTbl.none', symTbl, Option.map] at h; injection h with h'; subst h'; trivial)
  have hPre : ∀ o, fsPreOpB C encT o → (K.tbl o).isSome = true ∨ fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) o := by
    rintro (p | (⟨⟩ | symOp)) hp
    · exact Or.inr hp
    · exact Or.inl rfl
    · cases symOp <;> exact Or.inl rfl
  exact (compOps_inlR _ K.Rt _).2 (compOps_liftC (I := K.I₀R) (Emb := K.Emb) (tbl := K.tbl) (stbl := noStbl K.I₀R)
    (tblPostOps_of_some hPost) _ (CompOps.mono hPre _ (compOps_reSampC (fsSampFn ℓ Pt w hw0) _
      (compOps_compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) (exprOps_hybOpMacro_local C encT idOf)
        (fun s => by
          rcases s with s₀ | (_ | _ | (_ | _))
          · exact hSampOps s₀
          all_goals trivial)
        hQueryOps c))))

theorem fs2Kit_lift_twoStage_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (sampM : (s : (I₀_hyb.withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort
            (fun _ => 1))).smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort
            (fun _ => 1))).smp.sTy s)))
    (queryM0 : (g : (I₀_hyb.withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort
            (fun _ => 1))).dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort
            (fun _ => 1))).cod g)))
    (hsamp : ∀ s, sampM s = (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM).sampMacro s)
    (hquery : ∀ g, queryM0 g = (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM).queryMacro g)
    {rIn₁ : Ty (HSig0 Pt ℓ)}
    (pInit : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [rIn₁] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    let M : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
        (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) K.I₀ :=
      { baseTy := hybBaseTy, toDen := hybToDen, opMacro := hybOpMacro C ℓ encT idOf, sampMacro := sampM, queryMacro := queryM0 }
    let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw)
      (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := rIn₁) (fsaeadRatchetCodec ℓ Pt) M
        { σ := stTy, π := .unit, init := pInit, handlePre := pPre, chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧ RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧ RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧ RL.finish = K.liftC (compilePureComp MB pFin) := by
  intro MB M RL
  have hM : M = MB := by
    dsimp only [M, MB, mkHybMacroBundle]
    congr 1
    · funext s; exact hsamp s
    · funext g; exact hquery g
  have hCg : ∀ {Γ t} (p : Comp (HOps0 C ℓ encT idOf)
        (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
      (M₁ M₂ : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
        (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) K.I₀),
      M₁ = M₂ → HEq (K.liftC (compilePureComp M₁ p)) (K.liftC (compilePureComp M₂ p)) := by
    intro _ _ _ _ _ h; subst h; rfl
  exact ⟨eq_of_heq (hCg pInit M MB hM), eq_of_heq (hCg pPre M MB hM), eq_of_heq (hCg pCD M MB hM),
    eq_of_heq (hCg pRes M MB hM), eq_of_heq (hCg pPost M MB hM), eq_of_heq (hCg pFin M MB hM)⟩

theorem fs2Kit_elimDynRed2_phase_eqs {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rIn : Ty (atomicSig ℓ Pt)}
    (R0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    let L := pureOpLiftFs ℓ Pt C encT
    let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 L R0))
    RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
      (.bind (K.liftC ((elimDynComp L R0.init).renameM (ren2 (Γ := [dynInTy rIn]))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
    RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (K.liftC ((elimDynComp L R0.handlePre).renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))
        (.caseSum (.var .zero)
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (K.liftC ((elimDynComp L R0.chDone).renameM (ren3 (Γ := [RL.σ, .bool])))))) ∧
    RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.bind (K.liftC ((elimDynComp L R0.resume).renameM (ren4 (Γ := [RL.σ, RL.π, .unit]))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (K.liftC ((elimDynComp L R0.handlePost).renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (K.liftC ((elimDynComp L R0.finish).renameM (ren4 (Γ := [RL.σ, .bool, .unit]))))))) := by
  intro L RL; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RL, L, Fs2LiftKit.liftC, liftRestRed2, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]

theorem fs2Kit_elimDynRed2_wrappers {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rIn : Ty (atomicSig ℓ Pt)}
    (R0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    let L := pureOpLiftFs ℓ Pt C encT
    let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 L R0))
    let wrap {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
        (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t) :=
      K.liftC ((elimDynComp L c).renameM ren)
    (RL.init.cost ≤ (wrap (ren2 (Γ := [dynInTy rIn])) R0.init).cost + 50 ∧
     RL.handlePre.cost ≤ (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R0.handlePre).cost + 50 ∧
     RL.chDone.cost ≤ (wrap (ren3 (Γ := [RL.σ, .bool])) R0.chDone).cost + 50 ∧
     RL.resume.cost ≤ (wrap (ren4 (Γ := [RL.σ, RL.π, .unit])) R0.resume).cost + 50 ∧
     RL.handlePost.cost ≤ (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R0.handlePost).cost + 50 ∧
     RL.finish.cost ≤ (wrap (ren4 (Γ := [RL.σ, .bool, .unit])) R0.finish).cost + 50) ∧
    (∀ wTag : K.padI.Tag → ℕ,
      RL.init.queries wTag (fun _ => 0) = (wrap (ren2 (Γ := [dynInTy rIn])) R0.init).queries wTag (fun _ => 0) ∧
      RL.handlePre.queries wTag (fun _ => 0) = (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R0.handlePre).queries wTag (fun _ => 0) ∧
      RL.chDone.queries wTag (fun _ => 0) = (wrap (ren3 (Γ := [RL.σ, .bool])) R0.chDone).queries wTag (fun _ => 0) ∧
      RL.resume.queries wTag (fun _ => 0) = (wrap (ren4 (Γ := [RL.σ, RL.π, .unit])) R0.resume).queries wTag (fun _ => 0) ∧
      RL.handlePost.queries wTag (fun _ => 0) = (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R0.handlePost).queries wTag (fun _ => 0) ∧
      RL.finish.queries wTag (fun _ => 0) = (wrap (ren4 (Γ := [RL.σ, .bool, .unit])) R0.finish).queries wTag (fun _ => 0)) := by
  intro L RL wrap
  obtain ⟨hI, hP, hC, hR, hO, hF⟩ := fs2Kit_elimDynRed2_phase_eqs K R0
  dsimp only [RL, liftRestRed2, reSampR2, elimDynRed2] at hI hP hC hR hO hF ⊢
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun wTag => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hI]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · rw [hP]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v4]; omega
  · rw [hC]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v2]; omega
  · rw [hR]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v3, Expr.v4]; omega
  · rw [hO]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]; omega
  · rw [hF]; simp only [L, wrap, Comp.cost, Expr.cost, Expr.v0, Expr.v3]; omega
  · rw [hI]; simp only [L, wrap, Comp.queries, Nat.zero_add, Nat.add_zero]
  · rw [hP]; simp only [L, wrap, Comp.queries, Nat.zero_add, Nat.add_zero, max_self]
  · rw [hC]; simp only [L, wrap, Comp.queries, Nat.zero_add]
  · rw [hR]; simp only [L, wrap, Comp.queries, Nat.zero_add, Nat.add_zero]
  · rw [hO]; simp only [L, wrap, Comp.queries, Nat.zero_add, Nat.add_zero]
  · rw [hF]; simp only [L, wrap, Comp.queries, Nat.zero_add]

theorem fs2Kit_layoutOK_of_elimDyn2 {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hReqC : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t), compReq E K.EC cm ≤ 7 * cDepth cm)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧
      noLIdsC R_ext.chDone = true ∧ noLIdsC R_ext.resume = true ∧
      noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true)
    (hDep : let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
      cDepth R0.init ≤ 450 ∧ cDepth R0.handlePre ≤ 450 ∧ cDepth R0.chDone ≤ 450 ∧
      cDepth R0.resume ≤ 450 ∧ cDepth R0.handlePost ≤ 450 ∧ cDepth R0.finish ≤ 450) :
    let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.init) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.handlePre) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.chDone) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.resume) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.handlePost) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC RL.finish) := by
  intro RL
  have hTop : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t), cDepth cm ≤ 920 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E K.EC (K.liftC cm)) := fun cm hcm => by
    have h1 := cDepth_liftC_le K.I₀R K.Emb K.tbl (fsTbl_postE_eDepth_le C encT K.pe) (reSampC (fsSampFn ℓ Pt w hw0) cm)
    rw [cDepth_reSampC] at h1
    have hcd : cDepth (K.liftC cm) ≤ 4600 := by dsimp only [Fs2LiftKit.liftC]; rw [cDepth_inlR]; omega
    have h2 : compReq E K.EC (K.liftC cm) ≤ 32300 := (hReqC _).trans (by omega)
    dsimp only [LayoutOK, fsHB, fsFB, fsDst]; omega
  have hE := fun {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t)
      (hno : noLIdsC c = true) (hd : cDepth (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey c) ≤ 450) =>
    (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey c hno).trans (Nat.mul_le_mul_left 2 hd)
  refine ⟨hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init ?_,
    hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre ?_,
    hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone ?_,
    hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume ?_,
    hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost ?_,
    hTop (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish ?_⟩
  · have h0 := hE _ hNo.1 hDep.1
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.init)
      (ren2 (Γ := [dynInTy rIn]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v1, Expr.v2]; omega
  · have h0 := hE _ hNo.2.1 hDep.2.1
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePre)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v4]; omega
  · have h0 := hE _ hNo.2.2.1 hDep.2.2.1
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.chDone)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2]; omega
  · have h0 := hE _ hNo.2.2.2.1 hDep.2.2.2.1
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.resume)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), R_ext.π, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3, Expr.v4]; omega
  · have h0 := hE _ hNo.2.2.2.2.1 hDep.2.2.2.2.1
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePost)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v3]; omega
  · have h0 := hE _ hNo.2.2.2.2.2 hDep.2.2.2.2.2
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.finish)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3]; omega

theorem fs2Kit_elimDyn_transfer {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hWin : RAMWordWindow w) (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t)
    (hno : noLIdsC c = true) (ρ_st : Env Γ) (ρ_dyn : Env Δ)
    (hren : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ_dyn.get (ren v) = (appendEnv ρ_st (.cons (idA, idB) .nil)).get v) :
    let L := pureOpLiftFs ℓ Pt C encT
    let c_dyn := K.liftC ((elimDynComp L c).renameM ren)
    let c_st := K.liftC (instDynComp L idA idB c)
    (compFitsW w (aEnc ℓ Pt) K.A c_st ρ_st → compFitsW w (aEnc ℓ Pt) K.A c_dyn ρ_dyn) ∧
    gsupp K.padI K.A (wireEval c_dyn ρ_dyn) = gsupp K.padI K.A (wireEval c_st ρ_st) ∧
    exactXSum K.A E K.EC c_dyn ρ_dyn ≤ exactXSum K.A E K.EC c_st ρ_st := by
  intro L c_dyn c_st
  let emb := pureOpEmbFs ℓ Pt C encT; let f := fsSampFn ℓ Pt w hw0
  let c_rs := reSampC f c; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let A₀ : AnsPred I_wq := fun g x y => K.A (.inl g) x y
  have hfin₀ : GsuppFiniteAll I_wq A₀ := gsuppFiniteAll_unpad (O := atomicFsOps ℓ Pt C encT) I_wq K.Rt K.A K.hfin
  have hc_dyn_eq : c_dyn = Comp.inlR I_wq K.Rt ((liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R) (elimDynComp L c_rs)).renameM ren) := by
    dsimp only [c_dyn, Fs2LiftKit.liftC]
    rw [reSampC_renameM, reSampC_elimDynComp, liftC_noStbl_renameM K.I₀R K.Emb K.tbl K.tbl_postE_renameM ren _]
  have hc_st_eq : c_st = Comp.inlR I_wq K.Rt (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R) (instDynComp L idA idB c_rs)) := by
    dsimp only [c_st, Fs2LiftKit.liftC]; rw [reSampC_instDynComp]
  refine ⟨fun hfit => ?_, ?_, ?_⟩
  · rw [hc_dyn_eq]; rw [hc_st_eq] at hfit
    exact (compFitsW_inlR_iff (I := I_wq) (Rt := K.Rt) w (aEnc ℓ Pt) K.A _ ρ_dyn).mpr
      ((compFitsW_renameM_iff (I := I_wq) w (aEnc ℓ Pt) A₀ ren _ hren).mpr
        (compFitsW_liftC_elimDynComp emb hWin K.I₀R K.Emb K.tbl (noStbl K.I₀R) (fun _ => rfl) A₀ idA idB c_rs ρ_st
          ((compFitsW_inlR_iff (I := I_wq) (Rt := K.Rt) w (aEnc ℓ Pt) K.A _ ρ_st).mp hfit)))
  · rw [hc_dyn_eq, hc_st_eq]
    refine (gsupp_inlR_eq I_wq K.Rt K.A _ ρ_dyn).trans (Eq.trans ?_ (gsupp_inlR_eq I_wq K.Rt K.A _ ρ_st).symm)
    rw [wireEval_renameM_eq ren _ hren, wireEval_liftC_elimDynComp_eq emb K.I₀R K.Emb K.tbl (noStbl K.I₀R) (fun _ => rfl) idA idB c_rs ρ_st]
  · rw [hc_dyn_eq, hc_st_eq]
    refine (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ ρ_dyn).trans_le (le_trans ?_ (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ ρ_st).symm.le)
    exact (exactXSum_renameM_eq (I := I_wq) A₀ E (unpadEC I_wq K.Rt K.EC) ren _ hren).trans_le
      (exactXSum_liftC_elimDynComp_noLIds_le emb K.I₀R K.Emb K.tbl (noStbl K.I₀R) (fun _ => rfl) A₀ hfin₀ E
        (unpadEC I_wq K.Rt K.EC) idA idB c_rs ((noLIdsC_reSampC f c).trans hno) ρ_st)

theorem fs2Kit_cost_elimDyn_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t) (hno : noLIdsC c = true) :
    (K.liftC ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)).cost ≤
      (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)).cost := by
  dsimp only [Fs2LiftKit.liftC]
  rw [cost_inlR, cost_inlR, reSampC_renameM, reSampC_elimDynComp, reSampC_instDynComp,
    liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ren _, Comp.renameM_cost]
  exact cost_liftC_elimDynComp_noLIds_le (pureOpEmbFs ℓ Pt C encT) _ _ _ _ (fun _ => rfl) idA idB _ ((noLIdsC_reSampC _ c).trans hno)

theorem fs2Kit_queries_elimDyn_eq {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (idA idB : IdentityKey)
    (wTag : K.padI.Tag → ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t) :
    (K.liftC ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)).queries wTag (fun _ => 0) =
      (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)).queries wTag (fun _ => 0) := by
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  dsimp only [Fs2LiftKit.liftC]
  refine (queries_inlR_zero_samp I_wq K.Rt wTag _).trans (Eq.trans ?_ (queries_inlR_zero_samp I_wq K.Rt wTag _).symm)
  rw [reSampC_renameM, reSampC_elimDynComp, reSampC_instDynComp, liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ren _]
  exact (queries_renameM_eq (fun g => wTag (.inl g)) (fun _ => 0) ren _).trans
    (liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) _ _ _ _ (emb_qFree_pure (pureOpEmbFs ℓ Pt C encT) _ (fun _ => rfl)) idA idB _ (fun _ => 0) _)

theorem fs2Kit_hyb_hOK_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hWin : RAMWordWindow w)
    (K : Fs2LiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    {Δ u P Q B} (c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (hok : hybCompOK idOf K sampL queryM P c Q B)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) (hP : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exactXSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c)) ρ ≤ B := by
  obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC
    (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c))
    (fs2Kit_compOps_liftC_hyb idOf K sampL queryM hSampOps hQueryOps c)
  exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans (hok.dyn ρ hP hρ))

theorem fs2Kit_hyb_callPair_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Δ u v outT} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
    (body : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (u :: Δ) v)
    (retE : Expr (HOps0 C ℓ encT idOf) (v :: Δ) outT) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    qFree K.tbl (compilePureExpr MB arg) = true → (∀ ρ, exprExtra E (compilePureExpr MB arg) ρ = 0) →
    qFree K.tbl (compilePureExpr MB retE) = true → (∀ ρ, exprExtra E (compilePureExpr MB retE) ρ = 0) →
    ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_arm : ℕ},
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB body)) (.cons ((compilePureExpr MB arg).eval ρ) ρ) ≤ B_arm →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.bind (callC arg body) (.ret retE)))) ρ ≤ B_arm := by
  intro MB hqArg hArgEx hqRet hRetEx ρ B_arm hBody
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hBody0 := (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ _).symm.trans_le hBody
  refine (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ ρ).trans_le ?_
  dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
  rw [liftE_of_qFree _ _ _ _ _ hqArg]; dsimp only [exactXSum, wireEval]
  have hgs1 : gsupp I_wq (fun g x y => K.A (.inl g) x y) (pure ((compilePureExpr MB arg).eval ρ)) = {(compilePureExpr MB arg).eval ρ} := by
    ext z; simp [gsupp, OptionT.run_pure]
  rw [hgs1, Set.image_singleton, csSup_singleton, hArgEx ρ, Nat.zero_add]
  have hsup0 : ∀ S : Set (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v).denote,
      sSup ((fun z => exactXSum (fun g x y => K.A (.inl g) x y) E (unpadEC I_wq K.Rt K.EC)
        (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB retE)) (.cons z ρ)) '' S) = 0 :=
    fun S => Nat.eq_zero_of_le_zero (nat_sSup_le fun _ ⟨z, _, hz⟩ => by subst hz; rw [liftE_of_qFree _ _ _ _ _ hqRet]; exact (hRetEx _).le)
  exact (Nat.add_le_add_left (hsup0 _).le _).trans (by simpa using hBody0)

theorem fs2Kit_hyb_caseStep_exactXSum_eq {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
      Sum.elim (fun x => exactXSum K.A E K.EC (K.liftC (compilePureComp MB l)) (.cons x ρ))
        (fun y => exactXSum K.A E K.EC (K.liftC (compilePureComp MB r)) (.cons y ρ))
        (ρ.get (mapPureVar _ v)) := by
  intro MB; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  refine (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ ρ).trans ?_
  simp (config := { zeta := false }) only [compilePureComp, compilePureExpr, reSampC, liftC,
    qFree, ↓reduceIte, exactXSum, exprExtra, Expr.eval, Nat.zero_add]
  rcases ρ.get (mapPureVar MB.baseTy v) with x | y <;>
    dsimp (config := { zeta := false }) only [Sum.elim] <;> exact (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC _ _).symm

theorem fs2Kit_hyb_cr_hybCompOK {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hWin : RAMWordWindow w)
    (K : Fs2LiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {t0 t1 t2 t3 t5 : Ty (HSig0 Pt ℓ)} :
    hybCompOK idOf K sampL queryM
      (fun _ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [t0, t1, t2, t3, stTy, t5]) => True)
      ((.ite (orE (hsEnded (.fst .v4)) (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE (fsQ q) (.fst .v4))))
        (.ret (.inl (.pair (.inl .none) .v4))) (.ret (.inr (.pair .unit (.pair .unit .v4))))) :
          Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
            [t0, t1, t2, t3, stTy, t5] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
      (fun _ _ => True) 64 := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  refine hybCompOK.weaken_B (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
    (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun ρ4 _ _ => by
      cases ρ4 with | cons v ρ3 => cases ρ3 with | cons r3' ρ2 => cases ρ2 with | cons r2' ρ1 =>
        cases ρ1 with | cons r1' ρ0 => cases ρ0 with | cons s0 ρt =>
          have hAny := exprFitsW_anyUncompInTransitE idOf K sampL queryM hWin (fsQ q) (by omega)
            (st := .fst .v4) (ρ := .cons v (.cons r3' (.cons r2' (.cons r1' (.cons s0 ρt))))) trivial
          dsimp only [orE, hsEnded, hsChalls, Expr.v4, compilePureExpr, mkHybMacroBundle, exprFitsW]
          repeat' first | exact trivial | exact hFit0 | exact hAny | refine ⟨?_, ?_⟩ | split)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ _ => trivial))) (by omega)

/-- Generic 1-stage `SessAdv1Spec` closer from 3 closed banked-RAM phase obligations
(`init`, `handle`, `finish`), shared across `pubRed`, `lWireRed`, `lSaltRed`, and `slot{Salt,Wire}Red`. -/
theorem sessAdv1Spec_of_phases_closed {ℓ w n_red qF qOut cMax tTot : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt]
    {ι₁ ι₂ : Type} (G_in : OracleSpec ι₁) (G_out : OracleSpec ι₂)
    [BitCodec G_in.Domain] [OracleRangeCodec G_in] [BitCodec (Σ q', G_in.Range q')]
    [BitCodec G_out.Domain] [OracleRangeCodec G_out] [BitCodec (Σ q', G_out.Range q')]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (T : OracleRAMTransducer) (qPredIn : G_in.Domain → Prop) (qPredOut : G_out.Domain → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (tInitTight tStepTight tFinTight : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
    (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T.r → Prop)
    (qBuf : ℕ → List Bool → Prop)
    (hqBuf : qBuf = stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut)
    (hr_lo : 6 ≤ T.r) (hr_hi : T.r ≤ 256)
    (hProgBits : ramProgramBits T.initP + ramProgramBits T.handleP + ramProgramBits T.finishP ≤ 2 ^ 55)
    (hProgLen : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42)
    (hTK : T.tStepK = []) (htI : tInitTight ≤ T.tInit) (htS : tStepTight ≤ T.tStep) (htF : tFinTight ≤ T.tFin)
    (hTimeSum : tInitTight + qF * tStepTight + tFinTight ≤ tTot)
    (hqGameSum : Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ qOut)
    (hqPrimSum : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ cMax)
    (hqGI : Q_init.qGame ≤ 4) (hqGS : Q_step.qGame ≤ 2) (hqGF : Q_fin.qGame ≤ 4)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hExSum : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤ 64 * cMax + 4 * (qF + 1) * (n_red + 1))
    (hPhases0 : ∀ x : (IdentityKey × IdentityKey) × Unit,
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w T.initP tInitTight Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap₀ => Inv x qF snap₀) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w qBuf T.initP tInitTight
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out T.initP tInitTight Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv x (fuel + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w T.handleP tStepTight Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' => (outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits) ∧ Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w qBuf T.handleP tStepTight
            (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out T.handleP tStepTight Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv x fuel snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w T.finishP tFinTight Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w qBuf T.finishP tFinTight
          (ansBudgetSum bPrim ansG_out) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out T.finishP tFinTight Q_fin snap [b])) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red qF qOut cMax tTot
      primImpl T qPredIn qPredOut (fun _ _ => True) bPrim := by
  rcases T with ⟨r0, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hr_lo hr_hi hProgBits hProgLen hTK htI htS htF Inv hPhases0 ⊢
  subst hTK; subst hqBuf
  have htS_fuel : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStepTight ≤ stepFuel w tStep [] (gameOf G_in) gq := fun _ _ _ => htS
  have hPhasesSem : ∀ x : (IdentityKey × IdentityKey) × Unit, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w initP tInitTight Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap₀ => Inv x qF snap₀) (RAMSnapshot.empty r0) (BitCodec.encode x) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out initP tInitTight Q_init
          (RAMSnapshot.empty r0) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot r0), Inv x (fuel + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w handleP tStepTight Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits ∧ True ∧ Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out handleP tStepTight Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot r0), Inv x fuel snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w finishP tFinTight Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out finishP tFinTight Q_fin snap [b]) := by
    intro x _
    obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x
    refine ⟨⟨hPI.1, hPI.2.2⟩, fun fuel snap hInv gq hQt hlen => ?_,
      fun fuel snap hInv b => ⟨(hPF fuel snap hInv b).1, (hPF fuel snap hInv b).2.2⟩⟩
    obtain ⟨hHS, _, hQS⟩ := hPS fuel snap hInv gq hQt hlen
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + G_out)
      (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, trivial, h3⟩) hHS, hQS⟩
  exact
    { hr_lo := hr_lo, hr_hi := hr_hi, hProgBits := hProgBits, hProgLen := hProgLen
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le (ansG_in := ansG_in) (n_in := n_in)
        (ansG_out := ansG_out) (dA := ()) (w := w) (qF := qF) (qOut := qOut) (primImpl := primImpl)
        (R := ⟨r0, initP, handleP, finishP, tInit, tStep, tFin, []⟩)
        (qPredIn := qPredIn) (ansPredIn := fun _ _ => True) (bPrim := bPrim)
        (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin) (Inv := Inv)
        htI htS_fuel htF hqGameSum hPhasesSem
      hPhases := ⟨tInitTight, tStepTight, tFinTight, Q_init, Q_step, Q_fin, Inv,
        htI, htS_fuel, htF, hTimeSum, hqPrimSum, hqGI, hqGS, hqGF, hbI, hbS, hbF, hExSum,
        fun x hx => by
          obtain ⟨hPI, hPS, hPF⟩ := hPhases0 x; obtain ⟨hSI, hSS, hSF⟩ := hPhasesSem x hx
          exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _
                (fun _ _ h => ⟨List.eq_nil_of_length_eq_zero (encode_unit_length _), h⟩) hSI.1,
              hPI.2.1, hSI.2⟩,
            fun fuel snap hInv gq hQt hglen =>
              ⟨(hSS fuel snap hInv gq hQt hglen).1,
               (hPS fuel snap hInv gq hQt hglen).2.1,
               (hSS fuel snap hInv gq hQt hglen).2⟩,
            fun fuel snap hInv b =>
              ⟨(hSF fuel snap hInv b).1, (hPF fuel snap hInv b).2.1,
               (hSF fuel snap hInv b).2⟩⟩⟩ }

end Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
