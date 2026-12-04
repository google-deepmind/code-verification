/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and prngSigAt appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import RouterQueryCert, fsAuthCapK, fsAuthCapIn, RouterRInv, LocalRouterIn, and LocalRouterOut appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and EngineWordFit appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import corrECShiftedPaper and implECDFShiftedPaperGen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFCkaShiftedSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Multi-Session Outer `DeliverForge` FS-AEAD Engine & Helper `SubstSrcOK` Certificates (`OuterDFFsEngineSOK`)

**Not trusted.** Provides the shared `SubstSrcOK` combinators, concrete multi-session router
contract (`FsOuterRInv`, `FsOuterQPre`, `FsOuterQPost`), party/record/book invariants (`FsVpInv`,
`FsBookInv`), `outerDFQinOf` unpackers, `Fig8DFROutBound` bridges, shared multi-session pure/monadic
helpers (`tableLookupE`, `sessionsMemE`, `sessionsIdxOfE`, `sessionsLenE`, `sessionsAppendOneE`,
`fsTransFindE`, `fsTransFilterE`, `rangeListC`, `unliftMultiVRE`, `unliftMultiDFVRE`,
`anyExtMultiDFVRE`, `postLeakDFBucketE`), and `SubstSrcOK` engine subroutines (`vSendStep1C`,
`vSendC`, `vRecvStep1C`, `vRecvC`, `commitEC`, `transmitEC`, `challEC`, `deliverEC`, `injectEC`,
`injectECB1`, `injectECGen`, `deliverForgeEC`, `deliverForgeECB1`, `deliverForgeECGen`,
`corrECShiftedPaper`) for `#56` (`SESS-ODF-6`, `B_fs`) and `#59` (`SESS-ODF-9`, `B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (boolEq healedByE isSomeE ltOptE maxN orE otherE pGet pSet posEpoch
  posIdx posTy sendsInE)
open CryptoGames.SM.Construction (Header anyExtMultiDFVRE
  fsMultiDFBucketHsCache fsMultiDFBucketHsTy fsMultiVpTy fsTableEntryTy
  fsTransEntryTy fsTransFilterE fsTransFindE isExtMultiDFEntryE isHonestHdrMultiDFBucketE
  postLeakDFBucketE rangeListC sessionsAppendOneE sessionsIdxOfE sessionsLenE sessionsMemE
  tableLookupE unliftMultiDFEntryE unliftMultiDFVRE unliftMultiEntryE unliftMultiVRE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAuthOKE cChallContainsE cCompContainsE
  cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsEpoch cGsIdx cGsSetStP cGsSetWin cGsSt cGsTL
  cGsTy cGsWin cInTransitE cMustBeCorrectE cRecCt cRecMsg cRecPos cRecTy cRecordE cSafeChE
  cSafeInjE cTrivialB1E cTrivialE challEC commitEC corrDoomE corrECShiftedPaper deliverEC
  deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esSetG esSetH esTy hdrCtEqE
  hdrEqE injectEC injectECB1 injectECGen leakDoomE optNatLit transmitEC vRecvC vRecvStep1C vSendC
  vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTblTy vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV128 BV256 Comp Env Expr FSAEADTag IdKey Iface Ops PlainT PtT Sig Ty U32
  U64 Var atomicFig8Ops atomicSessionOps atomicSig ckaStT fig8HdrT fig8SmCodecDF fsRecvStOfV
  fsRecvStT fsRrDec fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lctV liftRen lpubOfV lpubT
  lpubV wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow
  fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap exprWk1
  fsMultiPureAuxBundle fsaeadMultiAtomicIface liftEnv1 liftEnvFst routerQueryMacro routerStTy
  substExpr substExpr_eval toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8DFQueryFit fsAnsCap
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsSendStOfV_len_eq encode_nat_len_le_124 encode_nat_len_le_of_lt_pow encode_opt_pt_len_le encode_vrTbl_len_le_of_skippedSum fig8DFROutBound_arm0_of_ctLen fig8DFROutBound_arm0_of_fsAnsCap fig8DFROutBound_arm1_accepted_none fig8DFROutBound_arm1_accepted_some fig8DFROutBound_arm1_rejected fig8SmRTSer_bits_arm2_some_eq sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK authOutE_sessOK
  cInTransitE_sessOK exprFitsW_cAcceptE exprFitsW_cAfterCorrShiftedE exprFitsW_cAuthOKE
  exprFitsW_cChallContainsE exprFitsW_cCompContainsE exprFitsW_cCorrAllowedPaperE
  exprFitsW_cEpMgmtE exprFitsW_cMustBeCorrectE exprFitsW_cRecordE exprFitsW_cTrivialB1E
  exprFitsW_cTrivialE exprFitsW_corrDoomE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leN
  exprFitsW_leakDoomE exprFitsW_ltOptE exprFitsW_maxN exprFitsW_optNatLit exprFitsW_orE
  exprFitsW_otherE exprFitsW_pGet exprFitsW_sendsInE exprOps_false_authOutE exprOps_false_cAcceptE
  exprOps_false_cAfterCorrShiftedE exprOps_false_cAuthOKE exprOps_false_cChallContainsE
  exprOps_false_cCompContainsE exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE
  exprOps_false_cMustBeCorrectE exprOps_false_cRecordE exprOps_false_cTrivialB1E
  exprOps_false_cTrivialE exprOps_false_corrDoomE exprOps_false_leakDoomE
  gsOK_cAcceptE gs_valFitsW hdrCtEqE_sessOK hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (exprFitsW_cGsSetWin
  exprFitsW_cSafeInjE exprOps_false_cGsSetWin exprOps_false_cSafeInjE gsOK_cGsSetWin
  pureAux_ret_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cAfterCorrShiftedE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SessOK.liftReE_substExpr_wire
  SubstSrcOK.ret_noOp SubstSrcOK.ret_pureAux prngSigAt toFsMultiCod toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_findB liftReE_fst liftReE_inl liftReE_inr
  liftReE_ite liftReE_letE liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_pair
  liftReE_snd liftReE_some liftReE_sub liftReE_tconst liftReE_tget liftReE_tset liftReE_unit
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (aEnc_bv_len_bv256 aEnc_bv_len_u32
  aEnc_plain_len encode_opt_bytes_le)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap shiftedBfsRecvOpCap
  shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost shiftedFsSendPre
  shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_foldrB pureAux_of_noOps
  pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (SubstOK.of_false env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprFitsW_substExpr exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst liftQFree_of_noOpExpr noOpExpr noOpExpr_compilePureAuxExpr
  noOpExpr_of_isWireOnly noOpExpr_substExpr rangeListBucketC_substOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert initRouterSt_valFitsW)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut RouterRInv
  fig8Ct_in_unpack fsAuthCapIn fsAuthCapK lPubOfExpr_eval_bytes_sum_le localRouterOut_dl_idx_le
  localRouterOut_ij_idx_le sessQueryMaxF8_le_fsAuthCapIn sessSendMaxF8_le_fsAuthCapK
  trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv le_maxWNat_of_fits lpubShp
  maxWNat ofCaps sat_bv256 sat_plain sat_u32 wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (sat_pt_of_len valFitsW_bytes_of_len)

/-! ## §1. `compilePureAuxExpr` Bundle Congruence & `SubstSrcOK` Combinators -/

section BundleCongrAndCombinators

/-- `compilePureAuxExpr` depends only on `fSort` and `opMacro`; therefore `fsMultiPureAuxBundle`
and `fsPureAuxBundle` compile every `Expr` identically! -/
theorem compilePureAuxExpr_fsMulti_eq_fsPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep' qR B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
      (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t),
      compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 sampBV) e =
        compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV) e
  | _, _, .var _ => rfl
  | _, _, .unit => rfl
  | _, _, .bool _ => rfl
  | _, _, .nat _ => rfl
  | _, _, .add a b => congrArg₂ Expr.add
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .sub a b => congrArg₂ Expr.sub
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .mulK k a => congrArg (Expr.mulK k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .divK k a => congrArg (Expr.divK k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .modK k a => congrArg (Expr.modK k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .lt a b => congrArg₂ Expr.lt
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .eqN a b => congrArg₂ Expr.eqN
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .not a => congrArg Expr.not
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .and a b => congrArg₂ Expr.and
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .ite c a b =>
      have hc := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV c
      have ha := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a
      have hb := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b
      by simp only [compilePureAuxExpr, hc, ha, hb]; rfl
  | _, _, .pair a b => congrArg₂ Expr.pair
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .fst a => congrArg Expr.fst
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .snd a => congrArg Expr.snd
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .inl a => congrArg Expr.inl
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .inr a => congrArg Expr.inr
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .none => rfl
  | _, _, .some a => congrArg Expr.some
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .caseOpt e n s =>
      have he := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV e
      have hn := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV n
      have hs := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV s
      by simp only [compilePureAuxExpr, he, hn, hs]; rfl
  | _, _, .caseSum e l r =>
      have he := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV e
      have hl := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV l
      have hr := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV r
      by simp only [compilePureAuxExpr, he, hl, hr]; rfl
  | _, _, .letE e b => congrArg₂ Expr.letE
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV e)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .op _ a =>
      have ha := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a
      by simp only [compilePureAuxExpr, ha]; rfl
  | _, _, .nil => rfl
  | _, _, .cons a b => congrArg₂ Expr.cons
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .len a => congrArg Expr.len
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .take a b => congrArg₂ Expr.take
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .appendL k a b => congrArg₂ (Expr.appendL k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .findB k a b => congrArg₂ (Expr.findB k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .anyB k a b => congrArg₂ (Expr.anyB k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .mapB k a b => congrArg₂ (Expr.mapB k)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .foldrB k a b c =>
      have ha := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a
      have hb := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b
      have hc := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV c
      by simp only [compilePureAuxExpr, ha, hb, hc]; rfl
  | _, _, .tconst a => congrArg Expr.tconst
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
  | _, _, .tget a b => congrArg₂ Expr.tget
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a)
      (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b)
  | _, _, .tset a b c =>
      have ha := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV a
      have hb := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV b
      have hc := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 sampBV c
      by simp only [compilePureAuxExpr, ha, hb, hc]; rfl


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Vacuous `SubstSrcOK` discharge when `P` is contradictory (`0` work, `0` elaboration of `c`). -/
theorem SubstSrcOK.of_false
 {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
 {I₁ : Iface S₁ T₁} {I₂ : Iface (sSig) T₁}
 {auxT rStTy : Ty (sSig)}
 (M : PureAuxBundle S₁ (sSig) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
 {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (sSig))},
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
 Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
 {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
 [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
 {Γ : List (Ty S₁)} {Δ : List (Ty (sSig))} {t : Ty S₁}
 {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
 {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
 (hFalse : ∀ ρ, P ρ → False) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl envMap rExpr P c Q B :=
  .direct (SubstOK.of_false hFalse (compilePureAuxComp M c) B)

/-- Pointwise `SubstSrcOK` constructor: fixes concrete `ρ₀ : Env Δ` with `P ρ₀` and
`EnvFitsW w (aEnc ℓ Pt) ρ₀`, collapsing environment quantification and exposing `ValFitsW` on all
bound variables at zero cost. -/
theorem SubstSrcOK.pointwise
 {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
 {I₁ : Iface S₁ T₁} {I₂ : Iface (sSig) T₁}
 {auxT rStTy : Ty (sSig)}
 (M : PureAuxBundle S₁ (sSig) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
 {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (sSig))},
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
 Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
 {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
 [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
 {Γ : List (Ty S₁)} {Δ : List (Ty (sSig))} {t : Ty S₁}
 {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
 {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
 (h : ∀ ρ₀ : Env Δ, P ρ₀ → EnvFitsW w (sEnc) ρ₀ → SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl envMap rExpr
 (fun ρ => ρ = ρ₀) c (fun _ y => Q ρ₀ y) B) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl envMap rExpr P c Q B :=
  .direct (.direct {
    fits := fun ρ hp hρ => (h ρ hp hρ).sessOK.fits ρ rfl hρ
    post := fun ρ hp hρ y hy => (h ρ hp hρ).sessOK.post ρ rfl hρ y hy
    dyn := fun ρ hp hρ => (h ρ hp hρ).sessOK.dyn ρ rfl hρ
  })

/-- `SubstSrcOK.ret` on `fsMultiPureAuxBundle` directly from a `SessOK` proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.ret_fsPure
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))} {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 (hwR : isWireOnly rExpr = true)
 {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
 {e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t}
 {Q₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
 {P : Env Δ → Prop}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {B : ℕ}
 (he : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e))
 Q₀ B)
 (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → P₀ (evalEnvMap envMap ρ))
 (hPost : ∀ ρ y, P ρ → EnvFitsW w (sEnc) ρ → Q₀ (evalEnvMap envMap ρ) y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ret e) Q B := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact SubstSrcOK.ret_pureAux _ hwEnv hwR (hEq.symm ▸ he) hPre hPost

/-- `SubstSrcOK.ite` from a `SessOK` boolean guard proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.ite_fsPure
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))} {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
 {b : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool}
 {Qb₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Bool → Prop}
 {P : Env Δ → Prop}
 {c d : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {Bb Bc Bd : ℕ}
 (hb : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) b))
 Qb₀ Bb)
 (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → P₀ (evalEnvMap envMap ρ))
 (hc : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr (fun ρ => P ρ ∧ Qb₀ (evalEnvMap envMap ρ) true) c Q Bc)
 (hd : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr (fun ρ => P ρ ∧ Qb₀ (evalEnvMap envMap ρ) false) d Q Bd) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ite b c d) Q (Bb + max Bc Bd) := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) b
  have hb' : SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) b)))
      (fun ρ v => Qb₀ (evalEnvMap envMap ρ) v) Bb := by
    have h0 := SessOK.liftReE_substExpr_wire envMap hwEnv (hEq.symm ▸ hb)
    exact {
      fits := fun ρ hp hρ => h0.fits ρ (hPre ρ hp hρ) hρ
      post := fun ρ hp hρ y hy => h0.post ρ (hPre ρ hp hρ) hρ y hy
      dyn := fun ρ hp hρ => h0.dyn ρ (hPre ρ hp hρ) hρ
    }
  exact .ite hb' hc hd

/-- `0`-work `SubstSrcOK.ite` for op-free `b` (`noOpExpr b = true`), recording exact boolean
equalities in both branches! -/
theorem SubstSrcOK.ite_noOp_fs
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))} {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P : Env Δ → Prop}
 (b : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
 {c d : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {Bc Bd : ℕ}
 (hbNo : noOpExpr b = true)
 (hbFit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) b)
 (evalEnvMap envMap ρ))
 (hc : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr
 (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) b).eval
 (evalEnvMap envMap ρ) = true) c Q Bc)
 (hd : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr
 (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) b).eval
 (evalEnvMap envMap ρ) = false) d Q Bd) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ite b c d) Q (max Bc Bd) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) b
  have hSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M b)) = true :=
    noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _
      (noOpExpr_compilePureAuxExpr M b hbNo)
  have hbSess : SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M b)))
      (fun ρ v => (compilePureAuxExpr MP b).eval (evalEnvMap envMap ρ) = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hSubNo)
      (fun ρ hp hρ => exprFitsW_substExpr w (sEnc) envMap _ ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w (sEnc) _ (hwEnv v) ρ)
        (hEq.symm ▸ hbFit ρ hp hρ))
      (fun ρ _ _ => by
        dsimp only [M, MP]
        rw [hEq, substExpr_eval])
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hSubNo ρ))
  exact (SubstSrcOK.ite hbSess hc hd).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `SubstSrcOK.caseOpt` from a `SessOK` scrutinee proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.caseOpt_fsPure
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {a t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
 {e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt a)}
 {Qe₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
 Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
 {P : Env Δ → Prop}
 {n : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ t}
 {s : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) (a :: Γ) t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {Be Bn Bs : ℕ}
 (he : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e))
 Qe₀ Be)
 (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → P₀ (evalEnvMap envMap ρ))
 (hn : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr (fun ρ => P ρ ∧ Qe₀ (evalEnvMap envMap ρ) none) n Q Bn)
 (hs : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 (Γ := a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) =>
 P (envTl ρ') ∧ Qe₀ (evalEnvMap envMap (envTl ρ')) (some (envHd ρ')))
 s (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseOpt e n s) Q (Be + max Bn Bs) := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  have he' : SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)))
      (fun ρ v => Qe₀ (evalEnvMap envMap ρ) v) Be := by
    have h0 := SessOK.liftReE_substExpr_wire envMap hwEnv (hEq.symm ▸ he)
    exact {
      fits := fun ρ hp hρ => h0.fits ρ (hPre ρ hp hρ) hρ
      post := fun ρ hp hρ y hy => h0.post ρ (hPre ρ hp hρ) hρ y hy
      dyn := fun ρ hp hρ => h0.dyn ρ (hPre ρ hp hρ) hρ
    }
  exact .caseOpt he' hn hs

/-- `0`-work `SubstSrcOK.caseOpt` for op-free `e` (`noOpExpr e = true`). -/
theorem SubstSrcOK.caseOpt_noOp_fs
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {a t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P : Env Δ → Prop}
 (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt a))
 {n : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ t}
 {s : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) (a :: Γ) t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {Bn Bs : ℕ}
 (heNo : noOpExpr e = true)
 (heFit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
 (evalEnvMap envMap ρ))
 (hn : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 envMap rExpr
 (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap ρ) = none) n Q Bn)
 (hs : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 (Γ := a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) =>
 P (envTl ρ') ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
 s (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  have hSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M e)) = true :=
    noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _
      (noOpExpr_compilePureAuxExpr M e heNo)
  have heSess : SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M e)))
      (fun ρ v => (compilePureAuxExpr MP e).eval (evalEnvMap envMap ρ) = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hSubNo)
      (fun ρ hp hρ => exprFitsW_substExpr w (sEnc) envMap _ ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w (sEnc) _ (hwEnv v) ρ)
        (hEq.symm ▸ heFit ρ hp hρ))
      (fun ρ _ _ =>
        ((congrArg (fun x => (substExpr envMap x).eval ρ) hEq).trans
          (substExpr_eval envMap (compilePureAuxExpr MP e) ρ)).symm)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hSubNo ρ))
  exact (SubstSrcOK.caseOpt heSess hn hs).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `0`-work `SubstSrcOK.caseSum` for op-free `e` (`noOpExpr e = true`). -/
theorem SubstSrcOK.caseSum_noOp_fs
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {a b t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
 {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P : Env Δ → Prop}
 (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum a b))
 {l : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) (a :: Γ) t}
 {r : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256))
 (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
 (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
 ($ᵗ Pt) ($ᵗ (BitVec 256))) (b :: Γ) t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {Bl Br : ℕ}
 (heNo : noOpExpr e = true)
 (heFit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
 (evalEnvMap envMap ρ))
 (hl : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 (Γ := a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) =>
 P (envTl ρ') ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ'))
 l (fun ρ' y => Q (envTl ρ') y) Bl)
 (hr : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
 (Γ := b :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) b :: Δ) =>
 P (envTl ρ') ∧ (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ'))
 r (fun ρ' y => Q (envTl ρ') y) Br) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseSum e l r) Q (max Bl Br) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  have hSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M e)) = true :=
    noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _
      (noOpExpr_compilePureAuxExpr M e heNo)
  have heSess : SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M e)))
      (fun ρ v => (compilePureAuxExpr MP e).eval (evalEnvMap envMap ρ) = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hSubNo)
      (fun ρ hp hρ => exprFitsW_substExpr w (sEnc) envMap _ ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w (sEnc) _ (hwEnv v) ρ)
        (hEq.symm ▸ heFit ρ hp hρ))
      (fun ρ _ _ =>
        ((congrArg (fun x => (substExpr envMap x).eval ρ) hEq).trans
          (substExpr_eval envMap (compilePureAuxExpr MP e) ρ)).symm)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hSubNo ρ))
  exact (SubstSrcOK.caseSum heSess hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

end AutoVars

end BundleCongrAndCombinators

/-! ## §2. Concrete Multi-Session Router Contract & Party / Book / Output Invariants -/

section RouterAndInvariants

/-- Router per-query input contract (`u + 1 ≤ uMax`, `Fits w sIdx`, `Fits w x.1`, and `LocalRouterIn`). -/
@[expose] def FsOuterQPre (ℓ w n uMax sIdx : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt]
    (g : FSHdrTag) (u : ℕ) (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u + 1 ≤ uMax ∧ Fits w sIdx ∧ Fits w x.1 ∧
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x.2

/-- Router per-query output contract (`Ans` on target session `x.1 = sIdx`, `LocalRouterOut` on `x.1 ≠ sIdx`). -/
@[expose] def FsOuterQPost (ℓ w n sIdx : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} (encT : Pt → PublicKey) {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (g : FSHdrTag) (u : ℕ) (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  if x.1 = sIdx then
    Ans (Sum.inr (Sum.inr (toFsTag g))) x.2 y1
  else
    LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u g x.2 y1

/-- Outer engine + CKA/PRNG step overhead (`0 * n` wire slope!) on top of router queries. -/
@[expose] def fsOuterStepOverhead (ℓ q : ℕ) : ℕ := 2 ^ 18 * ℓ + 2 ^ 35 * (q + 2)

/-- Step-budget fit for router per-query costs `qB`: at most 1 `.cs` query + 1 main query per step. -/
@[expose] def FsOuterRouterBudget (ℓ n q : ℕ) (qB : FSHdrTag → ℕ) : Prop :=
  qB .cs + max (max (qB .tr) (qB .ch)) (max (qB .dl) (qB .ij)) + fsOuterStepOverhead ℓ q ≤
    outerDFXS ℓ n q

/-- Concrete `pqB` / `addrB` send byte cap (`4 * ℓ + 2 ^ 18`, covering `sessSendMaxF8 ℓ`). -/
@[expose] def fsSendByteCap (ℓ : ℕ) : ℕ := 4 * ℓ + 2 ^ 18

/-- Concrete `serB` receive byte cap (`(2 * n + 36 * ℓ + 2 ^ 22) / 9`, keeping `fsReceive` at `489 * n`). -/
@[expose] def fsRecvByteCap (ℓ n : ℕ) : ℕ := (2 * n + 36 * ℓ + 2 ^ 22) / 9

/-- Honest send message invariant (`(BitCodec.encode (lpubOfV m.1, m.2)).length ≤ sessSendMaxF8 ℓ`). -/
@[expose] def FsSendMsgOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ sessSendMaxF8 ℓ

/-- Honest ciphertext invariant covering local `fsSend`, `defaultE`, `LocalRouterOut (.tr/.ch)`,
and `fsChalAnsA_opCap (.tr/.ch)`. -/
@[expose] def FsSendCtOK (ℓ q n : ℕ) (Pt : Type) [BitCodec Pt]
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ct.2.1.1.length ≤ 6 * ℓ + 2 ^ 23 ∧
  ((ct.1 < 2 ^ 60 ∧ ct.2.1.1.length ≤ 4 * ℓ + 2 ^ 20) ∨
    (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr)

/-- Unified receive output message invariant (`≤ 2 * n + 48 * ℓ + 2 ^ 25` bits). -/
@[expose] def FsRecvMsgOK (ℓ n : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

/-- Recorded in-transit entry invariant (`s0.trans`). -/
@[expose] def FsRecOK (ℓ q n : ℕ) (Pt : Type) [BitCodec Pt]
    (rec : (Bool × ℕ × ℕ) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) ×
      ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  FsSendMsgOK ℓ Pt rec.2.1 ∧ FsSendCtOK ℓ q n Pt rec.2.2.2

/-- Virtual party state invariant for multi-session `#56` and `#59`. -/
@[expose] def FsVpInv {ℓ : ℕ} {Pt : Type} (tcurCap sCntCap skipSumCap : ℕ)
    (vp : Bool × BitVec 256 × Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ) : Prop :=
  vp.2.2.2.2.2.2 ≤ tcurCap ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ sCntCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) → rs.2.1 < 2 ^ 60 ∧ ∀ p ∈ rs.2.2, p.1 < 2 ^ 60) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with
    | some (.inl rs) => rs.2.2.length
    | _ => 0).sum ≤ skipSumCap

theorem FsVpInv.mono {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 : ℕ}
    (htc : tc1 ≤ tc2) (hsc : sc1 ≤ sc2) (hsk : sk1 ≤ sk2) {vp} (h : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 vp) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2 vp :=
  ⟨h.1.trans htc, fun ss hss => (h.2.1 ss hss).trans hsc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hsk⟩

/-- Generalized `Fig8DFROutBound` arm 2 covering `tc ≤ 2 * q + 6` and `vs?` encoded length `≤ 4096`
(handles `none`, local `ss.2 < 2 ^ 60`, `fsChalAnsA_opCap .cs`, and `LocalRouterOut .cs` at `w ≤ 192`). -/
theorem fig8DFROutBound_arm2_fs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {p : Bool} {rk : BitVec 256} {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 4096) (htcBound : tc ≤ 2 * q + 6)
    (htc60 : tc < 2 ^ 60) (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60)
    (hSkSum : ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
        (q + 2) * 50000) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))))) := by
  dsimp only [Fig8DFROutBound]
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvr := encode_vrTbl_len_le_of_skippedSum (ℓ := ℓ) (Pt := Pt) vrTbl tc hNat
  have hcka : (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen := encode_nat_len_le_124 htc60
  have h1 : 383 * (tc + 1) ≤ 383 * (2 * q + 7) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 381 * ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
      381 * ((q + 2) * 50000) := Nat.mul_le_mul_left _ hSkSum
  have hc : 383 * 2 + 381 * 50000 ≤ 2 ^ 28 := by norm_num
  have hc0 : 1 + 1 + 256 + 4096 + 1 + 383 * 7 + 513 + 513 + 124 + 381 * 50000 * 2 ≤ 2 ^ 28 * 2 := by norm_num
  calc
    1 + 1 + 256 + (BitCodec.encode (vs?.map fsSendStOfV)).length +
        (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length +
        (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length +
        (BitCodec.encode cur?).length + (BitCodec.encode tc).length
      ≤ 1 + 1 + 256 + 4096 +
          (1 + 383 * (tc + 1) + 381 * ((List.range (tc + 1)).map fun k =>
            match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum) +
          513 + 513 + 124 :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hvsLen _) hvr) hcka) hcur) htcLen
    _ ≤ 1 + 1 + 256 + 4096 + (1 + 383 * (2 * q + 7) + 381 * ((q + 2) * 50000)) + 513 + 513 + 124 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) _) _) _) _
    _ = (383 * 2 + 381 * 50000) * q +
          (1 + 1 + 256 + 4096 + 1 + 383 * 7 + 513 + 513 + 124 + 381 * 50000 * 2) := by ring
    _ ≤ 2 ^ 28 * q + 2 ^ 28 * 2 := Nat.add_le_add (Nat.mul_le_mul_right q hc) hc0
    _ = 2 ^ 28 * (q + 2) := by ring
    _ ≤ 48 * ℓ + 2 ^ 28 * (q + 2) := Nat.le_add_left _ _

/-- `Fig8DFROutBound` arm 0 directly from `FsSendCtOK`. -/
theorem fig8DFROutBound_arm0_of_fsSendCtOK {ℓ w n q ep : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (t? : Option Pt) {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (_hℓ : ℓ < 10 ^ 6) (hep : ep < 2 ^ 60) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : FsSendCtOK ℓ q n Pt ct) : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), ct))) := by
  rcases ct with ⟨i, ⟨bytes, tag⟩, salt⟩
  rcases hct.2 with ⟨hi, hlen⟩ | hans
  · dsimp only at hi hlen
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
      rw [h20] at hlen; rw [h26]; omega)
  · exact fig8DFROutBound_arm0_of_fsAnsCap t? hep hPt (by dsimp only [fsAnsCap] at hans; exact hans)

/-- `Fig8DFROutBound` arm 1 on `some (.inr (ep, (i, msg?)))` from `ep < 2 ^ 60`, `i < 2 ^ 192`,
and `FsRecvMsgOK` on `msg?`. -/
theorem fig8DFROutBound_arm1_of_fsRecvMsgOK {ℓ w n q ep i : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {msg? : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 192) (hm : ∀ m, msg? = some m → FsRecvMsgOK ℓ n Pt m) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, msg?)))))) := by
  dsimp only [Fig8DFROutBound]
  rw [OuterDFCkaDFAdapters.fig8SmRTSer_bits_arm1_accepted_eq_fsRr]
  have hepL := encode_nat_len_le_124 hep
  have hiL := encode_nat_len_le_of_lt_pow hi
  cases msg? with
  | none =>
    have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        (fun p => (lpubOfV p.1, p.2)) (.inr (i, none))))).length =
        2 + (BitCodec.encode i).length + 1 := by
      change (true :: true :: (BitCodec.encode i ++ [false])).length = _
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
    rw [henc]
    have hc : 124 + (2 + (2 * 192 + 4) + 1) ≤ 2 ^ 26 := by norm_num
    omega
  | some m =>
    have hmL := hm m rfl
    unfold FsRecvMsgOK at hmL
    have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        (fun p => (lpubOfV p.1, p.2)) (.inr (i, some m))))).length =
        2 + (BitCodec.encode i).length + 1 +
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
      change (true :: true :: (BitCodec.encode i ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
      simp only [List.length_cons, List.length_append]; omega
    rw [henc]
    have hc : 2 ^ 25 + 124 + 2 + (2 * 192 + 4) + 1 ≤ 2 ^ 26 := by norm_num
    omega

/-- Unpacks `(BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ` into `FsSendMsgOK`,
`fsSendByteCap` bounds, and `Sat` at `fsAuthCapK ℓ`. -/
theorem sendMsg_unpack {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hK : Fits w (fsAuthCapK ℓ))
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (hpm : (BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ) :
    FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) ∧
    (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.1.length ≤ fsSendByteCap ℓ ∧
    optBytesLen (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.2.2 ≤ fsSendByteCap ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) (lpubV (ℓ := ℓ) (Pt := Pt) pub) ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m := by
  have hSend : FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := by
    unfold FsSendMsgOK
    rw [lpubOfV_lpubV]
    exact hpm
  obtain ⟨hpq, had⟩ := trans_msg_bytes_le hSend
  have hCapK : sessSendMaxF8 ℓ ≤ fsAuthCapK ℓ := sessSendMaxF8_le_fsAuthCapK ℓ
  have hpubLen : (BitCodec.encode pub).length ≤ sessSendMaxF8 ℓ := by
    rw [encode_prod_length] at hpm; dsimp only at hpm; omega
  have hpubEq : (BitCodec.encode pub).length =
      (BitCodec.encode pub.pn).length + (BitCodec.encode pub.pqmsg).length +
      (BitCodec.encode pub.salt).length + (BitCodec.encode pub.addrs).length := by
    rcases pub with ⟨pn, pq, salt, addrs⟩
    change (BitCodec.encode (pn, pq, salt, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  rw [hpubEq] at hpubLen
  have hpqEnc : (BitCodec.encode pub.pqmsg).length ≤ sessSendMaxF8 ℓ := by omega
  have hadEnc : (BitCodec.encode pub.addrs).length ≤ sessSendMaxF8 ℓ := by omega
  have hpqSat := (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pub.pqmsg (hpqEnc.trans hCapK)).2
  have hadSat : Sat (aEnc ℓ Pt) (.opt (B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) pub.addrs := by
    cases hAd : pub.addrs with
    | none => trivial
    | some a =>
      rw [hAd, encode_option_some_len] at hadEnc
      exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hSend, hpq.trans (by dsimp only [fsSendByteCap]; omega), had.trans (by dsimp only [fsSendByteCap]; omega),
    ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pub.pn, hpqSat,
      sat_bv256 (by dsimp only [fsAuthCapK]; omega) _, hadSat⟩,
    sat_plain (by dsimp only [fsAuthCapK]; omega) m⟩

/-- Unpacks incoming `(hdr, c)` with `(BitCodec.encode (hdr, c)).length ≤ sessQueryMaxF8 ℓ n`
and `natFieldsFit w` / `natFieldsFit 60` into `fsRecvByteCap ℓ n`, `< 2 ^ 60`, and `LocalRouterIn`. -/
theorem recvCt_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt] (hIn : Fits w (fsAuthCapIn ℓ n))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hEpW : Fits w c.1.1) (hIdxW : Fits w c.2.1) (hEp60 : c.1.1 < 2 ^ 60) (hIdx60 : c.2.1 < 2 ^ 60)
    (hLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧
    c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  obtain ⟨hserEnc, _, hlctSat⟩ := fig8Ct_in_unpack hIn c hEpW hIdxW hLen
  have hserB : c.2.2.1.1.length ≤ fsRecvByteCap ℓ n := by
    rw [bv8List_encode_length] at hserEnc
    dsimp only [fsRecvByteCap, sessQueryMaxF8] at hserEnc ⊢
    omega
  have hhdrSat : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) (c.1.1, c.1.2) := by
    refine ⟨le_maxWNat_of_fits hEpW, ?_⟩
    dsimp only [ofCaps, fig8HdrT]
    cases c.1.2 with
    | none => exact trivial
    | some p0 =>
      exact sat_pt_of_len (fun p => (hPt p).trans (by dsimp only [fsAuthCapK]; omega)) p0
  exact ⟨hserB, hIdx60, hEp60, hhdrSat, hlctSat⟩

/-- Converts `FsSendMsgOK` into `FsRecvMsgOK` (for recorded `cRecMsg r1` fallback on `.dl`). -/
theorem fsRecvMsgOK_of_send {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hm : FsSendMsgOK ℓ Pt m) : FsRecvMsgOK ℓ n Pt m := by
  unfold FsSendMsgOK at hm
  unfold FsRecvMsgOK
  dsimp only [sessSendMaxF8] at hm
  omega

/-- Converts `pv.2.1.length + optBytesLen pv.2.2.2 ≤ fsRecvByteCap ℓ n + 8` into `FsRecvMsgOK`. -/
theorem fsRecvMsgOK_of_bytes_sum {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ}
    (hsum : pv.2.1.length + optBytesLen pv.2.2.2 ≤ fsRecvByteCap ℓ n + 8) : FsRecvMsgOK ℓ n Pt (pv, pl) := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  unfold FsRecvMsgOK
  dsimp only at hsum ⊢
  rw [encode_prod_length]
  have hpl : (BitCodec.encode pl).length = 8 * ℓ := aEnc_plain_len (Pt := Pt) pl
  have hpn : (BitCodec.encode pn).length = 32 := aEnc_bv_len_u32 (ℓ := ℓ) (Pt := Pt) pn
  have hsv : (BitCodec.encode (ReductionDsl.salt32OfV sv)).length = 256 := by
    rw [encode_salt32OfV]; exact aEnc_bv_len_bv256 (ℓ := ℓ) (Pt := Pt) sv
  have hpq : (BitCodec.encode pq).length = 9 * pq.length + 1 := bv8List_encode_length pq
  have had : (BitCodec.encode addrs).length ≤ 9 * optBytesLen addrs + 2 := encode_opt_bytes_le addrs
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  have h9 : 9 * fsRecvByteCap ℓ n ≤ 2 * n + 36 * ℓ + 2 ^ 22 := Nat.mul_div_le (2 * n + 36 * ℓ + 2 ^ 22) 9
  have hc : 2 ^ 22 + 9 * 8 + 32 + 1 + 256 + 2 ≤ 2 ^ 25 := by norm_num
  rw [hpubEq, hpn, hpq, hsv, hpl]
  omega

/-- Extracts byte-length bounds `≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23` from `FsRecvMsgOK` (feeds `eqM`). -/
theorem fsRecvMsgOK_bytes_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hm : FsRecvMsgOK ℓ n Pt m) : m.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
    optBytesLen m.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 := by
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold FsRecvMsgOK at hm
  dsimp only at hm ⊢
  rw [encode_prod_length] at hm
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  rw [hpubEq] at hm
  have hpqEnc : (BitCodec.encode pq).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have hadEnc : (BitCodec.encode addrs).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have hdiv : 2 * n + 36 * ℓ + 2 ^ 22 ≤ 9 * fsRecvByteCap ℓ n + 8 := by
    have := Nat.div_add_mod (2 * n + 36 * ℓ + 2 ^ 22) 9
    have := Nat.mod_lt (2 * n + 36 * ℓ + 2 ^ 22) (by decide : 0 < 9)
    dsimp only [fsRecvByteCap]; omega
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨by rw [bv8List_encode_length, hc25] at hpqEnc; rw [hc22] at hdiv; rw [hc23]; omega, ?_⟩
  cases hAd : addrs with
  | none => simp [optBytesLen]
  | some a =>
    rw [hAd, encode_option_some_len, bv8List_encode_length, hc25] at hadEnc
    dsimp only [optBytesLen] at hadEnc ⊢
    rw [hc22] at hdiv; rw [hc23]
    omega

/-- Unpacks `outerDFQinOf` on `.tr` (`tq = .inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))`). -/
theorem outerDFQin_tr_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hK : Fits w (fsAuthCapK ℓ))
    (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))))) :
    FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) ∧
    (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.1.length ≤ fsSendByteCap ℓ ∧
    optBytesLen (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.2.2 ≤ fsSendByteCap ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) (lpubV (ℓ := ℓ) (Pt := Pt) pub) ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m := by
  have hfit : (BitCodec.encode
      ((.inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) : (Fig8DFG Pt ℓ).Domain)).length ≤
      sessSendMaxF8 ℓ := hQin.2.1
  have h5 : (BitCodec.encode
      ((.inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) : (Fig8DFG Pt ℓ).Domain)).length =
      5 + (BitCodec.encode (p, (pub, m), rOpt)).length := by
    simp only [encode_sum_inl, List.length_cons]; omega
  rw [h5] at hfit
  simp only [encode_prod_length] at hfit
  exact sendMsg_unpack hK pub m (by simp only [encode_prod_length]; omega)

/-- Unpacks `outerDFQinOf` on `.dl` (`tq = .inl (.inl (.inl (.inr (p, c))))`). -/
theorem outerDFQin_dl_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inr (p, c)))))) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧
    c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  have hfit : (BitCodec.encode ((.inl (.inl (.inl (.inr (p, c))))) : (Fig8DFG Pt ℓ).Domain)).length ≤
      sessQueryMaxF8 ℓ n := hQin.2.1
  have h4 : (BitCodec.encode ((.inl (.inl (.inl (.inr (p, c))))) : (Fig8DFG Pt ℓ).Domain)).length =
      4 + (BitCodec.encode (p, c)).length := by
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons]; omega
  rw [h4, encode_prod_length] at hfit; dsimp only at hfit
  have hW := hQin.1
  have h60 := hQin.2.2
  exact recvCt_unpack hIn hPt c hW.2.1.1 hW.2.2.1 h60.2.1.1 h60.2.2.1 (by omega)

/-- Unpacks `outerDFQinOf` on `.ij` (`tq = .inl (.inl (.inr (p, c)))`). -/
theorem outerDFQin_ij_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inr (p, c))))) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧
    c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  have hfit : (BitCodec.encode ((.inl (.inl (.inr (p, c)))) : (Fig8DFG Pt ℓ).Domain)).length ≤
      sessQueryMaxF8 ℓ n := hQin.2.1
  have h3 : (BitCodec.encode ((.inl (.inl (.inr (p, c)))) : (Fig8DFG Pt ℓ).Domain)).length =
      3 + (BitCodec.encode (p, c)).length := by
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons]; omega
  rw [h3, encode_prod_length] at hfit; dsimp only at hfit
  have hW := hQin.1
  have h60 := hQin.2.2
  exact recvCt_unpack hIn hPt c hW.2.1.1 hW.2.2.1 h60.2.1.1 h60.2.2.1 (by omega)

/-- Unpacks `outerDFQinOf` on `.df` (`tq = .inr (p, c0, c1)`). -/
theorem outerDFQin_df_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c0 c1 : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inr (p, c0, c1))) :
    ((lctV (ℓ := ℓ) (Pt := Pt) c0.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      (lctV (ℓ := ℓ) (Pt := Pt) c0.2).1 < 2 ^ 60 ∧
      c0.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
        ((c0.1.1, c0.1.2), lctV (ℓ := ℓ) (Pt := Pt) c0.2)) ∧
    ((lctV (ℓ := ℓ) (Pt := Pt) c1.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      (lctV (ℓ := ℓ) (Pt := Pt) c1.2).1 < 2 ^ 60 ∧
      c1.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
        ((c1.1.1, c1.1.2), lctV (ℓ := ℓ) (Pt := Pt) c1.2)) := by
  have hfit : (BitCodec.encode ((.inr (p, c0, c1)) : (Fig8DFG Pt ℓ).Domain)).length ≤
      sessQueryMaxF8 ℓ n := hQin.2.1
  have h1 : (BitCodec.encode ((.inr (p, c0, c1)) : (Fig8DFG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (p, c0, c1)).length := by
    simp only [encode_sum_inr, List.length_cons]; omega
  rw [h1, encode_prod_length, encode_prod_length] at hfit; dsimp only at hfit
  have hW := hQin.1
  have h60 := hQin.2.2
  exact ⟨recvCt_unpack hIn hPt c0 hW.2.1.1.1 hW.2.1.2.1 h60.2.1.1.1 h60.2.1.2.1 (by omega),
    recvCt_unpack hIn hPt c1 hW.2.2.1.1 hW.2.2.2.1 h60.2.2.1.1 h60.2.2.2.1 (by omega)⟩

end RouterAndInvariants

/-! ## §3. Shared Multi-Session Pure & Monadic Helpers -/

section SharedHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam

private theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

private theorem tableLookupE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {L B_eqI : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {AuxOK : auxT.denote → Prop} (tblE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (.prod (.base .i) (.base .k))))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i)) {Bt Bi : ℕ}
    (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (heqI : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .i)) (mapTy M.fSort (.base .i)), auxT] =>
        AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqI))
      (fun _ _ => True) B_eqI)
    (htbl : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M tblE))
      (fun _ _ => True) Bt)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (tableLookupE L tblE ikE)))
      (fun _ _ => True) ((Bt + Bi) + L * B_eqI) := by
  let entT : Ty (prngSigAt ℓ Pt) := .prod (.base CKASort.i) (.base CKASort.k)
  let Γ₁ := mapCtx M.fSort auxT (.prod (.list entT) (.base CKASort.i) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (True ∧ True)
  have hList : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun _ l => ∀ _ ∈ l.take L, True) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  let Γ₂ := mapCtx M.fSort auxT (entT :: .opt (.base CKASort.k) :: .prod (.list entT) (.base CKASort.i) :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl (envTl ρ'')) ∧ True ∧ True
  have hEqArg : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (.pair (.snd .v2) (.fst .v0) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (entT :: .opt (.base CKASort.k) :: .prod (.list entT) (.base CKASort.i) :: Γ)
            (.prod (.base CKASort.i) (.base CKASort.i)))))
      (fun _ _ => True) 0 :=
    (liftReE_pair (liftReE_snd (liftReE_var P₂ (.succ (.succ .zero))))
      (liftReE_fst (liftReE_var P₂ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hEqI := (pureAux_op M CKAOp.eqI (P := P₂) (Pop := fun ρ => AuxOK (envHd (envTl ρ)))
    (Qop := fun _ _ => True) hEqArg
    (fun ρ'' _ (hp : P₂ ρ'') _ => by
      simp only [envHd_cons, envTl_cons]
      rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]
      exact hAux _ hp.1.1)
    heqI).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqI).le
  have hStep : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.ite (compilePureAuxExpr M
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              CKAOp.eqI (.pair (.snd .v2) (.fst .v0)) :
              Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                (entT :: .opt (.base CKASort.k) :: .prod (.list entT) (.base CKASort.i) :: Γ) .bool))
          (.some (.snd (.var .zero))) (.var (.succ .zero))))
      (fun _ _ => True) B_eqI :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hEqI
      ((liftReE_some (liftReE_snd (liftReE_var P₂ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_var P₂ (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero B_eqI).le
  refine (liftReE_letE (Qb := fun _ _ => ∃ n ≤ L, True) (liftReE_pair htbl hik)
    (liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True) hL (fun _ hj => fits_mono hj hL) hList
      ((liftReE_none P₁).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ => hStep))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

/-- `tableLookupE L tblE ikE` on `fsPureAuxBundle`: scans at most `L` entries (`L * 3250000` work). -/
theorem tableLookupE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (tblE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.prod (.base .i) (.base .k))))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i)) {Bt Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (htbl : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tblE))
      (fun _ _ => True) Bt)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (tableLookupE L tblE ikE)))
      (fun _ _ => True) ((Bt + Bi) + L * 3250000) :=
  tableLookupE_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B)) hL tblE ikE hAux hOps.eqI htbl hik

private theorem sessionsMemE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {L B_eqI : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {AuxOK : auxT.denote → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (heqI : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .i)) (mapTy M.fSort (.base .i)), auxT] =>
        AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqI))
      (fun _ _ => True) B_eqI)
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M sesE))
      (fun _ _ => True) Bs)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (sessionsMemE L sesE ikE)))
      (fun _ _ => True) ((Bs + Bi) + L * B_eqI) := by
  let Γ₁ := mapCtx M.fSort auxT (.prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (True ∧ True)
  have hList : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun _ l => ∀ _ ∈ l.take L, True) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  let Γ₂ := mapCtx M.fSort auxT
    (.base CKASort.i :: .bool :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl (envTl ρ'')) ∧ True ∧ True
  have hEqArg : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (.pair .v0 (.snd .v2) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (.base CKASort.i :: .bool :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
            (.prod (.base CKASort.i) (.base CKASort.i)))))
      (fun _ _ => True) 0 :=
    (liftReE_pair (liftReE_var P₂ .zero) (liftReE_snd (liftReE_var P₂ (.succ (.succ .zero))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hEqI := (pureAux_op M CKAOp.eqI (P := P₂) (Pop := fun ρ => AuxOK (envHd (envTl ρ)))
    (Qop := fun _ _ => True) hEqArg
    (fun ρ'' _ (hp : P₂ ρ'') _ => by
      simp only [envHd_cons, envTl_cons]
      rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]
      exact hAux _ hp.1.1)
    heqI).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqI).le
  have hStep : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.ite (compilePureAuxExpr M
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqI (.pair .v0 (.snd .v2)) :
              Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                (.base CKASort.i :: .bool :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
                .bool))
          (.bool true) (.var (.succ .zero))))
      (fun _ _ => True) B_eqI :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hEqI
      ((liftReE_bool P₂ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_var P₂ (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero B_eqI).le
  refine (liftReE_letE (Qb := fun _ _ => ∃ n ≤ L, True) (liftReE_pair hses hik)
    (liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True) hL (fun _ hj => fits_mono hj hL) hList
      ((liftReE_bool P₁ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ => hStep))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

/-- `sessionsMemE L sesE ikE` on `fsPureAuxBundle`: scans at most `L` entries (`L * 3250000` work). -/
theorem sessionsMemE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sesE))
      (fun _ _ => True) Bs)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (sessionsMemE L sesE ikE)))
      (fun _ _ => True) ((Bs + Bi) + L * 3250000) :=
  sessionsMemE_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B)) hL sesE ikE hAux hOps.eqI hses hik

private theorem sessionsIdxOfE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {L B_eqI : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {AuxOK : auxT.denote → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (heqI : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .i)) (mapTy M.fSort (.base .i)), auxT] =>
        AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqI))
      (fun _ _ => True) B_eqI)
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M sesE))
      (fun _ _ => True) Bs)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (sessionsIdxOfE L sesE ikE)))
      (fun _ idx => idx ≤ L) ((Bs + Bi) + L * B_eqI) := by
  have h0 : Fits w 0 := Nat.two_pow_pos w
  have h1 : Fits w 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
  let Γ₁ := mapCtx M.fSort auxT (.prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (True ∧ True)
  have hList : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun _ l => ∀ _ ∈ l.take L, True) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  let Γ₂ := mapCtx M.fSort auxT (.base CKASort.i :: .nat :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl (envTl ρ'')) ∧ ∃ j < L, True ∧ ρ''.get (.succ .zero) ≤ j
  have hEqArg : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (.pair .v0 (.snd .v2) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (.base CKASort.i :: .nat :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
            (.prod (.base CKASort.i) (.base CKASort.i)))))
      (fun _ _ => True) 0 :=
    (liftReE_pair (liftReE_var P₂ .zero) (liftReE_snd (liftReE_var P₂ (.succ (.succ .zero))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hEqI := (pureAux_op M CKAOp.eqI (P := P₂) (Pop := fun ρ => AuxOK (envHd (envTl ρ)))
    (Qop := fun _ _ => True) hEqArg
    (fun ρ'' _ (hp : P₂ ρ'') _ => by
      simp only [envHd_cons, envTl_cons]
      rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]
      exact hAux _ hp.1.1)
    heqI).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqI).le
  have hStep : ∀ j < L, SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ'' : Env Γ₂ => P₁ (envTl (envTl ρ'')) ∧ True ∧ envHd (envTl ρ'') ≤ j)
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.ite (compilePureAuxExpr M
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqI (.pair .v0 (.snd .v2)) :
              Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                (.base CKASort.i :: .nat :: .prod (.list (.base CKASort.i)) (.base CKASort.i) :: Γ)
                .bool))
          (.nat 0) (.add (.var (.succ .zero)) (.nat 1))))
      (fun _ y => y ≤ j + 1) B_eqI := fun j hj => by
    let Pstep : Env Γ₂ → Prop :=
      fun ρ'' => P₁ (envTl (envTl ρ'')) ∧ True ∧ envHd (envTl ρ'') ≤ j
    have hIncJ : SessOK w (aEnc ℓ Pt) Ans Wd Pstep (lRE (fsaeadHeaderIface ℓ Pt) hw0
          (.add (.var (.succ .zero)) (.nat 1)))
        (fun _ y => y ≤ j + 1) 0 :=
      (liftReE_add (liftReE_var Pstep (.succ .zero)) (liftReE_nat Pstep 1 h1)
        (fun ρ'' x y (hp : Pstep ρ'') ha hb => by
          rw [env_get_succ, env_get_zero] at ha
          have hle : x ≤ j := ha ▸ hp.2.2
          rw [hb]
          exact fits_mono ((Nat.add_le_add_right hle 1).trans hj) hL)).conseq
        (fun _ h => h)
        (fun ρ'' y (hp : Pstep ρ'') ⟨x, _, ha, hb, hy⟩ => by
          rw [env_get_succ, env_get_zero] at ha
          have hle : x ≤ j := ha ▸ hp.2.2
          rw [hy, hb]
          exact Nat.add_le_add_right hle 1)
        le_rfl
    exact (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hEqI.conseq
        (fun ρ'' (hp : Pstep ρ'') =>
          ⟨hp.1, j, hj, trivial, by rw [env_get_succ, env_get_zero]; exact hp.2.2⟩)
        (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_nat Pstep 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; exact Nat.zero_le _) le_rfl)
      hIncJ).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero B_eqI).le
  refine (liftReE_letE (Qb := fun _ y => ∃ k ≤ L, y ≤ k) (liftReE_pair hses hik)
    (liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ k y => y ≤ k)
      hL (fun _ hj => fits_mono hj hL) hList
      ((liftReE_nat P₁ 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]) le_rfl)
      hStep)).conseq (fun _ h => h)
      (fun _ y _ ⟨k, hk, hy⟩ => hy.trans hk) ?_
  omega

/-- `sessionsIdxOfE L sesE ikE` on `fsPureAuxBundle`: returns an index `≤ L` in `L * 3250000` work! -/
theorem sessionsIdxOfE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sesE))
      (fun _ _ => True) Bs)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (sessionsIdxOfE L sesE ikE)))
      (fun _ idx => idx ≤ L) ((Bs + Bi) + L * 3250000) :=
  sessionsIdxOfE_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B)) hL sesE ikE hAux hOps.eqI hses hik

/-- `sessionsLenE L sesE` on `fsPureAuxBundle`: returns length `≤ L` in **`0`** work! -/
theorem sessionsLenE_sessOK {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i))) {Bs : ℕ}
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sesE))
      (fun _ _ => True) Bs) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (sessionsLenE L sesE)))
      (fun _ len => len ≤ L) Bs := by
  have h0 : Fits w 0 := Nat.two_pow_pos w
  have h1 : Fits w 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
  let Γ₂ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.i :: .nat :: Γ)
  exact (liftReE_foldrB (u := .nat) (Bf := 0) L (ElemOK := fun _ _ => True) (Inv := fun _ k (y : ℕ) => y ≤ k)
    hL (fun _ hj => fits_mono hj hL)
    (hses.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    ((liftReE_nat P 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by subst hy; omega) le_rfl) (fun j hj =>
      let Pstep : Env Γ₂ → Prop := fun ρ'' => P (envTl (envTl ρ'')) ∧ True ∧ envHd (envTl ρ'') ≤ j
      (liftReE_add (B₁ := 0) (B₂ := 0) (liftReE_var Pstep (.succ .zero)) (liftReE_nat Pstep 1 h1)
        (fun ρ'' x y (hp : Pstep ρ'') ha hb => by
          rw [env_get_succ, env_get_zero] at ha
          have hle : x ≤ j := ha ▸ hp.2.2
          rw [hb]
          exact fits_mono ((Nat.add_le_add_right hle 1).trans hj) hL)).conseq
        (fun _ h => h)
        (fun ρ'' y (hp : Pstep ρ'') ⟨x, _, ha, hb, hy⟩ => by
          rw [env_get_succ, env_get_zero] at ha
          have hle : x ≤ j := ha ▸ hp.2.2
          rw [hy, hb]
          exact Nat.add_le_add_right hle 1)
        le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ ⟨k, hk, hy⟩ => hy.trans hk) (by omega)

/-- `sessionsAppendOneE L sesE ikE` on `fsPureAuxBundle`: **`0`** extra work! -/
theorem sessionsAppendOneE_sessOK {B0 L : ℕ} (hL1 : Fits w (L + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sesE))
      (fun _ _ => True) Bs)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ikE))
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (sessionsAppendOneE L sesE ikE)))
      (fun _ _ => True) (Bs + Bi) := by
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have h1 : Fits w 1 := fits_mono (by omega) hL1
  let Γ₂ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.i :: .list (.base CKASort.i) :: Γ)
  exact (liftReE_foldrB (u := .list PtT) (Bf := 0) L (ElemOK := fun _ _ => True)
    (Inv := fun _ k (acc : List Pt) => acc.length = k + 1)
    hL (fun _ hj => fits_mono hj hL)
    (hses.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl) ((liftReE_cons hik (liftReE_nil P)
      (fun _ l _ hl => by subst hl; exact h1)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, l, _, hl, hz⟩ => by rw [hz, hl]; rfl)
      (Nat.add_zero Bi).le)
    (fun j hj =>
      (liftReE_cons (B₁ := 0) (B₂ := 0)
        (liftReE_var (fun ρ'' : Env Γ₂ =>
          P (envTl (envTl ρ'')) ∧ True ∧ (envHd (envTl ρ'')).length = j + 1) .zero)
        (liftReE_var _ (.succ .zero))
        (fun ρ'' l hp hl => by
          rw [env_get_succ, env_get_zero] at hl
          rw [hl, hp.2.2]
          exact fits_mono (by omega) hL1)).conseq
        (fun _ h => h)
        (fun ρ'' _ hp ⟨_, l, _, hl, hz⟩ => by
          rw [env_get_succ, env_get_zero] at hl
          rw [hz, List.length_cons, hl, hp.2.2])
        le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem fsTransFindE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {L cntCap B_eqT B_eqE : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {AuxOK : auxT.denote → Prop}
    {CtEntOK CtInOK : (mapTy M.fSort (.base CKASort.ct)).denote → Prop}
    {EqEPre : (mapTy M.fSort (.base CKASort.ct)).denote →
      (mapTy M.fSort (.base CKASort.ct)).denote → auxT.denote → Prop}
    (trE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (.prod .nat (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))))
    (hcE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    {Bt Bh : ℕ} (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (hPreE : ∀ ct1 ct2 aux, CtEntOK ct1 → CtInOK ct2 → AuxOK aux → EqEPre ct1 ct2 aux)
    (heqT : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqT))
      (fun _ _ => True) B_eqT)
    (heqE : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
        EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqE))
      (fun _ _ => True) B_eqE)
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M trE))
      (fun _ l => (List.take L l).length ≤ cntCap ∧ ∀ e ∈ List.take L l, CtEntOK e.2.2) Bt)
    (hhc : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M hcE))
      (fun _ cval => CtInOK cval.2) Bh) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (fsTransFindE L trE hcE)))
      (fun _ _ => True) ((Bt + Bh) + cntCap * (B_eqT + B_eqE)) := by
  let hctT := ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let entT : Ty (prngSigAt ℓ Pt) := .prod .nat hctT
  let Γ₁ := mapCtx M.fSort auxT (.prod (.list entT) hctT :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ ((List.take L (envHd ρ').1).length ≤ cntCap ∧
      ∀ e ∈ List.take L (envHd ρ').1, CtEntOK e.2.2) ∧ CtInOK (envHd ρ').2.2
  have hList : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun _ l => (List.take L l).length ≤ cntCap ∧ ∀ e ∈ List.take L l, CtEntOK e.2.2) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun ρ' l hp ⟨p0, hp0, hl⟩ => by
        rw [env_get_zero] at hp0; subst hp0; subst hl; exact hp.2.1) le_rfl
  let Γ₂ := mapCtx M.fSort auxT (entT :: .prod (.list entT) hctT :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ CtEntOK (envHd ρ'').2.2
  have hc1 : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.var .zero)))
      (fun _ a => CtEntOK a.2) 0 :=
    (liftReE_snd (liftReE_var P₂ .zero)).conseq (fun _ h => h) (fun ρ'' _ hp ⟨p0, hp0, ha⟩ => by
        rw [env_get_zero] at hp0; subst hp0; subst ha; exact hp.2) le_rfl
  have hc2 : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.var (.succ .zero))))
      (fun _ b => CtInOK b.2) 0 :=
    (liftReE_snd (liftReE_var P₂ (.succ .zero))).conseq (fun _ h => h) (fun ρ'' _ hp ⟨p0, hp0, hb⟩ => by
        rw [env_get_succ, env_get_zero] at hp0; subst hp0; subst hb; exact hp.1.2.2) le_rfl
  have hPred : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (hdrCtEqE (.snd .v0) (.snd .v1) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (entT :: .prod (.list entT) hctT :: Γ) .bool)))
      (fun _ _ => True) (B_eqT + B_eqE) :=
    (hdrCtEqE_sessOK M (Γ := entT :: .prod (.list entT) hctT :: Γ) (c₁ := .snd .v0) (c₂ := .snd .v1) (P := P₂)
      (EqTPre := fun _ _ aux => AuxOK aux)
      (EqEPre := EqEPre)
      hc1 hc2
      (fun ρ'' _ _ _ _ (hp : P₂ ρ'') _ _ _ _ => by
        rw [get_auxVar_cons, get_auxVar_cons]
        exact hAux _ hp.1.1)
      (fun ρ'' a b (hp : P₂ ρ'') ha hb => by
        refine hPreE a.2 b.2 _ ha hb ?_
        rw [get_auxVar_cons, get_auxVar_cons]
        exact hAux _ hp.1.1)
      heqT heqE).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_letE (Qb := fun _ y => ∀ x, y = some x → CtEntOK x.2.2) (liftReE_pair htr hhc)
    (liftReE_findB L cntCap hL hList hPred)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

/-- `fsTransFindE L trE hcE` on `fsPureAuxBundle`: scans at most `cntCap` entries (`0 * n` work!). -/
theorem fsTransFindE_sessOK {B0 L n cntCap pqB addrB : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
    (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (trE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (.prod .nat (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))))
    (hcE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    {Bt Bh : ℕ} (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) trE))
      (fun _ (l : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l).length ≤ cntCap ∧
          ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) Bt)
    (hhc : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hcE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) Bh) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (fsTransFindE L trE hcE)))
      (fun _ _ => True) ((Bt + Bh) + cntCap * 375000000) := by
  refine (fsTransFindE_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B))
    (CtEntOK := fun (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
      ct.2.1.1.length ≤ 6 * ℓ + 2 ^ 23)
    (CtInOK := fun (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
      ct.2.1.1.length ≤ fsRecvByteCap ℓ n)
    hL trE hcE hAux
    (EqEPre := fun (ct1 ct2 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) _ =>
      min ct1.2.1.1.length ct2.2.1.1.length ≤ 2 ^ 24 ∧
      ct1.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24 ∧
      ct2.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24)
    (fun ct1 ct2 _ ha hb _ => by
      have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      have ha24 : ct1.2.1.1.length ≤ 2 ^ 24 := by rw [hc23] at ha; rw [hc24]; omega
      exact ⟨(Nat.min_le_left _ _).trans ha24, by omega, by omega⟩)
    hOps.eqT hOps.eqE htr hhc).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  have hd : (2 : ℕ) ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hw64 (by norm_num)
  have hc : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
  have hper : 3250000 + (1377 * (2 ^ 24 / w) + 120000) ≤ 375000000 := by rw [hc] at hd; omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left cntCap hper) (Bt + Bh)

private theorem ite_eq_or_eq {α : Type} :
    ∀ (p : Prop) [Decidable p] (t f : α), (if p then t else f) = f ∨ (if p then t else f) = t
  | _, isFalse _, _, _ => Or.inl rfl
  | _, isTrue _, _, _ => Or.inr rfl

private theorem foldr_step_sub {α : Type} (step : α → List α → List α) (z : List α)
    (hz : z = []) (hstep : ∀ x acc, step x acc = acc ∨ step x acc = x :: acc) : ∀ (xs : List α),
      (xs.foldr step z).length ≤ xs.length ∧ ∀ e ∈ xs.foldr step z, e ∈ xs
  | [] => by rw [List.foldr_nil, hz]; exact ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    dsimp only [List.foldr_cons]
    rcases foldr_step_sub step z hz hstep xs with ⟨ihL, ihM⟩
    rcases hstep x (xs.foldr step z) with h | h <;> rw [h]
    · exact ⟨ihL.trans (Nat.le_succ _), fun e he => List.mem_cons_of_mem x (ihM e he)⟩
    · exact ⟨Nat.succ_le_succ ihL, fun e he => by
        rcases List.mem_cons.mp he with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ihM e hm)⟩

private theorem fsTransFilterE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {L cntCap : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {EntOK : (mapTy M.fSort (fsTransEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop}
    (trE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (fsTransEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
    (dropE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat) {Bt Bd : ℕ}
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M trE))
      (fun _ l => (List.take L l).length ≤ cntCap ∧ ∀ e ∈ List.take L l, EntOK e) Bt)
    (hdrop : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M dropE))
      (fun _ _ => True) Bd) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (fsTransFilterE L trE dropE)))
      (fun _ l' => (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', EntOK e)
      (Bt + Bd) := by
  let entT := fsTransEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let Γ₁ := mapCtx M.fSort auxT (.prod (.list entT) .nat :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ ((List.take L (envHd ρ').1).length ≤ cntCap ∧ ∀ e ∈ List.take L (envHd ρ').1, EntOK e) ∧ True
  let bodyE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod (.list entT) .nat :: Γ) (.list entT) :=
    .foldrB L (.fst .v0) .nil (.ite (.not (.eqN (.fst .v0) (.snd .v2))) (.cons .v0 .v1) .v1)
  have hFold : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M bodyE))
      (fun _ l' => (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', EntOK e) 0 :=
    pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (hw0 := hw0) M (P := P₁)
      (Q := fun _ l' => (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', EntOK e)
      bodyE
      (by dsimp [bodyE, ExprOps]; repeat constructor)
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨l0, d0⟩, ρ0⟩
        dsimp only [bodyE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, exprFitsW]
        refine ⟨hL, trivial, trivial, fun j _ hget => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split
        · refine ⟨trivial, trivial, fits_mono ?_ hL⟩
          have hj : j < (List.take L ((Expr.var (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) .zero).fst.eval
                (Env.cons (l0, d0) ρ0))).length :=
            (List.getElem?_eq_some_iff.mp hget).1
          have htk : (List.take L ((Expr.var (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) .zero).fst.eval
                (Env.cons (l0, d0) ρ0))).length ≤ L :=
            List.length_take_le L _
          have hlen : (List.drop (j + 1)
              (List.take L ((Expr.var (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) .zero).fst.eval
                (Env.cons (l0, d0) ρ0)))).length + 1 ≤ L := by
            simp only [List.length_drop]; omega
          let step1 : (mapTy M.fSort entT).denote →
              List (mapTy M.fSort entT).denote → List (mapTy M.fSort entT).denote :=
            fun y acc =>
              (Expr.ite (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                (.not (.eqN (.fst (.var .zero)) (.snd (.var (.succ (.succ .zero))))))
                (.cons (.var .zero) (.var (.succ .zero))) (.var (.succ .zero))).eval
                (Env.cons y (Env.cons acc (Env.cons (l0, d0) ρ0)))
          have hsub := (foldr_step_sub step1 [] rfl
            (fun x acc => by
              dsimp only [step1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
              exact ite_eq_or_eq _ _ _)
            (List.drop (j + 1)
              (List.take L ((Expr.var (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) .zero).fst.eval
                (Env.cons (l0, d0) ρ0))))).1
          dsimp only [Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
          exact (Nat.add_le_add_right hsub 1).trans hlen
        · exact trivial)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨l0, d0⟩, ρ0⟩
        obtain ⟨_, ⟨hlen, hall⟩, _⟩ := hp'
        simp only [envHd_cons] at hlen hall
        dsimp only [bodyE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, Expr.eval]
        simp only [Env.get_cons_succ, Env.get_cons_zero]
        let step2 : (mapTy M.fSort entT).denote →
            List (mapTy M.fSort entT).denote → List (mapTy M.fSort entT).denote :=
          fun x acc => if (!decide (x.1 = d0)) = true then x :: acc else acc
        have hsub := foldr_step_sub step2 [] rfl
          (fun x acc => by
            dsimp only [step2]
            by_cases hc : (!decide (x.1 = d0)) = true <;> simp [hc])
          (List.take L l0)
        refine ⟨(List.length_take_le' L _).trans (hsub.1.trans hlen), fun e he => ?_⟩
        exact hall e (hsub.2 e (List.mem_of_mem_take he)))
  exact (liftReE_letE (Qb := fun _ l' => (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', EntOK e)
    (liftReE_pair htr hdrop) hFold).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero (Bt + Bd)).le

/-- `fsTransFilterE L trE dropE` on `fsPureAuxBundle`: **`0`** extra work and preserves `take L`
length/ciphertext-byte bounds! -/
theorem fsTransFilterE_sessOK {B0 L cntCap : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (trE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (.prod .nat (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))))
    (dropE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat) {Bt Bd : ℕ}
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) trE))
      (fun _ (l : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l).length ≤ cntCap ∧
          ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) Bt)
    (hdrop : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) dropE))
      (fun _ _ => True) Bd) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (fsTransFilterE L trE dropE)))
      (fun _ (l' : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l').length ≤ cntCap ∧
          ∀ e ∈ List.take L l', e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) (Bt + Bd) :=
  fsTransFilterE_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    hL trE dropE htr hdrop

/-- `rangeListC L` (`[L - 1, ..., 0]`) inside `SubstSrcOK` (**`0`** dynamic work, `1`-line wrapper
around `RedFSAuthBody.rangeListBucketC_substOK`!). -/
theorem rangeListC_substSrcOK (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hrWire : isWireOnly rExpr = true) : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ') envMap rExpr P (rangeListC L)
      (fun ρ v => v.1.length = L ∧ (∀ k ∈ v.1, k < L) ∧ v.2 = rExpr.eval ρ) 0 :=
  .direct (rangeListBucketC_substOK stage la sIdx qep' qR B0 L hL envMap rExpr
    (noOpExpr_of_isWireOnly rExpr hrWire) (fun ρ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) rExpr hrWire ρ))

omit [BitCodec Pt] in
/-- Pointwise evaluation upper bound for `unliftMultiVRE` / `unliftMultiDFVRE` (identical ASTs!):
maps `.inl rs` to `some rs`, `.inr _` to `none`, and preserves `none` above `tcur` plus the
skipped-key sum bound! -/
theorem unliftMultiDFVRE_eval_props {B0 L tc skipCap : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) (hvNat : ∀ e rs, ((compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE).eval ρ) e =
        some (.inl rs) → rs.2.1 < 2 ^ 60 ∧ ∀ p ∈ rs.2.2, p.1 < 2 ^ 60)
    (hvNone : ∀ e > tc, ((compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE).eval ρ) e = none)
    (hvSk : ((List.range (tc + 1)).map fun e =>
      match ((compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE).eval ρ) e with
      | some (.inl rs) => rs.2.2.length
      | _ => 0).sum ≤ skipCap) :
    let vrTbl := (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (unliftMultiDFVRE L vRE rngE)).eval ρ
    (∀ e > tc, vrTbl e = none) ∧ (∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 60 ∧ ∀ p ∈ sk, p.1 < 2 ^ 60) ∧
    ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ skipCap := by
  intro vrTbl
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let vR0 := (compilePureAuxExpr MP vRE).eval ρ
  let rng0 := ((compilePureAuxExpr MP rngE).eval ρ).take L
  have hSub : ∀ (xs : List ℕ) (k : ℕ),
      let tbl := xs.foldr (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
        fun x => if x = t then
          match vR0 t with
          | none => none
          | some (.inl rs) => some rs
          | some (.inr _) => none
        else acc x) (fun _ => none)
      tbl k = none ∨ (∃ rs, vR0 k = some (.inl rs) ∧ tbl k = some rs) := by
    intro xs k
    induction xs with
    | nil => exact Or.inl rfl
    | cons t tl ih =>
      dsimp only [List.foldr_cons]
      by_cases hkt : k = t
      · subst hkt
        simp only [↓reduceIte]
        rcases hv : vR0 k with _ | (rs | _)
        · exact Or.inl rfl
        · exact Or.inr ⟨rs, rfl, rfl⟩
        · exact Or.inl rfl
      · simp only [hkt, ↓reduceIte]
        exact ih
  have hEqTbl : vrTbl = rng0.foldr
      (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
        fun x => if x = t then
          match vR0 t with
          | none => none
          | some (.inl rs) => some rs
          | some (.inr _) => none
        else acc x) (fun _ => none) := by
    funext x
    simp only [vrTbl, unliftMultiDFVRE, unliftMultiDFEntryE, compilePureAuxExpr,
      mapVarAux, Expr.v0, Expr.v1, Expr.v2, Expr.eval,
      Env.get_cons_zero, Env.get_cons_succ, vR0, rng0]
    generalize List.take L ((compilePureAuxExpr MP rngE).eval ρ) = xs
    induction xs generalizing x with
    | nil => rfl
    | cons t tl ih =>
      dsimp only [List.foldr_cons]
      by_cases hxt : x = t
      · subst hxt
        simp only [↓reduceIte, MP]
        rcases (compilePureAuxExpr
            (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE).eval ρ x with
          _ | (_ | _) <;> rfl
      · simp only [hxt, ↓reduceIte]; exact ih x
  refine ⟨fun e he => ?_, fun k _ rck ri sk hk => ?_, ?_⟩
  · rw [hEqTbl]
    rcases hSub rng0 e with h | ⟨rs, hrs, _⟩
    · exact h
    · have hve : vR0 e = none := hvNone e he
      rw [hve] at hrs; cases hrs
  · rw [hEqTbl] at hk
    rcases hSub rng0 k with h | ⟨rs, hrs, htbl⟩
    · rw [h] at hk; cases hk
    · rw [htbl] at hk; injection hk with hEq; subst hEq
      exact hvNat k _ hrs
  · have hPtLe : ∀ k ∈ List.range (tc + 1),
        (match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length) ≤
        (match vR0 k with | some (.inl rs) => rs.2.2.length | _ => 0) := by
      intro k _
      rw [hEqTbl]
      rcases hSub rng0 k with h | ⟨⟨rck, ri, sk⟩, hrs, htbl⟩
      · rw [h]; exact Nat.zero_le _
      · rw [htbl, hrs]
    exact (List.sum_le_sum hPtLe).trans hvSk

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
/-- Note `unliftMultiVRE` and `unliftMultiDFVRE` are definitionally equal! -/
theorem unliftMultiVRE_eq_df {B0 L : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat)) :
    unliftMultiVRE L vRE rngE = unliftMultiDFVRE L vRE rngE := rfl

omit [Zero Pt] [SampleableType Pt] in
private theorem exprFitsW_unliftMultiDFVRE_gen {B0 : ℕ} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (prngSigAt ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂ I₁ I₂ auxT)
    {L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hv : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (unliftMultiDFVRE L vRE rngE)) ρ := by
  dsimp only [unliftMultiDFVRE, unliftMultiDFEntryE, compilePureAuxExpr, exprFitsW]
  refine ⟨⟨hv, hr⟩, hL, trivial, trivial, fun _ _ _ => ⟨trivial, trivial, ⟨trivial, trivial⟩, ?_⟩⟩
  split
  · exact trivial
  · refine ⟨trivial, ?_⟩
    split <;> exact trivial

/-- `exprFitsW` of `unliftMultiDFVRE L vRE rngE` under `Fits w L` (`0` work!). -/
theorem exprFitsW_unliftMultiDFVRE {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) (hv : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (unliftMultiDFVRE L vRE rngE)) ρ :=
  exprFitsW_unliftMultiDFVRE_gen
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hL vRE rngE ρ hv hr

omit [Zero Pt] [SampleableType Pt] in
private theorem exprFitsW_anyExtMultiDFVRE_gen {B0 : ℕ} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (prngSigAt ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂ I₁ I₂ auxT)
    {L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hv : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (anyExtMultiDFVRE L vRE rngE)) ρ := by
  dsimp only [anyExtMultiDFVRE, isExtMultiDFEntryE, orE, compilePureAuxExpr, exprFitsW]
  refine ⟨⟨hv, hr⟩, hL, trivial, trivial, fun _ _ _ => ⟨?_, ?_⟩⟩
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    split
    · exact trivial
    · refine ⟨trivial, ?_⟩
      split <;> exact trivial
  · split <;> exact trivial

/-- `exprFitsW` of `anyExtMultiDFVRE L vRE rngE` under `Fits w L` (`0` work!). -/
theorem exprFitsW_anyExtMultiDFVRE {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) (hv : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (anyExtMultiDFVRE L vRE rngE)) ρ :=
  exprFitsW_anyExtMultiDFVRE_gen
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hL vRE rngE ρ hv hr

omit [Zero Pt] [SampleableType Pt] in
private theorem exprFitsW_postLeakDFBucketE_gen {B0 : ℕ} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (prngSigAt ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂ I₁ I₂ auxT)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l)
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hctx : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M ctxE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (postLeakDFBucketE tL ctxE)) ρ := by
  rcases tL with _ | l
  · dsimp only [postLeakDFBucketE, cGsTL, ltOptE, CryptoGames.SM.leN, optNatLit,
      compilePureAuxExpr, exprFitsW, Expr.eval]
    refine ⟨hctx, ?_⟩
    split
    · exact trivial
    · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  · dsimp only [postLeakDFBucketE, cGsTL, ltOptE, CryptoGames.SM.leN, optNatLit,
      compilePureAuxExpr, exprFitsW, Expr.eval]
    refine ⟨hctx, ?_⟩
    split
    · exact trivial
    · exact ⟨⟨htL l rfl, trivial⟩, trivial, trivial, trivial⟩

/-- `exprFitsW` of `postLeakDFBucketE tL ctxE` (`0` work!). -/
theorem exprFitsW_postLeakDFBucketE {B0 : ℕ} (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l)
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) (hctx : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctxE) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (postLeakDFBucketE tL ctxE)) ρ :=
  exprFitsW_postLeakDFBucketE_gen
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tL htL ctxE ρ hctx

private theorem isHonestHdrMultiDFBucketE_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {B_eqT : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {AuxOK : auxT.denote → Prop} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    {Bh Bd : ℕ} (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (heqT : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro CKAOp.eqT))
      (fun _ _ => True) B_eqT)
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M hE))
      (fun _ _ => True) Bh)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M hdrE))
      (fun _ _ => True) Bd) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (isHonestHdrMultiDFBucketE hE hdrE)))
      (fun _ _ => True) ((Bh + Bd) + B_eqT) := by
  let hsT := fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let hdrT := ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let ceT : Ty (prngSigAt ℓ Pt) :=
    .prod (.base CKASort.t) (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat)))
  let Γ₁ := mapCtx M.fSort auxT (.prod hsT hdrT :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (True ∧ True)
  let Γ₂ := mapCtx M.fSort auxT (.base CKASort.t :: .prod hsT hdrT :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ True
  let Γ₃ := mapCtx M.fSort auxT (ceT :: .base CKASort.t :: .prod hsT hdrT :: Γ)
  let P₃ : Env Γ₃ → Prop := fun ρ''' => P₂ (envTl ρ''') ∧ True
  have hEqT := (pureAux_op M CKAOp.eqT (P := P₃) (Pop := fun ρ => AuxOK (envHd (envTl ρ))) (Qop := fun _ _ => True)
    (a := (.pair (.fst .v0) .v1 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (ceT :: .base CKASort.t :: .prod hsT hdrT :: Γ) (.prod (.base CKASort.t) (.base CKASort.t))))
    ((liftReE_pair (liftReE_fst (liftReE_var P₃ .zero))
      (liftReE_var P₃ (.succ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun ρ''' _ (hp : P₃ ρ''') _ => by
      simp only [envHd_cons, envTl_cons]
      rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]
      exact hAux _ hp.1.1.1)
    heqT).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqT).le
  let opE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (ceT :: .base CKASort.t :: .prod hsT hdrT :: Γ) .bool :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT (.pair (.fst .v0) .v1)
  have hCase2 : SessOK w (aEnc ℓ Pt) Ans Wd P₂ (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero))))) (.bool false)
          (compilePureAuxExpr M opE)))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt ((liftReE_tget (liftReE_fst (liftReE_fst (liftReE_var P₂ (.succ .zero))))
        (liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero))))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le B_eqT))
      hEqT).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqT).le
  have hCase1 : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (.snd (.snd (.var .zero))) (.bool false)
          (.caseOpt (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero))))) (.bool false)
            (compilePureAuxExpr M opE))))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt ((liftReE_snd (liftReE_snd (liftReE_var P₁ .zero))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le B_eqT))
      hCase2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add B_eqT).le
  refine (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hh hhdr) hCase1).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

/-- `isHonestHdrMultiDFBucketE hE hdrE` on `fsPureAuxBundle`: at most 1 `CKAOp.eqT` (`3250000` work). -/
theorem isHonestHdrMultiDFBucketE_sessOK {B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    {Bh Bd : ℕ} (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      (fun _ _ => True) Bh)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE))
      (fun _ _ => True) Bd) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (isHonestHdrMultiDFBucketE hE hdrE)))
      (fun _ _ => True) ((Bh + Bd) + 3250000) :=
  isHonestHdrMultiDFBucketE_sessOK_gen
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B))
    hE hdrE hAux hOps.eqT hh hhdr

end SharedHelpers

end Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK

