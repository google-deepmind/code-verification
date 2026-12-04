/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import auxVar, mapCtx, and mapTy appear in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import compilePureAuxExpr appears in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForge  -- proof-setup: allow-public-import ConfigEC, HooksC, Policy, and engine terms appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import bucket FS terms appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import Mode and multi-FS terms appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import fSortCKA appears in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import fig8CkaOpsShallow and fsPureAuxBundle appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import evalEnvMap and routerStTy appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import SiteD appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, EnvFitsW, ValFitsW, and exprFitsW appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI appears in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessBankedQDom  -- proof-setup: allow-public-import Fig8DFTightOut, SubstGsuppQDom, compQTagsB, and csCrHdrTagB appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessQueryMaxF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import sessBaseIface and sessReSampFn appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import lctOfV appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters  -- proof-setup: allow-public-import FsMultiOpCerts, ckaCodecDF, and prngSigAt appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsOuterQPre/Post, FsRecOK, FsSend/RecvOK, and FsVpInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK  -- proof-setup: allow-public-import FsChalAnsOK, FsHookStepInv, and fsMultiHdrIface appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK  -- proof-setup: allow-public-import FsShiftedStepInv, mHsTyAt, and mVpTyAt appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK and fsPureLite appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK  -- proof-setup: allow-public-import mbEsTyAt and mbHsTyAt appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly and noOpExpr appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import LocalRouterIn, fsAuthCapIn, and fsAuthCapK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import maxWNat appears in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RouterSubstExt

/-!
# Tight Multi-FS & Bucket-Mode Subroutine `SubstGsuppQDom` Lemmas (`BankedSessionSpecsS4DFTightExtraFsSubs`)

**Not trusted.** Consolidates multi-session `fsSend`/`fsRecv`/`vSendC`/`vRecvC`/`reveal` and
engine subroutine (`transmitEC`, `challEC`, `deliverEC`, `injectEC[Gen]`, `deliverForgeEC[Gen]`,
`corrECShiftedPaper`, and `#59` bucket-mode) `SubstGsuppQDom` certificates over `AutoSessBankedQDom`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE isSomeE leN orE otherE pGet posTy senderOfE validGuessE)
open CryptoGames.SM.Construction (Mode anyExtMultiDFVRE bucketParPaperAuthCfgEC
  fsMultiDFBucketForgedHdrRevealC fsMultiDFBucketFsSendC fsMultiDFBucketHsBook
  fsMultiDFBucketHsCache fsMultiDFBucketHsGetBookAt fsMultiDFBucketHsLfWin fsMultiDFBucketHsMk
  fsMultiDFBucketHsSessionsTbl fsMultiDFBucketHsSetBookAt fsMultiDFBucketHsTableTbl
  fsMultiDFBucketModeRevealC fsMultiDFBucketPaperFsRecvC fsMultiDFBucketRedEsTy
  fsMultiDFBucketRevealC fsMultiFsRecvC fsMultiFsSendC fsMultiHsBook fsMultiHsCache
  fsMultiHsGetBookAt fsMultiHsLfWin fsMultiHsMk fsMultiHsSessions fsMultiHsSetBookAt
  fsMultiHsTable fsMultiRevealC fsTransFindE healEpoch hooksFSMultiC isHonestHdrMultiDFBucketE
  unliftMultiDFEntryE unliftMultiDFVRE unliftMultiEntryE unliftMultiVRE validGuessBucketParPaperE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAfterCorrE cChallContainsE cCorrAllowedPaperE
  cEpMgmtE cGsEpoch cGsIdx cGsSt cGsTy cGsWin cInTransitE cRecPos cRecTy cRecordE cSafeChE challEC commitEC
  corrECShiftedPaper deliverEC deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH
  esMk esSetG esTy injectEC injectECB1 injectECGen optNatLit realPartyE transmitEC vRecvC
  vRecvStep1C vSendC vSendStep1C vpΓ vpId vpMk vpRoot vpTcur vpTcurNat vpVR vpVS)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr IdKey Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fsRecvStT fsSendStOfV fsaeadHeaderIface lctOfV lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFsSubs

open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 exprWk1_eval fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_some_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessBankedQDom (Fig8DFTightOut SubstGsuppQDom
  SubstGsuppQDom.bind SubstGsuppQDom.caseOpt_fsPure SubstGsuppQDom.caseOpt_noOp
  SubstGsuppQDom.caseOpt_noOp_fits SubstGsuppQDom.caseOpt_triv SubstGsuppQDom.caseSum_noOp
  SubstGsuppQDom.combine_substSrcOK SubstGsuppQDom.conseq SubstGsuppQDom.ite_noOp
  SubstGsuppQDom.ite_triv SubstGsuppQDom.of_csCrB_and_substSrcOK SubstGsuppQDom.of_csCrB_triv
  SubstGsuppQDom.of_false SubstGsuppQDom.query_router_qDom SubstGsuppQDom.ret_noOp
  SubstGsuppQDom.ret_pair_fst_noOp compQTagsB csCrHdrTagB fig8DFTightOut_arm0_none
  fig8DFTightOut_arm1_none fig8DFTightOut_arm1_rejected fig8DFTightOut_arm2_none
  fig8TightDFArm0_of_fsSendCtOK fig8TightDFArm1_of_fsRecvMsgOK fig8TightDFArm2_fs
  fig8TightDFArm2_none sessChalQDomWhere_fs_dl sessChalQDomWhere_fs_ij sessChalQDomWhere_fs_tr)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_fsSendStOfV_len_eq
  encode_nat_len_le_124 sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_cCorrAllowedPaperE
  exprFitsW_cEpMgmtE exprFitsW_cRecordE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_orE
  exprFitsW_pGet exprOps_false_cChallContainsE exprOps_false_cCorrAllowedPaperE
  exprOps_false_cEpMgmtE exprOps_false_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts
  SubstSrcOK.query_router_noOp SubstSrcOK.withValFitsW ckaCodecDF prngSigAt toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre FsRecOK
  FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure fsRecvByteCap fsSendByteCap
  isHonestHdrMultiDFBucketE_sessOK unliftMultiDFVRE_eval_props unliftMultiVRE_eq_df)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK FsHookStepInv
  fsBookStrongTblOK_mono fsMultiDFBucketModeRevealC_substSrcOK fsMultiHdrIface vsLen_of_qPost_cs)
open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (FsShiftedPrefix FsShiftedStepInv
  auxVar_fsFst fits_of_lt64 mBookTyAt mHsTyAt mVpTyAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  SubstSrcOK.bind_fs SubstSrcOK.caseOpt_noOp_fs' SubstSrcOK.ite_noOp_fs' SubstSrcOK.le_work
  SubstSrcOK.ret_noOp_fs auxVar_fs1 cInTransitE_fs_sessOK challEC_noChall_substSrcOK
  compilePureAuxExpr_fsLite_eq_fsPure corrECShiftedPaper_substSrcOK deliverEC_substSrcOK
  deliverForgeECGen_substSrcOK deliverForgeEC_substSrcOK exprOps_false_of_noOpExpr fsPureLite
  injectECGen_substSrcOK injectEC_substSrcOK noOpExpr_of_exprOps_false transmitEC_substSrcOK
  vRecvC_substSrcOK vSendC_substSrcOK vSendStep1C_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK (mbEsTyAt mbHsTyAt)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool liftReE_ite
  liftReE_not liftReE_pair)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst isWireOnly_renameM noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (maxWNat)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

attribute [local irreducible] sessReSampFn WireQDom gsupp

/-! ## §1. Shared Type & Hook-Query Abbreviations -/

public section

abbrev ckaHdrTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev ckaHdrCtTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev ckaPsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev ckaRrTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev mbRedEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev ckaQTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q
abbrev ckaRTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).R
abbrev sendArgTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
abbrev mbStepTupTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (mbEsTyAt ℓ Pt) (.prod (.opt .nat) (ckaQTyAt ℓ Pt))
abbrev mbSendOutTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (.prod (mVpTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt))) (mbHsTyAt ℓ Pt)
abbrev mbInjOutTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (ckaRrTyAt ℓ Pt)) (mbEsTyAt ℓ Pt)
abbrev mbRecvArgTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (ckaHdrCtTyAt ℓ Pt)
private abbrev mRecvInTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (mVpTyAt ℓ Pt) (.prod .nat (.prod .nat (.base .msg)))

abbrev v8Local {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

abbrev v9Local {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 t8 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: t8 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

abbrev HookFsSendQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) {hsT : Ty (prngSigAt ℓ Pt)}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT) : Prop :=
  ∀ {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
    (r' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' (routerStTy ℓ Pt))
    (hX : Expr _ Γ' hsT) (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool)
    (tX : Expr _ Γ' .nat) (vX : Expr _ Γ' (.sum (.base .ss) .nat))
    (hdrX : Expr _ Γ' (ckaHdrTyAt ℓ Pt)) (mX : Expr _ Γ' (.base .msg))
    (pairX : Expr _ Γ' (.opt (.prod (.base .msg) (.base .msg)))) {P' : Env Δ' → Prop},
    (∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) → isWireOnly r' = true →
    noOpExpr hX = true → noOpExpr ctxX = true → noOpExpr pX = true →
    noOpExpr vX = true → noOpExpr hdrX = true → noOpExpr mX = true → noOpExpr pairX = true →
    (∀ ρ', P' ρ' →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap env' ρ'
      ((compilePureAuxExpr MP hdrX).eval ρM).1 < 2 ^ 60 ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mX).eval ρM) ∧
      (compilePureAuxExpr MP pairX).eval ρM = none) →
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 env' r' P'
      (hk.fsSend hX ctxX pX tX vX hdrX mX pairX) (fun _ _ => True)

abbrev HookFsRecvQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) {hsT : Ty (prngSigAt ℓ Pt)}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT) : Prop :=
  ∀ {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
    (r' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' (routerStTy ℓ Pt))
    (hX : Expr _ Γ' hsT) (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool)
    (tX : Expr _ Γ' .nat) (vX : Expr _ Γ' (.sum (.base .rs) .nat))
    (hdrX : Expr _ Γ' (ckaHdrTyAt ℓ Pt)) (ctX : Expr _ Γ' (.base .ct))
    (recX : Expr _ Γ' (.opt cRecTy)) {P' : Env Δ' → Prop},
    (∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) → isWireOnly r' = true →
    noOpExpr hX = true → noOpExpr ctxX = true → noOpExpr tX = true →
    noOpExpr vX = true → noOpExpr hdrX = true → noOpExpr ctX = true → noOpExpr recX = true →
    (∀ ρ', P' ρ' →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap env' ρ'
      let hdrVal := (compilePureAuxExpr MP hdrX).eval ρM
      let ctVal := (compilePureAuxExpr MP ctX).eval ρM
      hdrVal.1 < 2 ^ 60 ∧ ctVal.1 < 2 ^ 60 ∧
      (BitCodec.encode (hdrVal, lctOfV ctVal)).length ≤ sessQueryMaxF8 ℓ n) →
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 env' r' P'
      (hk.fsRecv hX ctxX pX tX vX hdrX ctX recX) (fun _ _ => True)

end

/-! ## §2. Multi-Session `fsSend`, `fsRecv`, `vSendC`, `vRecvC`, & `reveal` `SubstGsuppQDom` -/

section TightMultiFsEngine

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

private theorem fsSend_body_qDom {stage la : Bool} (withCs : Bool) {sIdx qep' qR B0 Δcka : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (_tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (ckaHdrTyAt ℓ Pt))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      ((compilePureAuxExpr MP hdrE).eval ρM).1 < 2 ^ 60 ∧ FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    let getBk := fun {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
          (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk := fun {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
          (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
        (entX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mBookTyAt ℓ Pt)) =>
      Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
        (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))
    let cBody : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ
        (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct)))
          (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool))))) :=
      if withCs then
        .bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
          (.caseSum (.fst (.snd (.snd (.snd .v0))))
            (.ret (.pair (.some (.pair
              (.inl (u := .nat) (.fst (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
              (.snd (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))) (.fst .v1)))
            (.bind (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) (.not (.fst (getBk (.fst .v1) .v0))))
                (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit))
                  (.caseOpt .v0 (.ret (.pair (.bool false) (.fst .v2)))
                    (.ret (.pair (.bool true) (setBk (.fst .v3) .v2 (.pair (.bool true) (.pair (.fst (.snd (getBk (.fst .v3) .v2))) (.snd (.snd (getBk (.fst .v3) .v2))))))))))
                (.ret (.pair (.bool true) (.fst .v1))))
              (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
                (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
                    (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
                    (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))))
                  (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
                    (.ret (.pair (.some (.pair (.inr .v3) .v0))
                      (setBk (.snd .v2) .v3 (.pair (.fst (getBk (.snd .v2) .v3))
                        (.pair (.add (.fst (.snd (getBk (.snd .v2) .v3))) (.nat 1))
                          (.cons (.pair (.add (.fst (.snd (getBk (.snd .v2) .v3))) (.nat 1)) (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0))
                            (.snd (.snd (getBk (.snd .v2) .v3))))))))))))))
      else
        .bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
          (.caseSum (.fst (.snd (.snd (.snd .v0))))
            (.ret (.pair (.some (.pair
              (.inl (u := .nat) (.fst (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
              (.snd (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))) (.fst .v1)))
            (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) (.not (.fst (getBk (.fst .v1) .v0))))
              (.ret (.pair .none (.fst .v1)))
              (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) .v0))))
                (.caseOpt .v0 (.ret (.pair .none (.fst .v2)))
                  (.ret (.pair (.some (.pair (.inr .v2) .v0))
                    (setBk (.fst .v3) .v2 (.pair (.fst (getBk (.fst .v3) .v2))
                      (.pair (.add (.fst (.snd (getBk (.fst .v3) .v2))) (.nat 1))
                        (.cons (.pair (.add (.fst (.snd (getBk (.fst .v3) .v2))) (.nat 1)) (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))
                          (.snd (.snd (getBk (.fst .v3) .v2)))))))))))))
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P cBody (fun _ _ => True) := by
  intro getBk setBk cBody
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hRet := SubstGsuppQDom.ret_noOp (n := n) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la)
    (sIdx := sIdx) (qep' := qep') (qR := qR) (P := P) hwEnv hrWire
    (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE))))))
    (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, hpNo, hvNo, hhdrNo, hmNo, hpairNo⟩)
    (Post := fun ρ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP pE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP hdrE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP mE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP pairE).eval (evalEnvMap envMap ρ)))
    (fun _ _ => rfl)
  cases withCs
  · dsimp only [cBody, Bool.false_eq_true, ↓reduceIte]
    refine SubstGsuppQDom.bind hRet (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnvFst hwEnv) _ rfl
      (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl) (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl))))
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ rfl ?_ ?_
    · refine SubstGsuppQDom.query_router_qDom (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
        ((isWireOnly_renameM _ _).trans rfl) .tr _ rfl ?_
      rintro (_ | ⟨_, _ | ⟨⟨tup, _⟩, ρ⟩⟩) ⟨⟨⟨hp0, htupEq⟩, _⟩, _⟩
      dsimp only; intro _
      obtain ⟨hh60, hmOK, _⟩ := hPre ρ hp0; simp only [envHd_cons, envTl_cons] at htupEq
      rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      dsimp only [toFsMultiDom, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
      rw [htupEq]; exact sessChalQDomWhere_fs_tr (Pt := Pt) hPt _ _ hh60 hmOK
    · refine SubstGsuppQDom.of_false _ ?_
      rintro (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩⟩) ⟨⟨⟨hp0, htupEq⟩, _⟩, hSome⟩
      obtain ⟨_, _, hNone⟩ := hPre ρ hp0; simp only [envHd_cons, envTl_cons] at htupEq hSome
      rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hSome
      dsimp only [compilePureAuxExpr, Expr.v1, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons] at hSome
      rw [htupEq, hNone] at hSome; cases hSome
  · dsimp only [cBody, ↓reduceIte]
    refine SubstGsuppQDom.bind hRet (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnvFst hwEnv) _ rfl
      (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
      (SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
          (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)))))
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) _ rfl ?_ ?_
    · refine SubstGsuppQDom.query_router_qDom (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
        rfl .tr _ rfl ?_
      rintro (_ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩) ⟨⟨⟨⟨hp0, htupEq⟩, _⟩, _⟩, _⟩
      dsimp only; intro _
      obtain ⟨hh60, hmOK, _⟩ := hPre ρ hp0; simp only [envHd_cons, envTl_cons] at htupEq
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      dsimp only [toFsMultiDom, compilePureAuxExpr, Expr.v1, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
      rw [htupEq]; exact sessChalQDomWhere_fs_tr (Pt := Pt) hPt _ _ hh60 hmOK
    · refine SubstGsuppQDom.of_false _ ?_
      rintro (_ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩⟩⟩) ⟨⟨⟨⟨hp0, htupEq⟩, _⟩, _⟩, hSome⟩
      obtain ⟨_, _, hNone⟩ := hPre ρ hp0; simp only [envHd_cons, envTl_cons] at htupEq hSome
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hSome
      dsimp only [compilePureAuxExpr, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons] at hSome
      rw [htupEq, hNone] at hSome; cases hSome

public theorem fsMultiFsSendC_qDom {stage la laAux : Bool} {sIdx qep' qR B0 Δcka : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (tE : Expr _ Γ .nat)
    (vE : Expr _ Γ (.sum (.base .ss) .nat)) (hdrE : Expr _ Γ (ckaHdrTyAt ℓ Pt))
    (mE : Expr _ Γ (.base .msg)) (pairE : Expr _ Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      ((compilePureAuxExpr MP hdrE).eval ρM).1 < 2 ^ 60 ∧ FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiFsSendC Δcka laAux hE ctxE pE tE vE hdrE mE pairE) (fun _ _ => True) := by
  cases laAux
  · exact fsSend_body_qDom true hPt envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire hhNo hctxNo hpNo hvNo hhdrNo hmNo hpairNo hPre
  · exact fsSend_body_qDom false hPt envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire hhNo hctxNo hpNo hvNo hhdrNo hmNo hpairNo hPre

public theorem fsMultiDFBucketFsSendC_qDom {stage la laAux : Bool} {sIdx qep' qR B0 Δcka : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (tE : Expr _ Γ .nat)
    (vE : Expr _ Γ (.sum (.base .ss) .nat)) (hdrE : Expr _ Γ (ckaHdrTyAt ℓ Pt))
    (mE : Expr _ Γ (.base .msg)) (pairE : Expr _ Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      ((compilePureAuxExpr MP hdrE).eval ρM).1 < 2 ^ 60 ∧ FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketFsSendC Δcka laAux hE ctxE pE tE vE hdrE mE pairE) (fun _ _ => True) :=
  fsSend_body_qDom true hPt envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire hhNo hctxNo hpNo hvNo hhdrNo hmNo hpairNo hPre

public theorem vSendC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSsTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX cX, compQTagsB csCrHdrTagB (hk.startSend hX ctxX pX tX γX σX cX) = true)
    (hFsQ : HookFsSendQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) (hTc60 : tcPost < 2 ^ 60)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (sE : Expr _ Γ (mVpTyAt ℓ Pt))
    (mE : Expr _ Γ (.base .msg)) (pairE : Expr _ Γ (.opt (.prod (.base .msg) (.base .msg))))
    (ccoinsE : Expr _ Γ (.opt (.base .ccoins))) {P : Env Δ → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ccoinsE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧ (compilePureAuxExpr MP pairE).eval ρM = none) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (vSendC hk hE ctxE pE sE mE pairE ccoinsE)
      (fun _ yr => ∀ s2 hdr ct, yr.1.1 = some (s2, hdr, ct) → hdr.1 < 2 ^ 60 ∧ FsSendCtOK ℓ q n Pt ct) := by
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (vSendC hk hE ctxE pE sE mE pairE ccoinsE) (fun _ _ => True) := by
    let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
    dsimp only [vSendC]
    refine SubstGsuppQDom.bind
      (Qa := fun ρ tup =>
        (EnvFitsW w (aEnc ℓ Pt) ρ ∧
          tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP pE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP sE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP mE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP pairE).eval (evalEnvMap envMap ρ),
            (compilePureAuxExpr MP ccoinsE).eval (evalEnvMap envMap ρ)) ∧ tup.2 = rExpr.eval ρ) ∧
        ValFitsW w (aEnc ℓ Pt)
          (.prod (mapTy (fSortCKA ℓ Pt) (.prod hsT (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .bool (.prod (mVpTyAt ℓ Pt)
            (.prod (.base .msg) (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins)))))))))
            (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire
          (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE ccoinsE))))))
          (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, hpNo, hsNo, hmNo, hpairNo, hcNo⟩)
          (fun ρ hp _ => let ⟨f1, f2, f3, f4, f5, f6, f7, _⟩ := hPre ρ hp; ⟨f1, f2, f3, f4, f5, f6, f7⟩)
          (fun _ _ hρ => ⟨hρ, rfl, rfl⟩))) hEnv) ?_
    refine SubstGsuppQDom.bind (a := .prod (.opt (mVpTyAt ℓ Pt)) hsT)
      (Qa := fun _ yr1 => ∀ s1, yr1.1.1 = some s1 → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd)
        (by dsimp only [vSendStep1C, compQTagsB]; simp only [hSsTag, Bool.and_true])
        ((vSendStep1C_substSrcOK (Γ := _ :: Γ) hHk h2Fit hTcFit (liftEnvFst envMap) (.snd (.var .zero))
          _ _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
          (fun ρ hp1 _ => by
            rcases ρ with _ | ⟨⟨tup, r0⟩, ρ⟩
            simp only [envHd_cons, envTl_cons] at hp1 ⊢
            obtain ⟨_, _, _, _, _, _, _, hHR0, _, hVp0, _⟩ := hPre ρ hp1.1
            rw [evalEnvMap_liftEnvFst]; dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero]
            rw [hp1.2.1.2.1, hp1.2.1.2.2]; exact ⟨trivial, trivial, trivial, trivial, trivial, hHR0, hVp0⟩)).conseq
          (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
        (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨hp1.2.2, hp1.2.1.1⟩)) ?_
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl
      (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
      (SubstGsuppQDom.caseOpt_triv (vpVS .v0) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)))
    refine hFsQ _ _ _ _ _ _ _ _ _ _
      (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))))
      ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans rfl))
      rfl rfl rfl rfl (by simp [vpTcurNat, vpTcur, noOpExpr, Expr.v1]) rfl rfl ?_
    rintro (_ | ⟨_, _ | ⟨s1, _ | ⟨⟨yr1, _⟩, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩⟩) hp4
    simp only [envHd_cons, envTl_cons] at hp4 ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmOK, hpairNone⟩ := hPre ρ hp4.1.1.1
    have hs1Some : yr1.1 = some s1 := by
      have h := hp4.2; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst] at h; exact h
    have hs1Vp := hp4.1.2 s1 hs1Some
    rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
    dsimp only [compilePureAuxExpr, vpTcurNat, vpTcur, Expr.v1, Expr.v3, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    rw [hp4.1.1.2.1.2.1]; exact ⟨lt_of_le_of_lt hs1Vp.1 hTc60, hmOK, hpairNone⟩
  exact (SubstGsuppQDom.combine_substSrcOK hQ
    (vSendC_substSrcOK hOps hHk h2Fit hTcFit envMap rExpr hE ctxE pE sE mE pairE ccoinsE
      hwEnv hrWire hhNo hctxNo hpNo hsNo hmNo hpairNo hcNo hAux (fun ρ hp _ => hPre ρ hp))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨hS, _⟩ s2 hdr ct hSome =>
      let ⟨_, hhdr, hct⟩ := hS.2 s2 hdr ct hSome; ⟨lt_of_le_of_lt hhdr hTc60, hct⟩)

private theorem fsRecvIjDl_qDom {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (h0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
    (sIdxE : Expr _ Γ .nat) (hdrE : Expr _ Γ (ckaHdrTyAt ℓ Pt)) (ctE : Expr _ Γ (.base .ct))
    (sIdxWkE : Expr _ (.prod .nat (ckaHdrCtTyAt ℓ Pt) :: Γ) .nat)
    (hdrWkE : Expr _ (.prod .nat (ckaHdrCtTyAt ℓ Pt) :: Γ) (ckaHdrTyAt ℓ Pt))
    (ctWkE : Expr _ (.prod .nat (ckaHdrCtTyAt ℓ Pt) :: Γ) (.base .ct))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hsNo : noOpExpr sIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hsWkNo : noOpExpr sIdxWkE = true) (hhdrWkNo : noOpExpr hdrWkE = true) (hctWkNo : noOpExpr ctWkE = true)
    (hhdrWkEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrWkE).eval (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE).eval ρM)
    (hctWkEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctWkE).eval (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctE).eval ρM)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      hdrVal.1 < 2 ^ 60 ∧ ctVal.1 < 2 ^ 60 ∧ (BitCodec.encode (hdrVal, lctOfV ctVal)).length ≤ sessQueryMaxF8 ℓ n) :
    let getBk := Expr.caseOpt (.tget (.fst (.snd (.snd (.snd h0E)))) sIdxE) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (.caseOpt (fsTransFindE L (.snd (.snd getBk)) (.pair hdrE ctE))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair sIdxE (.pair hdrE ctE)))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair sIdxWkE (.pair hdrWkE ctWkE)))) (fun _ _ => True) := by
  intro getBk
  refine SubstGsuppQDom.caseOpt_triv (fsTransFindE L (.snd (.snd getBk)) (.pair hdrE ctE)) ?_ ?_
  · refine SubstGsuppQDom.query_router_qDom hwEnv hrWire .ij _
      (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hsNo, hhdrNo, hctNo⟩)
      fun ρ hp _ => let ⟨hh60, hc60, hlen⟩ := hPre ρ hp; sessChalQDomWhere_fs_ij (Pt := Pt) _ _ hh60 hc60 hlen
  · refine SubstGsuppQDom.query_router_qDom (isWireOnly_liftEnv1 hwEnv) ((isWireOnly_renameM _ _).trans hrWire) .dl _
      (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hsWkNo, hhdrWkNo, hctWkNo⟩)
      fun ρ hp1 _ => by
        rcases ρ with _ | ⟨x, ρ⟩
        obtain ⟨hh60, hc60, hlen⟩ := hPre ρ hp1
        have h1 : (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrWkE).eval
            (evalEnvMap (liftEnv1 envMap) (.cons x ρ)) =
            (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE).eval (evalEnvMap envMap ρ) := by
          rw [evalEnvMap_liftEnv1]; exact hhdrWkEval x _
        have h2 : (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctWkE).eval
            (evalEnvMap (liftEnv1 envMap) (.cons x ρ)) =
            (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctE).eval (evalEnvMap envMap ρ) := by
          rw [evalEnvMap_liftEnv1]; exact hctWkEval x _
        dsimp only [toFsMultiDom, compilePureAuxExpr, Expr.eval]
        rw [h1, h2]; exact sessChalQDomWhere_fs_dl (Pt := Pt) _ _ hh60 hc60 hlen

public theorem fsMultiFsRecvC_qDom {stage la laAux : Bool} {sIdx qep' qR B0 L Δcka : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (tE : Expr _ Γ .nat)
    (vE : Expr _ Γ (.sum (.base .rs) .nat)) (hdrE : Expr _ Γ (ckaHdrTyAt ℓ Pt))
    (ctE : Expr _ Γ (.base .ct)) (recE : Expr _ Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (htNo : noOpExpr tE = true)
    (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      hdrVal.1 < 2 ^ 60 ∧ ctVal.1 < 2 ^ 60 ∧ (BitCodec.encode (hdrVal, lctOfV ctVal)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE) (fun _ _ => True) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hRet := SubstGsuppQDom.ret_noOp (n := n) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la)
    (sIdx := sIdx) (qep' := qep') (qR := qR) (P := P) hwEnv hrWire
    (.pair hE (.pair ctxE (.pair tE (.pair vE (.pair hdrE (.pair ctE recE))))))
    (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo⟩)
    (Post := fun ρ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP hdrE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP ctE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP recE).eval (evalEnvMap envMap ρ)))
    (fun _ _ => rfl)
  cases laAux
  · dsimp only [fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt]
    refine SubstGsuppQDom.bind hRet (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnvFst hwEnv) _ rfl
      (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
      (SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
          (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)))))
    refine fsRecvIjDl_qDom (L := L) _ _ _ _ _ _ _ _ _
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
      rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      fun ρ hp3 => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩⟩
        have htupEq := hp3.1.1.2; simp only [envHd_cons, envTl_cons] at htupEq
        dsimp only; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        dsimp only [compilePureAuxExpr, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
        rw [htupEq]; exact hPre ρ hp3.1.1.1
  · dsimp only [fsMultiFsRecvC, ↓reduceIte, fsMultiHsGetBookAt]
    refine SubstGsuppQDom.bind hRet (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnvFst hwEnv) _ rfl
      (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl))))
    refine fsRecvIjDl_qDom (L := L) _ _ _ _ _ _ _ _ _
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) ((isWireOnly_renameM _ _).trans rfl)
      rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      fun ρ hp2 => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩
        have htupEq := hp2.1.2; simp only [envHd_cons, envTl_cons] at htupEq
        dsimp only; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        dsimp only [compilePureAuxExpr, Expr.v1, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
        rw [htupEq]; exact hPre ρ hp2.1.1

public theorem fsMultiDFBucketPaperFsRecvC_qDom {stage la laAux : Bool} {sIdx qep' qR B0 L Δcka : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (tE : Expr _ Γ .nat)
    (vE : Expr _ Γ (.sum (.base .rs) .nat)) (hdrE : Expr _ Γ (ckaHdrTyAt ℓ Pt))
    (ctE : Expr _ Γ (.base .ct)) (recE : Expr _ Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (htNo : noOpExpr tE = true)
    (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      hdrVal.1 < 2 ^ 60 ∧ ctVal.1 < 2 ^ 60 ∧ (BitCodec.encode (hdrVal, lctOfV ctVal)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE) (fun _ _ => True) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  dsimp only [fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketHsGetBookAt]
  refine SubstGsuppQDom.bind
    (Qa := fun ρ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP hdrE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP ctE).eval (evalEnvMap envMap ρ),
        (compilePureAuxExpr MP recE).eval (evalEnvMap envMap ρ)))
    (SubstGsuppQDom.ret_noOp hwEnv hrWire (.pair hE (.pair ctxE (.pair tE (.pair vE (.pair hdrE (.pair ctE recE))))))
      (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo⟩) (fun _ _ => rfl))
    (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnvFst hwEnv) _ rfl (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
      (SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
          (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)))))
  refine fsRecvIjDl_qDom (L := L) _ _ _ _ _ _ _ _ _
    (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
    rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun ρ hp3 => by
      rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩⟩
      have htupEq := hp3.1.1.2; simp only [envHd_cons, envTl_cons] at htupEq
      dsimp only; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      dsimp only [compilePureAuxExpr, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
      rw [htupEq]; exact hPre ρ hp3.1.1.1

public theorem vRecvC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (sE : Expr _ Γ (mVpTyAt ℓ Pt))
    (cE : Expr _ Γ (ckaHdrCtTyAt ℓ Pt)) (recE : Expr _ Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr cE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := (compilePureAuxExpr MP cE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP cE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM) ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl cVal ∧
      (BitCodec.encode (cVal.1, lctOfV cVal.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (vRecvC hk hE ctxE pE sE cE recE)
      (fun _ yr => ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) → t' < 2 ^ 60 ∧ i' < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt m') := by
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (vRecvC hk hE ctxE pE sE cE recE) (fun _ _ => True) := by
    let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    dsimp only [vRecvC]
    refine SubstGsuppQDom.bind
      (Qa := fun ρ tup =>
        tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP pE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP sE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP cE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP recE).eval (evalEnvMap envMap ρ)))
      (SubstGsuppQDom.ret_noOp hwEnv hrWire (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE)))))
        (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, hpNo, hsNo, hcNo, hrecNo⟩) (fun _ _ => rfl))
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.bind (Qa := fun _ _ => True)
          (SubstGsuppQDom.of_csCrB_triv _ _ _ _ (by dsimp only [vRecvStep1C, compQTagsB]; simp only [hSrTag, Bool.and_true]))
          (SubstGsuppQDom.caseOpt_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
            (SubstGsuppQDom.caseOpt_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
              (SubstGsuppQDom.caseOpt_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
                (SubstGsuppQDom.bind (Qa := fun _ _ => True) ?_ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)))))))
    refine hFrQ _ _ _ _ _ _ _ _ _ _
      (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))))
      ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans rfl)))
      rfl rfl rfl rfl rfl rfl rfl ?_
    rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, ρ⟩⟩⟩⟩⟩) hp5
    have htupEq := hp5.1.2; simp only [envHd_cons, envTl_cons] at htupEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hc60, hh60, _, hLen, _⟩ := hPre ρ hp5.1.1
    rw [compilePureAuxExpr_fsLite_eq_fsPure] at hc60 hh60 hLen
    dsimp only; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
    dsimp only [compilePureAuxExpr, Expr.v4, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
    rw [htupEq]; exact ⟨hh60, hc60, hLen⟩
  exact (SubstGsuppQDom.combine_substSrcOK hQ
    (vRecvC_substSrcOK hHk h2Fit hTcFit hPt envMap rExpr hE ctxE pE sE cE recE hwEnv hrWire hhNo hctxNo hpNo hsNo hcNo hrecNo hAux
      (fun ρ hp _ => let ⟨f1, f2, f3, f4, f5, f6, hHR, hGs, hVp, hctB, hc60, hh60, hLR, _, hRec⟩ := hPre ρ hp
        ⟨f1, f2, f3, f4, f5, f6, hHR, hGs, hVp, hctB, hc60, hh60, hLR, hRec⟩)) hEnv).conseq
    (fun _ h => h) (fun _ _ _ ⟨hS, _⟩ s2 t' i' m' hSome => let ⟨_, _, ht60, _, hi192, _, hm⟩ := hS.2 s2 t' i' m' hSome; ⟨ht60, hi192, hm⟩)

private theorem revealLazyCsGate_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hsc60 : scPre < 2 ^ 60) (hu2 : u0 + 2 ≤ uMax)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix0 : (mapTy (fSortCKA ℓ Pt) t1).denote × (mapTy (fSortCKA ℓ Pt) t2).denote × (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.prod (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))) (mVpTyAt ℓ Pt) :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    {P : Env Δ → Prop} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hPre : ∀ ρ, P ρ →
      let tup : (mapTy (fSortCKA ℓ Pt) (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool))))).denote ×
        (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)).denote := (evalEnvMap envMap ρ).get .zero
      ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) tup.2 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 tup.1 (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.2) :
    let getBk := fun {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
          (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk := fun {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
          (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
        (entX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mBookTyAt ℓ Pt)) =>
      Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
        (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))
    let cVs : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) _
        (.prod (.opt (.opt (.base .ss))) (.prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool))))) :=
      .caseOpt (vpVS (.snd .v0)) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0)) (setBk (.fst .v4) .v2 (.pair (.bool true) (.snd (getBk (.fst .v4) .v2)))))))))
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P cVs
      (fun _ yh => ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096) := by
  intro getBk setBk cVs; dsimp only [cVs]
  refine SubstGsuppQDom.caseOpt_noOp hwEnv (vpVS (.snd .v0)) (by simp [vpVS, noOpExpr, Expr.v0])
    (SubstGsuppQDom.ret_noOp hwEnv hrWire _ rfl fun _ _ ssReal hSome => by
      injection hSome with hss; subst hss; change ([false] : List Bool).length ≤ 4096; decide)
    (SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnv1 hwEnv) .v0 rfl ?_ ?_)
  · refine SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))
      ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire)) _ rfl ?_
    rintro (_ | ⟨ss, _ | ⟨ssv, ρ⟩⟩) ⟨⟨hp, hSome⟩, hInl⟩ ssReal hOut
    simp only [envHd_cons, envTl_cons] at hp hSome hInl
    obtain ⟨_, _, hVp0⟩ := hPre ρ hp; rw [evalEnvMap_liftEnv1] at hInl
    dsimp only [compilePureAuxExpr, vpVS, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hInl hSome
    have hssLe := hVp0.2.1 ss (hSome.trans (congrArg some hInl))
    rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1] at hOut
    dsimp only [compilePureAuxExpr, Expr.v0, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOut
    injection hOut with hss; subst hss
    change (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096
    rw [encode_option_some_len (fsSendStOfV ss), encode_fsSendStOfV_len_eq]
    have h2 := encode_nat_len_le_124 (lt_of_le_of_lt hssLe hsc60); omega
  · refine SubstGsuppQDom.bind
      (Qa := fun _ qcs => ∀ ss, qcs.1 = some ss → (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := _ :: _ :: _ :: Γ) hc .cs u0
          (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr)) (.pair .v0 .unit)
          (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)) (by simp [noOpExpr, Expr.v0])
          ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire))
          (fun _ _ => by erw [compilePureAuxExpr_fsMulti_eq_fsPure]; exact (by simp [compilePureAuxExpr, exprFitsW, Expr.v0, mapVarAux]))
          (fun ρ ⟨⟨hp, hSome⟩, hInr⟩ => by
            rcases ρ with _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩
            change P ρ at hp
            change (compilePureAuxExpr _ (vpVS (.snd .v0))).eval (evalEnvMap envMap ρ) = some ssv at hSome
            change (compilePureAuxExpr _ .v0).eval (evalEnvMap (liftEnv1 envMap) (.cons ssv ρ)) = .inr sIdx' at hInr
            obtain ⟨hvpVf0, hInv0, _⟩ := hPre ρ hp; change ssv = .inr sIdx' at hInr
            dsimp only [compilePureAuxExpr, vpVS, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome
            have hsIdxVal : Fits w sIdx' := by have hv := hvpVf0.2.2.1; erw [hSome, hInr] at hv; exact hv
            erw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, exprWk1_eval, exprWk1_eval]
            exact ⟨⟨Nat.le_of_succ_le hu2, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
          (fun _ _ _ hqp _ ss hss => vsLen_of_qPost_cs hw192 hAns _ ss (hss ▸ hqp)))
        (fun ρ ⟨⟨hp, hSome⟩, hInr⟩ => by
          rcases ρ with _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩
          simp only [envHd_cons, envTl_cons] at hp hSome hInr
          obtain ⟨hvpVf0, _, _⟩ := hPre ρ hp; rw [evalEnvMap_liftEnv1] at hInr
          dsimp only [compilePureAuxExpr, vpVS, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hInr hSome
          have hsv : ValFitsW w (aEnc ℓ Pt) (.sum _ .nat) ssv := by have hv := hvpVf0.2.2.1; rw [hSome] at hv; exact hv
          have hsIdxVal : Fits w sIdx' := by rw [hInr] at hsv; exact hsv
          exact ⟨hsIdxVal, hsv, hEnv ρ hp⟩))
      (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) .v0 rfl
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) rfl _ rfl (fun _ _ _ h => nomatch h))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)))) rfl _
          (by simp [setBk, getBk, noOpExpr, Expr.v0, Expr.v2, Expr.v4])
          fun ρ ⟨⟨_, hLenPost⟩, hSomeCs⟩ ssReal hOut => by
            rcases ρ with _ | ⟨ss, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hSomeCs; rw [evalEnvMap_liftEnvFst] at hSomeCs
            dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSomeCs
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1] at hOut
            dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hOut
            injection hOut with hss; subst hss; exact hLenPost ss hSomeCs))

/-- Shared arm-2 tight output closure from `FsVpInv` + `unliftMultiDFVRE`. -/
private theorem fig8TightDFArm2_of_unlift_vp {q B0 L tcPre scPre skPre : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (vp0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)).denote)
    (ssReal : Option (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.base .ss)).denote)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    (hVp0 : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre vp0)
    (hvrEq : (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vrE).eval ρM = vp0.2.2.2.1) :
    let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    Fig8DFTightOut w n q (.inr (.inr (some (vp0.1, vp0.2.1, ssReal,
      (compilePureAuxExpr MP (unliftMultiDFVRE L vrE rngE)).eval ρM,
      vp0.2.2.2.2.1, vp0.2.2.2.2.2.1, vp0.2.2.2.2.2.2)))) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hUnl := unliftMultiDFVRE_eval_props (B0 := B0) (L := L) (tc := vp0.2.2.2.2.2.2) (skipCap := skPre)
    vrE rngE ρM (hvrEq ▸ hVp0.2.2.1) (hvrEq ▸ hVp0.2.2.2.1)
    ((le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => by
      rw [hvrEq]; rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl))).trans hVp0.2.2.2.2)
  let vrTbl0 : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
    (compilePureAuxExpr MP (unliftMultiDFVRE L vrE rngE)).eval ρM
  exact fig8TightDFArm2_fs (w := w) (q := q) (p := vp0.1) (rk := vp0.2.1) (vrTbl := vrTbl0)
    (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1) hPt hvsLen
    (hVp0.1.trans htcBound) (lt_of_le_of_lt hVp0.1 htc60) hUnl.2.1
    ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
      rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans (hUnl.2.2.trans hskBound))

public theorem fsMultiRevealC_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la laAux : Bool} {mo : Mode} {sIdx qep' qR B0 L tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) (hu2 : u0 + 2 ≤ uMax)
    {HPrefix0 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (vpE : Expr _ Γ (mVpTyAt ℓ Pt))
    {P : Env Δ → Prop} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiRevealC L mo laAux hE ctxE pE vpE) (fun _ yr => Fig8DFTightOut w n q (.inr (.inr yr.1.1))) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  cases laAux
  · dsimp only [fsMultiRevealC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstGsuppQDom.bind
      (Qa := fun ρ tup =>
        (EnvFitsW w (aEnc ℓ Pt) ρ ∧ tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ), (compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ∧ tup.2 = rExpr.eval ρ) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (OuterDFFsUBucketHooksSOK.ret_noOp_fs hwEnv hrWire (.pair hE vpE)
          (by simp [noOpExpr, hhNo, hvpNo]) (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun _ _ hρ => ⟨hρ, rfl, rfl⟩))) hEnv) ?_
    refine SubstGsuppQDom.bind (a := .prod (.opt (.opt (.base .ss))) (mHsTyAt ℓ Pt))
      (Qa := fun _ yh => ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (revealLazyCsGate_tight_gsuppQDom hc hAns hw192 hsIdxFit hsc60 hu2 (liftEnvFst envMap) (.snd (.var .zero))
        (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨hp1.2.2, hp1.2.1.1⟩) (isWireOnly_liftEnvFst hwEnv) rfl
        (fun ρ hp1 => by
          rcases ρ with _ | ⟨⟨tup, _⟩, ρ⟩
          simp only [envHd_cons, envTl_cons] at hp1
          obtain ⟨_, _, hInv0, hVp0⟩ := hPre ρ hp1.1
          have hvpVf : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) tup.2 := hp1.2.2.1.2
          rw [evalEnvMap_liftEnvFst]; dsimp only [Env.get_cons_zero, Expr.eval]
          rw [hp1.2.1.2.1] at hvpVf ⊢; rw [hp1.2.1.2.2]; exact ⟨hvpVf, hInv0, hVp0⟩))
      (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A))))
        (SubstGsuppQDom.ite_triv _
          (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A))))
          (SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
            (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))) rfl _
              (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE, unliftMultiEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
              fun ρ ⟨⟨⟨⟨hp0, ⟨_, htupEq, _⟩, _⟩, hLenPost⟩, hSomeSs⟩, _⟩ => by
                rcases ρ with _ | ⟨⟨rng, _⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, _⟩, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩⟩
                simp only [envHd_cons, envTl_cons] at hp0 htupEq hLenPost hSomeSs
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst] at hSomeSs
                dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSomeSs
                rw [unliftMultiVRE_eq_df, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
                dsimp only [compilePureAuxExpr, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                rw [htupEq]
                exact fig8TightDFArm2_of_unlift_vp (B0 := B0) (L := L)
                  (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0 _
                  ((compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ssReal
                  hPt (hLenPost ssReal hSomeSs) htcBound htc60 hskBound (hPre ρ hp0).2.2.2 rfl))))
  · dsimp only [fsMultiRevealC, ↓reduceIte]
    refine SubstGsuppQDom.bind
      (Qa := fun ρ tup => tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ), (compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)))
      (SubstGsuppQDom.ret_noOp hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo]) (fun _ _ => rfl)) ?_
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst hwEnv)
      (.caseOpt (vpVS (.snd .v0)) (.some .none) (.caseSum .v0 (.some (.some .v0)) .none)) (by simp [vpVS, noOpExpr, Expr.v0])
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A)))) ?_
    refine SubstGsuppQDom.ite_triv _
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) ((isWireOnly_renameM _ _).trans rfl) _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A)))) ?_
    refine SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl) ?_
    refine SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _
      (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE, unliftMultiEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2]) ?_
    rintro (_ | ⟨⟨rng, _⟩, _ | ⟨ssReal, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩) ⟨⟨⟨hp0, htupEq⟩, hSomeSs⟩, _⟩
    obtain ⟨_, _, _, hVp0⟩ := hPre ρ hp0; simp only [envHd_cons, envTl_cons] at htupEq hSomeSs
    rw [evalEnvMap_liftEnvFst] at hSomeSs
    dsimp only [compilePureAuxExpr, vpVS, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSomeSs
    rw [htupEq] at hSomeSs
    have hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 := by
      cases hvs : ((compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)).2.2.1 with
      | none => rw [hvs] at hSomeSs; injection hSomeSs with hss; subst hss; change ([false] : List Bool).length ≤ 4096; decide
      | some ssv =>
          rw [hvs] at hSomeSs; cases ssv with
          | inl ss =>
              dsimp only at hSomeSs; injection hSomeSs with hss; subst hss
              change (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096
              rw [encode_option_some_len (fsSendStOfV ss), encode_fsSendStOfV_len_eq]
              have h2 := encode_nat_len_le_124 (lt_of_le_of_lt (hVp0.2.1 ss hvs) hsc60); omega
          | inr _ => cases hSomeSs
    rw [unliftMultiVRE_eq_df, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
    dsimp only [compilePureAuxExpr, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    rw [htupEq]
    exact fig8TightDFArm2_of_unlift_vp (B0 := B0) (L := L)
      (vpVR (.snd (.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0 _
      ((compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ssReal
      hPt hvsLen htcBound htc60 hskBound hVp0 rfl

public theorem fsMultiDFBucketRevealC_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la laAux : Bool} {sIdx qep' qR B0 L tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) (hu2 : u0 + 2 ≤ uMax)
    {HPrefix0 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (vpE : Expr _ Γ (mVpTyAt ℓ Pt))
    {P : Env Δ → Prop} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketRevealC L laAux hE ctxE pE vpE) (fun _ yr => Fig8DFTightOut w n q (.inr (.inr yr.1.1))) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  dsimp only [fsMultiDFBucketRevealC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
    fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  refine SubstGsuppQDom.bind
    (Qa := fun ρ tup =>
      (EnvFitsW w (aEnc ℓ Pt) ρ ∧ tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ), (compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ∧ tup.2 = rExpr.eval ρ) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup)
    (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
      (SubstSrcOK.withValFitsW (OuterDFFsUBucketHooksSOK.ret_noOp_fs hwEnv hrWire (.pair hE vpE)
        (by simp [noOpExpr, hhNo, hvpNo]) (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun _ _ hρ => ⟨hρ, rfl, rfl⟩))) hEnv) ?_
  refine SubstGsuppQDom.bind (a := .prod (.opt (.opt (.base .ss))) (mbHsTyAt ℓ Pt))
    (Qa := fun _ yh => ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (revealLazyCsGate_tight_gsuppQDom hc hAns hw192 hsIdxFit hsc60 hu2 (liftEnvFst envMap) (.snd (.var .zero))
      (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨hp1.2.2, hp1.2.1.1⟩) (isWireOnly_liftEnvFst hwEnv) rfl
      (fun ρ hp1 => by
        rcases ρ with _ | ⟨⟨tup, _⟩, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1
        obtain ⟨_, _, hInv0, hVp0⟩ := hPre ρ hp1.1
        have hvpVf : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) tup.2 := hp1.2.2.1.2
        rw [evalEnvMap_liftEnvFst]; dsimp only [Env.get_cons_zero, Expr.eval]
        rw [hp1.2.1.2.1] at hvpVf ⊢; rw [hp1.2.1.2.2]; exact ⟨hvpVf, hInv0, hVp0⟩)) ?_
  refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl
    (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A)))) ?_
  refine SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl) ?_
  refine SubstGsuppQDom.ite_triv (anyExtMultiDFVRE L (vpVR (.snd .v3)) .v0)
    (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A)))) ?_
  refine SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))) rfl _
    (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiDFVRE, unliftMultiDFEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) ?_
  rintro (_ | ⟨⟨rng, _⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, _⟩, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩⟩) ⟨⟨⟨⟨hp0, ⟨_, htupEq, _⟩, _⟩, hLenPost⟩, hSomeSs⟩, _⟩
  simp only [envHd_cons, envTl_cons] at hp0 htupEq hLenPost hSomeSs
  rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst] at hSomeSs
  dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSomeSs
  rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
  dsimp only [compilePureAuxExpr, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  rw [htupEq]
  exact fig8TightDFArm2_of_unlift_vp (B0 := B0) (L := L)
    (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0 _
    ((compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ssReal
    hPt (hLenPost ssReal hSomeSs) htcBound htc60 hskBound (hPre ρ hp0).2.2.2 rfl

public theorem fsMultiDFBucketModeRevealC_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la gMain laAux : Bool} {tL : Option ℕ} {sIdx qep' qR B0 L tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) (hu2 : u0 + 2 ≤ uMax)
    {HPrefix0 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr _ Γ (cGsTy (mVpTyAt ℓ Pt))) (pE : Expr _ Γ .bool) (vpE : Expr _ Γ (mVpTyAt ℓ Pt))
    {P : Env Δ → Prop} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketModeRevealC L gMain laAux tL hE ctxE pE vpE)
      (fun _ yr => Fig8DFTightOut w n q (.inr (.inr yr.1.1))) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  cases gMain
  · dsimp only [fsMultiDFBucketModeRevealC, Bool.false_eq_true, ↓reduceIte, fsMultiDFBucketForgedHdrRevealC]
    refine SubstGsuppQDom.bind
      (Qa := fun ρ tup =>
        (EnvFitsW w (aEnc ℓ Pt) ρ ∧ tup.1 = ((compilePureAuxExpr MP hE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP ctxE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP pE).eval (evalEnvMap envMap ρ),
          (compilePureAuxExpr MP vpE).eval (evalEnvMap envMap ρ)) ∧ tup.2 = rExpr.eval ρ) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (mbHsTyAt ℓ Pt) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .bool (mVpTyAt ℓ Pt))))) (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (OuterDFFsUBucketHooksSOK.ret_noOp_fs hwEnv hrWire (.pair hE (.pair ctxE (.pair pE vpE)))
          (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨hhNo, hctxNo, hpNo, hvpNo⟩)
          (fun ρ hp _ => let ⟨f1, f2, f3, f4, _⟩ := hPre ρ hp; ⟨f1, f2, f3, f4⟩) (fun _ _ hρ => ⟨hρ, rfl, rfl⟩))) hEnv)
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8TightDFArm2_none (q := q) (n := n) (.inl (.inr .A)))) ?_)
    exact fsMultiDFBucketRevealC_tight_gsuppQDom (Γ := _ :: Γ) (laAux := laAux) (cntPre := cntPre) (HPrefix0 := HPrefix0)
      hc hAns hw192 hsIdxFit hPt htcBound htc60 hsc60 hskBound hu2 (liftEnvFst envMap) (.snd (.var .zero))
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨hp1.2.2, hp1.2.1.1⟩) (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl
      fun ρ hp1 => by
        rcases ρ with _ | ⟨⟨_, _⟩, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1
        obtain ⟨_, _, _, _, hInv0, hVp0⟩ := hPre ρ hp1.1; dsimp only; rw [evalEnvMap_liftEnvFst]
        dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero]
        rw [hp1.2.1.2.1, hp1.2.1.2.2]; exact ⟨trivial, trivial, hInv0, hVp0⟩
  · exact fsMultiDFBucketRevealC_tight_gsuppQDom (laAux := laAux) (cntPre := cntPre) (HPrefix0 := HPrefix0)
      hc hAns hw192 hsIdxFit hPt htcBound htc60 hsc60 hskBound hu2 envMap rExpr hE ctxE pE vpE hEnv hwEnv hrWire hhNo hvpNo
      (fun ρ hp => let ⟨f1, _, _, f4, hInv, hVp⟩ := hPre ρ hp; ⟨f1, f4, hInv, hVp⟩)

/-! ## §3. Tight Engine Subroutine `SubstGsuppQDom` Lemmas (`transmitEC`, `challEC`, `deliverEC`, `injectEC`, `deliverForgeEC`, `corrECShiftedPaper`) -/

public theorem transmitEC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSsTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX cX, compQTagsB csCrHdrTagB (hk.startSend hX ctxX pX tX γX σX cX) = true)
    (hFsQ : HookFsSendQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (π : Policy) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hQepFit : Fits w qep) (hEp1Fit : Fits w (epCap + 1))
    (hEpDFit : Fits w (epCap + Δ)) (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x)
    (hQepCap : qep ≤ epCap) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (sendArgTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP argE).eval ρM).2.1) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (transmitEC hk L Δ qep π esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaHdrCtTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inl yr.1.1)) := by
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_succ _)) hEp1Fit
  have hTc60 : tcPost < 2 ^ 60 := lt_of_le_of_lt hHk.tc_le_ep hEpLt60
  have hU1Fit : Fits w (used + 1) := fits_mono (Nat.succ_le_succ (Nat.le_succ _)) hU2Fit
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (transmitEC hk L Δ qep π esE argE) (fun _ yr => Fig8DFTightOut w n q (.inl yr.1.1)) := by
    dsimp only [transmitEC]
    refine SubstGsuppQDom.bind (a := .prod (esTy (mVpTyAt ℓ Pt) hsT) (sendArgTyAt ℓ Pt))
      (Qa := fun _ tup =>
        (HR0 tup.1.1.2.1 tup.2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
          FsSendMsgOK ℓ Pt tup.1.2.2.1) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (sendArgTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire (.pair esE argE)
          (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
          (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun ρ hp _ => (hPre ρ hp).2.2))) hEnv) ?_
    refine SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm0_none)) ?_
    refine SubstGsuppQDom.caseOpt_noOp_fits (Γ := _ :: Γ) (Wd := Wd)
      (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv)
      (cEpMgmtE Δ qep (esG (.fst .v0)) (.fst (.snd .v0)) (isSomeE (.snd (.snd (.snd .v0)))))
      (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
      (fun ρ hp1 => by
        rcases ρ with _ | ⟨⟨_, _⟩, _⟩
        rw [evalEnvMap_liftEnvFst, ← compilePureAuxExpr_fsLite_eq_fsPure]
        exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial) hp1.2.1.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm0_none)) ?_
    refine SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
      ((isWireOnly_renameM _ _).trans rfl) _ rfl (fun _ _ => fig8DFTightOut_arm0_none)) ?_
    refine SubstGsuppQDom.bind (a := .prod (.opt (.prod (mVpTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt))) hsT)
      (Qa := fun _ yr1 => ∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) → hdr.1 < 2 ^ 60 ∧ FsSendCtOK ℓ q n Pt ct)
      (vSendC_tight_gsuppQDom (Γ := _ :: _ :: Γ) hOps hHk hSsTag hFsQ h2Fit hTcFit hTc60
        (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _
        (by rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) hp2; exact ⟨hp2.2.2, hp2.1.2.2, hEnv _ hp2.1.1⟩)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ hp2 => by
          rcases ρ with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          have hs1Spec := gsOK_cEpMgmtE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) Δ qep hQepCap _ _ _ _ hp2.1.2.1.2.1 s1
            (by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact hp2.2.1)
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial,
            hp2.1.2.1.1, hs1Spec.1, hs1Spec.1.vpP tup.2.1, hp2.1.2.1.2.2, rfl⟩)) ?_
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) (.fst .v0) rfl
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ => fig8DFTightOut_arm0_none)) ?_
    let arm0Post : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy (fSortCKA ℓ Pt) (.opt (ckaHdrCtTyAt ℓ Pt))).denote → Prop :=
      fun _ ct? => Fig8DFTightOut w n q (.inl ct?)
    refine SubstGsuppQDom.ret_pair_fst_noOp (Post := arm0Post)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
      (.some (.snd .v0)) _ (by simp [noOpExpr, Expr.v0])
      fun ρ ⟨⟨_, hSendPost⟩, hSome⟩ => by
        rcases ρ with _ | ⟨⟨st', ⟨ep0, t?⟩, ct⟩, _ | ⟨⟨_, _⟩, _⟩⟩
        simp only [envHd_cons, envTl_cons] at hSome; rw [evalEnvMap_liftEnvFst] at hSome
        dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome
        obtain ⟨hhdr60, hctOK⟩ := hSendPost st' (ep0, t?) ct hSome
        rw [evalEnvMap_liftEnv1]; dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero]
        exact fig8TightDFArm0_of_fsSendCtOK (q := q) (n := n) t? hhdr60 hPt hctOK
  exact (SubstGsuppQDom.combine_substSrcOK hQ
    (SubstSrcOK.withValFitsW (transmitEC_substSrcOK hOps hHk π hℓ hPt h2Fit hLFit hQepFit hEp1Fit hEpDFit hIdx1Fit hU2Fit
      hPiStarFit hPiTLFit hQepCap hEpLt60 hIdxMa envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux (fun ρ hp _ => hPre ρ hp)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

public theorem challEC_noChall_tight_gsuppQDom {q : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ} {hsT : Ty (prngSigAt ℓ Pt)}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT)
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)) (π : Policy)
    (hNoChall : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), cfg.challOKE e = .bool false)
    {epCap idxCap maxAccCap used tcPre scPre skPre : ℕ}
    {HR : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    (h2Fit : Fits w 2) (hQepFit : Fits w qep) (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ))
    (hU1Fit : Fits w (used + 1)) (hQepCap : qep ≤ epCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    {P : Env Δctx → Prop} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (challEC hk L Δ qep cfg π esE argE)
      (fun _ yr =>
        (HR yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaHdrCtTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inl yr.1.1)) := by
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (challEC hk L Δ qep cfg π esE argE) (fun _ yr => Fig8DFTightOut w n q (.inl yr.1.1)) := by
    dsimp only [challEC]; simp only [hNoChall]
    refine SubstGsuppQDom.bind (Qa := fun _ _ => True)
      (SubstGsuppQDom.ret_noOp hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self]) (fun _ _ => trivial))
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm0_none))
        (SubstGsuppQDom.caseOpt_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm0_none))
          (SubstGsuppQDom.ite_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ rfl
            (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) ((isWireOnly_renameM _ _).trans rfl) _ rfl (fun _ _ => fig8DFTightOut_arm0_none))
            (SubstGsuppQDom.of_false _ fun _ hp2 => by
              have hb : (_ : Bool) = false := hp2.2; revert hb
              dsimp only [orE, compilePureAuxExpr, Expr.eval]; split_ifs <;> intro hb <;> simp at hb))))
  exact (SubstGsuppQDom.combine_substSrcOK (Wd := Wd) hQ
    (SubstSrcOK.withValFitsW (Wd := Wd) (challEC_noChall_substSrcOK (Wd := Wd) hk cfg π hNoChall
      h2Fit hQepFit hEp1Fit hEpDFit hU1Fit hQepCap envMap rExpr esE argE hwEnv hrWire hesNo hargNo (fun ρ hp _ => hPre ρ hp)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

public theorem deliverEC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L maxSkip : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (mbRecvArgTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl cVal ∧
      (BitCodec.encode (cVal.1, lctOfV cVal.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (deliverEC hk L maxSkip cfg esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inl yr.1.1))) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono hHk.tc_le_ep hEpFit
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (deliverEC hk L maxSkip cfg esE argE) (fun _ yr => Fig8DFTightOut w n q (.inr (.inl yr.1.1))) := by
    dsimp only [deliverEC]
    let ctx1 : List (Ty (prngSigAt ℓ Pt)) := .prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt) :: Γ
    refine SubstGsuppQDom.bind (a := .prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt))
      (Qa := fun _ tup =>
        (HR0 tup.1.1.2.1 tup.2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
          tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.1.1 < 2 ^ 60 ∧
          LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl tup.1.2.2 ∧
          (BitCodec.encode (tup.1.2.2.1, lctOfV tup.1.2.2.2)).length ≤ sessQueryMaxF8 ℓ n) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire (.pair esE argE)
          (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
          (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun ρ hp _ => (hPre ρ hp).2.2))) hEnv) ?_
    refine SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none)) ?_
    let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    refine SubstGsuppQDom.caseOpt_fsPure (Γ := ctx1) (a := cRecTy) (Wd := Wd)
      (P₀ := fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
        GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
        ((compilePureAuxExpr MP (Γ := ctx1) (.snd (.snd .v0))).eval ρM).2.2.1.1.length ≤ fsRecvByteCap ℓ n)
      (Qe₀ := fun _ (y : Option ((Bool × ℕ × ℕ) × (lpubT.denote × Plain ℓ) × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r)
      (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv)
      (cInTransitE_fs_sessOK hw64 hℓ hLFit hOps (Γ := ctx1) (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (fun _ h => h.1)
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ h _ => h.2.1))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ h _ => h.2.2)))
      (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1), by rw [evalEnvMap_liftEnvFst]; exact ⟨hp1.2.1.2.1, hp1.2.1.2.2.1⟩⟩)
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none)) ?_
    refine SubstGsuppQDom.bind (a := .prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT)
      (Qa := fun _ yr1 => ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) → t' < 2 ^ 60 ∧ i' < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt m')
      (vRecvC_tight_gsuppQDom (Γ := cRecTy :: ctx1) hHk hSrTag hFrQ h2Fit hTcFit hPt
        (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _
        (by rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) hp2; exact ⟨hp2.2.2, hp2.1.2.2, hEnv _ hp2.1.1⟩)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v1]) rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ hp2 => by
          rcases ρ with _ | ⟨r1, _ | ⟨⟨tup, _⟩, _⟩⟩
          obtain ⟨_, _, hr1OK⟩ := hp2.2.1 r1 rfl
          obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn, hWireLen⟩ := hp2.1.2.1
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
            hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn, hWireLen,
            fun r hr => by injection hr with hEq; subst hEq; exact hr1OK⟩)) ?_
    let arm1Post : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy (fSortCKA ℓ Pt) (.opt (ckaRrTyAt ℓ Pt))).denote → Prop :=
      fun _ rr? => Fig8DFTightOut w n q (.inr (.inl rr?))
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) (.fst .v0) rfl
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
      (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) .v0 rfl
        (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
          (.some (.inl .unit)) _ rfl (fun _ _ => fig8DFTightOut_arm1_rejected))
        (SubstGsuppQDom.bind (Qa := fun _ _ => True)
          (SubstGsuppQDom.of_csCrB_triv _ _ _ _ (by dsimp only [commitEC]; rw [hHk.commit_eq]; rfl))
          (SubstGsuppQDom.caseOpt_triv (.fst .v0)
            (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
            (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post)
              (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))))
              (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.ite (cChallContainsE L (esG (.fst .v6)) (cRecPos .v5)) .none (.some (.snd (.snd (.snd .v2))))))))) _
              (by simp only [noOpExpr, Expr.v2, Expr.v5, Expr.v6, esG, cRecPos, Bool.and_true, Bool.true_and]
                  exact noOpExpr_of_exprOps_false _ (exprOps_false_cChallContainsE L (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
              fun ρ ⟨⟨⟨⟨_, hRecvPost⟩, hSome1⟩, hSome2⟩, _⟩ => by
                rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
                simp only [envHd_cons, envTl_cons] at hSome1 hSome2
                rw [evalEnvMap_liftEnvFst] at hSome1; rw [evalEnvMap_liftEnv1] at hSome2
                dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome1 hSome2
                obtain ⟨ht60, hi192, hm'OK⟩ := hRecvPost st' t' i' m' (hSome1.trans (congrArg some hSome2))
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1]
                exact fig8TightDFArm1_of_fsRecvMsgOK (w := w) ht60 hi192 fun m hm => by
                  dsimp only [compilePureAuxExpr, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hm
                  split_ifs at hm; injection hm with hEq; subst hEq; exact hm'OK))))
  exact (SubstGsuppQDom.combine_substSrcOK hQ
    (SubstSrcOK.withValFitsW (deliverEC_substSrcOK hw64 hℓ hPt hOps cfg hHk h2Fit hL1Fit hEpFit hSkipFit
      envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux
      (fun ρ hp _ => let ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR, _⟩ := hPre ρ hp; ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR⟩)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

private theorem injDfAfterRecv_qDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    {Γ1 : List (Ty (prngSigAt ℓ Pt))} {Δ1 : List (Ty (atomicSig ℓ Pt))}
    {envMap1 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ1) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ1 u}
    {rExpr1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ1 (routerStTy ℓ Pt)} {P1 : Env Δ1 → Prop}
    {cRecv : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ1 (.prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT)}
    (hcRecv : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap1 rExpr1 P1 cRecv
      (fun _ yr1 => ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) → t' < 2 ^ 60 ∧ i' < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt m'))
    (hwEnv1 : ∀ ⦃u⦄ v, isWireOnly (envMap1 (u := u) v) = true)
    (esNoneE : Expr _ (.prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT :: Γ1) (esTy (mVpTyAt ℓ Pt) hsT))
    (esRej1E : Expr _ (.opt (mRecvInTyAt ℓ Pt) :: .prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT :: Γ1) (esTy (mVpTyAt ℓ Pt) hsT))
    (guardE trivE : Expr _ (mRecvInTyAt ℓ Pt :: .opt (mRecvInTyAt ℓ Pt) :: .prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT :: Γ1) .bool)
    (esRej2E esRej3E esComE : Expr _ (mRecvInTyAt ℓ Pt :: .opt (mRecvInTyAt ℓ Pt) :: .prod (.opt (.opt (mRecvInTyAt ℓ Pt))) hsT :: Γ1) (esTy (mVpTyAt ℓ Pt) hsT))
    (sComE : Expr _ _ (cGsTy (mVpTyAt ℓ Pt))) (pComE : Expr _ _ .bool)
    (oldComE newComE : Expr _ _ (mVpTyAt ℓ Pt)) (posComE : Expr _ _ posTy) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap1 rExpr1 P1
      (.bind cRecv (.caseOpt (.fst .v0) (.ret (.pair .none esNoneE))
        (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) esRej1E))
          (.ite guardE (.ret (.pair (.some (.inl .unit)) esRej2E))
            (.ite trivE (.bind (commitEC hk L esComE sComE pComE oldComE newComE posComE)
                (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
                  (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                    (esSetG (.snd .v1) .v0)))))
              (.ret (.pair (.some (.inl .unit)) esRej3E)))))))
      (fun _ yr => Fig8DFTightOut w n q (.inr (.inl yr.1.1))) := by
  let arm1Post : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy (fSortCKA ℓ Pt) (.opt (ckaRrTyAt ℓ Pt))).denote → Prop :=
    fun _ rr? => Fig8DFTightOut w n q (.inr (.inl rr?))
  refine SubstGsuppQDom.bind hcRecv
    (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst hwEnv1) (.fst .v0) rfl
      (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnvFst hwEnv1) .none _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
      (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)) .v0 rfl
        (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)) (.some (.inl .unit)) _ rfl (fun _ _ => fig8DFTightOut_arm1_rejected))
        (SubstGsuppQDom.ite_triv guardE
          (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) (.some (.inl .unit)) _ rfl (fun _ _ => fig8DFTightOut_arm1_rejected))
          (SubstGsuppQDom.ite_triv trivE
            (SubstGsuppQDom.bind (Qa := fun _ _ => True) (SubstGsuppQDom.of_csCrB_triv _ _ _ _ (by dsimp only [commitEC]; rw [hHk.commit_eq]; rfl))
              (SubstGsuppQDom.caseOpt_triv (.fst .v0)
                (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)))) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
                (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)))))
                  (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2)))))))) _ (by simp [noOpExpr, Expr.v2])
                  fun ρ ⟨⟨⟨⟨_, hRecvPost⟩, hSome1⟩, hSome2⟩, _⟩ => by
                    rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
                    simp only [envHd_cons, envTl_cons] at hSome1 hSome2
                    rw [evalEnvMap_liftEnvFst] at hSome1; rw [evalEnvMap_liftEnv1] at hSome2
                    dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome1 hSome2
                    obtain ⟨ht60, hi192, hm'OK⟩ := hRecvPost st' t' i' m' (hSome1.trans (congrArg some hSome2))
                    rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1]
                    exact fig8TightDFArm1_of_fsRecvMsgOK (w := w) ht60 hi192 fun m hm => by
                      dsimp only [compilePureAuxExpr, Expr.v2, mapVarAux, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hm
                      injection hm with hEq; subst hEq; exact hm'OK)))
            (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm1Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) (.some (.inl .unit)) _ rfl (fun _ _ => fig8DFTightOut_arm1_rejected))))))

/-- Shared `hQ` proof for both `injectEC` (`b1 = false`) and `injectECB1` (`b1 = true`). -/
private theorem injectECGen_hQ {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (mbRecvArgTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl cVal ∧
      (BitCodec.encode (cVal.1, lctOfV cVal.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (injectECGen b1 hk L Δ qep tStar cfg esE argE) (fun _ yr => Fig8DFTightOut w n q (.inr (.inl yr.1.1))) := by
  let ctx1 : List (Ty (prngSigAt ℓ Pt)) := .prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt) :: Γ
  have hPair : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (.ret (.pair esE argE))
      (fun _ tup =>
        (HR0 tup.1.1.2.1 tup.2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
          tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.1.1 < 2 ^ 60 ∧
          LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl tup.1.2.2 ∧
          (BitCodec.encode (tup.1.2.2.1, lctOfV tup.1.2.2.2)).length ≤ sessQueryMaxF8 ℓ n) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup) :=
    SubstGsuppQDom.of_csCrB_and_substSrcOK (n := n) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (envMap := envMap) (rExpr := rExpr) (P := P) rfl
      (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire (.pair esE argE)
        (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
        (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun ρ hp _ => (hPre ρ hp).2.2))) hEnv
  have hRecv := vRecvC_tight_gsuppQDom (Γ := ctx1) hHk hSrTag hFrQ h2Fit hTcFit hPt
    (liftEnvFst envMap) (.snd (.var .zero)) (esH (.fst .v0)) (esG (.fst .v0)) (.fst (.snd .v0))
    (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    (P := fun ρ1 => P (envTl ρ1) ∧
      ((HR0 (envHd ρ1).1.1.2.1 (envHd ρ1).2 ∧
        GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (envHd ρ1).1.1.1 ∧
        (envHd ρ1).1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ (envHd ρ1).1.2.2.2.1 < 2 ^ 60 ∧ (envHd ρ1).1.2.2.1.1 < 2 ^ 60 ∧
        LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (envHd ρ1).1.2.2 ∧
        (BitCodec.encode ((envHd ρ1).1.2.2.1, lctOfV (envHd ρ1).1.2.2.2)).length ≤ sessQueryMaxF8 ℓ n) ∧
       ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (mbRecvArgTyAt ℓ Pt))) (routerStTy ℓ Pt)) (envHd ρ1)))
    (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv) rfl
    rfl rfl rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0]) rfl rfl
    (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
    (fun ρ hp1 => by
      rcases ρ with _ | ⟨⟨tup, _⟩, _⟩
      obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn, hWireLen⟩ := hp1.2.1
      exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
        hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn, hWireLen, fun _ h => nomatch h⟩)
  cases b1 <;>
    (dsimp only [injectECGen, Bool.false_eq_true, ↓reduceIte, injectEC, injectECB1]
     exact SubstGsuppQDom.bind hPair (SubstGsuppQDom.ite_triv _
       (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
       (injDfAfterRecv_qDom hHk hRecv (isWireOnly_liftEnvFst hwEnv) _ _ _ _ _ _ _ _ _ _ _ _)))

public theorem injectEC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1)) (hEpDFit : Fits w (epCap + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (mbRecvArgTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl cVal ∧
      (BitCodec.encode (cVal.1, lctOfV cVal.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (injectEC hk L Δ qep cfg esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inl yr.1.1))) :=
  (SubstGsuppQDom.combine_substSrcOK
    (injectECGen_hQ (tStar := 0) false hPt cfg hHk hSrTag hFrQ h2Fit (fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpDFit)
      envMap rExpr esE argE hEnv hwEnv hrWire hesNo hargNo hAux hPre)
    (SubstSrcOK.withValFitsW (injectEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEpDFit
      envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux
      (fun ρ hp _ => let ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR, _⟩ := hPre ρ hp; ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR⟩)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

public theorem injectECGen_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (mbRecvArgTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl cVal ∧
      (BitCodec.encode (cVal.1, lctOfV cVal.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (injectECGen b1 hk L Δ qep tStar cfg esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inl yr.1.1))) :=
  (SubstGsuppQDom.combine_substSrcOK
    (injectECGen_hQ (tStar := tStar) b1 hPt cfg hHk hSrTag hFrQ h2Fit (fits_mono (hHk.tc_le_ep.trans (by omega)) hEpD2Fit)
      envMap rExpr esE argE hEnv hwEnv hrWire hesNo hargNo hAux hPre)
    (SubstSrcOK.withValFitsW (injectECGen_substSrcOK b1 hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
      hEpD2Fit htStarFit envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux
      (fun ρ hp _ => let ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR, _⟩ := hPre ρ hp; ⟨f1, f2, hHR, hGs, hB, hc60, hh60, hLR⟩)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

/-- Shared `hQ` proof for both `deliverForgeEC` (`b1 = false`) and `deliverForgeECB1` (`b1 = true`). -/
private theorem deliverForgeECGen_hQ {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hTcFit : Fits w tcPost)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt)))) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl c'0Val ∧
      (BitCodec.encode (c'0Val.1, lctOfV c'0Val.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE) (fun _ yr => Fig8DFTightOut w n q (.inr (.inl yr.1.1))) := by
  let ctx1 : List (Ty (prngSigAt ℓ Pt)) := .prod (esTy (mVpTyAt ℓ Pt) hsT) (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt))) :: Γ
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hPair : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (.ret (.pair esE argE))
      (fun _ tup =>
        (HR0 tup.1.1.2.1 tup.2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
          tup.1.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
          tup.1.2.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.2.1.1 < 2 ^ 60 ∧
          LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl tup.1.2.2.2 ∧
          (BitCodec.encode (tup.1.2.2.2.1, lctOfV tup.1.2.2.2.2)).length ≤ sessQueryMaxF8 ℓ n) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt))))) (routerStTy ℓ Pt)) tup) :=
    SubstGsuppQDom.of_csCrB_and_substSrcOK (n := n) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (envMap := envMap) (rExpr := rExpr) (P := P) rfl
      (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire (.pair esE argE)
        (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
        (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun ρ hp _ => (hPre ρ hp).2.2))) hEnv
  have hInTr := cInTransitE_fs_sessOK hw64 hℓ hLFit hOps (Γ := ctx1)
    (P := fun ρM =>
      ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
      ((compilePureAuxExpr MP (Γ := ctx1) (.fst (.snd (.snd .v0)))).eval ρM).2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (fun _ h => h.1)
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ h _ => h.2.1))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP _ (exprOps_false_of_noOpExpr _ rfl) (fun _ _ _ => trivial) (fun _ h _ => h.2.2))
  have hRecv := vRecvC_tight_gsuppQDom (Γ := cRecTy :: ctx1) hHk hSrTag hFrQ h2Fit hTcFit hPt
    (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
    (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
    (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd (.snd .v1))) .none
    (P := fun ρ2 =>
      (P (envTl (envTl ρ2)) ∧
        ((HR0 (envHd (envTl ρ2)).1.1.2.1 (envHd (envTl ρ2)).2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (envHd (envTl ρ2)).1.1.1 ∧
          (envHd (envTl ρ2)).1.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ (envHd (envTl ρ2)).1.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
          (envHd (envTl ρ2)).1.2.2.2.2.1 < 2 ^ 60 ∧ (envHd (envTl ρ2)).1.2.2.2.1.1 < 2 ^ 60 ∧
          LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (envHd (envTl ρ2)).1.2.2.2 ∧
          (BitCodec.encode ((envHd (envTl ρ2)).1.2.2.2.1, lctOfV (envHd (envTl ρ2)).1.2.2.2.2)).length ≤ sessQueryMaxF8 ℓ n) ∧
         ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) hsT) (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt))))) (routerStTy ℓ Pt)) (envHd (envTl ρ2)))) ∧
      ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) cRecTy) (envHd ρ2))
    (by rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) hp2; exact ⟨hp2.2, hp2.1.2.2, hEnv _ hp2.1.1⟩)
    (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v1]) rfl rfl
    (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
    (fun ρ hp2 => by
      rcases ρ with _ | ⟨_, _ | ⟨⟨tup, _⟩, _⟩⟩
      obtain ⟨hHR0, hGs0, _, hct'Len, hct'Idx60, hct'Ep60, hLocIn, hWireLen⟩ := hp2.1.2.1
      exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
        hHR0, hGs0, hGs0.vpP tup.2.1, hct'Len, hct'Idx60, hct'Ep60, hLocIn, hWireLen, fun _ h => nomatch h⟩)
  cases b1 <;>
    (dsimp only [deliverForgeECGen, Bool.false_eq_true, ↓reduceIte, deliverForgeEC, deliverForgeECB1]
     exact SubstGsuppQDom.bind hPair
       (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
         (SubstGsuppQDom.caseOpt_fsPure (Γ := ctx1) (a := cRecTy) (Wd := Wd)
           (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv) hInTr
           (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1; exact ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1), by rw [evalEnvMap_liftEnvFst]; exact ⟨hp1.2.1.2.1, hp1.2.1.2.2.1⟩⟩)
           (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
           (SubstGsuppQDom.ite_triv _
             (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) ((isWireOnly_renameM _ _).trans rfl) _ rfl (fun _ _ => fig8DFTightOut_arm1_none))
             ((injDfAfterRecv_qDom hHk hRecv (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ _ _ _ _ _ _ _ _ _ _ _).conseq
               (fun _ hp2 => ⟨hp2.1, hp2.2.2⟩) (fun _ _ _ h => h))))))

public theorem deliverForgeEC_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1)) (hEpDFit : Fits w (epCap + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt)))) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl c'0Val ∧
      (BitCodec.encode (c'0Val.1, lctOfV c'0Val.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (deliverForgeEC hk L Δ qep cfg esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inl yr.1.1))) :=
  (SubstGsuppQDom.combine_substSrcOK
    (deliverForgeECGen_hQ (tStar := 0) false hw64 hℓ hPt hOps cfg hHk hSrTag hFrQ h2Fit (fits_mono (Nat.le_succ _) hL1Fit)
      (fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpDFit) envMap rExpr esE argE hEnv hwEnv hrWire hesNo hargNo hAux hPre)
    (SubstSrcOK.withValFitsW (deliverForgeEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEpDFit
      envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux
      (fun ρ hp _ => let ⟨f1, f2, hHR, hGs, h0B, h1B, hc60, hh60, hLR, _⟩ := hPre ρ hp; ⟨f1, f2, hHR, hGs, h0B, h1B, hc60, hh60, hLR⟩)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

public theorem deliverForgeECGen_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSrTag : ∀ {Γ'} (hX : Expr _ Γ' hsT) ctxX pX tX γX σX pkX, compQTagsB csCrHdrTagB (hk.startRecv hX ctxX pX tX γX σX pkX) = true)
    (hFrQ : HookFsRecvQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) hsT))
    (argE : Expr _ Γ (.prod .bool (.prod (ckaHdrCtTyAt ℓ Pt) (ckaHdrCtTyAt ℓ Pt)))) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl c'0Val ∧
      (BitCodec.encode (c'0Val.1, lctOfV c'0Val.2)).length ≤ sessQueryMaxF8 ℓ n) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE)
      (fun _ yr =>
        (HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) hsT))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inl yr.1.1))) :=
  (SubstGsuppQDom.combine_substSrcOK
    (deliverForgeECGen_hQ (tStar := tStar) b1 hw64 hℓ hPt hOps cfg hHk hSrTag hFrQ h2Fit (fits_mono (Nat.le_succ _) hL1Fit)
      (fits_mono (hHk.tc_le_ep.trans (by omega)) hEpD2Fit) envMap rExpr esE argE hEnv hwEnv hrWire hesNo hargNo hAux hPre)
    (SubstSrcOK.withValFitsW (deliverForgeECGen_substSrcOK b1 hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit
      hQep1Fit hEpD2Fit htStarFit envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux
      (fun ρ hp _ => let ⟨f1, f2, hHR, hGs, h0B, h1B, hc60, hh60, hLR, _⟩ := hPre ρ hp; ⟨f1, f2, hHR, hGs, h0B, h1B, hc60, hh60, hLR⟩)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

public theorem corrECShiftedPaper_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la laAux : Bool} {mo : Mode}
    {sIdx qep' qR B0 L l Δqa epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost tblCap cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    {HR1 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hHk : FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q 0 stage la sIdx qep' qR B0
      (hooksFSMultiC L B0 Δqa mo laAux la) epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      (FsShiftedStepInv ℓ w Pt RInv tblCap cntPre u0) HR1
      (FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntPost (u0 + 2)) B_ss B_fs B_sr B_fr B_rv)
    (π : Policy) (hw192 : w ≤ 192) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hLFit : Fits w L) (hlFit : Fits w l) (hsIdxFit : Fits w sIdx) (hEp1Fit : Fits w (epCap + 1))
    (hU1Fit : Fits w (used + 1)) (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x)
    (hlCap : l - 1 ≤ epCap) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) (hu2 : u0 + 2 ≤ uMax)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) (mHsTyAt ℓ Pt)))
    (pE : Expr _ Γ .bool) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntPre u0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP esE).eval ρM).1) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (corrECShiftedPaper (hooksFSMultiC L B0 Δqa mo laAux la) L l π esE pE)
      (fun _ yr =>
        (FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntPost (u0 + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaPsTyAt ℓ Pt)) (esTy (mVpTyAt ℓ Pt) (mHsTyAt ℓ Pt)))) (routerStTy ℓ Pt)) yr) ∧
        Fig8DFTightOut w n q (.inr (.inr yr.1.1))) := by
  have hQ : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (corrECShiftedPaper (hooksFSMultiC L B0 Δqa mo laAux la) L l π esE pE)
      (fun _ yr => Fig8DFTightOut w n q (.inr (.inr yr.1.1))) := by
    dsimp only [corrECShiftedPaper, hooksFSMultiC]
    refine SubstGsuppQDom.bind (a := .prod (esTy (mVpTyAt ℓ Pt) (mHsTyAt ℓ Pt)) .bool)
      (Qa := fun _ tup =>
        (FsShiftedStepInv ℓ w Pt RInv tblCap cntPre u0 tup.1.1.2.1 tup.2 ∧
          GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (esTy (mVpTyAt ℓ Pt) (mHsTyAt ℓ Pt)) .bool)) (routerStTy ℓ Pt)) tup)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs hwEnv hrWire (.pair esE pE)
          (by simp only [noOpExpr, hesNo, hpNo, Bool.and_self])
          (fun ρ hp _ => ⟨(hPre ρ hp).1, (hPre ρ hp).2.1⟩) (fun ρ hp _ => (hPre ρ hp).2.2))) hEnv)
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm2_none))
        (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ => fig8DFTightOut_arm2_none)) ?_))
    let arm2Post : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy (fSortCKA ℓ Pt) (.opt (ckaPsTyAt ℓ Pt))).denote → Prop :=
      fun _ st? => Fig8DFTightOut w n q (.inr (.inr st?))
    refine SubstGsuppQDom.bind (a := .prod (.opt (ckaPsTyAt ℓ Pt)) (mHsTyAt ℓ Pt))
      (Qa := fun _ yr1 => Fig8DFTightOut w n q (.inr (.inr yr1.1.1)))
      (fsMultiRevealC_tight_gsuppQDom (Γ := _ :: Γ) (laAux := la) (mo := mo) (cntPre := cntPre) (HPrefix0 := FsShiftedPrefix tblCap)
        hc hAns hw192 hsIdxFit hPt htcBound htc60 hsc60 hskBound hu2 (liftEnvFst envMap) (.snd (.var .zero)) _ _ _ _
        (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv) rfl rfl
        (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0])
        (by rintro (_ | ⟨⟨tup, _⟩, _⟩) hp1; exact ⟨trivial, by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial, hp1.2.1.1, hp1.2.1.2.vpP tup.2⟩))
      (SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl
        (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm2Post) (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) .none _ rfl (fun _ _ => fig8DFTightOut_arm2_none))
        (SubstGsuppQDom.ret_pair_fst_noOp (Post := arm2Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))
          (.some .v0) _ (by simp [noOpExpr, Expr.v0])
          fun ρ ⟨⟨_, hRvPost⟩, hSome⟩ => by
            rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
            simp only [envHd_cons, envTl_cons] at hSome hRvPost; rw [evalEnvMap_liftEnvFst] at hSome
            dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome
            rw [hSome] at hRvPost; rw [evalEnvMap_liftEnv1]; exact hRvPost))
  exact (SubstGsuppQDom.combine_substSrcOK hQ
    (SubstSrcOK.withValFitsW (corrECShiftedPaper_substSrcOK π hHk hLFit hlFit hEp1Fit hU1Fit hPiStarFit hPiTLFit hlCap
      envMap rExpr esE pE hwEnv hrWire hesNo hpNo hAux (fun ρ hp _ => hPre ρ hp)))
    hEnv).conseq (fun _ h => h) (fun _ _ _ ⟨⟨⟨hHR, hGs, _⟩, hVf⟩, hT⟩ => ⟨⟨hHR, hGs, hVf⟩, hT⟩)

/-! ## §4. `#59` Bucket-Mode Subroutine Helpers -/

omit [BitCodec Pt] [SampleableType Pt] in
public theorem noOpExpr_bucketParPaperInjectFullE_local {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ht : noOpExpr tE = true) :
    noOpExpr ((bucketParPaperAuthCfgEC Δbucket tL par :
      ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)).injectFullE tE) = true := by
  dsimp only [bucketParPaperAuthCfgEC]
  cases tL <;> cases par <;>
    (simp [validGuessBucketParPaperE, validGuessE, healedByE, leN, optNatLit, senderOfE, Expr.v0, Expr.v1, noOpExpr]; exact ht)

public theorem exprFitsW_bucketParPaperInjectFullE_local {B0 Δbucket : ℕ} (hw64 : 64 ≤ w)
    {tL : Option ℕ} (par : Bool)
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty (prngSigAt ℓ Pt))}
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (ht : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE) ρM) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      ((bucketParPaperAuthCfgEC Δbucket tL par :
        ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)).injectFullE tE)) ρM := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have h1 : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hHeal : exprFitsW w (aEnc ℓ Pt) (healedByE (compilePureAuxExpr MP (optNatLit tL)) Δbucket (compilePureAuxExpr MP tE)) ρM := by
    refine exprFitsW_healedByE ?_ ht (fun x hx => ?_)
    · cases tL with | none => exact trivial | some x => exact (htLFit x rfl).1
    · cases tL with
      | none => cases hx
      | some x0 => dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx; injection hx with hEq; subst hEq; exact (htLFit x0 rfl).2
  dsimp only [bucketParPaperAuthCfgEC]; refine ⟨hHeal, trivial, ?_⟩
  cases par <;> (dsimp only [MP, compilePureAuxExpr, Expr.eval, ↓reduceIte]; exact ⟨⟨h2, ht⟩, h1⟩)

private theorem bucketModeTransmitPost_substSrcOK_local {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 L Δ : ℕ}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) (mbHsTyAt ℓ Pt)}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (h1Fit : Fits w 1) (hEpDFit : Fits w (epCap + Δ))
    (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2)) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v)
    (hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s)
    {u1 u2 u3 u4 u5 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ₃ : List (Ty (atomicSig ℓ Pt))}
    (env3 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (mbSendOutTyAt ℓ Pt :: cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt :: u1 :: u2 :: u3 :: u4 :: u5 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ₃ u)
    (rExpr3 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ₃ (routerStTy ℓ Pt)) {P₃ : Env Δ₃ → Prop}
    (hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true) (hr3 : isWireOnly rExpr3 = true)
    (hPre3 : ∀ ρ3, P₃ ρ3 →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap env3 ρ3
      let yr0 : (mapTy (fSortCKA ℓ Pt) (mbSendOutTyAt ℓ Pt)).denote := ρM.get .zero
      let s1 : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote := ρM.get (.succ .zero)
      let pmr : (mapTy (fSortCKA ℓ Pt) (sendArgTyAt ℓ Pt)).denote := ρM.get (.succ (.succ .zero))
      let es0 := (compilePureAuxExpr MP (.fst (v8Local : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval ρM
      HR2 yr0.2 (rExpr3.eval ρ3) ∧
      (∀ s2 hdr ct, yr0.1 = some (s2, hdr, ct) → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧ hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s1 ∧
      FsSendMsgOK ℓ Pt pmr.2.1) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt)) env3 rExpr3 P₃
      (.caseOpt (.fst .v0)
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (esMk (esG (.fst v8Local)) (.snd .v0) (.bool true)) (.fst (.snd v8Local)))))
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0)))))))
          (.pair (esMk (cRecordE L Δ .v2 (.fst .v3) (.fst .v0)
            (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
              (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)) (.snd .v1) (esAbort (.fst v9Local))) (.fst (.snd v9Local))))))
      (fun _ yr => HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFTightOut w n q (.inl r1)))
      (max 0 0) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  refine SubstSrcOK.caseOpt_noOp_fs' hw3 _ rfl (fun _ _ _ => trivial)
    (SubstSrcOK.ret_noOp_fs hw3 hr3 _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
      fun ρ3 hp3 _ => let ⟨hHR2, _, hGs0, _, _⟩ := hPre3 ρ3 hp3.1; ⟨hHR2, hGsIdle _ hGs0, ⟨none, rfl, fig8DFTightOut_arm0_none⟩⟩)
    (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 hw3) (by simp [exprWk1, hr3, isWireOnly_renameM]) _
      (by simp only [noOpExpr, esMk, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, v9Local, Bool.and_true, Bool.true_and]
          exact noOpExpr_of_exprOps_false _ (exprOps_false_cRecordE L Δ (exprOps_false_of_noOpExpr _ rfl)
            (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
      (fun ρ hp4 _ => by
        rcases ρ with _ | ⟨_, ρ3⟩
        obtain ⟨_, _, _, hs1OK, _⟩ := hPre3 ρ3 hp4.1
        let ρM := evalEnvMap env3 ρ3
        have hIdxFit : Fits w ((if (ρM.get (.succ (.succ .zero))).1 then (ρM.get (.succ .zero)).2.2.2.2.1.2 else (ρM.get (.succ .zero)).2.2.2.2.1.1) + 1) :=
          fits_mono (Nat.succ_le_succ (hs1OK.idxP (ρM.get (.succ (.succ .zero))).1)) hIdx1Fit
        rw [evalEnvMap_liftEnv1]
        exact ⟨trivial, ⟨exprFitsW_cRecordE MP L Δ _ _ _ _ _ _ trivial trivial trivial
          ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1Fit, hIdxFit⟩⟩, trivial, trivial⟩ trivial hs1OK hEpDFit hU2Fit, trivial, trivial⟩, trivial⟩)
      fun ρ hp4 _ => by
        rcases ρ with _ | ⟨⟨st', ⟨ep0, t?⟩, ct⟩, ρ3⟩
        obtain ⟨hHR2, hSomeSpec, _, hs1OK, hmOK⟩ := hPre3 ρ3 hp4.1
        obtain ⟨hst'Inv, hhdrLe, hctOK⟩ := hSomeSpec st' (ep0, t?) ct hp4.2
        let ρM := evalEnvMap env3 ρ3; let s1 := ρM.get (.succ .zero); let pmr := ρM.get (.succ (.succ .zero))
        have hIdx1 : (if pmr.1 then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ idxCap + 1 := Nat.succ_le_succ (hs1OK.idxP pmr.1)
        rw [evalEnvMap_liftEnv1, exprWk1_eval]
        refine ⟨hHR2, ?_, ⟨some ((ep0, t?), ct), rfl, fig8TightDFArm0_of_fsSendCtOK (q := q) (n := n) t? (lt_of_le_of_lt (hhdrLe.trans hHk.tc_le_ep) hEpLt60) hPt hctOK⟩⟩
        dsimp only [esMk, compilePureAuxExpr, Expr.eval]
        exact gsOK_cRecordE MP L Δ _ _ _ _ _ _ hs1OK hVpMono (Nat.le_succ _) hst'Inv ⟨hmOK, hctOK⟩ (hs1OK.epP pmr.1) hIdx1 (hIdx1.trans hIdxMa))

public theorem bucketModeTransmit_tight_gsuppQDom {q stage_u : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 L Δ qep pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) (mbHsTyAt ℓ Pt)}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ}
    (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hSsTag : ∀ {Γ'} (hX : Expr _ Γ' (mbHsTyAt ℓ Pt)) ctxX pX tX γX σX cX, compQTagsB csCrHdrTagB (hk.startSend hX ctxX pX tX γX σX cX) = true)
    (hFsQ : HookFsSendQ (n := n) hw0 Ans stage la sIdx qep' qR B0 hk)
    (_hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (h2Fit : Fits w 2) (hQepFit : Fits w qep) (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ))
    (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
    (hQepCap : qep ≤ epCap) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    {t1 t2 t3 t4 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval ρM
      let pmr0 : (mapTy (fSortCKA ℓ Pt) (sendArgTyAt ℓ Pt)).denote := ρM.get .zero
      HR0 es0.2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
      FsSendMsgOK ℓ Pt pmr0.2.1) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt)) envMap rExpr P
      (.bind (.ret .v0) (.ite (orE (esAbort (.fst .v6)) (cGsWin (esG (.fst .v6))))
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
        (.caseOpt (cEpMgmtE Δ qep (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
          (.bind (vSendC hk (esH (.fst .v7)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1)))
            (.caseOpt (.fst .v0)
              (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (esMk (esG (.fst v8Local)) (.snd .v0) (.bool true)) (.fst (.snd v8Local)))))
              (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0)))))))
                (.pair (esMk (cRecordE L Δ .v2 (.fst .v3) (.fst .v0)
                  (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                    (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)) (.snd .v1) (esAbort (.fst v9Local))) (.fst (.snd v9Local))))))))))
      (fun _ yr => HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFTightOut w n q (.inl r1))) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_succ _)) hEp1Fit
  have hTc60 : tcPost < 2 ^ 60 := lt_of_le_of_lt hHk.tc_le_ep hEpLt60
  have hU1Fit : Fits w (used + 1) := fits_mono (Nat.succ_le_succ (Nat.le_succ _)) hU2Fit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step) ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono
  refine (SubstGsuppQDom.combine_substSrcOK
    (Wd := Wd) (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
    (Post₁ := fun _ _ => True)
    ?_ (SubstSrcOK.withValFitsW (B := B_ss + max 65000 B_fs)
      (Q := fun _ (yr : (Ty.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)).denote) =>
        HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFTightOut w n q (.inl r1))) ?_) hEnv).conseq
    (fun _ h => h) (fun _ _ _ h => ⟨h.1.1.1, h.1.1.2.1, h.1.2, h.1.1.2.2⟩)
  · refine SubstGsuppQDom.bind (a := sendArgTyAt ℓ Pt)
      (Qa := fun ρ pmr =>
        (let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap ρ)
         HR0 es0.2.1 pmr.2 ∧ GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧ FsSendMsgOK ℓ Pt pmr.1.2.1) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (sendArgTyAt ℓ Pt)) (routerStTy ℓ Pt)) pmr)
      (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl
        (SubstSrcOK.withValFitsW (SubstSrcOK.ret_noOp_fs (w := w) (idOf := idOf) (B0 := B0) hwEnv hrWire .v0 rfl (fun _ _ _ => trivial) (fun ρ hp _ => hPre ρ hp))) hEnv)
      (SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
        (SubstGsuppQDom.caseOpt_noOp_fits (Γ := _ :: _ :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ) (Wd := Wd)
          (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) (isWireOnly_liftEnvFst hwEnv)
          (cEpMgmtE Δ qep (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
          (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
          (fun ρ hp1 => by
            rcases ρ with _ | ⟨⟨_, _⟩, _⟩
            rw [evalEnvMap_liftEnvFst, ← compilePureAuxExpr_fsLite_eq_fsPure]
            exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial) hp1.2.1.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
          (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl)
          (SubstGsuppQDom.bind (Qa := fun _ _ => True)
            ((vSendC_tight_gsuppQDom (Γ := _ :: _ :: _ :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ) hOps hHk hSsTag hFsQ h2Fit hTcFit hTc60
              (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _
              (by rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) hp2; exact ⟨hp2.2.2, hp2.1.2.2, hEnv _ hp2.1.1⟩)
              (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
              (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
              (fun ρ hp2 => by
                rcases ρ with _ | ⟨s1, _ | ⟨⟨pmr, r0⟩, ρ⟩⟩
                have hs1Spec := gsOK_cEpMgmtE MP Δ qep hQepCap
                  (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
                  (evalEnvMap (liftEnvFst envMap) (.cons (pmr, r0) ρ))
                  (by rw [evalEnvMap_liftEnvFst]; exact hp2.1.2.1.2.1) s1
                  (by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact hp2.2.1)
                have hesEq : (compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                    (cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt :: sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ) (mbStepTupTyAt ℓ Pt)))).eval
                    (evalEnvMap (liftEnv1 (liftEnvFst envMap)) (.cons s1 (.cons (pmr, r0) ρ))) =
                    (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap ρ) := by
                  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; rfl
                exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial,
                  by rw [exprWk1_eval]; change HR0 ((compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval _).2.1 r0; rw [hesEq]; exact hp2.1.2.1.1,
                  by rw [evalEnvMap_liftEnv1]; exact hs1Spec.1, by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hs1Spec.1.vpP pmr.1,
                  by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hp2.1.2.1.2.2, rfl⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial))
            (SubstGsuppQDom.of_csCrB_triv _ _ _ _ rfl))))
  · refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 ((B_ss + max 65000 B_fs) + max 0 0))) (by omega) ?_
    refine SubstSrcOK.bind_fs
      (Qa := fun ρ pmr =>
        let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap ρ)
        HR0 es0.2.1 pmr.2 ∧ GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧ FsSendMsgOK ℓ Pt pmr.1.2.1)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => hPre ρ hp))
      (SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
        (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1 _; rw [evalEnvMap_liftEnvFst]; exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsIdle _ hp1.1.2.2.1, ⟨none, rfl, fig8DFTightOut_arm0_none⟩⟩))
        (SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
          (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
          (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1 _; rw [evalEnvMap_liftEnvFst]; exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial) hp1.1.2.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
          (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
            (by rintro (_ | ⟨⟨_, _⟩, _⟩) hp1 _; rw [evalEnvMap_liftEnvFst]; exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1), hGsIdle _ hp1.1.1.2.2.1, ⟨none, rfl, fig8DFTightOut_arm0_none⟩⟩)) ?_))
    have hInv2 : ∀ (ρ2 : Env (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt)) :: .prod (mapTy (fSortCKA ℓ Pt) (sendArgTyAt ℓ Pt)) (routerStTy ℓ Pt) :: Δctx)),
        (((P (envTl (envTl ρ2)) ∧
            (let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap (envTl (envTl ρ2)))
             HR0 es0.2.1 (envHd (envTl ρ2)).2 ∧ GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧ FsSendMsgOK ℓ Pt (envHd (envTl ρ2)).1.2.1)) ∧
          (compilePureAuxExpr MP (orE (esAbort (.fst .v6)) (cGsWin (esG (.fst .v6))))).eval (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = false) ∧
          (compilePureAuxExpr MP (cEpMgmtE Δ qep (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))).eval (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = some (envHd ρ2)) →
        let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap (envTl (envTl ρ2)))
        HR0 es0.2.1 (envHd (envTl ρ2)).2 ∧ GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (envHd ρ2) ∧
        FsSendMsgOK ℓ Pt (envHd (envTl ρ2)).1.2.1 ∧
        (compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt :: sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ) (mbStepTupTyAt ℓ Pt)))).eval
          (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2) = es0 := by
      rintro (_ | ⟨s1, _ | ⟨⟨_, _⟩, _⟩⟩) hp2
      have hs1Spec := gsOK_cEpMgmtE MP Δ qep hQepCap _ _ _ _ (by simp only [envTl_cons, evalEnvMap_liftEnvFst]; exact hp2.1.1.2.2.1) s1 hp2.2
      exact ⟨hp2.1.1.2.1, hp2.1.1.2.2.1, hs1Spec.1, hp2.1.1.2.2.2, by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; rfl⟩
    refine SubstSrcOK.bind_fs
      (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ (∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧ hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct))
      (vSendC_substSrcOK hOps hHk h2Fit hTcFit _ (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
        (fun ρ2 hp2 _ => by
          obtain ⟨hHR0, _, hs1OK, hmOK, hesEq⟩ := hInv2 ρ2 hp2; rcases ρ2 with _ | ⟨s1, _ | ⟨⟨pmr, r0⟩, ρ⟩⟩
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial,
            by change HR0 ((compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval _).2.1 r0; rw [hesEq]; exact hHR0,
            by rw [evalEnvMap_liftEnv1]; exact hs1OK, by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hs1OK.vpP pmr.1,
            by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hmOK, rfl⟩))
      (bucketModeTransmitPost_substSrcOK_local hHk hPt h1Fit hEpDFit hIdx1Fit hU2Fit hEpLt60 hIdxMa hVpMono hGsIdle _ _
        (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl
        fun ρ hp3 => by
          rcases ρ with _ | ⟨⟨_, _⟩, ρ2⟩
          obtain ⟨_, hGs0, hs1OK, hmOK, hesEq⟩ := hInv2 ρ2 hp3.1; dsimp only; rw [evalEnvMap_liftEnvFst]
          refine ⟨hp3.2.1, hp3.2.2, ?_, ?_, ?_⟩
          · dsimp only [v8Local, compilePureAuxExpr, Expr.eval, mapVarAux, Env.get_cons_succ]
            change GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
              ((compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2)).1
            rw [hesEq]; exact hGs0
          · rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hs1OK
          · rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hmOK)

public theorem bucketModeInjectRet_tight_gsuppQDom {q : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la gMain : Bool} {sIdx qep' qR B0 epCap idxCap maxAccCap used tcPre scPre skPre tcPost scPost skPost : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
    (h1Fit : Fits w 1) (hTc1Fit : Fits w (tcPre + 1))
    {t1 t2 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let yr := (compilePureAuxExpr MP (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbInjOutTyAt ℓ Pt))).eval ρM
      let es0 := (compilePureAuxExpr MP (.fst (Expr.v4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval ρM
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
      HR2 yr.2.2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.2.1 ∧
      Fig8DFTightOut w n q (.inr (.inl yr.1))) :
    SubstGsuppQDom (idOf := idOf) (n := n) hw0 Ans stage la sIdx qep' qR B0 (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt)) envMap rExpr P
      (.ret (.pair (.inl (.inl (.inr (.fst .v0)))) (.pair (.snd .v0)
        (.ite (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0))))
            (orE (.bool gMain) (.and (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
              (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))
          (.some (.fst (.fst (.snd .v1)))) (.fst (.snd .v4))))))
      (fun _ yr => HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inr r1)) ∧ Fig8DFTightOut w n q (.inr (.inl r1)))) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) → Prop :=
    fun ρM => ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP (.fst (Expr.v4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval ρM).1
  have hHon := isHonestHdrMultiDFBucketE_sessOK hOps (P := P₀) (esH (.fst .v4)) (.fst (.snd .v1)) (fun _ h => h.1)
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  have hEqEp := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
    (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
    (exprOps_false_of_noOpExpr _ (by simp [vpTcurNat, pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v1, Expr.v4]))
    (fun ρM h _ => ⟨trivial, exprFitsW_pGet trivial trivial, h1Fit,
      fits_mono (Nat.succ_le_succ (h.2.vpP ((compilePureAuxExpr MP (.fst (Expr.v1 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbRecvArgTyAt ℓ Pt)))).eval ρM)).1) hTc1Fit⟩)
    (fun _ _ _ => trivial)
  have hLeft := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
    (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0)))) (exprOps_false_of_noOpExpr _ (by simp [cGsWin, esG, noOpExpr, Expr.v0, Expr.v4]))
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  have hCond : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
        (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0))))
          (orE (.bool gMain) (.and (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
            (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1))))))))) (fun _ _ => True) 3250000 := by
    have hOr : SessOK w (aEnc ℓ Pt) Ans Wd P₀
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (orE (.bool gMain) (.and (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
            (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))) (fun _ _ => True) 3250000 := by
      dsimp only [orE, compilePureAuxExpr]
      exact (liftReE_ite (Q := fun _ _ => True) (liftReE_bool _ gMain)
        ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
        ((liftReE_and (Qa := fun _ _ => True) hEqEp (liftReE_not (Qa := fun _ _ => True) hHon)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by simp))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by simp)
    exact (liftReE_and (Qa := fun _ _ => True) hLeft hOr).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by simp)
  have hWinEp := liftReE_ite (Q := fun _ _ => True) hCond
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP (.some (.fst (.fst (.snd .v1)))) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP (.fst (.snd .v4)) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  have hOutE := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀)
    (Q := fun ρM y => y = .inl (.inl (.inr ((compilePureAuxExpr MP (.fst (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbInjOutTyAt ℓ Pt)))).eval ρM))))
    MP (.inl (.inl (.inr (.fst .v0))) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (ckaRTyAt ℓ Pt)) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hEsE := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₀)
    (Q := fun ρM y => y = (compilePureAuxExpr MP (.snd (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbInjOutTyAt ℓ Pt)))).eval ρM)
    MP (.snd .v0) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  let eRet : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
      (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt)) :=
    .pair (.inl (.inl (.inr (.fst .v0)))) (.pair (.snd .v0)
      (.ite (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0))))
          (orE (.bool gMain) (.and (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
            (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))
        (.some (.fst (.fst (.snd .v1)))) (.fst (.snd .v4))))
  have hS := SubstSrcOK.ret_fsPure (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR)
    (e := eRet)
    (Q := fun _ yr => HR2 yr.1.2.1.2.1 yr.2 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
      (∃ r1, yr.1.1 = .inl (.inl (.inr r1)) ∧ Fig8DFTightOut w n q (.inr (.inl r1))))
    hwEnv hrWire (liftReE_pair hOutE (liftReE_pair hEsE hWinEp))
    (fun ρ hp _ => ⟨hAux ρ hp, (hPre ρ hp).1⟩)
    (fun ρ _ hp _ ⟨hOutEq, hEsEq, _⟩ => let ⟨_, hHR, hGs, hBnd⟩ := hPre ρ hp; by rw [hEsEq]; exact ⟨hHR, hGs, ⟨_, hOutEq, hBnd⟩⟩)
  exact (SubstGsuppQDom.of_csCrB_and_substSrcOK (Wd := Wd) rfl (SubstSrcOK.withValFitsW hS) hEnv).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨hHR, hGs, hOut⟩, hVf⟩ => ⟨hHR, hGs, hVf, hOut⟩)

public theorem bucketModeCorrupt_tight_gsuppQDom {q uMax : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la gMain : Bool} {tL : Option ℕ}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hLFit : Fits w L) (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL)) (hU1Fit : Fits w (used + 1))
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60) (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    (htcStep : tcPre ≤ tcPost) (hscStep : scPre ≤ scPost) (hskStep : skPre ≤ skPost)
    {HPrefix0 HPrefix1 : _ → Prop} (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {t1 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt)) {P : Env Δctx → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ)) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let es0 := (compilePureAuxExpr MP (.fst (Expr.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (mbStepTupTyAt ℓ Pt)))).eval ρM
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 es0.2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1) :
    SubstGsuppQDom (idOf := idOf) (n := n) hw0 Ans stage la sIdx qep' qR B0 (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt)) envMap rExpr P
      (.ite (orE (esAbort (.fst .v2)) (orE (cGsWin (esG (.fst .v2))) (.not (cCorrAllowedPaperE L (esG (.fst .v2)) .v0))))
        (.ret (.pair (.inl (.inr .none)) (.pair (.fst .v2) (.fst (.snd .v2)))))
        (.bind (fsMultiDFBucketModeRevealC L gMain la tL (esH (.fst .v2)) (esG (.fst .v2)) .v0 (pGet (cGsSt (esG (.fst .v2))) .v0))
          (.caseOpt (.fst .v0)
            (.ret (.pair (.inl (.inr .none)) (.pair (esMk (esG (.fst .v3)) (.snd .v0) (.bool true)) (.fst (.snd .v3)))))
            (.ret (.pair (.inl (.inr (.some .v0))) (.pair (esMk (cAfterCorrE L (esG (.fst .v4)) .v2) (.snd .v1) (esAbort (.fst .v4))) (.fst (.snd .v4))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr ∧
        (∃ r1, yr.1.1 = .inl (.inr r1) ∧ Fig8DFTightOut w n q (.inr (.inr r1)))) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  have hStepIdle : ∀ h r, FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 h r → FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) h r :=
    fun _ _ h => ⟨h.1, hPref _ h.2.1, fsBookStrongTblOK_mono hCnt h.2.2.1, hRMono (Nat.le_add_right u0 2) hu2 h.2.2.2⟩
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono htcStep hscStep hskStep
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) hVpMono
  let mbArm2Post : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy (fSortCKA ℓ Pt) (ckaRTyAt ℓ Pt)).denote → Prop :=
    fun _ r => ∃ r1, r = .inl (.inr r1) ∧ Fig8DFTightOut w n q (.inr (.inr r1))
  refine (SubstGsuppQDom.combine_substSrcOK
    (Wd := Wd) (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
    (Post₁ := fun _ yr => ∃ r1, yr.1.1 = .inl (.inr r1) ∧ Fig8DFTightOut w n q (.inr (.inr r1)))
    ?_ (SubstSrcOK.withValFitsW (B := qB .cs)
      (Q := fun _ (yr : (Ty.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)).denote) =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1) ?_) hEnv).conseq
    (fun _ h => h) (fun _ _ _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)
  · refine SubstGsuppQDom.ite_triv _ (SubstGsuppQDom.ret_noOp hwEnv hrWire _ rfl (fun _ _ => ⟨none, rfl, fig8DFTightOut_arm2_none⟩)) ?_
    refine SubstGsuppQDom.bind (a := .prod (.opt (ckaPsTyAt ℓ Pt)) (mbHsTyAt ℓ Pt)) (Qa := fun _ yr1 => Fig8DFTightOut w n q (.inr (.inr yr1.1.1)))
      (fsMultiDFBucketModeRevealC_tight_gsuppQDom (gMain := gMain) (laAux := la) (tL := tL)
        hc hAns hw192 hsIdxFit hPt htcBound htc60 hsc60 hskBound hu2 envMap rExpr
        (esH (.fst .v2)) (esG (.fst .v2)) .v0 (pGet (cGsSt (esG (.fst .v2))) .v0) hEnv hwEnv hrWire rfl rfl rfl
        (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v2])
        (fun ρ hp => let ⟨hStep0, hGs0⟩ := hPre ρ hp
          ⟨trivial, trivial, trivial, by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
           hStep0, hGs0.vpP ((compilePureAuxExpr MP (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ .bool)).eval (evalEnvMap envMap ρ))⟩)) ?_
    refine SubstGsuppQDom.caseOpt_noOp (isWireOnly_liftEnvFst hwEnv) (.fst .v0) rfl
      (SubstGsuppQDom.ret_pair_fst_noOp (Post := mbArm2Post) (isWireOnly_liftEnvFst hwEnv) (.inl (.inr .none)) _ rfl (fun _ _ => ⟨none, rfl, fig8DFTightOut_arm2_none⟩)) ?_
    refine SubstGsuppQDom.ret_pair_fst_noOp (Post := mbArm2Post) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) (.inl (.inr (.some .v0))) _ (by simp [noOpExpr, Expr.v0]) ?_
    rintro ρ ⟨⟨_, hRvPost⟩, hSome⟩
    rcases ρ with _ | ⟨stOut, _ | ⟨⟨_, _⟩, _⟩⟩
    simp only [envHd_cons, envTl_cons] at hSome hRvPost; rw [evalEnvMap_liftEnvFst] at hSome
    dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hSome
    rw [hSome] at hRvPost; rw [evalEnvMap_liftEnv1]; exact ⟨some stOut, rfl, hRvPost⟩
  · refine SubstSrcOK.le_work (B := max 0 (qB .cs + max 0 0)) (by omega) ?_
    refine SubstSrcOK.ite_noOp_fs' hwEnv _
      (by simp only [orE, esAbort, cGsWin, esG, noOpExpr, Expr.v0, Expr.v2, Bool.and_true, Bool.true_and]
          exact noOpExpr_of_exprOps_false _ (exprOps_false_cCorrAllowedPaperE L (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
      (fun _ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE _ L hLFit _ _ _ trivial trivial)))
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hp _ => ⟨hStepIdle _ _ (hPre ρ hp.1).1, hGsIdle _ (hPre ρ hp.1).2⟩))
      (SubstSrcOK.bind_fs (Qa := fun _ yr1 => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr1.1.2 yr1.2)
        ((fsMultiDFBucketModeRevealC_substSrcOK (B0 := B0) (gMain := gMain) (tL := tL) hc hAns hw192 hLFit hsIdxFit htHFit hPt htcBound htc60 hsc60 hskBound hPref hCnt hu2 hRMono
          envMap rExpr (esH (.fst .v2)) (esG (.fst .v2)) .v0 (pGet (cGsSt (esG (.fst .v2))) .v0)
          hwEnv hrWire rfl rfl rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v2]) (fun ρ hp => hAux ρ hp.1)
          (fun ρ hp _ => let ⟨hStep0, hGs0⟩ := hPre ρ hp.1
            ⟨trivial, trivial, trivial, by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
             hStep0, hGs0, hGs0.vpP ((compilePureAuxExpr MP (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ .bool)).eval (evalEnvMap envMap ρ))⟩)).conseq
          (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
        (SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => trivial)
          (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
            (by rintro (_ | ⟨⟨_, _⟩, ρ⟩) hp1 _; rw [evalEnvMap_liftEnvFst]; exact ⟨hp1.1.2, hGsIdle _ (hPre ρ hp1.1.1.1).2⟩))
          (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _
            (by simp only [noOpExpr, esMk, esAbort, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Bool.and_true, Bool.true_and]
                exact noOpExpr_of_exprOps_false _ (exprOps_false_cAfterCorrE L (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
            (fun ρ hp2 _ => by
              rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              exact ⟨trivial, ⟨exprFitsW_cAfterCorrE _ L hLFit hU1Fit _ _ _ (hPre ρ hp2.1.1.1).2 trivial trivial, trivial, trivial⟩, trivial⟩)
            fun ρ hp2 _ => by
              rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, ρ⟩⟩
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              exact ⟨hp2.1.2, (gsOK_cAfterCorrE MP L _ _ _ (hPre ρ hp2.1.1.1).2).mono le_rfl le_rfl le_rfl le_rfl hVpMono⟩)))

end TightMultiFsEngine

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFsSubs
