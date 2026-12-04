/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import DynFig8TightExtra, sessFig8QPred, and sessFsQPred appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxFs appears in exported signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs
import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire
import Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPkg
import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.RedFSAuthReach
import Computational.Proofs.WordRAM.Session.RouterSessOK
import Computational.Proofs.WordRAM.Session.RouterSubstExt

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Certificate for `#47` (`Session/Fig8DynTightOutAndQDomFsAuth`)

**Not trusted.** Proves `DynFig8TightExtra` (`dynRedFSAuth_tightExtra`) for the multi-session
authenticated `FsG Pt ℓ`-targeted `Fig8` reduction `dynFig8RedFSAuth` (`#47`, Session `#22` Slice
`s3`), together with named kernel-checked Regime A (`w = 64, ℓ = 64`, `w = 64, ℓ = 999999`) and
Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130`, zero `ramWireMax`) satisfiability witnesses.

LEAVES: `#22` (`TCH-2` Session `s3`, `#47`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq isSomeE orE otherE pGet posEpoch posIdx
  sendsInE)
open CryptoGames.SM.Construction (Header bucketAuthCfgEC fsaeadMultiHeaderAdIface healEpoch)
open CryptoGames.SM.Engine (cAcceptE cAfterCorrE cAuthOKE cChallContainsE cCorrAllowedE cEpMgmtE
  cGsB cGsEpoch cGsIdx cGsSetStP cGsSetWin cGsSt cGsTrans cGsTy cGsWin cInTransitE
  cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE cTrivialE commitEC deliverEC
  esAbort esG esH esMk esSetG esSetH injectEC optNatLit realPartyE vRecvC vRecvStep1C vSendC
  vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp CostedReduction Env Expr FSAEADTag IdKey
  Iface OTCCATag Ops PlainT Sig Ty UniformSamplerTag Var anyML atomicFig8Ops atomicFsOps
  atomicPureOps atomicSamplers atomicSessionOps atomicSig coinOnlyBaseIface consumeFirstML fig8CtT
  fig8HdrT fig8PubAdT fig8SmCodec findML foldML fsRecvStOfV fsRecvStT fsRrT fsSendStOfV fsSendStT
  fsaeadHeaderIface iterM lctOfV lctT lctV liftRen lpubOfV lpubT lpubV mapML slotOtccaTargetIface
  smRrT wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFsAuth

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (anyExtMultiBucketVRE
  fsMultiBucketAuthCommitC fsMultiBucketAuthFsRecvC fsMultiBucketAuthFsSendC
  fsMultiBucketAuthRevealC fsMultiBucketAuthStartRecvC fsMultiBucketAuthStartSendC
  fsTransFilterBucketE fsTransFindBucketE hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  isHonestHdrMultiBucketE mbHsGetBookAt mbHsLfWin mbHsSetBookAt mbHsSetLfWin rangeListBucketC
  redFSAuthMultiBucketProg unliftMultiBucketEntryE unliftMultiBucketVRE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctOfV_lctV lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8AdaptR fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp ensureSessInit
  envFst2 envGet_evalEnvMap envId1 evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst
  evalEnvMap_wk1 exprWk1 exprWk1_eval fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr
  liftBaseSamp liftEnv1 liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 liftFsCoinComp
  liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep mapRrWithPubExpr renId2
  routerQueryMacro routerStTy runLazyPubSess slotOtccaImpl substExpr substExpr_eval
  substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_opt_pt_len_le)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv dynExtOps dynInTy elimDynComp
  elimDynRed instDynComp instDynRed pureOpLiftFig8 pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)

open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps
  inlOpsC inlOpsE isSamplePt noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase (compTagsIn
  compTagsIn_compilePureAuxComp compTagsIn_mono compTagsIn_renameM guardQ_of_false
  mem_gsupp_pure_self mem_of_gsupp_liftReE_let_findB reDrop_renameM toSessOpsC
  wireQDom_liftReC_csCr wireQDom_liftReC_noQuery wireQDom_liftReE)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs (fsCertAns_dl_msg40
  fsCertAns_ij_msg40 gsupp_ckaOpMacro_fsReceive_sum_le liftReC_eq_of_liftC_eq liftRe_query_qFree
  msg40_of_encode_msg_le sessChalQDomWhere_fs_dl sessChalQDomWhere_fs_ij sessChalQDomWhere_fs_tr)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs.GsuppQDom (liftRe_caseOpt_any
  liftRe_caseOpt_qFree liftRe_caseSum_qFree liftRe_ite_any liftRe_ite_qFree liftRe_ret_qFree)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra GsuppQDom
  IdFig8TightExtra dynFig8TightExtra_mk fig8AnsCap_of_match_arm0 fig8SmRTSer_inl_none_le_ansCap
  fig8SmRTSer_inr_inl_none_le_ansCap fig8SmRTSer_inr_inr_none_le_ansCap fig8TightArm1_of_msg40
  fig8TightArm2_of_valFitsW idFig8TightExtra_mk sessChalQDomWhere sessFig8QPred sessFsQPred
  sessFsQPred_cs wireQDom_anyML wireQDom_consumeFirstML wireQDom_findML wireQDom_mapML
  wireQDom_query wireQDom_sample)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsHdr FsMsg FsRS)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8OfQ fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE
  liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap fsQueryFit
  sessQueryMaxF8 sessQueryMaxFs sessSendMaxF8 sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (clamped_redFSAuth_eq_of_gt
  clamped_redFSAuth_eq_of_le fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprWork_fig8SplitIn_le isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  liftQFree_of_noOpExpr noOpExpr noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly noOpExpr_renameM
  noOpExpr_substExpr redFSAuth_handle_ch_substOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (redFSAuth_init_substSrcOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_hDlIj_closed
  redFSAuth_regimeA_maxℓ_hW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed
  substOK_compilePureAuxRed_handle26 substOK_compilePureAuxRed_init)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (redFSAuth_hTrCr_closed
  redFSAuth_regimeA_hW redFSAuth_regimeB_hW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (fsChalAnsA_at_proj)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy fsAuthRInitPred_init
  fsMultiCodEq fsMultiDomEq isWireOnly_envTop3 lPubOfExpr_eval_bytes_sum_le substOK_wkTop2_of_src)

section IrreducibleReSamp

attribute [local irreducible]
  sessReSampFn
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

private theorem env_cons_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x :=
  (env_get_zero _).trans (envHd_cons _ _)

private theorem env_cons_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v :=
  (env_get_succ _ _).trans (congrArg (Env.get · v) (envTl_cons _ _))


private abbrev FsMultiSig' (ℓ : ℕ) (Pt : Type) :=
  prngSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev FsMultiIface' (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev fsBnd (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep' qR B0 : ℕ) :
    PureAuxBundle (FsMultiSig' ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (FsMultiIface' ℓ Pt) (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).opMacro
  sampMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).sampMacro
  queryMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).queryMacro

private abbrev fsAnsRe {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) :=
  fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q


/-! ## §1. Private `compTagsIn`, `WireQDom`, & `sessFsQPred` Tag Helpers -/

section TagAndQDomHelpers

private theorem compTagsIn_substNoQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {U₂ : I₂.Tag → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ} (e : Expr O Δ (I₁.smp.sDom s)), compTagsIn U₂ (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0),
      compTagsIn U₂ (substNoQueryComp mapSamp envMap c hc) := by
  intro Γ Δ t envMap c hc
  induction c generalizing Δ with
  | ret _ => exact trivial
  | sample s _ => exact hSamp s _
  | query _ _ => exfalso; simp [Comp.queries] at hc
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk => exact ⟨ihc envMap _, ihk _ _⟩
  | caseSum _ _ _ ihl ihr => exact ⟨ihl _ _, ihr _ _⟩
  | iter m _ _ ih | foldM m _ _ _ ih | findM m _ _ ih | anyM m _ _ ih | mapM m _ _ ih
  | consumeFirstM m _ _ _ ih => cases m with | zero => exact trivial | succ _ => exact ih _ _

private theorem compTagsIn_substQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    {U₁ : I₁.Tag → Prop} {U₂ : I₂.Tag → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ} (e : Expr O Δ (I₁.smp.sDom s)), compTagsIn U₂ (mapSamp s e))
    (hQuery : ∀ g, U₁ g → compTagsIn U₂ (qImpl g)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) {c : Comp O I₁ Γ t},
      compTagsIn U₁ c → compTagsIn U₂ (substQueryComp mapSamp qImpl envMap rExpr c) := by
  intro Γ Δ t envMap rExpr c hc
  induction c generalizing Δ with
  | ret _ => exact trivial
  | sample s _ => exact ⟨hSamp s _, trivial⟩
  | query g _ => exact ⟨trivial, trivial, trivial, (compTagsIn_renameM U₂ renId2 (qImpl g)).2 (hQuery g hc)⟩
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk => exact ⟨ihc envMap rExpr hc.1, ihk _ _ hc.2⟩
  | caseOpt _ _ _ ihn ihs => exact ⟨ihn envMap rExpr hc.1, ihs _ _ hc.2⟩
  | caseSum _ _ _ ihl ihr => exact ⟨ihl _ _ hc.1, ihr _ _ hc.2⟩
  | iter _ _ _ ih | foldM _ _ _ _ ih => exact ih _ _ hc
  | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih | consumeFirstM K _ _ _ ih =>
      cases K with
      | zero => exact trivial
      | succ K =>
          dsimp only [substQueryComp]
          split_ifs with hc0
          · exact ⟨compTagsIn_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
          · first | exact ⟨⟨ih _ _ hc, trivial⟩, trivial⟩
                  | exact ⟨trivial, ih _ _ hc⟩
                  | exact ⟨⟨ih _ _ hc, trivial⟩, trivial, trivial⟩
                  | exact ⟨⟨trivial, ih _ _ hc, trivial, trivial⟩, trivial, trivial⟩

section FsTagHelpers
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}

private theorem compTagsIn_liftBaseSamp {Γ : List (Ty (atomicSig ℓ Pt))} {U : FSAEADTag → Prop}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s)) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) U (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact trivial

private theorem compTagsIn_liftFsCoinComp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c with
  | ret _ => exact trivial
  | sample s _ => exact compTagsIn_liftBaseSamp s _
  | query g _ => exact nomatch g
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk => exact ⟨ihc, ihk⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compTagsIn_liftNoQuerySlotComp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (dflt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt wireSaltCtT))
    (dfltM : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt PlainT))
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (liftNoQuerySlotComp dflt dfltM c) := by
  induction c with
  | ret _ => exact trivial
  | sample s _ => exact compTagsIn_liftBaseSamp s _
  | query g _ => cases g <;> exact trivial
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk => exact ⟨ihc, ihk⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compTagsIn_slotOtccaImpl (nf : Bool) (qSim : ℕ) (g : OTCCATag) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g) := by
  cases g <;> exact ⟨trivial, (compTagsIn_renameM (fun _ => False) _ _).2 (compTagsIn_liftNoQuerySlotComp _ _ _), trivial⟩

private theorem compTagsIn_liftSlotHybStep {qTy rTy : Ty (atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.hybSessStTy ℓ Pt]
      (.prod rTy (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.hybSessStTy ℓ Pt))) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c) := by
  have htriv : ∀ {Γ' t'} (d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (slotOtccaTargetIface ℓ Pt) Γ' t'),
      compTagsIn (fun _ : OTCCATag => True) d := by
    intro _ _ d; induction d <;> simp [compTagsIn, *]
  exact ⟨compTagsIn_substQueryComp (U₁ := fun _ => True) (U₂ := fun _ => False)
    (fun s {_} e => liftBaseSamp s e)
    (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (fun s {_} e => compTagsIn_liftBaseSamp s e) (fun g _ => compTagsIn_slotOtccaImpl nf qSim g)
    _ _ (htriv (liftFsSlotComp c)), trivial⟩

private theorem compTagsIn_runLazyPubSess {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp _ _ [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)}
    {chS : Comp _ _ [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)}
    {csS : Comp _ _ [.unit, sTy] (.prod (.opt fsSendStT) sTy)}
    {crS : Comp _ _ [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)}
    {dlS ijS : Comp _ _ [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    (hInit : compTagsIn (fun _ : FSAEADTag => False) mkInit)
    (hTr : compTagsIn (fun _ : FSAEADTag => False) trS)
    (hCh : compTagsIn (fun _ : FSAEADTag => False) chS)
    (hCs : compTagsIn (fun _ : FSAEADTag => False) csS)
    (hCr : compTagsIn (fun _ : FSAEADTag => False) crS)
    (hDl : compTagsIn (fun _ : FSAEADTag => False) dlS)
    (hIj : compTagsIn (fun _ : FSAEADTag => False) ijS) (g : FSAEADTag) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hEns : compTagsIn (fun _ : FSAEADTag => False) (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
    ⟨(compTagsIn_renameM (fun _ => False) _ mkInit).2 hInit, trivial⟩
  cases g with
  | tr => exact ⟨trivial, (compTagsIn_renameM _ _ _).2 hEns, trivial, (compTagsIn_renameM _ _ _).2 hTr, trivial⟩
  | ch => exact ⟨trivial, (compTagsIn_renameM _ _ _).2 hEns, trivial, (compTagsIn_renameM _ _ _).2 hCh, trivial⟩
  | cs => exact ⟨trivial, (compTagsIn_renameM _ _ _).2 hEns, (compTagsIn_renameM _ _ _).2 hCs, trivial⟩
  | cr => exact ⟨trivial, (compTagsIn_renameM _ _ _).2 hEns, (compTagsIn_renameM _ _ _).2 hCr, trivial⟩
  | dl => exact ⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 hEns, trivial, (compTagsIn_renameM _ _ _).2 hDl, trivial, trivial⟩
  | ij => exact ⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 hEns, trivial, (compTagsIn_renameM _ _ _).2 hIj, trivial, trivial⟩

private theorem compTagsIn_initRealSessComp :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.initRealSessComp ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, trivial⟩

private theorem compTagsIn_initSlotSessComp :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)) :=
  ⟨trivial, trivial⟩

private theorem compTagsIn_slotCsStep (qSim : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) :=
  ⟨trivial, (compTagsIn_renameM _ _ _).2 (compTagsIn_liftFsCoinComp _), trivial⟩


private theorem compTagsIn_slotTrStep (nf : Bool) (qSim N : ℕ) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N) :=
  compTagsIn_liftSlotHybStep (idOf := idOf) nf qSim _

private theorem compTagsIn_slotChStep (nf : Bool) (qSim N : ℕ) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N) :=
  compTagsIn_liftSlotHybStep (idOf := idOf) nf qSim _

private theorem compTagsIn_slotDlStep (nf : Bool) (qSim N : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N la) :=
  compTagsIn_liftSlotHybStep (idOf := idOf) nf qSim _

private theorem compTagsIn_slotIjStep (nf : Bool) (qSim N : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N la) :=
  compTagsIn_liftSlotHybStep (idOf := idOf) nf qSim _

private theorem compTagsIn_realTrStep (jPos mSlot : ℕ) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realTrStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) :=
  compTagsIn_liftFsCoinComp _

private theorem compTagsIn_realChStep (jPos mSlot : ℕ) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realChStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) :=
  compTagsIn_liftFsCoinComp _

private theorem compTagsIn_realCsStep (qSim : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) :=
  compTagsIn_liftFsCoinComp _

private theorem compTagsIn_realDlStep (qSim jPos mSlot : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) :=
  compTagsIn_liftFsCoinComp _

private theorem compTagsIn_realIjStep (qSim jPos mSlot : ℕ) (la : Bool) :
    compTagsIn (I := fsaeadHeaderIface ℓ Pt) (fun _ : FSAEADTag => False)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) :=
  compTagsIn_liftFsCoinComp _

private theorem compTagsIn_routerQueryMacro (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun g' : FSAEADTag => g' = toFsTag g)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g) := by
  dsimp only [routerQueryMacro]
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  let hS := fun s c => compTagsIn_runLazyPubSess (compTagsIn_initSlotSessComp (idOf := idOf))
    (compTagsIn_slotTrStep (idOf := idOf) s (2 * qR + 4) c)
    (compTagsIn_slotChStep (idOf := idOf) s (2 * qR + 4) c)
    (compTagsIn_slotCsStep (idOf := idOf) (2 * qR + 4) la)
    (show compTagsIn (fun _ : FSAEADTag => False) (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotCrStep ℓ Pt C Dh encPt encT lam) from trivial)
    (compTagsIn_slotDlStep (idOf := idOf) s (2 * qR + 4) c la)
    (compTagsIn_slotIjStep (idOf := idOf) s (2 * qR + 4) c la) (toFsTag g)
  let hR := fun c => compTagsIn_runLazyPubSess (compTagsIn_initRealSessComp (idOf := idOf))
    (compTagsIn_realTrStep (idOf := idOf) c c)
    (compTagsIn_realChStep (idOf := idOf) c c)
    (compTagsIn_realCsStep (idOf := idOf) (2 * qR + 4) la)
    (show compTagsIn (fun _ : FSAEADTag => False) (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realCrStep ℓ Pt C Dh encPt encT lam) from trivial)
    (compTagsIn_realDlStep (idOf := idOf) (2 * qR + 4) c c la)
    (compTagsIn_realIjStep (idOf := idOf) (2 * qR + 4) c c la)
    (toFsTag g)
  cases stage <;>
    exact ⟨compTagsIn_mono (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ h => False.elim h)
        ⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 (by first | exact hS _ _ | exact hR _), trivial⟩,
      compTagsIn_mono (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ h => False.elim h)
        ⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 (by first | exact hR _ | exact hS _ _), trivial⟩⟩

private theorem compTagsIn_subst_cpa {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (FsMultiSig' ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {U₁ : FSHdrTag → Prop} {U₂ : FSAEADTag → Prop}
    (hMap : ∀ g, U₁ g → U₂ (toFsTag g))
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsMultiIface' ℓ Pt) Γ t}
    (hc : compTagsIn U₁ c) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) U₂
      (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr
        (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) c)) :=
  compTagsIn_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (U₁ := U₁) (U₂ := U₂) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    (fun _ {_} _ => trivial)
    (fun g hg => compTagsIn_mono (fun _ h => h ▸ hMap g hg) (compTagsIn_routerQueryMacro stage la sIdx qR g))
    envMap rExpr
    (compTagsIn_compilePureAuxComp _
      (fun s => by rcases s <;> simp [fsMultiPureAuxBundle,
        Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro, compTagsIn])
      (fun g hg => by cases g <;> exact hg) hc)

private theorem compTagsIn_subst_cpa_noQuery {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (FsMultiSig' ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsMultiIface' ℓ Pt) Γ t}
    (hc : compTagsIn (fun _ : FSHdrTag => False) c) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ : FSAEADTag => False)
      (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr
        (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) c)) :=
  compTagsIn_subst_cpa (fun _ h => False.elim h) envMap rExpr hc

private theorem compTagsIn_subst_cpa_csCr {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (FsMultiSig' ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsMultiIface' ℓ Pt) Γ t}
    (hc : compTagsIn (fun g : FSHdrTag => g = .cs ∨ g = .cr) c) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun g' : FSAEADTag => g' = .cs ∨ g' = .cr)
      (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr
        (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) c)) :=
  compTagsIn_subst_cpa (fun _ hg => by rcases hg with rfl | rfl <;> simp [toFsTag]) envMap rExpr hc

end FsTagHelpers
end TagAndQDomHelpers

/-! ## §2. Private `GsuppQDom` Combinators, `findB` Membership, & `ckaOpMacro .fsReceive` -/

section GsuppCombinators

private theorem fig8TightArm0_of_ser_encode {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hm : Fig8RMatch t (.inl (some hc)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) hc)
    (hser : (BitCodec.encode hc.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some hc))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm0 hm, fig8SmRTSer_bits_arm0]
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨ct, tag⟩, salt⟩⟩
  dsimp only at hser; rw [bv8List_encode_length] at hser
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hepBits := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le (show ep < 2 ^ w from hvf.1.1) hpow)
  have hidxBits := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le (show idx < 2 ^ w from hvf.2.1) hpow)
  have htBits := encode_opt_pt_len_le hPt t?
  change (true :: ((BitCodec.encode ep ++ BitCodec.encode t?) ++
      BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (idx, ((ct, tag), salt))))).length ≤ _
  simp only [List.length_cons, List.length_append]; rw [encode_lctOfV_len_eq]
  have h16 : (2 ^ 16 : ℕ) = 65536 := rfl; omega

section LiftReEHelpers
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem mem_gsupp_liftReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ)) :
    v = e.eval ρ := by
  have heq : liftReE C K Dh encPt encT decT lam I hw0 e =
      liftReC C K Dh encPt encT decT lam I hw0 (.ret e) := rfl
  rw [heq, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] at hv
  dsimp only [wireEval] at hv; rw [liftReX_eval] at hv; exact mem_gsupp_pure hv

private theorem mem_gsupp_liftReE_self_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ) := by
  have heq : liftReE C K Dh encPt encT decT lam I hw0 e =
      liftReC C K Dh encPt encT decT lam I hw0 (.ret e) := rfl
  rw [heq, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  dsimp only [wireEval]; rw [liftReX_eval]; exact mem_gsupp_pure_self Ans (e.eval ρ)

private theorem mem_gsupp_liftReE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂) (ρ : Env Γ) {p : (Ty.prod t₁ t₂).denote}
    (hp : p ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b)) ρ)) :
    p.1 ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 a) ρ) ∧
    p.2 ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 b) ρ) := by
  by_cases hqf : LiftQFree (W := W) C K Dh encPt encT decT lam (.pair a b)
  · have hqfAB := Bool.and_eq_true_iff.1 (by dsimp only [LiftQFree,
      Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX, inlOpsE, qFree] at hqf; exact hqf)
    rw [mem_gsupp_liftReE_of_qFree (.pair a b) hqf ρ hp]
    exact ⟨mem_gsupp_liftReE_self_of_qFree a hqfAB.1 ρ, mem_gsupp_liftReE_self_of_qFree b hqfAB.2 ρ⟩
  · have hqf' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsE (.pair a b))) = false :=
      Bool.eq_false_iff.2 hqf
    have hsplit : liftReE C K Dh encPt encT decT lam I hw0 (.pair a b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
          (.bind ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      let cb := toSessOpsC C K Dh encPt encT decT lam I (.ret b)
      let la := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (toSessOpsC C K Dh encPt encT decT lam I (.ret a))
      let lb := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cb
      have hL : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (toSessOpsC C K Dh encPt encT decT lam I (.ret (.pair a b))) =
          .bind la (.bind (lb.renameM (fun ⦃_⦄ v => .succ v)) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
        guardQ_of_false _ _ hqf'
      change liftReC C K Dh encPt encT decT lam I hw0 _ = _
      rw [liftReC_eq_of_liftC_eq C K Dh encPt encT decT lam I hw0 _ _ hL (hL ▸ noSamplePt_liftC W I _ _)]
      exact congrArg (Comp.bind _) (congrArg (Comp.bind · (.ret (.pair (.var (.succ .zero)) (.var .zero))))
        (reDrop_renameM (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (fun ⦃_⦄ v => .succ v) lb
          (noSamplePt_liftC W I _ cb) _))
    rw [hsplit] at hp; dsimp only [wireEval] at hp
    obtain ⟨va, hva, hb1⟩ := mem_gsupp_bind hp
    obtain ⟨vb, hvb, hret⟩ := mem_gsupp_bind hb1
    rw [wireEval_renameM (liftReE C K Dh encPt encT decT lam I hw0 b) (fun ⦃_⦄ v => .succ v) ρ (.cons va ρ) (fun ⦃_⦄ _ => rfl)] at hvb
    rw [mem_gsupp_pure hret]; exact ⟨hva, hvb⟩

private theorem mem_gsupp_liftReE_letE_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₁ :: Γ) t₂)
    (hqA : LiftQFree (W := W) C K Dh encPt encT decT lam a) (ρ : Env Γ) {o : t₂.denote}
    (ho : o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 (.letE a b)) ρ)) :
    o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 b) (.cons (a.eval ρ) ρ)) := by
  by_cases hqfB : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · have hqAB : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE a b) := by
      dsimp only [LiftQFree, Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX, inlOpsE, qFree]
      exact Bool.and_eq_true_iff.2 ⟨hqA, hqfB⟩
    rw [mem_gsupp_liftReE_of_qFree (.letE a b) hqAB ρ ho]
    exact mem_gsupp_liftReE_self_of_qFree b hqfB (.cons (a.eval ρ) ρ)
  · have hletF : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsE (.letE a b))) = false := by
      dsimp only [inlOpsE, qFree]; rw [Bool.eq_false_iff.2 hqfB, Bool.and_false]
    have hsplit : liftReE C K Dh encPt encT decT lam I hw0 (.letE a b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 a) (liftReE C K Dh encPt encT decT lam I hw0 b) := by
      have hL : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (toSessOpsC C K Dh encPt encT decT lam I (.ret (.letE a b))) =
          .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (toSessOpsC C K Dh encPt encT decT lam I (.ret a)))
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (toSessOpsC C K Dh encPt encT decT lam I (.ret b))) :=
        guardQ_of_false _ _ hletF
      change liftReC C K Dh encPt encT decT lam I hw0 _ = _
      rw [liftReC_eq_of_liftC_eq C K Dh encPt encT decT lam I hw0 _ _ hL (hL ▸ noSamplePt_liftC W I _ _)]; rfl
    rw [hsplit] at ho; dsimp only [wireEval] at ho
    obtain ⟨va, hva, hvb⟩ := mem_gsupp_bind ho
    rwa [← mem_gsupp_liftReE_of_qFree a hqA ρ hva]

section IrreducibleFsRecv

attribute [local irreducible]
  liftReE
  Computational.Proofs.ReductionDsl.Fig8Atomic.unitsPowExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.aeadDecExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.appAux

private def envAux0 {S : Sig} {O : Ops S} {a auxT : Ty S} {Δ : List (Ty S)}
    (auxE : Expr O Δ auxT) : ∀ ⦃u⦄, Var [a, auxT] u → Expr O (a :: Δ) u
  | _, .zero => .var .zero
  | _, .succ .zero => exprWk1 auxE

private theorem evalEnvMap_envAux0 {S : Sig} {O : Ops S} {a auxT : Ty S} {Δ : List (Ty S)}
    (auxE : Expr O Δ auxT) (x : a.denote) (ρ : Env Δ) :
    evalEnvMap (envAux0 auxE) (.cons x ρ) = .cons x (.cons (auxE.eval ρ) .nil) := by
  change Env.cons x (Env.cons ((exprWk1 auxE).eval (.cons x ρ)) .nil) = _; rw [exprWk1_eval]

private theorem gsupp_subst_ckaOpMacro_fsReceive_sum_le {idOf : Party → IdentityKey}
    (qep' qR B0 bCap : ℕ) {Γ : List (Ty (FsMultiSig' ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwire : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true)
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom (CKAOp.fsReceive bCap)))
    (harg : noOpExpr argE = true) (ρ : Env Δ) {res : Option (FsRS × ℕ × FsMsg ℓ)}
    (hres : res ∈ gsupp _ Ans (wireEval
      (liftReE C K Dh encPt encT decT lam I hw0
        (substExpr envMap (compilePureAuxExpr (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
          (.op (CKAOp.fsReceive bCap) argE)))) ρ))
    {rs' : FsRS} {i' : ℕ} {pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ}
    (hsome : res = some (rs', (i', (pub, pl)))) :
    let M := fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    pub.2.1.length + optBytesLen pub.2.2.2 ≤
      ((compilePureAuxExpr M argE).eval (evalEnvMap envMap ρ)).2.2.2.1.1.length + 8 := by
  intro M
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let argC := substExpr envMap (compilePureAuxExpr M argE)
  have hnoArg : noOpExpr argC = true :=
    noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwire v)) _ (noOpExpr_compilePureAuxExpr M argE harg)
  have hbody := mem_gsupp_liftReE_letE_qFree argC _ (liftQFree_of_noOpExpr argC hnoArg) ρ hres
  rw [substExpr_eval envMap (compilePureAuxExpr M argE) ρ] at hbody
  dsimp only [M, fsBnd, fsMultiPureAuxBundle] at hbody
  let argVal : inT.denote := (compilePureAuxExpr M argE).eval (evalEnvMap envMap ρ)
  let auxE := envMap (u := .prod IdKey IdKey) (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)
  let σ₂ : ∀ ⦃u⦄, Var [inT, .prod IdKey IdKey] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (inT :: Δ) u :=
    envAux0 (a := inT) auxE
  have hσ₂ : ∀ ⦃u⦄ (v : Var [inT, .prod IdKey IdKey] u), isWireOnly (σ₂ v) = true := fun ⦃_⦄ v => by
    rcases v with _ | (_ | v)
    · exact rfl
    · exact (isWireOnly_renameM _ _).trans (hwire (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    · exact nomatch v
  have hsubEq : substExpr (liftEnv1 envMap)
      (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive bCap))) =
      substExpr σ₂ (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive bCap)) := by
    dsimp only [callPureMacroAux]
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.substExpr_renameM_eq]
    exact Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.substExpr_congr _ fun ⦃_⦄ v => by
      rcases v with _ | (_ | v) <;> [rfl; rfl; exact nomatch v]
  have heq : wireEval (liftReE C K Dh encPt encT decT lam I hw0
        (substExpr σ₂ (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive bCap)))) (.cons argVal ρ) =
      wireEval (liftReE C K Dh encPt encT decT lam I hw0
        (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive bCap))) (.cons argVal (.cons (auxE.eval ρ) .nil)) := by
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.liftReE_substExpr_of_wire (W := W) C K Dh encPt encT decT lam I hw0 σ₂ hσ₂,
      Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.wireEval_substComp,
      Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.evalEnvMap_inlOpsE,
      Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire.evalEnvMap_inlOpsE, evalEnvMap_envAux0 auxE argVal ρ]
  exact gsupp_ckaOpMacro_fsReceive_sum_le B0 bCap argVal (auxE.eval ρ) (heq ▸ hsubEq ▸ hbody) hsome

end IrreducibleFsRecv
end LiftReEHelpers
end GsuppCombinators

/-! ## §3. Router Query `GsuppQDom` (`routerQueryMacro` on `.cs`, `.tr`, `.dl`, `.ij`) -/

private theorem mapRrWithPubExpr_msg {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (optRrE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (fsRrT PlainT)))
    (pubE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ lpubT) (ρ : Env Γ)
    {idx : ℕ} {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ}
    (h : (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam optRrE pubE).eval ρ = some (.inr (idx, some (pv, pl)))) :
    pubE.eval ρ = pv := by
  dsimp only [mapRrWithPubExpr, Expr.eval] at h
  cases hx : optRrE.eval ρ with
  | none => rw [hx] at h; cases h
  | some rr =>
      rw [hx] at h; dsimp only [Env.get] at h
      cases hrr : rr with
      | inl _ => rw [hrr] at h; cases h
      | inr p =>
          rw [hrr] at h; rcases p with ⟨idx0, mo⟩
          cases hmo : mo with
          | none => rw [hmo] at h; cases h
          | some pl0 => rw [hmo] at h; simp only [Env.get, exprWk1_eval, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1

section RouterGsupp

attribute [local irreducible] WireQDom gsupp GsuppQDom

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}

include w n K decT hw0

local notation "FsReI0" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
local notation:max "FsGQ" Ans:max =>
  GsuppQDom Ans (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

private theorem gsuppQDom_noQuery_true {Ans : AnsPred FsReI0} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ : FSAEADTag => False) c) :
    FsGQ Ans P (liftFsC c) (fun _ _ => True) := by
  unfold GsuppQDom; exact fun ρ _ => ⟨wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0 Ans hc ρ, fun _ _ => trivial⟩

private theorem gsuppQDom_csCr_true {Ans : AnsPred FsReI0} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun g : FSAEADTag => g = .cs ∨ g = .cr) c) :
    FsGQ Ans P (liftFsC c) (fun _ _ => True) := by
  unfold GsuppQDom; exact fun ρ _ => ⟨wireQDom_liftReC_csCr C K Dh encPt encT decT lam hw0 Ans hc ρ, fun _ _ => trivial⟩

private theorem gsuppQDom_callBinary {Ans : AnsPred FsReI0}
    {a b c : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → b.denote → Prop} {Post : a.denote → b.denote → c.denote → Prop}
    {m : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) [a, b] c}
    (hm : FsGQ Ans (fun ρ : Env [a, b] => P (envHd ρ) (envHd (envTl ρ))) (liftFsC m)
      (fun ρ y => Post (envHd ρ) (envHd (envTl ρ)) y)) :
    FsGQ Ans (fun ρ : Env (.prod a b :: Δ) => P (envHd ρ).1 (envHd ρ).2) (liftFsC (callBinaryComp m))
      (fun ρ y => Post (envHd ρ).1 (envHd ρ).2 y) := by
  dsimp only [callBinaryComp]; rw [liftReC_bind, liftReC_bind, liftReC_renameM]
  exact GsuppQDom.bind
    (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) (.snd .v0) rfl (Post := fun ρ x => x = (envHd ρ).2)
      fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
    (GsuppQDom.bind
      (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) (.fst (.var (.succ .zero))) rfl
        (Post := fun ρ₁ x => x = (envHd (envTl ρ₁)).1) fun ρ₁ _ => by rcases ρ₁ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      (hm.renameM renId2 (fun ρ₂ => .cons (envHd ρ₂) (.cons (envHd (envTl ρ₂)) .nil))
        (fun ρ₂ _ v => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _⟩⟩; rcases v with _ | (_ | v) <;> [rfl; rfl; exact nomatch v])
        (fun ρ₂ hp₂ => by
          rcases ρ₂ with _ | ⟨x1, _ | ⟨x2, _ | ⟨⟨a0, b0⟩, _⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at hp₂ ⊢
          exact hp₂.2.symm ▸ hp₂.1.2.symm ▸ hp₂.1.1)
        (fun ρ₂ y hp₂ hy => by
          rcases ρ₂ with _ | ⟨x1, _ | ⟨x2, _ | ⟨⟨a0, b0⟩, _⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at hp₂ hy ⊢
          exact hp₂.2 ▸ hp₂.1.2 ▸ hy)))

private theorem gsuppQDom_router_tr (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Ans : AnsPred FsReI0} (stage la : Bool) (sIdx qR : ℕ) :
    FsGQ Ans
      (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom .tr), routerStTy ℓ Pt] =>
        (envHd ρ).2.1.1 < 2 ^ 60 ∧
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (envHd ρ).2.2.1, (envHd ρ).2.2.2)).length ≤ sessSendMaxF8 ℓ)
      (liftFsC (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR .tr))
      (fun _ _ => True) := by
  dsimp only [routerQueryMacro, toFsTag]
  refine liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) (.eqN (.fst .v0) (.nat sIdx)) rfl ?_ ?_
  · rw [liftReC_bind]
    exact GsuppQDom.bind
      (liftRe_query_qFree (fsaeadHeaderWireBij ℓ Pt) .tr (.snd .v0) rfl fun ρ hp => by
        rcases ρ with _ | ⟨⟨_, x2⟩, _⟩; exact sessChalQDomWhere_fs_tr hPt n x2 hp.1.1 hp.1.2)
      (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ rfl fun _ _ => trivial)
  · let hS := fun s c => compTagsIn_runLazyPubSess (compTagsIn_initSlotSessComp (idOf := idOf))
      (compTagsIn_slotTrStep (idOf := idOf) s (2 * qR + 4) c)
      (compTagsIn_slotChStep (idOf := idOf) s (2 * qR + 4) c)
      (compTagsIn_slotCsStep (idOf := idOf) (2 * qR + 4) la)
      (show compTagsIn (fun _ : FSAEADTag => False) (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotCrStep ℓ Pt C Dh encPt encT lam) from trivial)
      (compTagsIn_slotDlStep (idOf := idOf) s (2 * qR + 4) c la)
      (compTagsIn_slotIjStep (idOf := idOf) s (2 * qR + 4) c la) .tr
    let hR := fun c => compTagsIn_runLazyPubSess (compTagsIn_initRealSessComp (idOf := idOf))
      (compTagsIn_realTrStep (idOf := idOf) c c)
      (compTagsIn_realChStep (idOf := idOf) c c)
      (compTagsIn_realCsStep (idOf := idOf) (2 * qR + 4) la)
      (show compTagsIn (fun _ : FSAEADTag => False) (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realCrStep ℓ Pt C Dh encPt encT lam) from trivial)
      (compTagsIn_realDlStep (idOf := idOf) (2 * qR + 4) c c la)
      (compTagsIn_realIjStep (idOf := idOf) (2 * qR + 4) c c la) .tr
    refine gsuppQDom_noQuery_true ?_
    cases stage <;>
      exact ⟨⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 (by first | exact hS _ _ | exact hR _), trivial⟩,
             ⟨trivial, trivial, (compTagsIn_renameM _ _ _).2 (by first | exact hR _ | exact hS _ _), trivial⟩⟩

private theorem gsuppQDom_runLazy_recv {Ans : AnsPred FsReI0} {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp _ _ [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)}
    {chS : Comp _ _ [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)}
    {csS : Comp _ _ [.unit, sTy] (.prod (.opt fsSendStT) sTy)}
    {crS : Comp _ _ [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)}
    {dlS ijS : Comp _ _ [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    (hInit : compTagsIn (fun _ : FSAEADTag => False) mkInit) (isIj : Bool)
    (hStep : compTagsIn (fun _ : FSAEADTag => False) (if isIj then ijS else dlS)) :
    match isIj with
    | false =>
      FsGQ Ans (fun ρ : Env [((fsaeadHeaderIface ℓ Pt).dom .dl), .prod .bool (.opt sTy)] =>
          (BitCodec.encode (envHd ρ).2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
        (liftFsC (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS .dl))
        (fun _ y => ∀ idx m, y.1 = some (.inr (idx, some m)) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
    | true =>
      FsGQ Ans (fun ρ : Env [((fsaeadHeaderIface ℓ Pt).dom .ij), .prod .bool (.opt sTy)] =>
          (BitCodec.encode (envHd ρ).2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
        (liftFsC (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS .ij))
        (fun _ y => ∀ idx m, y.1 = some (.inr (idx, some m)) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  have hEns : compTagsIn (fun _ : FSAEADTag => False) (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
    ⟨(compTagsIn_renameM (fun _ => False) _ mkInit).2 hInit, trivial⟩
  cases isIj <;> (
    dsimp only [runLazyPubSess] at *
    refine liftRe_caseOpt_qFree (fsaeadHeaderWireBij ℓ Pt)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero))))) rfl ?_ ?_
    · refine liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ rfl fun ρ _ _ _ hy => ?_
      dsimp only [Expr.eval] at hy
      try (by_cases hb : (ρ.get (.succ .zero)).1 = true <;> simp [hb] at hy)
      try cases hy
    · rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind]
      exact GsuppQDom.bind (gsuppQDom_noQuery_true trivial)
        (GsuppQDom.bind (gsuppQDom_noQuery_true ((compTagsIn_renameM _ _ _).2 hEns))
          (GsuppQDom.bind (gsuppQDom_noQuery_true trivial)
            (GsuppQDom.bind (gsuppQDom_noQuery_true ((compTagsIn_renameM _ _ _).2 hStep))
              (GsuppQDom.bind (gsuppQDom_noQuery_true trivial)
                (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ rfl fun ρ₇ hp₇ idx m hy => by
                  rcases ρ₇ with _ | ⟨optRr, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pub, _ | ⟨x2, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
                  have hpv : pub = m.1 := mapRrWithPubExpr_msg (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) _ hy
                  have hpubEval : (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons x2.2.2 .nil) = some pub := by
                    have h := hp₇.1.1.1.1.1.2
                    rwa [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr_eval] at h
                  have hsum := lPubOfExpr_eval_bytes_sum_le C encT x2.2.2 (hpv ▸ hpubEval)
                  have hser : (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n := hp₇.1.1.1.1.1.1
                  rw [bv8List_encode_length] at hser; dsimp only [sessQueryMaxF8] at hser
                  have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl; have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl; omega))))))

private theorem gsuppQDom_routerBranch_recv {Ans : AnsPred FsReI0}
    {domT codT entryT : Ty (atomicSig ℓ Pt)}
    (getTblE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod .nat domT, routerStTy ℓ Pt] entryT)
    (hqGet : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam getTblE)
    (setTblE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod codT entryT, domT, entryT, .prod .nat domT, routerStTy ℓ Pt] (routerStTy ℓ Pt))
    (hqSet : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam setTblE)
    {stepC : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [domT, entryT] (.prod codT entryT)}
    {P : domT.denote → Prop} {Post : codT.denote → Prop}
    (hStep : FsGQ Ans (fun ρ : Env [domT, entryT] => P (envHd ρ)) (liftFsC stepC) (fun _ y => Post y.1)) :
    FsGQ Ans (fun ρ : Env [.prod .nat domT, routerStTy ℓ Pt] => P (envHd ρ).2)
      (liftFsC (.bind (.ret getTblE) (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind (stepC.renameM renId2) (.ret (.pair (.fst (.var .zero)) setTblE))))))
      (fun _ y => Post y.1) := by
  rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]
  exact GsuppQDom.bind (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) getTblE hqGet (Post := fun _ _ => True) fun _ _ => trivial)
    (GsuppQDom.bind (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) (.snd (.var (.succ .zero))) rfl
        (Post := fun ρ₁ d => d = (envHd (envTl ρ₁)).2) fun ρ₁ _ => by rcases ρ₁ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      (GsuppQDom.bind
        (hStep.renameM renId2 (fun ρ₂ => .cons (envHd ρ₂) (.cons (envHd (envTl ρ₂)) .nil))
          (fun ρ₂ _ v => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _⟩⟩; rcases v with _ | (_ | v) <;> [rfl; rfl; exact nomatch v])
          (fun ρ₂ hp₂ => by rcases ρ₂ with _ | ⟨d0, _ | ⟨_, _ | ⟨⟨_, d⟩, _⟩⟩⟩; have hd : d0 = d := hp₂.2; subst hd; exact hp₂.1.1)
          (fun _ _ _ hy => hy))
        (liftRe_ret_qFree (K := K) (decT := decT) (fsaeadHeaderWireBij ℓ Pt)
          (.pair (.fst (.var .zero)) setTblE) (Bool.and_eq_true_iff.2 ⟨rfl, hqSet⟩)
          fun ρ₃ hp₃ => by rcases ρ₃ with _ | ⟨_, _⟩; exact hp₃.2)))

private theorem gsuppQDom_router_recv {q : ℕ} (stage la isIj : Bool) (sIdx qR : ℕ) :
    let Ans := fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0
    match isIj with
    | false =>
      FsGQ Ans
        (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom .dl), routerStTy ℓ Pt] =>
          (envHd ρ).2.1.1 < 2 ^ 60 ∧ (envHd ρ).2.2.1 < 2 ^ 60 ∧
          (BitCodec.encode ((envHd ρ).2.1, lctOfV (ℓ := ℓ) (Pt := Pt) (envHd ρ).2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
          (BitCodec.encode (envHd ρ).2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
        (liftFsC (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR .dl))
        (fun _ (y : (Ty.prod ((fsaeadHeaderIface ℓ Pt).cod .dl) (routerStTy ℓ Pt)).denote) =>
          ∀ idx m, y.1 = some (.inr (idx, some m)) →
            9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
    | true =>
      FsGQ Ans
        (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom .ij), routerStTy ℓ Pt] =>
          (envHd ρ).2.1.1 < 2 ^ 60 ∧ (envHd ρ).2.2.1 < 2 ^ 60 ∧
          (BitCodec.encode ((envHd ρ).2.1, lctOfV (ℓ := ℓ) (Pt := Pt) (envHd ρ).2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
          (BitCodec.encode (envHd ρ).2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
        (liftFsC (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR .ij))
        (fun _ (y : (Ty.prod ((fsaeadHeaderIface ℓ Pt).cod .ij) (routerStTy ℓ Pt)).denote) =>
          ∀ idx m, y.1 = some (.inr (idx, some m)) →
            9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  intro Ans
  cases isIj with
  | false =>
    dsimp only [routerQueryMacro, toFsTag]
    refine liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) (.eqN (.fst .v0) (.nat sIdx)) rfl ?_ ?_
    · rw [liftReC_bind]
      refine GsuppQDom.bind
        (liftRe_query_qFree (fsaeadHeaderWireBij ℓ Pt) .dl (.snd .v0) rfl fun ρ hp => by
          rcases ρ with _ | ⟨⟨_, x2⟩, _⟩
          exact sessChalQDomWhere_fs_dl n x2 hp.1.1 hp.1.2.1 hp.1.2.2.1)
        (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ rfl fun ρ' hp' idx m hy => by
          rcases ρ' with _ | ⟨y0, _ | ⟨⟨_, x2⟩, _⟩⟩; dsimp only [Expr.eval, Env.get] at hy; subst hy
          exact fsCertAns_dl_msg40 (hw0 := hw0) hp'.2)
    · refine liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) (.lt (.fst .v0) (.nat sIdx)) rfl ?_ ?_ <;>
        cases stage <;>
        exact (gsuppQDom_routerBranch_recv (n := n) (Ans := Ans)
          (P := fun (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) => (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
          (Post := fun (r : ((fsaeadHeaderIface ℓ Pt).cod .dl).denote) => ∀ idx m, r = some (.inr (idx, some m)) →
            9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
          _ rfl _ rfl
          (by first
            | exact gsuppQDom_runLazy_recv compTagsIn_initSlotSessComp false (compTagsIn_slotDlStep (idOf := idOf) _ _ _ la)
            | exact gsuppQDom_runLazy_recv compTagsIn_initRealSessComp false (compTagsIn_realDlStep (idOf := idOf) _ _ _ la))).conseq
          (fun _ h => h.1.1.2.2.2) (fun _ _ h => h) (fun _ _ _ h => h)
  | true =>
    dsimp only [routerQueryMacro, toFsTag]
    refine liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) (.eqN (.fst .v0) (.nat sIdx)) rfl ?_ ?_
    · rw [liftReC_bind]
      refine GsuppQDom.bind
        (liftRe_query_qFree (fsaeadHeaderWireBij ℓ Pt) .ij (.snd .v0) rfl fun ρ hp => by
          rcases ρ with _ | ⟨⟨_, x2⟩, _⟩
          exact sessChalQDomWhere_fs_ij n x2 hp.1.1 hp.1.2.1 hp.1.2.2.1)
        (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ rfl fun ρ' hp' idx m hy => by
          rcases ρ' with _ | ⟨y0, _ | ⟨⟨_, x2⟩, _⟩⟩; dsimp only [Expr.eval, Env.get] at hy; subst hy
          exact fsCertAns_ij_msg40 (hw0 := hw0) hp'.2)
    · refine liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) (.lt (.fst .v0) (.nat sIdx)) rfl ?_ ?_ <;>
        cases stage <;>
        exact (gsuppQDom_routerBranch_recv (n := n) (Ans := Ans)
          (P := fun (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) => (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
          (Post := fun (r : ((fsaeadHeaderIface ℓ Pt).cod .ij).denote) => ∀ idx m, r = some (.inr (idx, some m)) →
            9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
          _ rfl _ rfl
          (by first
            | exact gsuppQDom_runLazy_recv compTagsIn_initSlotSessComp true (compTagsIn_slotIjStep (idOf := idOf) _ _ _ la)
            | exact gsuppQDom_runLazy_recv compTagsIn_initRealSessComp true (compTagsIn_realIjStep (idOf := idOf) _ _ _ la))).conseq
          (fun _ h => h.1.1.2.2.2) (fun _ _ h => h) (fun _ _ _ h => h)

end RouterGsupp

/-! ## §4. Source-Level `SubstSrcGQ` Combinators (`substQueryComp` + `compilePureAuxComp M`) -/

section PostRouterIrreducible

attribute [local irreducible] WireQDom gsupp routerQueryMacro ckaOpMacro fsCertAns

section SubstSrcGQ

private def SubstSrcGQ {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    {Γ : List (Ty (FsMultiSig' ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (P : Env Δ → Prop)
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsMultiIface' ℓ Pt) Γ t)
    (Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop) : Prop :=
  GsuppQDom
    (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0)
    (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
    P
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (substQueryComp
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr
        (compilePureAuxComp (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) c)))
    Post

private theorem noOpExpr_liftEnvFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noOpExpr (liftEnvFst (a := a) (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ v => (noOpExpr_renameM _ _).trans (henv v)

section LiftBind
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}

include w K decT hw0

local notation "FsReI'" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

private theorem liftRe_bind {Ans : AnsPred FsReI'} {Q : ∀ g, ((FsReI').dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (a :: Γ) b}
    (hc : GsuppQDom Ans Q P (liftFsC c) Qa)
    (hk : GsuppQDom Ans Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (liftFsC k) (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom Ans Q P (liftFsC (.bind c k)) Qb := by
  rw [liftReC_bind]; exact GsuppQDom.bind hc hk

private theorem liftRe_bind_qa {Ans : AnsPred FsReI'} {Q : ∀ g, ((FsReI').dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → b.denote → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (a :: Γ) b}
    (Qa : Env Γ → a.denote → Prop) (hc : GsuppQDom Ans Q P (liftFsC c) Qa)
    (hk : GsuppQDom Ans Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (liftFsC k) (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom Ans Q P (liftFsC (.bind c k)) Qb :=
  liftRe_bind hc hk
end LiftBind

section SubstSrcComb
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {stage la : Bool} {sIdx qep' qR B0 : ℕ} {Δ : List (Ty (atomicSig ℓ Pt))}

include w n q C K Dh encPt encT decT idOf lam hw0 stage la sIdx qep' qR B0

local notation "FsAOO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "FsAM" => fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
local notation "FsAOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsACtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "FsATy" => mapTy (fSortCKA ℓ Pt)
local notation "SSGQ" =>
  SubstSrcGQ (hw0 := hw0) (n := n) (q := q) (K := K) (decT := decT) stage la sIdx qep' qR B0

private theorem SubstSrcGQ.with_liftEnv1 {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps (FsATy a :: Δ) (routerStTy ℓ Pt)}
    {P : Env (FsATy a :: Δ) → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) t}
    {Post : Env (FsATy a :: Δ) → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (FsACtx Γ) u), isWireOnly (envMap v) = true)
    (k : (∀ ⦃u⦄ (v : Var (FsACtx (a :: Γ)) u), isWireOnly (liftEnv1 (a := FsATy a) envMap v) = true) →
      SSGQ (liftEnv1 envMap) rExpr P c Post) : SSGQ (liftEnv1 envMap) rExpr P c Post :=
  k (isWireOnly_liftEnv1 henv)

private theorem SubstSrcGQ.with_liftEnvFst {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u}
    {rExpr : Expr FsAOps (.prod (FsATy a) (routerStTy ℓ Pt) :: Δ) (routerStTy ℓ Pt)}
    {P : Env (.prod (FsATy a) (routerStTy ℓ Pt) :: Δ) → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) t}
    {Post : Env (.prod (FsATy a) (routerStTy ℓ Pt) :: Δ) → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (FsACtx Γ) u), isWireOnly (envMap v) = true)
    (k : (∀ ⦃u⦄ (v : Var (FsACtx (a :: Γ)) u), isWireOnly (liftEnvFst (a := FsATy a) (rStTy := routerStTy ℓ Pt) envMap v) = true) →
      SSGQ (liftEnvFst envMap) rExpr P c Post) : SSGQ (liftEnvFst envMap) rExpr P c Post :=
  k (isWireOnly_liftEnvFst henv)

private theorem SubstSrcGQ.of_false {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} (hF : ∀ ρ, P ρ → False) (c : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t)
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop} :
    SSGQ envMap rExpr P c Post := by
  unfold SubstSrcGQ GsuppQDom; exact fun ρ hp => False.elim (hF ρ hp)

private theorem SubstSrcGQ.noQuery_true {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (hc : compTagsIn (fun _ : FSHdrTag => False) c) (hPost : ∀ ρ y, P ρ → Post ρ y) :
    SSGQ envMap rExpr P c Post := by
  unfold SubstSrcGQ
  exact (gsuppQDom_noQuery_true (compTagsIn_subst_cpa_noQuery envMap rExpr hc)).conseq
    (fun _ h => h) (fun _ _ h => h) (fun ρ y hp _ => hPost ρ y hp)

private theorem SubstSrcGQ.csCr_true {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (hc : compTagsIn (fun g : FSHdrTag => g = .cs ∨ g = .cr) c) (hPost : ∀ ρ y, P ρ → Post ρ y) :
    SSGQ envMap rExpr P c Post := by
  unfold SubstSrcGQ
  exact (gsuppQDom_csCr_true (compTagsIn_subst_cpa_csCr envMap rExpr hc)).conseq
    (fun _ h => h) (fun _ _ h => h) (fun ρ y hp _ => hPost ρ y hp)

private theorem SubstSrcGQ.ret_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {e : Expr FsAOO Γ t} {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (he : noOpExpr e = true) (hr : noOpExpr rExpr = true)
    (hPost : ∀ ρ, P ρ → Post ρ ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SSGQ envMap rExpr P (.ret e) Post := by
  let pE := Expr.pair (substExpr envMap (compilePureAuxExpr FsAM e)) rExpr
  have hnoP : noOpExpr pE = true := Bool.and_eq_true_iff.2
    ⟨noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v))
      (compilePureAuxExpr FsAM e) (noOpExpr_compilePureAuxExpr FsAM e he), hr⟩
  unfold SubstSrcGQ; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) pE (liftQFree_of_noOpExpr pE hnoP)
    fun ρ hp => by dsimp only [pE, Expr.eval]; rw [substExpr_eval envMap (compilePureAuxExpr FsAM e) ρ]; exact hPost ρ hp

private theorem SubstSrcGQ.bind {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a b : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) Γ a} {k : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) b}
    {Qa : Env Δ → (Ty.prod (FsATy a) (routerStTy ℓ Pt)).denote → Prop}
    {Qb : Env Δ → (Ty.prod (FsATy b) (routerStTy ℓ Pt)).denote → Prop}
    (hc : SSGQ envMap rExpr P c Qa)
    (hk : SSGQ (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y)) :
    SSGQ envMap rExpr P (.bind c k) Qb := by
  unfold SubstSrcGQ at hc hk ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  rw [liftReC_bind]; exact GsuppQDom.bind hc hk

private theorem SubstSrcGQ.bind_qa {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a b : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp FsAOO (FsMultiIface' ℓ Pt) Γ a} {k : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) b}
    {Qb : Env Δ → (Ty.prod (FsATy b) (routerStTy ℓ Pt)).denote → Prop}
    (Qa : Env Δ → (Ty.prod (FsATy a) (routerStTy ℓ Pt)).denote → Prop)
    (hc : SSGQ envMap rExpr P c Qa)
    (hk : SSGQ (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y)) :
    SSGQ envMap rExpr P (.bind c k) Qb :=
  SubstSrcGQ.bind hc hk

private theorem SubstSrcGQ.ite_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {b : Expr FsAOO Γ .bool} {c d : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hb : noOpExpr b = true)
    (hc : SSGQ envMap rExpr (fun ρ => P ρ ∧ (compilePureAuxExpr FsAM b).eval (evalEnvMap envMap ρ) = true) c Post)
    (hd : SSGQ envMap rExpr (fun ρ => P ρ ∧ (compilePureAuxExpr FsAM b).eval (evalEnvMap envMap ρ) = false) d Post) :
    SSGQ envMap rExpr P (.ite b c d) Post := by
  let bS := substExpr envMap (compilePureAuxExpr FsAM b)
  have hnoB : noOpExpr bS = true := noOpExpr_substExpr envMap
    (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v)) (compilePureAuxExpr FsAM b) (noOpExpr_compilePureAuxExpr FsAM b hb)
  unfold SubstSrcGQ at hc hd ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) bS (liftQFree_of_noOpExpr bS hnoB)
    (hc.conseq (fun ρ h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM b) ρ).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
    (hd.conseq (fun ρ h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM b) ρ).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))

private theorem SubstSrcGQ.ite_any {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {b : Expr FsAOO Γ .bool} {c d : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (hc : SSGQ envMap rExpr P c Post) (hd : SSGQ envMap rExpr P d Post) :
    SSGQ envMap rExpr P (.ite b c d) Post := by
  unfold SubstSrcGQ at hc hd ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_ite_any (fsaeadHeaderWireBij ℓ Pt) _ hc hd

private theorem SubstSrcGQ.caseOpt_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {e : Expr FsAOO Γ (.opt a)} {nBr : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t}
    {sBr : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (he : noOpExpr e = true)
    (hn : SSGQ envMap rExpr (fun ρ => P ρ ∧ (compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ) = none) nBr Post)
    (hs : SSGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ (compilePureAuxExpr FsAM e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      sBr (fun ρ' y => Post (envTl ρ') y)) :
    SSGQ envMap rExpr P (.caseOpt e nBr sBr) Post := by
  let eS := substExpr envMap (compilePureAuxExpr FsAM e)
  have hnoE : noOpExpr eS = true := noOpExpr_substExpr envMap
    (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v)) (compilePureAuxExpr FsAM e) (noOpExpr_compilePureAuxExpr FsAM e he)
  unfold SubstSrcGQ at hn hs ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_caseOpt_qFree (fsaeadHeaderWireBij ℓ Pt) eS (liftQFree_of_noOpExpr eS hnoE)
    (hn.conseq (fun ρ h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM e) ρ).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
    (hs.conseq (fun ρ' h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM e) (envTl ρ')).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))

private theorem SubstSrcGQ.caseOpt_any {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {e : Expr FsAOO Γ (.opt a)} {Qa : Env Δ → (Ty.opt (FsATy a)).denote → Prop}
    {nBr : Comp FsAOO (FsMultiIface' ℓ Pt) Γ t} {sBr : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (he : GsuppQDom (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0)
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (substExpr envMap (compilePureAuxExpr FsAM e))) Qa)
    (hn : SSGQ envMap rExpr (fun ρ => P ρ ∧ Qa ρ none) nBr Post)
    (hs : SSGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (some (envHd ρ'))) sBr (fun ρ' y => Post (envTl ρ') y)) :
    SSGQ envMap rExpr P (.caseOpt e nBr sBr) Post := by
  unfold SubstSrcGQ at hn hs ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_caseOpt_any (fsaeadHeaderWireBij ℓ Pt) _ he hn hs

private theorem SubstSrcGQ.caseSum_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))} {a b t : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {e : Expr FsAOO Γ (.sum a b)} {lBr : Comp FsAOO (FsMultiIface' ℓ Pt) (a :: Γ) t}
    {rBr : Comp FsAOO (FsMultiIface' ℓ Pt) (b :: Γ) t}
    {Post : Env Δ → (Ty.prod (FsATy t) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (he : noOpExpr e = true)
    (hl : SSGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ (compilePureAuxExpr FsAM e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ'))
      lBr (fun ρ' y => Post (envTl ρ') y))
    (hr : SSGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ (compilePureAuxExpr FsAM e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ'))
      rBr (fun ρ' y => Post (envTl ρ') y)) :
    SSGQ envMap rExpr P (.caseSum e lBr rBr) Post := by
  let eS := substExpr envMap (compilePureAuxExpr FsAM e)
  have hnoE : noOpExpr eS = true := noOpExpr_substExpr envMap
    (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v)) (compilePureAuxExpr FsAM e) (noOpExpr_compilePureAuxExpr FsAM e he)
  unfold SubstSrcGQ at hl hr ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact liftRe_caseSum_qFree (fsaeadHeaderWireBij ℓ Pt) eS (liftQFree_of_noOpExpr eS hnoE)
    (hl.conseq (fun ρ' h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM e) (envTl ρ')).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
    (hr.conseq (fun ρ' h => ⟨h.1, (substExpr_eval envMap (compilePureAuxExpr FsAM e) (envTl ρ')).symm.trans h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))

private theorem SubstSrcGQ.query_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} (g : FSHdrTag) {e : Expr FsAOO Γ ((FsMultiIface' ℓ Pt).dom g)}
    {QPre : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → (routerStTy ℓ Pt).denote → Prop}
    {QPost : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → (routerStTy ℓ Pt).denote →
      (Ty.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)).denote → Prop}
    {Post : Env Δ → (Ty.prod (FsATy ((FsMultiIface' ℓ Pt).cod g)) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (he : noOpExpr e = true) (hr : noOpExpr rExpr = true)
    (hPre : ∀ ρ, P ρ →
      QPre (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g)) ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ))) (rExpr.eval ρ))
    (hCall : GsuppQDom (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0)
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt] => QPre (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g))
      (fun ρ y => QPost (envHd ρ) (envHd (envTl ρ)) y))
    (hPost : ∀ ρ y, P ρ →
      QPost (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g)) ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ)))
        (rExpr.eval ρ) (cast (congrArg Ty.denote (fsMultiCodEq ℓ Pt g)) y.1, y.2) → Post ρ y) :
    SSGQ envMap rExpr P (.query g e) Post := by
  let pE := Expr.pair (substExpr envMap (compilePureAuxExpr FsAM e)) rExpr
  have hnoP : noOpExpr pE = true := Bool.and_eq_true_iff.2
    ⟨noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v))
      (compilePureAuxExpr FsAM e) (noOpExpr_compilePureAuxExpr FsAM e he), hr⟩
  let rMacro := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g
  cases g
  all_goals
    dsimp only [fsMultiDomEq, fsMultiCodEq, cast_eq] at hPre hPost
    unfold SubstSrcGQ
    change GsuppQDom _ _ P (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.bind (.ret pE) (.bind (.ret (.pair (.fst .v0) (.snd .v0))) (callBinaryComp rMacro)))) Post
    exact liftRe_bind
      (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) pE (liftQFree_of_noOpExpr pE hnoP)
        (Post := fun ρ v => v = ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ), rExpr.eval ρ))
        fun ρ _ => Prod.ext (substExpr_eval envMap (compilePureAuxExpr FsAM e) ρ) rfl)
      (liftRe_bind
        (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) (.pair (.fst .v0) (.snd .v0))
          (liftQFree_of_noOpExpr (.pair (.fst .v0) (.snd .v0)) rfl)
          (Post := fun ρ₁ v => v = envHd ρ₁) fun ρ₁ _ => by rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; rfl)
        ((gsuppQDom_callBinary hCall).conseq
          (fun ρ₂ hp₂ => by
            rcases ρ₂ with _ | ⟨v2, _ | ⟨v1, ρ⟩⟩
            have hp : P ρ := hp₂.1.1
            have hv1 : v1 = ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ), rExpr.eval ρ) := hp₂.1.2
            have hv2 : v2 = v1 := hp₂.2
            change QPre v2.1 v2.2; rw [hv2, hv1]; exact hPre ρ hp)
          (fun _ _ h => h)
          (fun ρ₂ y hp₂ hy => by
            rcases ρ₂ with _ | ⟨v2, _ | ⟨v1, ρ⟩⟩
            have hp : P ρ := hp₂.1.1
            have hv1 : v1 = ((compilePureAuxExpr FsAM e).eval (evalEnvMap envMap ρ), rExpr.eval ρ) := hp₂.1.2
            have hv2 : v2 = v1 := hp₂.2
            change QPost v2.1 v2.2 y at hy; rw [hv2, hv1] at hy; exact hPost ρ y hp hy)))

private theorem SubstSrcGQ.ret_pair_fst_noOp {Γ : List (Ty (FsMultiSig' ℓ Pt))} {t₁ t₂ : Ty (FsMultiSig' ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {a : Expr FsAOO Γ t₁} {b : Expr FsAOO Γ t₂}
    {Post : Env Δ → (Ty.prod (FsATy (.prod t₁ t₂)) (routerStTy ℓ Pt)).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (ha : noOpExpr a = true) (hr : noOpExpr rExpr = true)
    (hPost : ∀ ρ y, P ρ →
      y.1.1 = (compilePureAuxExpr FsAM a).eval (evalEnvMap envMap ρ) → y.2 = rExpr.eval ρ → Post ρ y) :
    SSGQ envMap rExpr P (.ret (.pair a b)) Post := by
  let A := substExpr envMap (compilePureAuxExpr FsAM a)
  let B := substExpr envMap (compilePureAuxExpr FsAM b)
  have hnoA : noOpExpr A = true := noOpExpr_substExpr envMap
    (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv v)) (compilePureAuxExpr FsAM a) (noOpExpr_compilePureAuxExpr FsAM a ha)
  unfold SubstSrcGQ GsuppQDom; intro ρ hp; dsimp only [compilePureAuxComp, substQueryComp]
  change WireQDom _ _ _ (wireEval (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.pair (.pair A B) rExpr)) ρ) ∧
    ∀ y ∈ gsupp _ _ (wireEval (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.pair (.pair A B) rExpr)) ρ), Post ρ y
  refine ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt)
      (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0)
      (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.pair (.pair A B) rExpr) ρ, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_gsupp_liftReE_pair (.pair A B) rExpr ρ hy
  obtain ⟨hy11, _⟩ := mem_gsupp_liftReE_pair A B ρ hy1
  exact hPost ρ y hp
    ((mem_gsupp_liftReE_of_qFree A (liftQFree_of_noOpExpr A hnoA) ρ hy11).trans (substExpr_eval envMap (compilePureAuxExpr FsAM a) ρ))
    (mem_gsupp_liftReE_of_qFree rExpr (liftQFree_of_noOpExpr rExpr hr) ρ hy2)
end SubstSrcComb
end SubstSrcGQ

/-! ## §5. Per-Arm `SubstSrcGQ` Discharges (`.tr`, `.ch`, `.dl`, `.ij`, `.cr`) -/

section ArmDischarges

attribute [local irreducible] SubstSrcGQ

local macro "eval_goal" : tactic => `(tactic| (
  try dsimp only [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2,
    ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, ReductionDsl.Expr.v5,
    ReductionDsl.Expr.v6, ReductionDsl.Expr.v7, compilePureAuxExpr, Expr.eval, mapVarAux]
  repeat (first | simp only [envTl_cons] | simp only [envHd_cons] | simp only [evalEnvMap_liftEnv1] | simp only [evalEnvMap_liftEnvFst])
  repeat (first | simp only [env_cons_get_zero] | simp only [env_cons_get_succ] | simp only [exprWk1_eval])
  try dsimp only [Expr.eval]
  repeat (first | simp only [env_cons_get_zero] | simp only [env_cons_get_succ])
  try dsimp only [Expr.eval]))

local macro "eval_hyp" h:ident : tactic => `(tactic| (
  try dsimp only [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2,
    ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, ReductionDsl.Expr.v5,
    ReductionDsl.Expr.v6, ReductionDsl.Expr.v7, compilePureAuxExpr, Expr.eval, mapVarAux] at $h:ident
  try simp only [envTl_cons, envHd_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst,
    env_cons_get_zero, env_cons_get_succ, exprWk1_eval] at $h:ident
  try dsimp only [Expr.eval] at $h:ident
  try simp only [env_cons_get_zero, env_cons_get_succ] at $h:ident
  try dsimp only [Expr.eval] at $h:ident))

private abbrev FsAuthVpRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  @Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.fsMultiBucketVpTy
    (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev FsAuthGsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) := cGsTy (FsAuthVpRawTy ℓ Pt)

private abbrev FsAuthHsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  @Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.fsMultiBucketHsTy
    (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev FsAuthEsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  CryptoGames.SM.Engine.esTy (FsAuthVpRawTy ℓ Pt) (FsAuthHsRawTy ℓ Pt)

private abbrev FsAuthRecRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  @cRecTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev FsAuthHdrRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) := .prod .nat (.opt (.base .t))
private abbrev FsAuthHdrCtRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) := .prod (FsAuthHdrRawTy ℓ Pt) (.base .ct)
private abbrev TrSendArgRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
private abbrev FsMultiQRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig' ℓ Pt) :=
  CryptoGames.CKA.ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private theorem cLeakE_eval_fst {KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0 : Type} {S₂ : Sig}
    {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0)} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0) T}
    {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0) S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0)}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0))}
    (s : Expr O₁ Γ (cGsTy vpT)) (l : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (CryptoGames.SM.Engine.cLeakE s l)).eval ρ).1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  dsimp only [CryptoGames.SM.Engine.cLeakE, CryptoGames.SM.Engine.cGsMk, cGsSt,
    ReductionDsl.Expr.v0, compilePureAuxExpr, Expr.eval, mapVarAux]; rw [env_cons_get_zero]

private theorem ite_some_st_eq {α β : Type} {c : Prop} [Decidable c] {a b : Option (α × β)}
    {s1 : α × β} {x : α} (ha : ∀ s, a = some s → s.1 = x) (hb : ∀ s, b = some s → s.1 = x)
    (h : (if c then a else b) = some s1) : s1.1 = x := by
  split_ifs at h with hc <;> [exact ha s1 h; exact hb s1 h]

private theorem fst_ite {α β : Type} {c : Prop} [Decidable c] (a b : α × β) (x : α)
    (ha : a.1 = x) (hb : b.1 = x) : (if c then a else b).1 = x := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem cEpMgmtE_st_eq {KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0 : Type} {S₂ : Sig}
    {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0)} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0) T}
    {I₂ : Iface S₂ T} {auxT : Ty S₂}
    {M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0) S₂ O₁ O₂ I₁ I₂ auxT}
    {vpT : Ty (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0)}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γ0 CCoins T0 I0 KR RSt K0 SS RS M0 E0))}
    {Δcka qep : ℕ} {sE : Expr O₁ Γ (cGsTy vpT)} {pE badE : Expr O₁ Γ .bool}
    {ρ : Env (mapCtx M.fSort auxT Γ)} {s1 : (mapTy M.fSort (cGsTy vpT)).denote}
    (h : (compilePureAuxExpr M (cEpMgmtE Δcka qep sE pE badE)).eval ρ = some s1) :
    s1.1 = ((compilePureAuxExpr M sE).eval ρ).1 := by
  dsimp only [cEpMgmtE, CryptoGames.SM.Engine.cGsMk, cGsSt,
    ReductionDsl.Expr.v0, compilePureAuxExpr, Expr.eval, mapVarAux] at h
  refine ite_some_st_eq (fun s1 h => ?_) (fun s1 h => ?_) h <;>
    refine ite_some_st_eq (fun _ h => by cases h) (fun s1 h => ?_) h <;>
    (injection h with hs; subst hs; rw [env_cons_get_zero])
  exact fst_ite _ _ _
    ((cLeakE_eval_fst M _ _ _).trans (by dsimp only [ReductionDsl.Expr.v0, compilePureAuxExpr, Expr.eval, mapVarAux]; rw [env_cons_get_zero]))
    (by rw [env_cons_get_zero])

private def unliftVrEntry {ℓ : ℕ} {Pt : Type}
    (x : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) : Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
  match x with | some (.inl rs) => some rs | _ => none

private theorem unliftFoldr_entry_le {ℓ : ℕ} {Pt : Type}
    (vr : ℕ → Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) (e : ℕ) :
    ∀ xs : List ℕ,
      (match xs.foldr (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
          Function.update acc t (unliftVrEntry (ℓ := ℓ) (Pt := Pt) (vr t))) (fun _ => none) e with
      | none => 0 | some rs => rs.2.2.length) ≤
        (match vr e with | some (.inl rs) => rs.2.2.length | _ => 0)
  | [] => Nat.zero_le _
  | t :: xs => by
      dsimp only [List.foldr_cons]
      by_cases hte : e = t
      · subst hte; rw [Function.update_self]
        cases vr e with | none => exact Nat.zero_le _ | some s => cases s <;> exact le_rfl
      · rw [Function.update_of_ne hte]; exact unliftFoldr_entry_le vr e xs

private theorem list_map_sum_le {α : Type} (f g : α → ℕ) (h : ∀ x, f x ≤ g x) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map g).sum
  | [] => le_rfl
  | x :: xs => Nat.add_le_add (h x) (list_map_sum_le f g h xs)

private def mbVrSkipSum {ℓ : ℕ} {Pt : Type}
    (vr : ℕ → Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) (tc : ℕ) : ℕ :=
  ((List.range (tc + 1)).map fun e => match vr e with | some (.inl rs) => rs.2.2.length | _ => 0).sum

private theorem unliftFoldr_vrCostSum_le {ℓ : ℕ} {Pt : Type}
    (vr : ℕ → Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) (tc : ℕ) (xs : List ℕ) :
    vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc
      (xs.foldr (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
          Function.update acc t (unliftVrEntry (ℓ := ℓ) (Pt := Pt) (vr t))) (fun _ => none)) ≤
      mbVrSkipSum vr tc :=
  list_map_sum_le _ _ (fun e => by
    have h := unliftFoldr_entry_le vr e xs; revert h
    cases (xs.foldr (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      Function.update acc t (unliftVrEntry (ℓ := ℓ) (Pt := Pt) (vr t))) (fun _ => none) e) <;>
      cases vr e with | none => intro h; exact h | some s => cases s <;> exact id) _

private def TightSrcPost (ℓ n q : ℕ) {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (tq : (Fig8G Pt ℓ).Domain)
    (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  match tq with
  | .inl (.inl (.inl (.inl _))) =>
      (v.1.1 = .inl (.inl (.inl (.inl none)))) ∨
      (∃ ct rec0 tl, v.1.1 = .inl (.inl (.inl (.inl (some ct)))) ∧
        v.1.2.1.1.2.2.2.2.2.2.1 = rec0 :: tl ∧ rec0.2.2 = ct)
  | .inl (.inl (.inl (.inr _))) => v.1.1 = .inl (.inl (.inl (.inr none)))
  | .inl (.inl (.inr _)) =>
      (v.1.1 = .inl (.inl (.inr none))) ∨
      (∃ rr, v.1.1 = .inl (.inl (.inr (some rr))) ∧
        ∀ ep idx m, rr = .inr (ep, idx, some m) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
  | .inl (.inr _) =>
      (v.1.1 = .inl (.inr none)) ∨
      (∃ rr, v.1.1 = .inl (.inr (some rr)) ∧
        ∀ ep idx m, rr = .inr (ep, idx, some m) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
  | .inr _ =>
      (v.1.1 = .inr none) ∨
      (∃ stOut, v.1.1 = .inr (some stOut) ∧ stOut.2.2.2.2.2.2 ≤ q ∧
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          stOut.2.2.2.2.2.2 stOut.2.2.2.1 ≤ q * maxForwardJumps)

private theorem encode_ct_bounds {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n) :
    (BitCodec.encode (c.1, lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c.2))).length ≤ sessQueryMaxF8 ℓ n ∧
    (BitCodec.encode c.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n := by
  rw [lctOfV_lctV]; refine ⟨hcLen, ?_⟩
  rcases c with ⟨hdr, idx, ⟨ser, tag⟩, salt⟩
  simp only [encode_prod_length] at hcLen; dsimp only at hcLen ⊢; omega

private theorem encode_dl_ij_ct_bounds {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (isIj : Bool) (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hfit : Computational.Proofs.WordRAM.Session.LinkSlices.fig8QueryFit ℓ n
      (if isIj then (.inl (.inr (p, c)) : (Fig8G Pt ℓ).Domain) else .inl (.inl (.inr (p, c))))) :
    (BitCodec.encode (c.1, lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c.2))).length ≤ sessQueryMaxF8 ℓ n ∧
    (BitCodec.encode c.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n := by
  cases isIj <;> (
    simp only [↓reduceIte, Bool.false_eq_true] at hfit
    dsimp only [Computational.Proofs.WordRAM.Session.LinkSlices.fig8QueryFit] at hfit
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons] at hfit
    rw [encode_prod_length] at hfit
    exact encode_ct_bounds c (by dsimp only at hfit; omega))

private theorem encode_tr_msg_bound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (p : Party) (pub : LibsignalMsgPublicPart) (pl : Plain ℓ) (rOpt : Option (BitVec 256))
    (hfit : (BitCodec.encode (Sum.inl (.inl (.inl (.inl (p, (pub, pl), rOpt)))) : (Fig8G Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ) :
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub), pl)).length ≤ sessSendMaxF8 ℓ := by
  rw [lpubOfV_lpubV]
  simp only [encode_sum_inl, List.length_cons, encode_prod_length] at hfit ⊢; omega

private def pGetVal {α : Type} (pr : α × α) (b : Bool) : α := if b then pr.2 else pr.1

private theorem pGetVal_mem_pair {α : Type} (pr : α × α) (b : Bool) :
    pGetVal pr b = pr.1 ∨ pGetVal pr b = pr.2 := by cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

section ArmHelpers
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}
  {gMain la par : Bool} {qep' qR B0 : ℕ} {tL : Option ℕ}

private theorem compTagsIn_startSend {Γ : List (Ty (FsMultiSig' ℓ Pt))} (L Δcka qep : ℕ)
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthHsRawTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins))) :
    compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False)
      (fsMultiBucketAuthStartSendC L Δcka qep gMain tL par hE ctxE pE tE γE σE rE) := by
  dsimp only [fsMultiBucketAuthStartSendC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.rootFSMultiBucketAuthC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.lookupMultiBucketFC, compTagsIn]
  repeat' constructor

private theorem compTagsIn_vRecvStep1C {Γ : List (Ty (FsMultiSig' ℓ Pt))} (L B Δcka qep : ℕ)
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthHsRawTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthVpRawTy ℓ Pt))
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthHdrCtRawTy ℓ Pt)) :
    compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False)
      (vRecvStep1C (hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) hE ctxE pE sE cE) := by
  dsimp only [vRecvStep1C, hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.lookupMultiBucketFC, compTagsIn]
  repeat' constructor

private theorem compTagsIn_commitEC {Γ : List (Ty (FsMultiSig' ℓ Pt))} (L B Δcka qep : ℕ)
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthEsRawTy ℓ Pt))
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthVpRawTy ℓ Pt))
    (posE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ CryptoGames.SM.posTy) :
    compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False)
      (commitEC (hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) L esE sE pE oldE newE posE) := by
  dsimp only [commitEC, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, compTagsIn]; repeat' constructor

private theorem eval_unliftMultiBucketVRE [Zero Pt] {Γ : List (Ty (FsMultiSig' ℓ Pt))} (L : ℕ)
    (vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)) :
    (compilePureAuxExpr (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) (unliftMultiBucketVRE L vRE rngE)).eval ρ =
      (((compilePureAuxExpr (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) rngE).eval ρ).take L).foldr
        (fun t (acc : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
          Function.update acc t (unliftVrEntry (ℓ := ℓ) (Pt := Pt) ((compilePureAuxExpr (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) vRE).eval ρ t)))
        (fun _ => none) := by
  dsimp only [unliftMultiBucketVRE, unliftMultiBucketEntryE, compilePureAuxExpr, Expr.eval,
    ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, mapVarAux, unliftVrEntry]
  simp only [env_cons_get_zero, env_cons_get_succ]
  refine congrFun (congrArg₂ List.foldr (funext fun t => funext fun acc => ?_) rfl) _
  funext j; by_cases hj : j = t
  · subst hj; simp only [ite_true, Function.update_self]
    cases ((compilePureAuxExpr (fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) vRE).eval ρ) j with | none => rfl | some sv => cases sv <;> rfl
  · simp [hj]
end ArmHelpers

private theorem compTagsIn_initProg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {gMain la par : Bool} {tL : Option ℕ} (L B Δcka qep maxSkip : ℕ) :
    compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False)
      (redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par :
        FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B).init := by
  dsimp only [redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.rootFSMultiBucketAuthC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.lookupMultiBucketFC, compTagsIn]
  repeat' constructor

private theorem compTagsIn_finishProg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {gMain la par : Bool} {tL : Option ℕ} (L B Δcka qep maxSkip : ℕ) :
    compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False)
      (redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par :
        FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B).finish := by
  dsimp only [redFSAuthMultiBucketProg, compTagsIn]; repeat' constructor

section ArmBody
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ}
  {Δ : List (Ty (atomicSig ℓ Pt))}

include w n q C K Dh encPt encT decT idOf lam hw0 stage la sIdx qep' qR B0

local notation "FsAOO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "FsAM" => fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
local notation "FsAOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsACtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "SSGQ" =>
  SubstSrcGQ (hw0 := hw0) (n := n) (q := q) (K := K) (decT := decT) stage la sIdx qep' qR B0

private theorem vSendStep1C_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {sE : Expr FsAOO Γ (FsAuthVpRawTy ℓ Pt)} {rE : Expr FsAOO Γ (.opt (.base .ccoins))}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (hp : noOpExpr pE = true)
    (hs : noOpExpr sE = true) (hrE : noOpExpr rE = true) {P : Env Δ → Prop}
    (hTcur : ∀ ρ, P ρ → ((compilePureAuxExpr FsAM sE).eval (evalEnvMap envMap ρ)).2.2.2.2.2.2 + 1 ≤ q) :
    SSGQ envMap rExpr P
      (vSendStep1C (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE rE)
      (fun _ y => ∀ s1, y.1.1 = some s1 → s1.2.2.2.2.2.2 < 2 ^ 60) := by
  have h60 : q < 2 ^ 60 := lt_trans (by omega : q < 2 ^ 32) (by decide : 2 ^ 32 < 2 ^ 60)
  dsimp only [vSendStep1C, hooksFSMultiBucketAuthC]
  refine SubstSrcGQ.bind_qa (fun _ v => v.1.2.2.2.1.2.2.2.2.2.2 + 1 ≤ q)
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, hp, hs, hrE]) hr hTcur) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 => SubstSrcGQ.ite_noOp henv1 rfl ?_ ?_
  · exact SubstSrcGQ.bind (SubstSrcGQ.noQuery_true (compTagsIn_startSend (q + 1) 1 qep' _ _ _ _ _ _ _) fun _ _ _ => trivial)
      (SubstSrcGQ.with_liftEnvFst henv1 fun henv2 =>
        SubstSrcGQ.caseOpt_noOp henv2 rfl (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ _ hs1 => by cases hs1)
          (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 => SubstSrcGQ.ret_noOp henv3 rfl rfl fun ρ₃ hp₃ s1 hs1 => by
            rcases ρ₃ with _ | ⟨⟨_, _, _, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨tup5, _⟩, _⟩⟩⟩
            dsimp only [vpMk, vpTcurNat, vpTcur] at hs1; eval_hyp hs1
            injection hs1 with hs1'; subst hs1'; exact lt_of_le_of_lt hp₃.1.1.1.2 h60))
  · exact SubstSrcGQ.ret_noOp henv1 rfl rfl fun ρ₁ hp₁ s1 hs1 => by
      rcases ρ₁ with _ | ⟨⟨tup5, _⟩, _⟩; eval_hyp hs1
      injection hs1 with hs1'; subst hs1'; exact (Nat.lt_of_succ_le hp₁.1.2).trans h60

private theorem fsSendC_tr_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {tE : Expr FsAOO Γ .nat} {ssvE : Expr FsAOO Γ (.sum (.base .ss) .nat)}
    {hdrE : Expr FsAOO Γ (FsAuthHdrRawTy ℓ Pt)} {mE : Expr FsAOO Γ (.base .msg)}
    {pairE : Expr FsAOO Γ (.opt (.prod (.base .msg) (.base .msg)))}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (hp : noOpExpr pE = true)
    (_ht : noOpExpr tE = true) (hssv : noOpExpr ssvE = true) (hhdr : noOpExpr hdrE = true)
    (hm : noOpExpr mE = true) (hpair : noOpExpr pairE = true) {P : Env Δ → Prop}
    (hArgs : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      ((compilePureAuxExpr FsAM hdrE).eval ρ₀).1 < 2 ^ 60 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) ((compilePureAuxExpr FsAM mE).eval ρ₀).1,
        ((compilePureAuxExpr FsAM mE).eval ρ₀).2)).length ≤ sessSendMaxF8 ℓ ∧
      (compilePureAuxExpr FsAM pairE).eval ρ₀ = none) :
    SSGQ envMap rExpr P (fsMultiBucketAuthFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE) (fun _ _ => True) := by
  dsimp only [fsMultiBucketAuthFsSendC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.2.2.1.1 < 2 ^ 60 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2.2.2.1.1,
        (v.1.2.2.2.2.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ ∧ v.1.2.2.2.2.2.2 = none)
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, hp, hssv, hhdr, hm, hpair]) hr hArgs) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.caseSum_noOp henv1 rfl (SubstSrcGQ.noQuery_true trivial fun _ _ _ => trivial)
      (SubstSrcGQ.with_liftEnv1 henv1 fun henv2 =>
        SubstSrcGQ.bind (Qa := fun _ _ => True)
          (SubstSrcGQ.csCr_true ⟨⟨Or.inl rfl, trivial, trivial⟩, trivial⟩ fun _ _ _ => trivial)
          (SubstSrcGQ.with_liftEnvFst henv2 fun henv3 =>
            SubstSrcGQ.ite_noOp henv3 rfl (SubstSrcGQ.noQuery_true trivial fun _ _ _ => trivial)
              (SubstSrcGQ.bind (Qa := fun _ _ => True)
                (SubstSrcGQ.caseOpt_noOp henv3 rfl ?_ ?_)
                (SubstSrcGQ.noQuery_true ⟨trivial, trivial⟩ fun _ _ _ => trivial))))
  · exact SubstSrcGQ.query_noOp .tr henv3 rfl rfl
      (QPre := fun x _ => x.2.1.1 < 2 ^ 60 ∧
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ)
      (QPost := fun _ _ _ => True)
      (fun ρ₃ hp₃ => by rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; eval_goal; exact ⟨hp₃.1.1.1.1.2.1, hp₃.1.1.1.1.2.2.1⟩)
      (gsuppQDom_router_tr hPt stage la sIdx qR) (fun _ _ _ _ => trivial)
  · exact SubstSrcGQ.of_false (fun ρ₄ hp₄ => by
      rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup7, _⟩, _⟩⟩⟩⟩
      have hSome := hp₄.2; have hNone := hp₄.1.1.1.1.2.2.2
      eval_hyp hSome; eval_hyp hNone; rw [hNone] at hSome; cases hSome) _

private theorem vSendC_tr_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {sE : Expr FsAOO Γ (FsAuthVpRawTy ℓ Pt)}
    {mE : Expr FsAOO Γ (.base .msg)} {rE : Expr FsAOO Γ (.opt (.base .ccoins))}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (hp : noOpExpr pE = true)
    (hs : noOpExpr sE = true) (hm : noOpExpr mE = true) (hrE : noOpExpr rE = true) {P : Env Δ → Prop}
    (hPre : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      ((compilePureAuxExpr FsAM sE).eval ρ₀).2.2.2.2.2.2 + 1 ≤ q ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) ((compilePureAuxExpr FsAM mE).eval ρ₀).1,
        ((compilePureAuxExpr FsAM mE).eval ρ₀).2)).length ≤ sessSendMaxF8 ℓ) :
    SSGQ envMap rExpr P
      (vSendC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE mE .none rE)
      (fun _ _ => True) := by
  dsimp only [vSendC, hooksFSMultiBucketAuthC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.2.1.2.2.2.2.2.2 + 1 ≤ q ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2.2.1.1,
        (v.1.2.2.2.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ ∧ v.1.2.2.2.2.2.1 = none)
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, hp, hs, hm, hrE]) hr
      fun ρ hp0 => ⟨(hPre ρ hp0).1, (hPre ρ hp0).2, rfl⟩) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.bind (vSendStep1C_substSrcGQ hq32 henv1 rfl rfl rfl rfl rfl rfl fun ρ₁ hp₁ => by
      rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; eval_goal; exact hp₁.2.1)
      (SubstSrcGQ.with_liftEnvFst henv1 fun henv2 =>
        SubstSrcGQ.caseOpt_noOp henv2 rfl (SubstSrcGQ.noQuery_true trivial fun _ _ _ => trivial)
          (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 =>
            SubstSrcGQ.caseOpt_noOp henv3 rfl (SubstSrcGQ.noQuery_true trivial fun _ _ _ => trivial)
              (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 =>
                SubstSrcGQ.bind (fsSendC_tr_substSrcGQ hPt henv4 rfl rfl rfl rfl rfl rfl rfl rfl rfl fun ρ₄ hp₄ => by
                  rcases ρ₄ with _ | ⟨_, _ | ⟨s1, _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
                  have hs1Eq := hp₄.1.2; dsimp only [vpTcurNat, vpTcur] at hs1Eq ⊢; eval_hyp hs1Eq; eval_goal
                  exact ⟨hp₄.1.1.2 s1 (by repeat (first | rw [envTl_cons] | rw [envHd_cons]); exact hs1Eq),
                    hp₄.1.1.1.2.2.1, hp₄.1.1.1.2.2.2⟩)
                  (SubstSrcGQ.noQuery_true ⟨trivial, trivial⟩ fun _ _ _ => trivial))))

private theorem fsRecvC_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {tE : Expr FsAOO Γ .nat} {rsvE : Expr FsAOO Γ (.sum (.base .rs) .nat)}
    {hdrE : Expr FsAOO Γ (FsAuthHdrRawTy ℓ Pt)} {eE : Expr FsAOO Γ (.base .ct)} {recE : Expr FsAOO Γ (.opt (FsAuthRecRawTy ℓ Pt))}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (ht : noOpExpr tE = true)
    (hrsv : noOpExpr rsvE = true) (hhdr : noOpExpr hdrE = true) (he : noOpExpr eE = true) (hrec : noOpExpr recE = true)
    {P : Env Δ → Prop}
    (hArgs : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      let hdr0 : FsHdr Pt := (compilePureAuxExpr FsAM hdrE).eval ρ₀
      let e0 : (lctT (ℓ := ℓ) (Pt := Pt)).denote := (compilePureAuxExpr FsAM eE).eval ρ₀
      hdr0.1 < 2 ^ 60 ∧ e0.1 < 2 ^ 60 ∧
      (BitCodec.encode (hdr0, lctOfV (ℓ := ℓ) (Pt := Pt) e0)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode e0.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r, (compilePureAuxExpr FsAM recE).eval ρ₀ = some r →
        9 * r.2.1.1.2.1.length + 9 * optBytesLen r.2.1.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)) :
    SSGQ envMap rExpr P
      (fsMultiBucketAuthFsRecvC (q + 1) B0 la 1 hE ctxE pE tE rsvE hdrE eE recE)
      (fun _ y => ∀ v' idx m, y.1.1 = some (some (v', idx, m)) →
        9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  dsimp only [fsMultiBucketAuthFsRecvC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.2.2.1.1 < 2 ^ 60 ∧ v.1.2.2.2.2.2.1.1 < 2 ^ 60 ∧
      (BitCodec.encode ((v.1.2.2.2.2.1 : FsHdr Pt), lctOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2.2.2.1)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode (v.1.2.2.2.2.2.1.2.1.1 : Bytes)).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r, v.1.2.2.2.2.2.2 = some r →
        9 * r.2.1.1.2.1.length + 9 * optBytesLen r.2.1.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25))
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, ht, hrsv, hhdr, he, hrec]) hr hArgs) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 => SubstSrcGQ.caseSum_noOp henv1 rfl ?_ ?_
  · refine SubstSrcGQ.with_liftEnv1 henv1 fun henv2 =>
      SubstSrcGQ.caseOpt_any
        (Qa := fun _ opt => ∀ rs' idx m, opt = some (rs', (idx, m)) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
        (fun ρ₂ hp₂ => ?_)
        (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ _ _ _ h => by cases h)
        (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 => SubstSrcGQ.ret_noOp henv3 rfl rfl fun ρ₃ hp₃ v' idx m hy => by
          rcases ρ₃ with _ | ⟨⟨rs', idx0, m0⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
          eval_hyp hy; simp only [Option.some.injEq, Prod.mk.injEq] at hy
          rcases hy with ⟨_, rfl, rfl⟩; exact hp₃.2 rs' idx0 m0 rfl)
    refine ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt)
        (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ₂,
      fun opt hopt rs' idx ⟨pub, pl⟩ hsome => ?_⟩
    have hsum := gsupp_subst_ckaOpMacro_fsReceive_sum_le
      (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      (Ans := fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0) qep' qR B0 B0
      (Γ := Ty.base CryptoGames.CKA.CKASort.rs ::
        .prod (FsAuthHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt)
          (.prod .nat (.prod (.sum (.base CryptoGames.CKA.CKASort.rs) .nat)
            (.prod (FsAuthHdrRawTy ℓ Pt) (.prod (.base CryptoGames.CKA.CKASort.ct) (.opt (FsAuthRecRawTy ℓ Pt))))))) :: Γ)
      (liftEnv1 (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap)) henv2
      (.pair ReductionDsl.Expr.v0 (.pair (.fst (.snd (.snd (.snd (.snd ReductionDsl.Expr.v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd ReductionDsl.Expr.v1)))))))) rfl ρ₂ hopt hsome
    rcases ρ₂ with _ | ⟨_, _ | ⟨⟨tup7, _⟩, _⟩⟩
    have hser : (BitCodec.encode tup7.2.2.2.2.2.1.2.1.1).length ≤ sessQueryMaxF8 ℓ n := hp₂.1.2.2.2.2.1
    eval_hyp hsum; dsimp only at hsum ⊢; rw [bv8List_encode_length] at hser; dsimp only [sessQueryMaxF8] at hser
    have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl; have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl; omega
  · refine SubstSrcGQ.with_liftEnv1 henv1 fun henv2 =>
      SubstSrcGQ.bind (Qa := fun _ _ => True)
        (SubstSrcGQ.caseOpt_any (Qa := fun _ _ => True)
          (fun ρ₂ _ => ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt)
            (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ₂,
            fun _ _ => trivial⟩)
          (SubstSrcGQ.csCr_true ⟨⟨Or.inl rfl, trivial, trivial⟩, trivial⟩ fun _ _ _ => trivial)
          (SubstSrcGQ.noQuery_true trivial fun _ _ _ => trivial))
        (SubstSrcGQ.with_liftEnvFst henv2 fun henv3 =>
          SubstSrcGQ.ite_noOp henv3 rfl (SubstSrcGQ.ret_noOp henv3 rfl rfl fun _ _ _ _ _ h => by cases h)
            (SubstSrcGQ.bind
              (Qa := fun _ z => ∀ idx m, z.1 = some (.inr (idx, some m)) →
                9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
              (SubstSrcGQ.caseOpt_any (Qa := fun _ _ => True)
                (fun ρ₃ _ => ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt)
                  (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ₃,
                  fun _ _ => trivial⟩)
                (SubstSrcGQ.query_noOp .ij henv3 rfl rfl
                  (QPre := fun x _ => x.2.1.1 < 2 ^ 60 ∧ x.2.2.1 < 2 ^ 60 ∧
                    (BitCodec.encode (x.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
                    (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
                  (QPost := fun _ _ y => ∀ idx m, y.1 = some (.inr (idx, some m)) →
                    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
                  (fun ρ₃ hp₃ => by rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; eval_goal; exact ⟨hp₃.1.1.1.1.2.1, hp₃.1.1.1.1.2.2.1, hp₃.1.1.1.1.2.2.2.1, hp₃.1.1.1.1.2.2.2.2.1⟩)
                  (gsuppQDom_router_recv stage la true sIdx qR) (fun _ _ _ h => h))
                (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 => SubstSrcGQ.query_noOp .dl henv4 rfl rfl
                  (QPre := fun x _ => x.2.1.1 < 2 ^ 60 ∧ x.2.2.1 < 2 ^ 60 ∧
                    (BitCodec.encode (x.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
                    (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n)
                  (QPost := fun _ _ y => ∀ idx m, y.1 = some (.inr (idx, some m)) →
                    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
                  (fun ρ₄ hp₄ => by rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; eval_goal; exact ⟨hp₄.1.1.1.1.2.1, hp₄.1.1.1.1.2.2.1, hp₄.1.1.1.1.2.2.2.1, hp₄.1.1.1.1.2.2.2.2.1⟩)
                  (gsuppQDom_router_recv stage la false sIdx qR) (fun _ _ _ h => h)))
              (SubstSrcGQ.with_liftEnvFst henv3 fun henv4 =>
                SubstSrcGQ.caseOpt_noOp henv4 rfl (SubstSrcGQ.ret_noOp henv4 rfl rfl fun _ _ _ _ _ h => by cases h)
                  (SubstSrcGQ.with_liftEnv1 henv4 fun henv5 =>
                    SubstSrcGQ.caseSum_noOp henv5 rfl
                      (SubstSrcGQ.with_liftEnv1 henv5 fun henv6 => SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ _ _ _ h => by cases h)
                      (SubstSrcGQ.with_liftEnv1 henv5 fun henv6 =>
                        SubstSrcGQ.ite_any (SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ _ _ _ h => by cases h)
                          (SubstSrcGQ.ret_pair_fst_noOp henv6 rfl rfl fun ρ₆ _ hp₆ hy11 _ v' idx m hy => by
                            rcases ρ₆ with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨resOpt, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup7, _⟩, _⟩⟩⟩⟩⟩⟩
                            have hResOpt := hp₆.1.2; have hResSum := hp₆.2
                            rw [hy11] at hy; dsimp only [cRecMsg] at hResOpt hResSum hy
                            eval_hyp hResOpt; eval_hyp hResSum; eval_hyp hy
                            cases hmo : mo' with
                            | none =>
                                rw [hmo] at hy; dsimp only [Expr.eval] at hy
                                cases hrec0 : tup7.2.2.2.2.2.2 with
                                | none => rw [hrec0] at hy; cases hy
                                | some r =>
                                    rw [hrec0] at hy; dsimp only [Expr.eval] at hy
                                    rcases Option.some.inj (Option.some.inj hy) with ⟨_, _, rfl⟩
                                    exact hp₆.1.1.1.1.1.1.2.2.2.2.2 r hrec0
                            | some msg =>
                                rw [hmo] at hy; dsimp only [Expr.eval] at hy
                                simp only [Option.some.injEq, Prod.mk.injEq] at hy
                                rcases hy with ⟨_, rfl, rfl⟩
                                exact hp₆.1.1.2 msgIdx msg (by
                                  repeat (first | rw [envTl_cons] | rw [envHd_cons])
                                  dsimp only [Expr.eval]; rw [hResOpt, hResSum, hmo])))))))

private theorem vRecvC_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {sE : Expr FsAOO Γ (FsAuthVpRawTy ℓ Pt)}
    {cE : Expr FsAOO Γ (FsAuthHdrCtRawTy ℓ Pt)} {recE : Expr FsAOO Γ (.opt (FsAuthRecRawTy ℓ Pt))}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (hp : noOpExpr pE = true)
    (hs : noOpExpr sE = true) (hc : noOpExpr cE = true) (hrec : noOpExpr recE = true) {P : Env Δ → Prop}
    (hArgs : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      let c0 : FsHdr Pt × (lctT (ℓ := ℓ) (Pt := Pt)).denote := (compilePureAuxExpr FsAM cE).eval ρ₀
      c0.1.1 < 2 ^ 60 ∧ c0.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (c0.1, lctOfV (ℓ := ℓ) (Pt := Pt) c0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode c0.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r, (compilePureAuxExpr FsAM recE).eval ρ₀ = some r →
        9 * r.2.1.1.2.1.length + 9 * optBytesLen r.2.1.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)) :
    SSGQ envMap rExpr P
      (vRecvC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE cE recE)
      (fun _ y => ∀ s2 t0 idx mOut, y.1.1 = some (some (s2, t0, idx, mOut)) →
        9 * mOut.1.2.1.length + 9 * optBytesLen mOut.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  dsimp only [vRecvC, hooksFSMultiBucketAuthC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.2.2.1.1.1 < 2 ^ 60 ∧ v.1.2.2.2.2.1.2.1 < 2 ^ 60 ∧
      (BitCodec.encode ((v.1.2.2.2.2.1.1 : FsHdr Pt), lctOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2.2.1.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode (v.1.2.2.2.2.1.2.2.1.1 : Bytes)).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r, v.1.2.2.2.2.2 = some r →
        9 * r.2.1.1.2.1.length + 9 * optBytesLen r.2.1.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25))
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, hp, hs, hc, hrec]) hr hArgs) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.ite_noOp henv1 rfl (SubstSrcGQ.ret_noOp henv1 rfl rfl fun _ _ _ _ _ _ h => by cases h)
      (SubstSrcGQ.bind (SubstSrcGQ.noQuery_true (compTagsIn_vRecvStep1C (q + 1) B0 1 qep' _ _ _ _ _) fun _ _ _ => trivial)
        (SubstSrcGQ.with_liftEnvFst henv1 fun henv2 =>
          SubstSrcGQ.caseOpt_noOp henv2 rfl (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ _ _ _ _ h => by cases h)
            (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 =>
              SubstSrcGQ.caseOpt_noOp henv3 rfl (SubstSrcGQ.ret_noOp henv3 rfl rfl fun _ _ _ _ _ _ h => by cases h)
                (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 =>
                  SubstSrcGQ.caseOpt_noOp henv4 rfl (SubstSrcGQ.ret_noOp henv4 rfl rfl fun _ _ _ _ _ _ h => by cases h)
                    (SubstSrcGQ.with_liftEnv1 henv4 fun henv5 =>
                      SubstSrcGQ.bind (fsRecvC_substSrcGQ henv5 rfl rfl rfl rfl rfl rfl rfl rfl fun ρ₅ hp₅ => by
                          rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; eval_goal; exact hp₅.1.1.1.1.1.2)
                        (SubstSrcGQ.with_liftEnvFst henv5 fun henv6 =>
                          SubstSrcGQ.caseOpt_noOp henv6 rfl (SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ _ _ _ _ h => by cases h)
                            (SubstSrcGQ.with_liftEnv1 henv6 fun henv7 =>
                              SubstSrcGQ.caseOpt_noOp henv7 rfl (SubstSrcGQ.ret_noOp henv7 rfl rfl fun _ _ _ _ _ _ h => by cases h)
                                (SubstSrcGQ.with_liftEnv1 henv7 fun henv8 =>
                                  SubstSrcGQ.ret_noOp henv8 rfl rfl fun ρ₈ hp₈ s2 t0 idx mOut hy => by
                                    rcases ρ₈ with _ | ⟨⟨v', idx0, m0⟩, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
                                    have hRes := hp₈.1.2; have hInner := hp₈.2
                                    dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat] at hRes hInner hy
                                    eval_hyp hRes; eval_hyp hInner; eval_hyp hy
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hy
                                    rcases hy with ⟨_, _, rfl, rfl⟩
                                    exact hp₈.1.1.2 v' idx0 m0 (by
                                      repeat (first | rw [envTl_cons] | rw [envHd_cons])
                                      dsimp only [Expr.eval]; rw [hRes, hInner])))))))))

private theorem deliverEC_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {esE : Expr FsAOO Γ (FsAuthEsRawTy ℓ Pt)} {argE : Expr FsAOO Γ (.prod .bool (FsAuthHdrCtRawTy ℓ Pt))}
    (hes : noOpExpr esE = true) (harg : noOpExpr argE = true) {P : Env Δ → Prop}
    (hArgs : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      let es0 := (compilePureAuxExpr FsAM esE).eval ρ₀
      let c0 : FsHdr Pt × (lctT (ℓ := ℓ) (Pt := Pt)).denote := ((compilePureAuxExpr FsAM argE).eval ρ₀).2
      c0.1.1 < 2 ^ 60 ∧ c0.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (c0.1, lctOfV (ℓ := ℓ) (Pt := Pt) c0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode c0.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r ∈ es0.1.2.2.2.2.2.2.1,
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, (r.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ)) :
    SSGQ envMap rExpr P
      (deliverEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1)
        maxForwardJumps (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ y => ∀ ep idx m, y.1.1 = some (.inr (ep, idx, some m)) →
        9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  dsimp only [deliverEC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.1.1 < 2 ^ 60 ∧ v.1.2.2.2.1 < 2 ^ 60 ∧
      (BitCodec.encode ((v.1.2.2.1 : FsHdr Pt), lctOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode (v.1.2.2.2.2.1.1 : Bytes)).length ≤ sessQueryMaxF8 ℓ n ∧
      (∀ r ∈ v.1.1.1.2.2.2.2.2.2.1,
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, (r.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ))
    (SubstSrcGQ.ret_noOp henv (Bool.and_eq_true_iff.2 ⟨hes, harg⟩) hr hArgs) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.ite_noOp henv1 rfl (SubstSrcGQ.ret_noOp henv1 rfl rfl fun _ _ _ _ _ h => by cases h)
      (SubstSrcGQ.caseOpt_any (a := FsAuthRecRawTy ℓ Pt)
        (Qa := fun _ opt => ∀ r1, opt = some r1 →
          9 * r1.2.1.1.2.1.length + 9 * optBytesLen r1.2.1.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
        (fun ρ₁ hp₁ => ?_) (SubstSrcGQ.ret_noOp henv1 rfl rfl fun _ _ _ _ _ h => by cases h) ?_)
  · refine ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt)
        (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ₁,
      fun opt hopt r1 hr1 => ?_⟩
    let envMap1 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthEsRawTy ℓ Pt) (.prod .bool (FsAuthHdrCtRawTy ℓ Pt))))
      (rStTy := routerStTy ℓ Pt) envMap
    let tupSrcE : Expr FsAOO (.prod (FsAuthEsRawTy ℓ Pt) (.prod .bool (FsAuthHdrCtRawTy ℓ Pt)) :: Γ)
        (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (FsAuthHdrCtRawTy ℓ Pt))) :=
      .pair (esG (.fst (.var .zero))) (.pair (otherE (.fst (.snd (.var .zero)))) (.snd (.snd (.var .zero))))
    let trSrcE : Expr FsAOO (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (FsAuthHdrCtRawTy ℓ Pt)) ::
        .prod (FsAuthEsRawTy ℓ Pt) (.prod .bool (FsAuthHdrCtRawTy ℓ Pt)) :: Γ) (.list (FsAuthRecRawTy ℓ Pt)) :=
      cGsTrans (.fst (.var .zero))
    have hnoTup := noOpExpr_substExpr envMap1 (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (henv1 v)) _ (noOpExpr_compilePureAuxExpr FsAM tupSrcE rfl)
    have hnoTr := noOpExpr_substExpr (liftEnv1 envMap1) (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (isWireOnly_liftEnv1 henv1 v)) _ (noOpExpr_compilePureAuxExpr FsAM trSrcE rfl)
    have hmem := mem_of_gsupp_liftReE_let_findB (q + 1)
      (substExpr envMap1 (compilePureAuxExpr FsAM tupSrcE))
      (substExpr (liftEnv1 envMap1) (compilePureAuxExpr FsAM trSrcE)) _
      (liftQFree_of_noOpExpr _ hnoTup) (liftQFree_of_noOpExpr _ hnoTr) ρ₁ hopt hr1
    rcases ρ₁ with _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩
    rw [substExpr_eval, substExpr_eval] at hmem; dsimp only [tupSrcE, trSrcE, cGsTrans, esG, otherE] at hmem; eval_hyp hmem
    exact msg40_of_encode_msg_le (n := n) ((hp₁.1.2.2.2.2.2 r1 hmem).trans (by
      dsimp only [sessSendMaxF8]; have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl; have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl; omega))
  · refine SubstSrcGQ.with_liftEnv1 henv1 fun henv2 =>
      SubstSrcGQ.bind (vRecvC_substSrcGQ henv2 rfl rfl rfl rfl rfl rfl rfl fun ρ₂ hp₂ => by
          rcases ρ₂ with _ | ⟨r1, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩; eval_goal
          exact ⟨hp₂.1.1.2.1, hp₂.1.1.2.2.1, hp₂.1.1.2.2.2.1, hp₂.1.1.2.2.2.2.1,
            fun r hr => Option.some.inj hr ▸ hp₂.2 r1 rfl⟩)
        (SubstSrcGQ.with_liftEnvFst henv2 fun henv3 =>
          SubstSrcGQ.caseOpt_noOp henv3 rfl (SubstSrcGQ.ret_noOp henv3 rfl rfl fun _ _ _ _ _ h => by cases h)
            (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 =>
              SubstSrcGQ.caseOpt_noOp henv4 rfl (SubstSrcGQ.ret_noOp henv4 rfl rfl fun _ _ _ _ _ h => by cases h)
                (SubstSrcGQ.with_liftEnv1 henv4 fun henv5 =>
                  SubstSrcGQ.bind (SubstSrcGQ.noQuery_true (compTagsIn_commitEC (q + 1) B0 1 qep' _ _ _ _ _ _) fun _ _ _ => trivial)
                    (SubstSrcGQ.with_liftEnvFst henv5 fun henv6 =>
                      SubstSrcGQ.caseOpt_noOp henv6 rfl (SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ _ _ _ h => by cases h)
                        (SubstSrcGQ.with_liftEnv1 henv6 fun henv7 =>
                          SubstSrcGQ.ret_pair_fst_noOp henv7 rfl rfl fun ρ₇ _ hp₇ hy11 _ ep idx m hy => by
                            rcases ρ₇ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
                            have hRes := hp₇.1.1.1.2; have hInner := hp₇.1.1.2
                            rw [hy11] at hy; eval_hyp hRes; eval_hyp hInner; eval_hyp hy
                            simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hy
                            rcases hy with ⟨rfl, rfl, hmOut⟩
                            split at hmOut
                            · cases hmOut
                            · cases Option.some.inj hmOut
                              exact hp₇.1.1.1.1.2 st' t' i' m (by
                                repeat (first | rw [envTl_cons] | rw [envHd_cons])
                                dsimp only [Expr.eval]; rw [hRes, hInner]))))))

private theorem injectEC_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {esE : Expr FsAOO Γ (FsAuthEsRawTy ℓ Pt)} {argE : Expr FsAOO Γ (.prod .bool (FsAuthHdrCtRawTy ℓ Pt))}
    (hes : noOpExpr esE = true) (harg : noOpExpr argE = true) {P : Env Δ → Prop}
    (hArgs : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      let c0 : FsHdr Pt × (lctT (ℓ := ℓ) (Pt := Pt)).denote := ((compilePureAuxExpr FsAM argE).eval ρ₀).2
      c0.1.1 < 2 ^ 60 ∧ c0.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (c0.1, lctOfV (ℓ := ℓ) (Pt := Pt) c0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode c0.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n) :
    SSGQ envMap rExpr P
      (injectEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1) 3 qep'
        (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ y => ∀ ep idx m, y.1.1 = some (.inr (ep, idx, some m)) →
        9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) := by
  dsimp only [injectEC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.1.1 < 2 ^ 60 ∧ v.1.2.2.2.1 < 2 ^ 60 ∧
      (BitCodec.encode ((v.1.2.2.1 : FsHdr Pt), lctOfV (ℓ := ℓ) (Pt := Pt) v.1.2.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode (v.1.2.2.2.2.1.1 : Bytes)).length ≤ sessQueryMaxF8 ℓ n)
    (SubstSrcGQ.ret_noOp henv (Bool.and_eq_true_iff.2 ⟨hes, harg⟩) hr hArgs) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.ite_any (SubstSrcGQ.ret_noOp henv1 rfl rfl fun _ _ _ _ _ h => by cases h)
      (SubstSrcGQ.bind (vRecvC_substSrcGQ henv1 rfl rfl rfl rfl rfl rfl rfl fun ρ₁ hp₁ => by
          rcases ρ₁ with _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩; eval_goal
          exact ⟨hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1, hp₁.2.2.2.2, fun _ hr => by cases hr⟩)
        (SubstSrcGQ.with_liftEnvFst henv1 fun henv2 =>
          SubstSrcGQ.caseOpt_noOp henv2 rfl (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ _ _ _ h => by cases h)
            (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 =>
              SubstSrcGQ.caseOpt_noOp henv3 rfl (SubstSrcGQ.ret_noOp henv3 rfl rfl fun _ _ _ _ _ h => by cases h)
                (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 =>
                  SubstSrcGQ.ite_noOp henv4 rfl (SubstSrcGQ.ret_noOp henv4 rfl rfl fun _ _ _ _ _ h => by cases h)
                    (SubstSrcGQ.ite_noOp henv4 rfl
                      (SubstSrcGQ.bind (SubstSrcGQ.noQuery_true (compTagsIn_commitEC (q + 1) B0 1 qep' _ _ _ _ _ _) fun _ _ _ => trivial)
                        (SubstSrcGQ.with_liftEnvFst henv4 fun henv5 =>
                          SubstSrcGQ.caseOpt_noOp henv5 rfl (SubstSrcGQ.ret_noOp henv5 rfl rfl fun _ _ _ _ _ h => by cases h)
                            (SubstSrcGQ.with_liftEnv1 henv5 fun henv6 =>
                              SubstSrcGQ.ret_pair_fst_noOp henv6 rfl rfl fun ρ₆ _ hp₆ hy11 _ ep idx m hy => by
                                rcases ρ₆ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
                                have hRes := hp₆.1.1.1.1.1.2; have hInner := hp₆.1.1.1.1.2
                                rw [hy11] at hy; eval_hyp hRes; eval_hyp hInner; eval_hyp hy
                                simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hy
                                rcases hy with ⟨rfl, rfl, rfl⟩
                                exact hp₆.1.1.1.1.1.1.2 st' t' i' m' (by
                                  repeat (first | rw [envTl_cons] | rw [envHd_cons])
                                  dsimp only [Expr.eval]; rw [hRes, hInner]))))
                      (SubstSrcGQ.ret_pair_fst_noOp henv4 rfl rfl fun _ _ _ hy11 _ _ _ _ hy => by rw [hy11] at hy; cases hy))))))

private theorem revealC_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (FsACtx Γ) u → Expr FsAOps Δ u} {rExpr : Expr FsAOps Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true)
    {hE : Expr FsAOO Γ (FsAuthHsRawTy ℓ Pt)} {ctxE : Expr FsAOO Γ (FsAuthGsRawTy ℓ Pt)}
    {pE : Expr FsAOO Γ .bool} {vpE : Expr FsAOO Γ (FsAuthVpRawTy ℓ Pt)}
    (hh : noOpExpr hE = true) (hctx : noOpExpr ctxE = true) (hvp : noOpExpr vpE = true) {P : Env Δ → Prop}
    (hVp : ∀ ρ, P ρ →
      let vp0 := (compilePureAuxExpr FsAM vpE).eval (evalEnvMap envMap ρ)
      vp0.2.2.2.2.2.2 ≤ q ∧ mbVrSkipSum vp0.2.2.2.1 vp0.2.2.2.2.2.2 ≤ q * maxForwardJumps) :
    SSGQ envMap rExpr P (fsMultiBucketAuthRevealC (q + 1) gMain la tL hE ctxE pE vpE)
      (fun _ y => ∀ stOut, y.1.1 = some stOut →
        stOut.2.2.2.2.2.2 ≤ q ∧
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          stOut.2.2.2.2.2.2 stOut.2.2.2.1 ≤ q * maxForwardJumps) := by
  dsimp only [fsMultiBucketAuthRevealC]
  refine SubstSrcGQ.bind_qa
    (fun _ v => v.1.2.2.2.2.2.2.2.2 ≤ q ∧ mbVrSkipSum v.1.2.2.2.2.2.1 v.1.2.2.2.2.2.2.2.2 ≤ q * maxForwardJumps)
    (SubstSrcGQ.ret_noOp henv (by simp [noOpExpr, hh, hctx, hvp]) hr hVp) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 =>
    SubstSrcGQ.ite_noOp henv1 rfl (SubstSrcGQ.ret_noOp henv1 rfl rfl fun _ _ _ h => by cases h)
      (SubstSrcGQ.bind (Qa := fun _ _ => True)
        (SubstSrcGQ.csCr_true ⟨trivial, trivial, Or.inl rfl, trivial, trivial⟩ fun _ _ _ => trivial)
        (SubstSrcGQ.with_liftEnvFst henv1 fun henv2 =>
          SubstSrcGQ.caseOpt_noOp henv2 rfl (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ _ h => by cases h)
            (SubstSrcGQ.with_liftEnv1 henv2 fun henv3 =>
              SubstSrcGQ.bind (Qa := fun _ _ => True) (SubstSrcGQ.noQuery_true ⟨trivial, trivial⟩ fun _ _ _ => trivial)
                (SubstSrcGQ.with_liftEnvFst henv3 fun henv4 =>
                  SubstSrcGQ.ite_any (SubstSrcGQ.ret_noOp henv4 rfl rfl fun _ _ _ h => by cases h)
                    (SubstSrcGQ.ret_noOp henv4 rfl rfl fun ρ₄ hp₄ stOut hst => by
                      rcases ρ₄ with _ | ⟨⟨rng, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, ⟨_, _, _, vr0, _, _, tcurNat0⟩⟩, _⟩, _⟩⟩⟩⟩
                      have hVp0 := hp₄.1.1.1.1.2; eval_hyp hVp0
                      dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval] at hst
                      rw [eval_unliftMultiBucketVRE] at hst; dsimp only [vpVR] at hst; eval_hyp hst
                      injection hst with hstEq; subst hstEq
                      exact ⟨hVp0.1, Nat.le_trans (unliftFoldr_vrCostSum_le (ℓ := ℓ) (Pt := Pt) vr0 tcurNat0 (rng.take (q + 1))) hVp0.2⟩)))))

end ArmBody

section HandleTop
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {Δ : List (Ty (atomicSig ℓ Pt))}

private theorem handle_tr_body_substSrcGQ {Γ : List (Ty (FsMultiSig' ℓ Pt))}
    {stage la gMain par : Bool} {sIdx qep' qR : ℕ} {tL : Option ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (pl : Plain ℓ) (rOpt : Option (BitVec 256))
    (env5 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) (TrSendArgRawTy ℓ Pt :: Γ)) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr5 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv5 : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (env5 v) = true) (hr5 : noOpExpr rExpr5 = true)
    {tQ : Ty (FsMultiSig' ℓ Pt)} (tupV : Var (TrSendArgRawTy ℓ Pt :: Γ) (.prod (FsAuthEsRawTy ℓ Pt) (.prod (.opt .nat) tQ)))
    {P5 : Env Δ → Prop}
    (hPre5 : ∀ ρ₅, P5 ρ₅ →
      let M := fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR ((q + 1) * (maxForwardJumps + 1))
      let ρ₀ := evalEnvMap env5 ρ₅
      let x0 := ρ₀.get .zero
      let es0 := (compilePureAuxExpr M (.fst (.var tupV))).eval ρ₀
      (∀ vp : (mapTy (fSortCKA ℓ Pt) (FsAuthVpRawTy ℓ Pt)).denote, vp = es0.1.1.1 ∨ vp = es0.1.1.2 → vp.2.2.2.2.2.2 ≤ q - (k + 1)) ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.1.1, (x0.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ)
    {cBody : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
      (FsMultiIface' ℓ Pt) (TrSendArgRawTy ℓ Pt :: Γ)
      (.prod (CryptoGames.CKA.ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        (.prod (FsAuthEsRawTy ℓ Pt) (.opt .nat)))}
    (hcEq : cBody =
      .bind (.ret ReductionDsl.Expr.v0)
        (.ite (orE (esAbort (.fst (.var (.succ tupV)))) (cGsWin (esG (.fst (.var (.succ tupV))))))
          (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst (.var (.succ tupV))) (.fst (.snd (.var (.succ tupV)))))))
          (.caseOpt (cEpMgmtE 3 qep' (esG (.fst (.var (.succ tupV)))) (.fst .v0) (isSomeE (.snd (.snd .v0))))
            (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst (.var (.succ tupV))) (.fst (.snd (.var (.succ tupV)))))))
            (.bind (vSendC (hooksFSMultiBucketAuthC (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' gMain tL par la)
                (esH (.fst (.var (.succ (.succ tupV))))) .v0 (.fst .v1)
                (pGet (cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1)))
              (.caseOpt (.fst .v0)
                (.ret (.pair (.inl (.inl (.inl (.inl .none))))
                  (.pair (esMk (esG (.fst (.var (.succ (.succ (.succ tupV)))))) (.snd .v0) (.bool true))
                    (.fst (.snd (.var (.succ (.succ (.succ tupV)))))))))
                (.ret (.pair (.inl (.inl (.inl (.inl (.some (.snd .v0))))))
                  (.pair (esMk (cRecordE (q + 1) 3 .v2 (.fst .v3) (.fst .v0)
                      (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                        (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false))
                    (.snd .v1) (esAbort (.fst (.var (.succ (.succ (.succ (.succ tupV))))))))
                    (.fst (.snd (.var (.succ (.succ (.succ (.succ tupV))))))))))))))) :
    SubstSrcGQ (hw0 := hw0) (n := n) (q := q) (K := K) (decT := decT)
      stage la sIdx qep' qR ((q + 1) * (maxForwardJumps + 1)) env5 rExpr5 P5 cBody
      (fun _ v => TightSrcPost ℓ n q (.inl (.inl (.inl (.inl (p, (pub, pl), rOpt))))) v) := by
  subst hcEq
  refine SubstSrcGQ.bind_qa (a := TrSendArgRawTy ℓ Pt)
    (fun ρ₅ v =>
      let M := fsBnd ℓ Pt C Dh encPt encT idOf lam qep' qR ((q + 1) * (maxForwardJumps + 1))
      let es0 := (compilePureAuxExpr M (.fst (.var tupV))).eval (evalEnvMap env5 ρ₅)
      (∀ vp : (mapTy (fSortCKA ℓ Pt) (FsAuthVpRawTy ℓ Pt)).denote, vp = es0.1.1.1 ∨ vp = es0.1.1.2 → vp.2.2.2.2.2.2 ≤ q - (k + 1)) ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) v.1.2.1.1, (v.1.2.1.2 : Plain ℓ))).length ≤ sessSendMaxF8 ℓ)
    (SubstSrcGQ.ret_noOp henv5 rfl hr5 hPre5) ?_
  refine SubstSrcGQ.with_liftEnvFst henv5 fun henv6 =>
    SubstSrcGQ.ite_noOp henv6 rfl (SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ => Or.inl rfl)
      (SubstSrcGQ.caseOpt_noOp henv6 rfl (SubstSrcGQ.ret_noOp henv6 rfl rfl fun _ _ => Or.inl rfl)
        (SubstSrcGQ.with_liftEnv1 henv6 fun henv7 =>
          SubstSrcGQ.bind (vSendC_tr_substSrcGQ (stage := stage) (la := la) (gMain := gMain) (par := par) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := (q + 1) * (maxForwardJumps + 1)) (tL := tL) hq32 hPt henv7 rfl rfl rfl rfl rfl rfl rfl fun ρ₇ hp₇ => by
              rcases ρ₇ with _ | ⟨s1, _ | ⟨⟨⟨p0, _, _⟩, _⟩, _⟩⟩
              have hQa := hp₇.1.1.2; have hs1St := cEpMgmtE_st_eq hp₇.2
              dsimp only at hQa; eval_hyp hQa; dsimp only [pGet, esG, cGsSt] at hs1St ⊢; eval_hyp hs1St; eval_goal
              rw [← hs1St] at hQa
              have htcurLe := hQa.1 (pGetVal s1.1 p0) (pGetVal_mem_pair s1.1 p0)
              exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt htcurLe (Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k))), hQa.2⟩)
            (SubstSrcGQ.with_liftEnvFst henv7 fun henv8 =>
              SubstSrcGQ.caseOpt_noOp henv8 rfl (SubstSrcGQ.ret_noOp henv8 rfl rfl fun _ _ => Or.inl rfl)
                (SubstSrcGQ.with_liftEnv1 henv8 fun henv9 =>
                  SubstSrcGQ.ret_noOp henv9 rfl rfl fun ρ₉ _ => by
                    rcases ρ₉ with _ | ⟨⟨_, ct⟩, _ | ⟨_, _ | ⟨s1, _ | ⟨⟨⟨p0, m0, _⟩, _⟩, _⟩⟩⟩⟩
                    refine Or.inr ⟨ct, ((p0, (pGetVal s1.2.2.2.1 p0, pGetVal s1.2.2.2.2.1 p0 + 1)), (m0, ct)),
                      s1.2.2.2.2.2.2.1, ?_, ?_, rfl⟩
                    · eval_goal
                    · dsimp only [esMk, cRecordE, CryptoGames.SM.Engine.cGsMk, cGsEpoch, cGsIdx, cGsTrans, pGet, pGetVal]; eval_goal))))

local macro "peel_q_contra" hAq:ident : tactic => `(tactic| (
  exact SubstSrcGQ.of_false (fun ρ hp => by
    first
    | (rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩⟩⟩
       have hq0 := hp.1.1.1.1.2.2.trans $hAq; change q0 = _ at hq0
       have h1 := hp.1.1.1.2; have h2 := hp.1.1.2; have h3 := hp.1.2; have h4 := hp.2
       eval_hyp h1; eval_hyp h2; eval_hyp h3; eval_hyp h4
       rw [hq0] at h1; first | (cases h1; done) | (injection h1 with h1'; rw [← h1'] at h2; first | (cases h2; done) | (injection h2 with h2'; rw [← h2'] at h3; first | (cases h3; done) | (injection h3 with h3'; rw [← h3'] at h4; cases h4; done))))
    | (rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩⟩
       have hq0 := hp.1.1.1.2.2.trans $hAq; change q0 = _ at hq0
       have h1 := hp.1.1.2; have h2 := hp.1.2; have h3 := hp.2
       eval_hyp h1; eval_hyp h2; eval_hyp h3
       rw [hq0] at h1; first | (cases h1; done) | (injection h1 with h1'; rw [← h1'] at h2; first | (cases h2; done) | (injection h2 with h2'; rw [← h2'] at h3; cases h3; done)))
    | (rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩
       have hq0 := hp.1.1.2.2.trans $hAq; change q0 = _ at hq0
       have h1 := hp.1.2; have h2 := hp.2
       eval_hyp h1; eval_hyp h2
       rw [hq0] at h1; first | (cases h1; done) | (injection h1 with h1'; rw [← h1'] at h2; cases h2; done))
    | (rcases ρ with _ | ⟨_, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩
       have hq0 := hp.1.2.2.trans $hAq; change q0 = _ at hq0
       have h1 := hp.2; eval_hyp h1; rw [hq0] at h1; cases h1; done)) _))

set_option maxHeartbeats 600000 in
private theorem handle_substSrcGQ
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (stage la gMain par : Bool) (sIdx qep' qR : ℕ) (tL : Option ℕ)
    {k : ℕ} (hk : k < q) {tq : (Fig8G Pt ℓ).Domain}
    (hqin : fig8QinOf Pt ℓ w n tq) (hqpred : sessFig8QPred ℓ n tq)
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) [.prod (FsAuthEsRawTy ℓ Pt) (.opt .nat), FsMultiQRawTy ℓ Pt]) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (envMap v) = true) (hr : noOpExpr rExpr = true) {P : Env Δ → Prop}
    (hP : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
        ((ρ₀.get .zero, (idOf .A, idOf .B)), rExpr.eval ρ) ∧
      ρ₀.get (.succ .zero) = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) :
    SubstSrcGQ (hw0 := hw0) (n := n) (q := q) (K := K) (decT := decT)
      stage la sIdx qep' qR ((q + 1) * (maxForwardJumps + 1)) envMap rExpr P
      (redFSAuthMultiBucketProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps gMain la tL par :
        FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1))).handle
      (fun _ v => TightSrcPost ℓ n q tq v) := by
  have hAq := Computational.Proofs.WordRAM.Session.RedFSAuthAdapters.fig8AdaptQ_eval_qenc
    (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) tq
  dsimp only [redFSAuthMultiBucketProg]
  refine SubstSrcGQ.bind_qa (a := .prod (FsAuthEsRawTy ℓ Pt) (.prod (.opt .nat) (FsMultiQRawTy ℓ Pt)))
    (fun _ v => FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
        (((v.1.1, v.1.2.1), (idOf .A, idOf .B)), v.2) ∧
      v.1.2.2 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))
    (SubstSrcGQ.ret_noOp henv rfl hr fun ρ hp0 => hP ρ hp0) ?_
  refine SubstSrcGQ.with_liftEnvFst henv fun henv1 => SubstSrcGQ.caseSum_noOp henv1 rfl ?_ ?_
  · refine SubstSrcGQ.with_liftEnv1 henv1 fun henv2 => SubstSrcGQ.caseSum_noOp henv2 rfl ?_ ?_
    · refine SubstSrcGQ.with_liftEnv1 henv2 fun henv3 => SubstSrcGQ.caseSum_noOp henv3 rfl ?_ ?_
      · refine SubstSrcGQ.with_liftEnv1 henv3 fun henv4 => SubstSrcGQ.caseSum_noOp henv4 rfl ?_ ?_
        · rcases tq with (((⟨p, ⟨pub, pl⟩, rOpt⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
          · refine SubstSrcGQ.with_liftEnv1 henv4 fun henv5 =>
              handle_tr_body_substSrcGQ (stage := stage) (la := la) (gMain := gMain) (par := par)
                (sIdx := sIdx) (qep' := qep') (qR := qR) (tL := tL) hq32 hPt hk p pub pl rOpt
                _ _ henv5 rfl (.succ (.succ (.succ (.succ .zero)))) (fun ρ₅ hp₅ => by
                  rcases ρ₅ with _ | ⟨x, _ | ⟨q3, _ | ⟨q2, _ | ⟨q1, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩⟩⟩
                  have hq0 := hp₅.1.1.1.1.2.2.trans hAq; change q0 = _ at hq0
                  have h1 := hp₅.1.1.1.2; have h2 := hp₅.1.1.2; have h3 := hp₅.1.2; have h4 := hp₅.2
                  eval_hyp h1; eval_hyp h2; eval_hyp h3; eval_hyp h4; eval_goal
                  rw [hq0] at h1; injection h1 with h1'; rw [← h1'] at h2; injection h2 with h2'
                  rw [← h2'] at h3; injection h3 with h3'; rw [← h3'] at h4; injection h4 with h4'; subst h4'
                  exact ⟨fun vp hvp => (hp₅.1.1.1.1.2.1.vp_ok vp hvp).1, encode_tr_msg_bound (Pt := Pt) p pub pl rOpt hqin.2⟩) rfl
          all_goals peel_q_contra hAq
        · rcases tq with (((_ | _) | _) | _) | _
          rotate_left 1
          · exact SubstSrcGQ.with_liftEnv1 henv4 fun henv5 => SubstSrcGQ.ret_noOp henv5 rfl rfl fun _ _ => rfl
          all_goals peel_q_contra hAq
      · rcases tq with (((_ | _) | ⟨p, c⟩) | _) | _
        rotate_left 2
        · obtain ⟨hcEnc, hserEnc⟩ := encode_dl_ij_ct_bounds false p c hqpred.1
          have hc60 := hqpred.2.2
          refine SubstSrcGQ.with_liftEnv1 henv3 fun henv4 =>
            SubstSrcGQ.bind (deliverEC_substSrcGQ (stage := stage) (la := la) (gMain := gMain) (par := par) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := (q + 1) * (maxForwardJumps + 1)) (tL := tL) henv4 rfl rfl rfl fun ρ₄ hp₄ => by
                rcases ρ₄ with _ | ⟨x, _ | ⟨q2, _ | ⟨q1, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩⟩
                have hq0 := hp₄.1.1.1.2.2.trans hAq; change q0 = _ at hq0
                have h1 := hp₄.1.1.2; have h2 := hp₄.1.2; have h3 := hp₄.2
                eval_hyp h1; eval_hyp h2; eval_hyp h3; eval_goal
                rw [hq0] at h1; injection h1 with h1'; rw [← h1'] at h2; injection h2 with h2'
                rw [← h2'] at h3; injection h3 with h3'; subst h3'
                exact ⟨hc60.1, hc60.2, hcEnc, hserEnc, fun r hr => (hp₄.1.1.1.2.1.trans_ok r hr).2.2.1⟩)
              (SubstSrcGQ.with_liftEnvFst henv4 fun henv5 => SubstSrcGQ.ret_noOp henv5 rfl rfl fun ρ₅ hp₅ => by
                rcases ρ₅ with _ | ⟨⟨⟨out, _⟩, _⟩, _⟩; dsimp only [TightSrcPost]; eval_goal
                cases hout : out with
                | none => exact Or.inl rfl
                | some rr => exact Or.inr ⟨rr, rfl, fun ep idx m hrr => hp₅.2 ep idx m (by rw [envHd_cons, hout, hrr])⟩)
        all_goals peel_q_contra hAq
    · rcases tq with (((_ | _) | _) | ⟨p, c⟩) | _
      rotate_left 3
      · obtain ⟨hcEnc, hserEnc⟩ := encode_dl_ij_ct_bounds true p c hqpred.1
        have hc60 := hqpred.2.2
        refine SubstSrcGQ.with_liftEnv1 henv2 fun henv3 =>
          SubstSrcGQ.bind (injectEC_substSrcGQ (stage := stage) (la := la) (gMain := gMain) (par := par) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := (q + 1) * (maxForwardJumps + 1)) (tL := tL) henv3 rfl rfl rfl fun ρ₃ hp₃ => by
              rcases ρ₃ with _ | ⟨x, _ | ⟨q1, _ | ⟨⟨⟨_, _, q0⟩, _⟩, _⟩⟩⟩
              have hq0 := hp₃.1.1.2.2.trans hAq; change q0 = _ at hq0
              have h1 := hp₃.1.2; have h2 := hp₃.2
              eval_hyp h1; eval_hyp h2; eval_goal
              rw [hq0] at h1; injection h1 with h1'; rw [← h1'] at h2; injection h2 with h2'; subst h2'
              exact ⟨hc60.1, hc60.2, hcEnc, hserEnc⟩)
            (SubstSrcGQ.with_liftEnvFst henv3 fun henv4 =>
              SubstSrcGQ.ret_pair_fst_noOp henv4 rfl rfl fun ρ₄ _ hp₄ hy11 _ => by
                rcases ρ₄ with _ | ⟨⟨⟨out, _⟩, _⟩, _⟩; eval_hyp hy11; dsimp only [TightSrcPost]
                cases hout : out with
                | none => rw [hout] at hy11; exact Or.inl hy11
                | some rr => rw [hout] at hy11; exact Or.inr ⟨rr, hy11, fun ep idx m hrr => hp₄.2 ep idx m (by rw [envHd_cons, hout, hrr])⟩)
      all_goals peel_q_contra hAq
  · rcases tq with (((_ | _) | _) | _) | p
    rotate_left 4
    · refine SubstSrcGQ.with_liftEnv1 henv1 fun henv2 =>
        SubstSrcGQ.ite_any (SubstSrcGQ.ret_noOp henv2 rfl rfl fun _ _ => Or.inl rfl)
          (SubstSrcGQ.bind (revealC_substSrcGQ (stage := stage) (la := la) (gMain := gMain) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := (q + 1) * (maxForwardJumps + 1)) (tL := tL) henv2 rfl rfl rfl rfl fun ρ₂ hp₂ => by
              rcases ρ₂ with _ | ⟨p0, _ | ⟨⟨⟨es0, _, _⟩, _⟩, _⟩⟩; dsimp only [pGet, esG, cGsSt]; eval_goal
              obtain ⟨htc, _, _, _, _, _, hsum⟩ := hp₂.1.2.1.vp_ok _ (pGetVal_mem_pair es0.1.1 p0)
              exact ⟨htc.trans (Nat.sub_le _ _), hsum.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))⟩)
            (SubstSrcGQ.with_liftEnvFst henv2 fun henv3 =>
              SubstSrcGQ.caseOpt_noOp henv3 rfl (SubstSrcGQ.ret_noOp henv3 rfl rfl fun _ _ => Or.inl rfl)
                (SubstSrcGQ.with_liftEnv1 henv3 fun henv4 => SubstSrcGQ.ret_noOp henv4 rfl rfl fun ρ₄ hp₄ => by
                  rcases ρ₄ with _ | ⟨stOut, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
                  have hRes := hp₄.2; eval_hyp hRes; dsimp only [TightSrcPost]; eval_goal
                  exact Or.inr ⟨stOut, rfl, hp₄.1.2 stOut (by rw [envTl_cons, envHd_cons]; exact hRes)⟩)))
    all_goals peel_q_contra hAq

end HandleTop
end ArmDischarges

/-! ## §6. Adapter/Router/Clamp/Dyn Peeling, `dynRedFSAuth_tightExtra`, & Named Regime A/B Witnesses -/

section MainTheorem

private abbrev FsMultiCkaRed6 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsMultiIface' ℓ Pt)
    (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
    (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

private abbrev Top3EnvCtx (ℓ : ℕ) (Pt : Type) (σRaw : Ty (FsMultiSig' ℓ Pt)) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) σRaw) (routerStTy ℓ Pt),
   .prod (fig8SrcQT ℓ Pt) (routerStTy ℓ Pt),
   .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
   .prod (.prod (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) σRaw) (.prod IdKey IdKey)) (routerStTy ℓ Pt),
   (fig8SmCodec ℓ Pt).Q]

private theorem noOpExpr_fig8AdaptQ (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    noOpExpr (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem noOpExpr_fig8AdaptR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    noOpExpr (fig8AdaptR ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem tightAnsCap_of_tightSrcPost {ℓ w n q qep' k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {gMain la par : Bool} {tL : Option ℕ}
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (tq : (Fig8G Pt ℓ).Domain) (out0 : (fig8SrcRT ℓ Pt).denote) (st0 : (FsAuthStTy ℓ Pt).denote) (r0 : (routerStTy ℓ Pt).denote)
    (hSrc : TightSrcPost ℓ n q tq ((out0, st0), r0))
    (hReachNext : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k ((st0, (idOf .A, idOf .B)), r0))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R
      ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))))
    (hm : Fig8RMatch tq ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt tq).1 := by
  rcases tq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
  all_goals dsimp only [TightSrcPost] at hSrc
  · rcases hSrc with hNone | ⟨ct, rec0, tl, hSome, hTrEq, hRecCt⟩
    · rw [hNone]; exact fig8SmRTSer_inl_none_le_ansCap (Pt := Pt) w q n _
    · rw [hSome] at hvf hm ⊢
      have hser := (hReachNext.trans_ok rec0 (hTrEq ▸ List.mem_cons_self)).2.2.2
      exact fig8TightArm0_of_ser_encode hw192 hPt hm hvf (hRecCt ▸ hser)
  · change out0 = _ at hSrc; rw [hSrc]; exact fig8SmRTSer_inl_none_le_ansCap (Pt := Pt) w q n _
  · rcases hSrc with hNone | ⟨rr, hSome, hMsg⟩
    · rw [hNone]; exact fig8SmRTSer_inr_inl_none_le_ansCap (Pt := Pt) w q n _
    · rw [hSome] at hvf hm ⊢; exact fig8TightArm1_of_msg40 hw192 hm hvf fun ep idx _ m' hrr hmo => hMsg ep idx m' (hmo ▸ hrr)
  · rcases hSrc with hNone | ⟨rr, hSome, hMsg⟩
    · rw [hNone]; exact fig8SmRTSer_inr_inl_none_le_ansCap (Pt := Pt) w q n _
    · rw [hSome] at hvf hm ⊢; exact fig8TightArm1_of_msg40 hw192 hm hvf fun ep idx _ m' hrr hmo => hMsg ep idx m' (hmo ▸ hrr)
  · rcases hSrc with hNone | ⟨stOut, hSome, htc, hsk⟩
    · rw [hNone]; exact fig8SmRTSer_inr_inr_none_le_ansCap (Pt := Pt) w q n _
    · rw [hSome] at hvf hm ⊢; exact fig8TightArm2_of_valFitsW hw192 hPt hm hvf htc hsk

attribute [local irreducible] fig8AdaptQ fig8AdaptR

section MainBody
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}

local notation "FsAOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "FsAns" => fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0
local notation "FsGQ" => GsuppQDom FsAns (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))

private theorem compTagsIn_cpaRed_phase_noQuery (isFin : Bool) (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R_sub := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    match isFin with
    | false =>
        compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False) R.init →
        compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ : FSAEADTag => False) R_sub.init
    | true =>
        compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False) R.finish →
        compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ : FSAEADTag => False) R_sub.finish := by
  intro M R_sub
  cases isFin with
  | false =>
      intro hPh
      have hcpa : compTagsIn (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (fun _ : FSHdrTag => False) (compilePureAuxComp M R.init) :=
        compTagsIn_compilePureAuxComp M
          (fun s => by dsimp only [M, fsMultiPureAuxBundle]
                       unfold Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro
                       rcases s <;> simp [compTagsIn])
          (fun _ h => False.elim h) hPh
      have hRed : compTagsIn (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (fun _ : FSHdrTag => False)
          (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).init := by
        dsimp only [compilePureAuxRed, Comp.wkTop2, compTagsIn]
        exact ⟨trivial, trivial, trivial, (compTagsIn_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) _ _ _).2 hcpa, trivial⟩
      exact ⟨compTagsIn_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (U₁ := fun _ : FSHdrTag => False) (U₂ := fun _ : FSAEADTag => False)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (fun _ {_} _ => trivial) (fun _ h => False.elim h) _ _ hRed, trivial⟩
  | true =>
      intro hPh
      have hcpa : compTagsIn (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (fun _ : FSHdrTag => False) (compilePureAuxComp M R.finish) :=
        compTagsIn_compilePureAuxComp M
          (fun s => by dsimp only [M, fsMultiPureAuxBundle]
                       unfold Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro
                       rcases s <;> simp [compTagsIn])
          (fun _ h => False.elim h) hPh
      have hRed : compTagsIn (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (fun _ : FSHdrTag => False)
          (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).finish := by
        dsimp only [compilePureAuxRed, Comp.wkTop3, compTagsIn]
        exact ⟨trivial, trivial, trivial, (compTagsIn_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) _ _ _).2 hcpa, trivial⟩
      exact ⟨compTagsIn_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (U₁ := fun _ : FSHdrTag => False) (U₂ := fun _ : FSAEADTag => False)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (fun _ {_} _ => trivial) (fun _ h => False.elim h) _ _ hRed, trivial⟩

private theorem sessOK_liftRe_of_kit {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : Computational.Proofs.WordRAM.Compile.DynSites.SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp FsAOps (withAtomicSmp I) Γ t}
    (h : SessOK w (aEnc ℓ Pt) A Wd P (Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B := h

private theorem substQueryComp_wkTop3_eq (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ},
        Expr FsAOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp FsAOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    substQueryComp mapSamp qImpl
      (liftEnvFst (a := mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := FsAOps) (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))))
      (.snd (.var .zero)) (Comp.wkTop3 (compilePureAuxComp M R.handle)) =
    substQueryComp mapSamp qImpl
      (Computational.Proofs.WordRAM.Session.RedFSAuthReach.envTop3 (O := FsAOps)
        (a := mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey)
        (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
      (.snd (.var .zero)) (compilePureAuxComp M R.handle) := by
  intro M Ad mapSamp qImpl
  exact (Computational.Proofs.WordRAM.Session.RedFSAuthReach.substQueryComp_renameM mapSamp qImpl _ _ _ _).trans
    (congrArg (fun em => substQueryComp mapSamp qImpl em (.snd (.var .zero)) (compilePureAuxComp M R.handle))
      (by funext u v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noOpExpr_envFst2 (aTy bTy : Ty (atomicSig ℓ Pt)) :
    ∀ ⦃u⦄ (v : Var [aTy, bTy] u),
      noOpExpr (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := aTy) (b := bTy) (r := routerStTy ℓ Pt) v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl

section MainBodyGQ
include w n q C K Dh encPt encT decT lam hw0

private theorem cpaRed_step2_gq (aTy : Ty (atomicSig ℓ Pt)) :
    let env1 := liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
      (envFst2 (O := FsAOps) (a := aTy) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))
    ∀ (P : Env [.prod (.prod IdKey IdKey) (routerStTy ℓ Pt), .prod aTy (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q] → Prop),
      FsGQ P (liftFsC (.ret (.pair (substExpr env1
          (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)))) (.snd (.var .zero)))))
        (fun ρ₁ v => v.1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons (envHd (envTl (envTl ρ₁))) .nil) ∧ v.2 = (envHd ρ₁).2) := by
  intro env1 P
  have hno1 := noOpExpr_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) (noOpExpr_envFst2 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) aTy (fig8SmCodec ℓ Pt).Q)
  let eStep2 : Expr FsAOps [.prod (.prod IdKey IdKey) (routerStTy ℓ Pt), .prod aTy (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]
      (.prod (fig8SrcQT ℓ Pt) (routerStTy ℓ Pt)) :=
    .pair (substExpr env1 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)))) (.snd (.var .zero))
  have hnoStep2 : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam eStep2 :=
    liftQFree_of_noOpExpr eStep2 (Bool.and_eq_true_iff.2 ⟨noOpExpr_substExpr env1 hno1 _
      (Bool.and_eq_true_iff.2 ⟨rfl, (noOpExpr_renameM _ _).trans (noOpExpr_fig8AdaptQ ℓ Pt C Dh encPt encT lam)⟩), rfl⟩)
  exact liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) eStep2 hnoStep2 fun ρ₁ _ => by
    rcases ρ₁ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨q2, _⟩⟩⟩
    dsimp only [eStep2, Expr.eval]; refine ⟨?_, rfl⟩
    rw [substExpr_eval]; dsimp only [Expr.eval, evalEnvMap, env1, liftEnvFst, envFst2, Env.get, exprWk1]
    repeat (first | rw [env_cons_get_zero] | rw [env_cons_get_succ])
    exact Expr.renameM_eval (fig8AdaptQ ℓ Pt C Dh encPt encT lam) fun ⦃_⦄ v => by
      cases v with | zero => exact env_cons_get_zero _ _ | succ w => nomatch w

private theorem cpaRed_step5_gq (sTy aTy : Ty (atomicSig ℓ Pt))
    (SrcPost : (Ty.prod (.prod (fig8SrcRT ℓ Pt) sTy) (routerStTy ℓ Pt)).denote → Prop) (tq : (Fig8G Pt ℓ).Domain) :
    let env4 := liftEnvFst (a := .prod (fig8SrcRT ℓ Pt) sTy) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := sTy) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := FsAOps) (a := aTy) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))))
    FsGQ (fun ρ₄ : Env [.prod (.prod (fig8SrcRT ℓ Pt) sTy) (routerStTy ℓ Pt), .prod sTy (routerStTy ℓ Pt),
          .prod (fig8SrcQT ℓ Pt) (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
          .prod aTy (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q] =>
        envHd (envTl (envTl (envTl (envTl (envTl ρ₄))))) = (fig8SmCodec ℓ Pt).qenc tq ∧ SrcPost (envHd ρ₄))
      (liftFsC (.ret (.pair (substExpr env4
          (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
            (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))) (.snd (.var .zero)))))
      (fun ρ₄ v => ∃ out0, SrcPost ((out0, v.1.2.1), v.2) ∧
        v.1.1 = (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ∧
        v.1.2.2 = (envHd (envTl (envTl (envTl ρ₄)))).1) := by
  intro env4
  have hno4 := noOpExpr_liftEnvFst (a := .prod (fig8SrcRT ℓ Pt) sTy) (rStTy := routerStTy ℓ Pt)
    (noOpExpr_liftEnvFst (a := sTy) (rStTy := routerStTy ℓ Pt)
      (noOpExpr_liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (noOpExpr_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (noOpExpr_envFst2 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) aTy (fig8SmCodec ℓ Pt).Q))))
  let eStep5 : Expr FsAOps [.prod (.prod (fig8SrcRT ℓ Pt) sTy) (routerStTy ℓ Pt), .prod sTy (routerStTy ℓ Pt),
        .prod (fig8SrcQT ℓ Pt) (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
        .prod aTy (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]
      (.prod (.prod (fig8SmCodec ℓ Pt).R (.prod sTy (.prod IdKey IdKey))) (routerStTy ℓ Pt)) :=
    .pair (substExpr env4 (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
      (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))) (.snd (.var .zero))
  have hnoStep5 : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam eStep5 :=
    liftQFree_of_noOpExpr eStep5 (Bool.and_eq_true_iff.2 ⟨noOpExpr_substExpr env4 hno4 _
      (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, (noOpExpr_renameM _ _).trans (noOpExpr_fig8AdaptR ℓ Pt C Dh encPt encT lam)⟩, rfl⟩), rfl⟩)
  exact liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) eStep5 hnoStep5 fun ρ₄ ⟨hQ, hT⟩ => by
    rcases ρ₄ with _ | ⟨⟨⟨out0, st1⟩, rs4⟩, _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩⟩
    cases ρ; change q2 = (fig8SmCodec ℓ Pt).qenc tq at hQ; dsimp only [eStep5, Expr.eval]
    have hev0 : evalEnvMap (envFst2 (O := FsAOps) (a := aTy) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))
        (.cons (s0, rs0) (.cons q2 .nil)) = .cons s0 (.cons q2 .nil) := rfl
    refine ⟨out0, hT, ?_, ?_⟩
    · rw [substExpr_eval]; dsimp only [env4]; simp only [evalEnvMap_liftEnvFst]; rw [hev0]; dsimp only [Expr.eval]; rw [env_cons_get_zero]
      rw [callAdaptR_eval (a := .prod (fig8SrcRT ℓ Pt) sTy) (b := sTy) (c := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey) (e := aTy)
        (fig8AdaptR ℓ Pt C Dh encPt encT lam) out0 (out0, st1) sr qa ax s0 q2, hQ]
    · rw [substExpr_eval]; dsimp only [env4]; simp only [evalEnvMap_liftEnvFst]; rw [hev0]; dsimp only [Expr.eval]
      repeat (first | rw [env_cons_get_zero] | rw [env_cons_get_succ]); rfl

private theorem substQueryRed_handle_gsuppQDom_of_core (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (SrcPost : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote → Prop)
    (tq : (Fig8G Pt ℓ).Domain) (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore : SubstSrcGQ (hw0 := hw0) (n := n) (q := q) (K := K) (decT := decT)
      (Γ := [R.σ, FsMultiQRawTy ℓ Pt]) (Δ := Top3EnvCtx ℓ Pt R.σ) stage la sIdx qep' qR B0
      (Computational.Proofs.WordRAM.Session.RedFSAuthReach.envTop3 (O := FsAOps)
        (a := mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey)
        (x := .prod (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
        (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ₃ : Env (Top3EnvCtx ℓ Pt R.σ) =>
        Pre (((envHd ρ₃).1, (envHd (envTl (envTl ρ₃))).1), (envHd ρ₃).2) ∧
        (envHd (envTl ρ₃)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
        (envHd (envTl (envTl ρ₃))).1 = (idOf .A, idOf .B))
      R.handle (fun _ v => SrcPost v)) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R_sub := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    FsGQ (fun ρ : Env [R_sub.σ, (fig8SmCodec ℓ Pt).Q] => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (liftFsC R_sub.handle)
      (fun ρ v => ∃ out0, SrcPost ((out0, v.2.1.1), v.2.2) ∧
        v.1 = (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ∧
        v.2.1.2 = (envHd ρ).1.2) := by
  intro M R_sub; unfold SubstSrcGQ at hCore
  have hCore' := (congrArg (fun sq => FsGQ _ (liftFsC sq) (fun _ v => SrcPost v))
    (substQueryComp_wkTop3_eq stage la sIdx qep' qR B0 R).symm).mp hCore
  dsimp only [R_sub, substQueryRed, compilePureAuxRed, ckaToFig8Adapters, substQueryComp]
  refine liftRe_bind_qa (fun ρ v => ∃ out0, SrcPost ((out0, v.1.2.1), v.2) ∧
      v.1.1 = (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ∧
      v.1.2.2 = (envHd ρ).1.2) ?_
    (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt)
      (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero)))) (liftQFree_of_noOpExpr _ rfl)
      fun ρ₅ hp₅ => by rcases ρ₅ with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩; exact hp₅.2)
  refine liftRe_bind_qa (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
    (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt)
      (.pair (substExpr (envFst2 (O := FsAOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
        (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)) (.snd (.var .zero))) (.snd (.var .zero)))
      (liftQFree_of_noOpExpr _ rfl) fun ρ _ => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)
    (liftRe_bind_qa (fun ρ₁ v => v.1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons (envHd (envTl (envTl ρ₁))) .nil) ∧ v.2 = (envHd ρ₁).2)
      (cpaRed_step2_gq (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ _)
      (liftRe_bind_qa (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
        (liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt)
          (.pair (substExpr (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
              (envFst2 (O := FsAOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))) (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
          (liftQFree_of_noOpExpr _ rfl) fun ρ₂ _ => by rcases ρ₂ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)
        (liftRe_bind (hCore'.conseq (fun ρ₃ hp₃ => by
            obtain ⟨⟨⟨⟨hPre, hQ⟩, hA1, hR1⟩, hAq, hR2⟩, hS1, hR3⟩ := hp₃
            rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, _⟩⟩⟩⟩⟩
            change Pre (s0, rs0) at hPre; change q2 = _ at hQ; change ax = s0.2 at hA1; change rs1 = rs0 at hR1
            change qa = _ at hAq; change rs2 = rs1 at hR2; change sr = s0.1 at hS1; change rs3 = rs2 at hR3
            exact ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
              by change qa = _; rw [hAq]; dsimp only [envHd, envTl]; exact congrArg (fun x => (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons x .nil)) hQ,
              by change ax = _; exact hA1.trans (hAuxEq s0 rs0 hPre)⟩)
            (fun _ _ h => h) (fun _ _ _ h => h))
          ((cpaRed_step5_gq (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ)
            (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ SrcPost tq).conseq
            (fun ρ₄ hp₄ => ⟨hp₄.1.1.1.1.2, hp₄.2⟩) (fun _ _ h => h)
            (fun ρ₄ v hp₄ ⟨out0, hT, hwEq, haxEq⟩ => ⟨out0, hT, hwEq, haxEq.trans hp₄.1.1.1.2.1⟩)))))

end MainBodyGQ

private theorem idFig8TightExtra_of_substQueryRed [Inhabited Pt] {qep : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Reach : ℕ → ((mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (SrcPost : (Fig8G Pt ℓ).Domain →
      (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote → Prop)
    (hAuxEq : ∀ k s r, Reach k (s, r) → s.2 = (idOf .A, idOf .B))
    (hInitNoQ : compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False) R.init)
    (hFinNoQ : compTagsIn (I := FsMultiIface' ℓ Pt) (fun _ : FSHdrTag => False) R.finish)
    (hTriple :
      let hw0' : 0 < w := pos_of_ramWordWindow hWin
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let R_sub := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      Computational.Proofs.WordRAM.Session.SessKitSOK.KitSessTriple hWin.1 hWin.2
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0' hLaw C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0' n q) R_sub Reach (fig8QinOf Pt ℓ w n)
        (fun tq r => Fig8RMatch tq r ∧ Computational.Proofs.WordRAM.Session.RedFSAuthPosts.Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
        q (fig8XI ℓ q) (fig8XS ℓ n q) Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8XF)
    (hCore : ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq → sessFig8QPred ℓ n tq →
      SubstSrcGQ (hw0 := pos_of_ramWordWindow hWin) (n := n) (q := q) (K := K) (decT := decT)
        (Γ := [R.σ, FsMultiQRawTy ℓ Pt]) (Δ := Top3EnvCtx ℓ Pt R.σ) stage la sIdx qep' qR B0
        (Computational.Proofs.WordRAM.Session.RedFSAuthReach.envTop3 (O := FsAOps)
          (a := mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey)
          (x := .prod (mapTy (S₁ := FsMultiSig' ℓ Pt) (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
          (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ₃ : Env (Top3EnvCtx ℓ Pt R.σ) =>
          Reach (k + 1) (((envHd ρ₃).1, (envHd (envTl (envTl ρ₃))).1), (envHd ρ₃).2) ∧
          (envHd (envTl ρ₃)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ₃))).1 = (idOf .A, idOf .B))
        R.handle (fun _ v => SrcPost tq v))
    (hTight : ∀ k tq out0 st0 r0, SrcPost tq ((out0, st0), r0) → Reach k ((st0, (idOf .A, idOf .B)), r0) →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) →
      Fig8RMatch tq ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons out0 (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))).length ≤
        fig8AnsCap ℓ q n (fig8OfQ ℓ Pt tq).1) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    IdFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt) (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)) := by
  intro M
  let hw0' : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam hw0'
  let R_sub := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
  have hInitSess := sessOK_liftRe_of_kit (hw0 := hw0') hTriple.init
  refine Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_eq
    (rfl : R_sub = ⟨R_sub.σ, R_sub.init, R_sub.handle, R_sub.finish⟩)
    (idFig8TightExtra_mk hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) Ans
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (σ := R_sub.σ) (c_init := R_sub.init) (hdl := R_sub.handle) (fin := R_sub.finish) Reach
      (wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0' Ans
        (compTagsIn_cpaRed_phase_noQuery false stage la sIdx qep' qR B0 R hInitNoQ) (.cons () .nil))
      (fun v hv => hInitSess.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv)
      (fun k hk tq hqin hqpred s hsFit hReach => ?_)
      (fun _ _ s _ _ b => wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0' Ans
        (compTagsIn_cpaRed_phase_noQuery true stage la sIdx qep' qR B0 R hFinNoQ) (.cons s (.cons b .nil))))
  have hGQ := substQueryRed_handle_gsuppQDom_of_core (w := w) (n := n) (q := q) (K := K) (decT := decT)
    (hw0 := hw0') stage la sIdx qep' qR B0 R (Reach (k + 1)) (SrcPost tq) tq (hAuxEq (k + 1)) (hCore k hk tq hqin hqpred)
    (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ⟨hReach, rfl⟩
  have hQinVal := Computational.Proofs.WordRAM.Session.RedFSAuthAdapters.fig8QinVal_of_slice hWin hℓ hW tq hqin
  refine ⟨hGQ.1, fun v hv hvFit hm _ => ?_⟩
  have hReachNext : Reach k v.2 :=
    ((sessOK_liftRe_of_kit (hw0 := hw0') (hTriple.handle k hk tq hqin)).post
      (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ⟨hReach, rfl⟩ ⟨hsFit, hQinVal, trivial⟩ v hv).1
  obtain ⟨out0, hT, hwEq, hauxEq⟩ := hGQ.2 v hv
  have hauxEq' : v.2.1.2 = (idOf .A, idOf .B) :=
    (hauxEq.trans (congrArg (fun z => z.1.2) (envHd_cons s _))).trans (hAuxEq (k + 1) s.1 s.2 hReach)
  have hEq : ((v.2.1.1, (idOf .A, idOf .B)), v.2.2) = v.2 := by
    rcases v with ⟨_, ⟨⟨_, _⟩, _⟩⟩; exact congrArg (fun a => ((_, a), _)) hauxEq'.symm
  exact ⟨hReachNext, (congrArg (fun x => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits x).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt tq).1) hwEq.symm).mp
    (hTight k tq out0 v.2.1.1 v.2.2 hT (hEq ▸ hReachNext) (hwEq ▸ hvFit.1) (hwEq ▸ hm))⟩

end MainBody

private theorem idFig8TightExtra_compileFsMulti {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ) (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    IdFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsAnsRe (ℓ := ℓ) (w := w) (n := n) (q := q) C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep' q).redFSAuth stage la j tL t) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let B0 := (q + 1) * (maxForwardJumps + 1); let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2); let idOf := idsOf idA idB
  let gMain := decide (j = 0); let par := decide (Party.senderOf t == .A)
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  let R6 : FsMultiCkaRed6 ℓ Pt C Dh encPt encT idOf lam B0 := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  have hRedEq : (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redFSAuth stage la j tL t =
      substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) (compilePureAuxRed M Ad R) := by
    change Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx qep' qR B0 R6 = _
    unfold Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic
    exact ite_eq_left_of_eq_true _ _ (eq_true (Computational.Proofs.WordRAM.Session.RedFSAuthAdapters.compileFsMultiAtomic_guard_holds hℓ ht hj))
  have hqFits : Fits w (q + 9) := by
    have h := Computational.Proofs.WordRAM.Session.OuterDFSimHooks.sessionRAMTimeMax_fits_headroom64 hWin.1 hW
    unfold Fits at h ⊢; omega
  have hInitCore := substOK_wkTop2_of_src _ _ _ _
    (redFSAuth_init_substSrcOK hWin hℓ hW hLaw (fun p => (hPt p).trans (by omega)) C K idA idB Dh encPt encT decT lam stage la j qep' tL t hqep' htL)
  have hTrCr := redFSAuth_hTrCr_closed hWin hℓ hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la j qep' tL t hqep' htL ht hj
  have hDlIj := redFSAuth_hDlIj_closed hWin hℓ hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la j qep' tL t hqep' htL ht hj
  have hTriple := Computational.Proofs.WordRAM.Session.RouterSessOK.kitSessTriple_substQueryRed
    (hw64 := hWin.1) (hw192 := hWin.2)
    (hfin := fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLaw C K Dh encPt encT decT lam)
    (qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q)
    (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) (compilePureAuxRed M Ad R)
    (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf) (fig8QinOf Pt ℓ w n)
    (fun tq r => Fig8RMatch tq r ∧ Computational.Proofs.WordRAM.Session.RedFSAuthPosts.Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
    q (fig8XI ℓ q) (fig8XS ℓ n q) Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8XF
    (fun k sr hk hR => (hR.fits_and_aux hWin.1 k hk sr.1 sr.2).1)
    ((substOK_compilePureAuxRed_init (hw64 := hWin.1) (hw192 := hWin.2) stage la sIdx qep' qR B0 R
      (fun ρ => exprWork_fig8SplitIn_le hWin.1 hWin.2 _ _ idOf ρ) (fsAuthRInitPred_init ℓ w Pt) hInitCore).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr.redFSAuthBInit_le_fig8XI hWin.2))
    (fun k hk tq htq =>
      substOK_compilePureAuxRed_handle26 (hw0 := hw0) stage la sIdx qep' qR B0 R
        (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
        (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k) tq (fun _ _ hR => hR.aux_eq)
        (by
          rcases tq with (((⟨p, m, rOpt⟩ | ⟨p, m0, m1, rOpt⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
          · exact hTrCr k hk _ htq (Or.inl ⟨p, m, rOpt, rfl⟩)
          · exact (redFSAuth_handle_ch_substOK stage la gMain par sIdx qep' qR B0 maxForwardJumps tL _ _
              (fun sr hR => hR.mono k hk sr) p m0 m1 rOpt).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
          · exact hDlIj k hk _ htq (Or.inl ⟨p, c, rfl⟩)
          · exact hDlIj k hk _ htq (Or.inr ⟨p, c, rfl⟩)
          · exact hTrCr k hk _ htq (Or.inr ⟨p, rfl⟩)))
    (fun k hk =>
      (Computational.Proofs.WordRAM.Session.RedFSAuthPkg.substOK_compilePureAuxRed_finish (hw0 := hw0) stage la sIdx qep' qR B0 R
        (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k) (fun _ _ hR => hR.aux_eq)
        (Computational.Proofs.WordRAM.Session.RedFSAuthBody.redFSAuth_finish_substOK stage la gMain par sIdx q qep' qR B0 maxForwardJumps tL
          (Computational.Proofs.WordRAM.Session.RedFSAuthBody.redFSAuthFinishBudget_of_bounds hWin.1 hqFits hqep' htL))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
  exact Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_eq hRedEq
    (idFig8TightExtra_of_substQueryRed hWin hℓ hW hLaw stage la sIdx qep' qR B0 R
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf) (TightSrcPost ℓ n q)
      (fun _ _ _ hR => hR.aux_eq)
      (compTagsIn_initProg (gMain := gMain) (la := la) (tL := tL) (par := par) (q + 1) B0 1 qep' maxForwardJumps)
      (compTagsIn_finishProg (gMain := gMain) (la := la) (tL := tL) (par := par) (q + 1) B0 1 qep' maxForwardJumps)
      hTriple
      (fun k hk tq hqin hqpred =>
        handle_substSrcGQ (w := w) (n := n) (q := q) (K := K) (decT := decT) (hw0 := hw0)
          hq32 hPt stage la gMain par sIdx qep' qR tL hk hqin hqpred _ (.snd (.var .zero)) isWireOnly_envTop3 rfl
          (fun ρ₃ hp₃ => by
            rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, ρ⟩⟩⟩⟩⟩
            cases ρ
            exact ⟨(congrArg (fun a => FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1) ((sr, a), rs3)) hp₃.2.2).mp hp₃.1, hp₃.2.1⟩))
      (fun _ tq out0 st0 r0 hSrc hReachNext hvf hm =>
        tightAnsCap_of_tightSrcPost hWin.2 hPt tq out0 st0 r0 hSrc hReachNext hvf hm))

end MainTheorem
end PostRouterIrreducible
end IrreducibleReSamp

section MainTheorem

/-- **Master `DynFig8TightExtra` certificate for `#47` (`dynFig8RedFSAuth`)**: proves tight
serialized output bit-length bounds (`fig8AnsCap`, arm 0 `48 * ℓ + 2 ^ 25 + 2 ^ 16`) and
`FsG Pt ℓ` query-domain bounds (`sessQueryMaxFs ℓ n`, `sessFsQPred ℓ n`) across every phase and
every dynamic `(idA, idB)` pair, with **zero** `Fits w (qep + 1)` binders and **zero**
`ramWireMax` hypotheses. -/
theorem dynRedFSAuth_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hj : j < q + 1) :
    DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K idA idB Dh encPt encT decT
      lam (fsaeadHeaderWireBij ℓ Pt) (fsCertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (dynFig8RedFSAuth ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hClamped : IdFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT
      decT lam (fsaeadHeaderWireBij ℓ Pt) (fsCertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
    by_cases hqep : qep ≤ q + 4
    · exact Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_eq
        (clamped_redFSAuth_eq_of_le (K := K) (decT := decT) hqep stage la j tL t)
        (idFig8TightExtra_compileFsMulti hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
          stage la j (qep + 1) tL t (by omega) htL ht hj)
    · refine Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_eq
        (clamped_redFSAuth_eq_of_gt (K := K) (decT := decT) (Nat.lt_of_not_ge hqep) stage la j tL t) ?_
      split_ifs with hm
      · exact idFig8TightExtra_compileFsMulti hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT
          decT lam stage la j (q + 4 + 1) tL t (by omega) hm.1 hm.2 hj
      · exact Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_dummyFig8SmRed
          hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) _ _ _ _
  exact Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs.IdFig8TightExtra.to_elimDynRed
    (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (W := FsG Pt ℓ) (hWin := hWin)
    (C := C) (K := K) (idA := idA) (idB := idB) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hI := fsaeadHeaderWireBij ℓ Pt)
    (Ans := fsCertAns C K Dh encPt encT decT lam w n q)
    (qPredIn := sessFig8QPred ℓ n) (n_out := sessQueryMaxFs ℓ n) (qPredOut := sessFsQPred ℓ n)
    (dynFig8RedFSAuthExt ℓ C Dh encPt encT lam qep q stage la j tL t)
    (Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs.IdFig8TightExtra.of_eq
      (dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t)
      hClamped)

end MainTheorem

end Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFsAuth
