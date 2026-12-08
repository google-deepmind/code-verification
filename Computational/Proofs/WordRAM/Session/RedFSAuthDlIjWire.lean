/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessRestRouter  -- proof-setup: allow-public-import re-exports wire-substitution commutation lemmas
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, and RedFSAuth4ArmCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import FsAuthReach and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Native.SessAnsBridge  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures

/-!
# `#47 redFSAuth` Receive-Side Wire-Substitution & `fsQC` Ops (`Session/RedFSAuthDlIjWire`, C7C)

**Not trusted.** §1 Wire-substitution `liftReE` invariance (`SessOK.liftReE_substWire`) & §2 concrete `fsQC` (`opCap`) `PrimQueryBnd` and `fsRecvExpr` wrapper (Shard 1/5 of `RedFSAuthDlIj`, ≤3000 lines, 0 raises).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses boolEq healedByE isSomeE leN ltOptE
  maxAccGet maxAccSet maxN minN orE otherE pGet pSet posEpoch posEq posIdx posSender posTy
  senderOfE sendsInE validGuessE)
open CryptoGames.SM.Construction (Header bucketAuthCfgEC healEpoch)
open CryptoGames.SM.Engine (cAcceptE cChallContainsE cDeleteE cGsEpoch cGsMaxAcc cGsSetStP
  cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin cInTransitE cMustBeCorrectE cRecCt cRecMsg cRecPos
  cRecTy cTrivialE commitEC deliverEC esAbort esG esH esMk esSetG esSetH esTy hdrCtEqE injectEC
  optNatLit optTEqE vRecvC vRecvStep1C vpId vpMk vpRoot vpSetVR vpTblTy vpTcur vpTcurNat vpVR
  vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf vecU8)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp B BV128
  BV256 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT fig8CtV fig8HdrT fig8SmCodec
  fsRecvStT fsRrDec fsRrT fsSendStT fsaeadHeaderIface lctT lctV liftRen lpubOfV lpubT lpubV
  partyToBool toLEBytes wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthStartRecvC fsMultiBucketHsTy fsMultiBucketRedEsTy
  fsMultiBucketSessBookTy fsMultiBucketTransEntryTy fsMultiBucketVpTy fsTransFilterBucketE
  fsTransFindBucketE hooksFSMultiBucketAuthC isHonestHdrMultiBucketE lookupMultiBucketFC mbHsBook
  mbHsCache mbHsGetBookAt mbHsLfWin mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin
  mbHsSetSessionsAt mbHsSetTableAt mbHsTableTbl pbaTableEntryTy pbaTableLookupE postLeakBucketE
  redFSAuthMultiBucketProg regSessMultiBucketE sessionsAppendOneBucketE sessionsIdxOfBucketE
  sessionsLenBucketE sessionsMemBucketE validGuessBucketParAuthE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (ckaRecvExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsRecvExpr prngUpExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold liftEnvFst routerQueryMacro routerStTy
  substExpr substExpr_eval toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift (fsRecvExpr_fits_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_sat_ofCapAndNat fsQC_dl_XQ_le
  fsQC_ij_XQ_le fsQC_prim_XQ_le_opCap fsQC_samplePt_XQ_le_opCap)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length optPtBitsLe ptEncTag
  pureOpSite symTag valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SessOK.liftRe_ret liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxAccSet_fst
  eval_maxAccSet_snd eval_maxN eval_pSet exprFitsW_boolEq exprFitsW_cAcceptE
  exprFitsW_cDeleteE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leN
  exprFitsW_ltOptE exprFitsW_maxAccGet exprFitsW_minN exprFitsW_orE exprFitsW_pGet exprFitsW_pSet
  exprFitsW_posEq exprFitsW_sendsInE exprFitsW_validGuessE foldr_filter_length_le foldr_filter_mem)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_callPureMacroAux liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_findB liftReE_fst
  liftReE_inl liftReE_inr liftReE_ite liftReE_letE liftReE_lt liftReE_mulK liftReE_nat liftReE_nil
  liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some liftReE_sub liftReE_tget
  liftReE_tset liftReE_var qFree_extract)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd aEnc_bv_len_bv256
  aEnc_bv_len_u32 aEnc_plain_len ckaRecvExpr_ok encode_idKey_length encode_opt_bv_length
  encode_opt_bytes_le eqEExpr_ok eqMExpr_ok eqPtExpr_ok fitsBytesHead_bytes fitsBytesHead_io
  fitsBytesHead_plain fits_mono fsInitRecvExpr_ok prngUpExpr_ok sessOpTag_len_grp
  sessOpTag_len_ptEnc sessOpTag_len_sym_hmac1 sessOpTag_len_sym_nonHmac valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (exprOps_false_compilePureAuxExpr
  liftReE_foldrB liftReE_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fig8QinVal_of_slice
  fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (SubstOK.of_false env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprFitsW_substExpr exprWork_of_noOpExpr isWireOnly
  isWireOnly_envFst2 isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  liftQFree_of_noOpExpr mkHandle5Arm noOpExpr noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly
  sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_nat_length_le_of_lt_pow
  encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  LocalRouterOut RouterRInv SubstSrcOK.query_router_noOp SubstSrcOK.sample_bv256_fsMulti envTop3
  fig8Ct_in_unpack fsAuthCapIn fsAuthCapK fsMultiCodEq fsMultiDomEq isWireOnly_envTop3
  lPubOfExpr_eval_bytes_sum_le localRouterOut_dl_idx_le localRouterOut_ij_idx_le
  mkHandle5Arm_dl_substOK mkHandle5Arm_ij_substOK trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv RouterStInv.mono
  le_maxWNat_of_fits lpubShp maxWNat ofCaps wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fs_gsuppFiniteAll_opCap)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ## §1. Wire-Substitution `liftReE` Invariance (`SessOK.liftReE_substWire`) -/

section SubstWire

export AutoSessRestRouter (substComp wireEval_substComp substExpr_congr substExpr_renameM_eq
  evalEnvMap_inlOpsE)
export AutoSessRestRouter (liftReE_substExpr_of_wire isWireOnly_liftEnv2
  envFitsW_evalEnvMap_of_wire SessOK.substComp_wire SessOK.liftReE_substWire)

/-- Fast-path `SessOK` at budget `0` on `liftReE … (compilePureAuxExpr M e)` when `noOpExpr e`. -/
theorem liftReE_pureAux_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 := by
  have hcNo := noOpExpr_compilePureAuxExpr M e heNo
  exact SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hcNo) hFit hPost
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hcNo ρ))

/-- Source-level `SubstSrcOK.ret_src`: lifts an unsubstituted `liftReE (compilePureAuxExpr M e)`
`SessOK` certificate directly to `SubstSrcOK … (.ret e)` across any `isWireOnly` `envMap` & `rExpr`. -/
theorem SubstSrcOK.ret_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q₀ : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    {e : Expr O₁ Γ t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (he : SessOK w enc A Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      Q₀ B)
    (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hQ : ∀ ρ y, P ρ → Q₀ (evalEnvMap envMap ρ) y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ret e) Q B := by
  have hrNo := noOpExpr_of_isWireOnly rExpr hr
  have hrSess : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 rExpr)
      (fun ρ rv => rv = rExpr.eval ρ) 0 :=
    SessOK.liftRe_ret rExpr (liftQFree_of_noOpExpr rExpr hrNo)
      (fun ρ _ _ => exprFitsW_of_isWireOnly w enc rExpr hr ρ)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ rExpr hrNo ρ))
  have heSub := SessOK.liftReE_substWire envMap henv he hP (fun _ _ _ h => h)
  exact (SubstSrcOK.ret (SessOK.liftReE_pair _ rExpr heSub hrSess)).conseq
    (fun _ h => h)
    (fun ρ ⟨y, rv⟩ hp ⟨hq, hrv⟩ => by subst hrv; exact hQ ρ y hp hq)
    (Nat.add_zero B).le

/-- Source-level `SubstSrcOK.ite_src`: lifts an unsubstituted `liftReE (compilePureAuxExpr M b)`
`SessOK` certificate directly to `SubstSrcOK … (.ite b c d)` across any `isWireOnly` `envMap`. -/
theorem SubstSrcOK.ite_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop} {Qb₀ : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {P : Env Δ → Prop} {Qb : Env Δ → Bool → Prop}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {Bb Bc Bd : ℕ}
    {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hb : SessOK w enc A Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M b))
      Qb₀ Bb)
    (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hQb : ∀ ρ bv, P ρ → Qb₀ (evalEnvMap envMap ρ) bv → Qb ρ bv)
    (hc : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ Qb ρ true) c Q Bc)
    (hd : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ Qb ρ false) d Q Bd) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ite b c d) Q (Bb + max Bc Bd) :=
  .ite (SessOK.liftReE_substWire envMap henv hb hP hQb) hc hd

/-- Source-level `SubstSrcOK.caseOpt_src`. -/
theorem SubstSrcOK.caseOpt_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe₀ : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {P : Env Δ → Prop} {Qe : Env Δ → Option (mapTy M.fSort a).denote → Prop}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {Be Bn Bs : ℕ}
    {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (he : SessOK w enc A Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      Qe₀ Be)
    (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hQe : ∀ ρ ev, P ρ → Qe₀ (evalEnvMap envMap ρ) ev → Qe ρ ev)
    (hn : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ Qe ρ none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr) (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseOpt e n s) Q
      (Be + max Bn Bs) :=
  .caseOpt (SessOK.liftReE_substWire envMap henv he hP hQe) hn hs

/-- Source-level `SubstSrcOK.caseSum_src`. -/
theorem SubstSrcOK.caseSum_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe₀ : Env (mapCtx M.fSort auxT Γ) →
      ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {P : Env Δ → Prop}
    {Qe : Env Δ → ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {Be Bl Br : ℕ}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (he : SessOK w enc A Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      Qe₀ Be)
    (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hQe : ∀ ρ ev, P ρ → Qe₀ (evalEnvMap envMap ρ) ev → Qe ρ ev)
    (hl : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr) (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) l
      (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := b :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr) (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) r
      (fun ρ' y => Q (envTl ρ') y) Br) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseSum e l r) Q
      (Be + max Bl Br) :=
  .caseSum (SessOK.liftReE_substWire envMap henv he hP hQe) hl hr

/-- Attaches `ValFitsW w enc` automatically to any `SubstSrcOK` postcondition via `SessOK.valFitsW`. -/
theorem SubstSrcOK.withValFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {B : ℕ} {c : Comp O₁ I₁ Γ t}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c
      (fun ρ y => Q ρ y ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) y) B :=
  .direct (.direct ⟨h.substOK.sessOK.fits,
    fun ρ hp hρ y hy => ⟨h.substOK.sessOK.post ρ hp hρ y hy, h.substOK.sessOK.valFitsW hp hρ hy⟩,
    h.substOK.sessOK.dyn⟩)

/-- Lifts `henv : ∀ v, isWireOnly (envMap v) = true` across any `SubstSrcOK` step `h`, fixing `{a, rStTy}`
automatically without manual type annotations. -/
theorem henv_after {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {B : ℕ} {c : Comp O₁ I₁ Γ t}
    (_ : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B)
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT (t :: Γ)) u),
      isWireOnly (liftEnvFst (a := mapTy M.fSort t) (rStTy := rStTy) envMap v) = true :=
  isWireOnly_liftEnvFst henv

theorem isWireOnly_wk_var0_snd {S : Sig} {O : Ops S} {a b : Ty S} {Δ : List (Ty S)} :
    isWireOnly (.snd (.var .zero) : Expr O (.prod a b :: Δ) b) = true := rfl

abbrev EnvOfHenv {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (_ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) : Type :=
  Env Δ

abbrev envMapOfHenv {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (_ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄, Var Γ u → Expr O Δ u :=
  envMap

theorem intro_henv1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapTy M.fSort a :: Δ) rStTy}
    {P : Env (mapTy M.fSort a :: Δ) → Prop}
    {Q : Env (mapTy M.fSort a :: Δ) → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {B : ℕ} {c : Comp O₁ I₁ (a :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (k : (∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT (a :: Γ)) u),
      isWireOnly (liftEnv1 (a := mapTy M.fSort a) envMap v) = true) →
      SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap) rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap) rExpr P c Q B :=
  k (isWireOnly_liftEnv1 henv)

theorem intro_henvFst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (.prod (mapTy M.fSort a) rStTy :: Δ) rStTy}
    {P : Env (.prod (mapTy M.fSort a) rStTy :: Δ) → Prop}
    {Q : Env (.prod (mapTy M.fSort a) rStTy :: Δ) → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {B : ℕ} {c : Comp O₁ I₁ (a :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (k : (∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT (a :: Γ)) u),
      isWireOnly (liftEnvFst (a := mapTy M.fSort a) (rStTy := rStTy) envMap v) = true) →
      SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ)
        (liftEnvFst (a := mapTy M.fSort a) (rStTy := rStTy) envMap) rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ)
      (liftEnvFst (a := mapTy M.fSort a) (rStTy := rStTy) envMap) rExpr P c Q B :=
  k (isWireOnly_liftEnvFst henv)

theorem SubstSrcOK.of_pre_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {B B' : ℕ} {c : Comp O₁ I₁ Γ t}
    (P' : Env Δ → Prop)
    (hP : ∀ ρ, P ρ → P' ρ)
    (hB : B' ≤ B)
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P' c Q B') :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B :=
  SubstSrcOK.conseq h hP (fun _ _ _ hq => hq) hB

/-- Fast-path `SubstSrcOK.ret_noOp` at budget `0` when `noOpExpr e = true`. -/
theorem SubstSrcOK.ret_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {e : Expr O₁ Γ t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr M e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ret e) Q 0 := by
  have hPairNo : noOpExpr (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr) = true := by
    simp only [noOpExpr, Bool.and_eq_true]
    exact ⟨RedFSAuthBody.noOpExpr_substExpr envMap (fun _ v => noOpExpr_of_isWireOnly _ (henv v))
        (compilePureAuxExpr M e) (noOpExpr_compilePureAuxExpr M e heNo),
      noOpExpr_of_isWireOnly _ hr⟩
  exact SubstSrcOK.ret (SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo)
    (fun ρ hp hρ =>
      ⟨exprFitsW_substExpr w enc envMap (compilePureAuxExpr M e) ρ
        (fun _ v => exprFitsW_of_isWireOnly w enc _ (henv v) ρ) (hFit ρ hp hρ),
       exprFitsW_of_isWireOnly w enc rExpr hr ρ⟩)
    (fun ρ hp _ => by dsimp only [Expr.eval]; rw [substExpr_eval]; exact hPost ρ hp)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ)))

/-- Fast-path `SubstSrcOK.ite_noOp` (`max Bc Bd` cost) when `noOpExpr b = true`. -/
theorem SubstSrcOK.ite_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bc Bd : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hbNo : noOpExpr b = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M b) (evalEnvMap envMap ρ))
    (hc : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval (evalEnvMap envMap ρ) = true) c Q Bc)
    (hd : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval (evalEnvMap envMap ρ) = false) d Q Bd) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ite b c d) Q (max Bc Bd) := by
  have hbSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M b)) = true :=
    RedFSAuthBody.noOpExpr_substExpr envMap (fun _ v => noOpExpr_of_isWireOnly _ (henv v))
      (compilePureAuxExpr M b) (noOpExpr_compilePureAuxExpr M b hbNo)
  have hbSess : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap (compilePureAuxExpr M b)))
      (fun ρ bv => (compilePureAuxExpr M b).eval (evalEnvMap envMap ρ) = bv) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hbSubNo)
      (fun ρ hp hρ =>
        exprFitsW_substExpr w enc envMap (compilePureAuxExpr M b) ρ
          (fun _ v => exprFitsW_of_isWireOnly w enc _ (henv v) ρ) (hFit ρ hp hρ))
      (fun ρ _ _ => (substExpr_eval envMap (compilePureAuxExpr M b) ρ).symm)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hbSubNo ρ))
  exact (SubstSrcOK.ite hbSess hc hd).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- Fast-path `SubstSrcOK.caseOpt_noOp` (`max Bn Bs` cost) when `noOpExpr e = true`. -/
theorem SubstSrcOK.caseOpt_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bn Bs : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hn : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseOpt e n s) Q
      (max Bn Bs) := by
  have heSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M e)) = true :=
    RedFSAuthBody.noOpExpr_substExpr envMap (fun _ v => noOpExpr_of_isWireOnly _ (henv v))
      (compilePureAuxExpr M e) (noOpExpr_compilePureAuxExpr M e heNo)
  have heSess : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap (compilePureAuxExpr M e)))
      (fun ρ ev => (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) = ev) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ heSubNo)
      (fun ρ hp hρ =>
        exprFitsW_substExpr w enc envMap (compilePureAuxExpr M e) ρ
          (fun _ v => exprFitsW_of_isWireOnly w enc _ (henv v) ρ) (hFit ρ hp hρ))
      (fun ρ _ _ => (substExpr_eval envMap (compilePureAuxExpr M e) ρ).symm)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ heSubNo ρ))
  exact (SubstSrcOK.caseOpt heSess hn hs).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- Fast-path `SubstSrcOK.caseSum_noOp` (`max Bl Br` cost) when `noOpExpr e = true`. -/
theorem SubstSrcOK.caseSum_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bl Br : ℕ} {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hl : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ')) l
      (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := b :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ')) r
      (fun ρ' y => Q (envTl ρ') y) Br) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseSum e l r) Q
      (max Bl Br) := by
  have heSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr M e)) = true :=
    RedFSAuthBody.noOpExpr_substExpr envMap (fun _ v => noOpExpr_of_isWireOnly _ (henv v))
      (compilePureAuxExpr M e) (noOpExpr_compilePureAuxExpr M e heNo)
  have heSess : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap (compilePureAuxExpr M e)))
      (fun ρ ev => (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) = ev) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ heSubNo)
      (fun ρ hp hρ =>
        exprFitsW_substExpr w enc envMap (compilePureAuxExpr M e) ρ
          (fun _ v => exprFitsW_of_isWireOnly w enc _ (henv v) ρ) (hFit ρ hp hρ))
      (fun ρ _ _ => (substExpr_eval envMap (compilePureAuxExpr M e) ρ).symm)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ heSubNo ρ))
  exact (SubstSrcOK.caseSum heSess hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

end SubstWire

/-! ## §2. Concrete `fsQC` (`opCap`) `PrimQueryBnd` & `fsRecvExpr_fsQC` -/

section FsQCOps

private theorem fsQC_prim_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (so : SessionPrim.SessOp)
    (hTag : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := fsaeadHeaderIface ℓ Pt) g = some so)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).dom g).denote)
    (L B : ℕ)
    (hLen : (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)).toQ g x)).length ≤ L)
    (hB : 97 * L + (3002 * Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap ℓ so + w + 8000) ≤ B) :
    (sessDynKit (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      hWin.1 hWin.2 RAMMacros.none
      (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
        C K Dh encPt encT decT lam)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W.q g x ≤ B :=
  (fsQC_prim_XQ_le_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) n q
    g so hTag x).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 97 hLen) _).trans hB)

private theorem primSumInl_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (so : SessionPrim.SessOp) (x : SessionPrim.SessOp.Dom ℓ Pt so) {L : ℕ}
    (h : (BitCodec.encode so).length + (BitCodec.encode (α := SessionPrim.SessOp.Dom ℓ Pt so) x).length + 1 ≤ L) :
    (BitCodec.encode (Sum.inl ⟨so, x⟩ : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ L := by
  rw [encode_sum_inl, List.length_cons]
  have hql : (BitCodec.encode (⟨so, x⟩ : SessionPrim.SessPrimQuery ℓ Pt)).length =
      (BitCodec.encode so).length + (BitCodec.encode (α := SessionPrim.SessOp.Dom ℓ Pt so) x).length :=
    List.length_append
  omega

/-- Explicit per-tag `PrimQueryBnd` on `(sessDynKit … fsQC).W` under `SessOpAnsCap.fsSessQueryCode_opCap`:
fixed-size primitive/sampler tags pay `sessOpAnsCap = 1024` (`0 * ℓ`, `0 * n`), while
variable-length symmetric tags pay `sessOpAnsCap = 18 * ℓ + 2 ^ 14`. -/
@[expose] noncomputable def primQueryBnd_fsQC {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (sessDynKit (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
        hWin.1 hWin.2 RAMMacros.none
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
          C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n q)).W where
  qPtEnc := 3002 * 1024 + w + 90000
  qHmac1 := 3002 * 1024 + w + 40000
  qDerive := 3002 * 1024 + w + 66000
  qAesEnc := 776 * ℓ + 3002 * (18 * ℓ + 2 ^ 14) + w + 50000
  qSigEncBase := 3002 * (18 * ℓ + 2 ^ 14) + w + 125000
  qSigEncSlope := 873
  qMacBase := 3002 * 1024 + w + 90000
  qMacSlope := 873
  qAesDecBase := 3002 * (18 * ℓ + 2 ^ 14) + w + 50000
  qAesDecSlope := 873
  qPtBase := 3002 * 1024 + w + 13000
  qPtLam := 3002 * 1024 + w + 13000
  qPtDh := 3002 * 1024 + w + 112000
  qExtractPrf := 3002 * 1024 + w + 112000
  qRootExpand := 3002 * 1024 + w + 38000
  qPtEq := 3002 * 1024 + w + 162000
  qSamplePt := 149 * 1024 + w + 2000
  ok_pure _ _ := le_rfl
  ok_ptEnc x := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩) .ptEnc rfl x 809 _
      (primSumInl_len_le .ptEnc x (by have := sessOpTag_len_ptEnc; have := hPt x; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_hmac1 ck bs hbs := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op 1))))), rfl⟩) (.sym (.hmacSha256Op 1)) rfl (ck, bs) 310 _
      (primSumInl_len_le (.sym (.hmacSha256Op 1)) (ck, bs) (by
        have := sessOpTag_len_sym_hmac1; have := encode_bitVec_length ck; have := bv8List_encode_length bs
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_derive := fun ⟨seed, idx, salt⟩ => by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))), rfl⟩) (.sym .deriveMsgKeys) rfl (seed, idx, salt) 590 _
      (primSumInl_len_le (.sym .deriveMsgKeys) (seed, idx, salt) (by
        have := sessOpTag_len_sym_nonHmac .deriveMsgKeys (fun _ h => by cases h)
        have := encode_bitVec_length seed; have := encode_bitVec_length idx; have := encode_opt_bv_length salt
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_aesEnc := fun ⟨k, iv, m⟩ => by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) (.sym .aes256CbcEnc) rfl (k, iv, m) (8 * ℓ + 430) _
      (primSumInl_len_le (.sym .aes256CbcEnc) (k, iv, m) (by
        have := sessOpTag_len_sym_nonHmac .aes256CbcEnc (fun _ h => by cases h)
        have := encode_bitVec_length k; have := encode_bitVec_length iv; have := encode_plain_length ℓ m
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_sigEnc := fun ⟨ver, rk, cnt, prev⟩ ct pq addr idA idB mk => by
    have hoaddr : OuterDFPrngOps.optBytesLen addr = optBytesLen addr := by cases addr <;> rfl
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩) (.sym .signalMsgEncode) rfl
      ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk) (9 * (ct.length + pq.length + optBytesLen addr) + 1200) _
      (primSumInl_len_le (.sym .signalMsgEncode) ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk) (by
        have := sessOpTag_len_sym_nonHmac .signalMsgEncode (fun _ h => by cases h)
        have := bv8List_encode_length ct; have := bv8List_encode_length pq; have := encode_opt_bytes_le addr
        have := encode_bitVec_length ver; have := encode_publicKey_length rk; have := encode_bitVec_length cnt
        have := encode_bitVec_length prev; have := encode_idKey_length idA; have := encode_idKey_length idB
        have := encode_bitVec_length mk
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_mac wire addr idA idB mk := by
    have hoaddr : OuterDFPrngOps.optBytesLen addr = optBytesLen addr := by cases addr <;> rfl
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩) (.sym .signalMsgVerifyMac) rfl
      (wire, addr, idA, idB, mk) (9 * (wire.length + optBytesLen addr) + 820) _
      (primSumInl_len_le (.sym .signalMsgVerifyMac) (wire, addr, idA, idB, mk) (by
        have := sessOpTag_len_sym_nonHmac .signalMsgVerifyMac (fun _ h => by cases h)
        have := bv8List_encode_length wire; have := encode_opt_bytes_le addr
        have := encode_idKey_length idA; have := encode_idKey_length idB; have := encode_bitVec_length mk
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_aesDec k iv ct := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (.sym .aes256CbcDec) rfl
      (k, iv, ct) (9 * ct.length + 430) _
      (primSumInl_len_le (.sym .aes256CbcDec) (k, iv, ct) (by
        have := sessOpTag_len_sym_nonHmac .aes256CbcDec (fun _ h => by cases h)
        have := encode_bitVec_length k; have := encode_bitVec_length iv; have := bv8List_encode_length ct
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_ptBase x := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .ptBase)), rfl⟩) (.grp .ptBase) rfl x 41 _
      (primSumInl_len_le (.grp .ptBase) x (by have := sessOpTag_len_grp .ptBase; have := encode_unit_length x; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_ptLam x := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .ptLam)), rfl⟩) (.grp .ptLam) rfl x 41 _
      (primSumInl_len_le (.grp .ptLam) x (by have := sessOpTag_len_grp .ptLam; have := encode_unit_length x; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_ptDh := fun ⟨sk, p⟩ => by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .ptDh)), rfl⟩) (.grp .ptDh) rfl (sk, p) 1065 _
      (primSumInl_len_le (.grp .ptDh) (sk, p) (by
        have := sessOpTag_len_grp .ptDh; have := hPt p; have := encode_bitVec_length sk
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_extractPrf := fun ⟨sk, p⟩ => by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .extractPrfTag)), rfl⟩) (.grp .extractPrfTag) rfl (sk, p) 1065 _
      (primSumInl_len_le (.grp .extractPrfTag) (sk, p) (by
        have := sessOpTag_len_grp .extractPrfTag; have := hPt p; have := encode_bitVec_length sk
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_rootExpand x := by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .rootExpandPrg)), rfl⟩) (.grp .rootExpandPrg) rfl x 297 _
      (primSumInl_len_le (.grp .rootExpandPrg) x (by have := sessOpTag_len_grp .rootExpandPrg; have := encode_bitVec_length x; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_ptEq := fun ⟨a, b⟩ => by
    exact fsQC_prim_le hWin hLawfulPt C K Dh encPt encT decT lam
      (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (.grp .ptEq) rfl (a, b) 1580 _
      (primSumInl_len_le (.grp .ptEq) (a, b) (by
        have := sessOpTag_len_grp .ptEq; have := hPt a; have := hPt b
        dsimp only [SessionPrim.SessOp.Dom]; simp only [encode_prod_length]; omega))
      (by dsimp only [Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap]; omega)
  ok_samplePt := fun () =>
    fsQC_samplePt_XQ_le_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) n q

private theorem dummyKey_vecU8_len : (vecU8 dummyKey.bytes).length = 32 := by
  simp [vecU8, CryptoVerification.E2E.toU8, dummyKey.bytes.toList_length]

/-- Concrete `SessOK` wrapper for `fsRecvExpr B0 B` under any `PrimQueryBnd` (combining
`Fig8CkaFsRecvLift.fsRecvExpr_sessOK` so `c0.1` needs **no** `< 2 ^ 60` bound at `w = 192`!). -/
theorem fsRecvExpr_of_primQueryBnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (B0 B wLen : ℕ)
    (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) (hB : Fits w B)
    (hHead : FitsBytesHead w ℓ (2 * wLen + 80)) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe 768 hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
        25001 * (2 * qb.qHmac1 + 20000) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000) := by
  refine (fsRecvExpr_fits_sessOK (ptCap := 768) (wLen := wLen) hw B0 B hB0 hB01 hB
    (fitsBytesHead_plain hw hHead)
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (bLitC := 10000) (bLitM := 10000) (bHmac := qb.qHmac1) (bBvEq := 10000)
    (bLit8 := 28000) (bApp0 := 1377 * (2 * (wLen / 32)) + 16000)
    (bParse := 1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000)
    (bU32Lit := 5000) (bDerive := qb.qDerive) (bU64Le := 16000)
    (bAppTag := 1377 * (2 * (wLen / 32)) + 16000)
    (bPkLit := 95000) (bPkOf := 65000) (bPtEnc := qb.qPtEnc)
    (bU8Lit := 5000) (bU8Eq := 8000) (bPkEq := 12000) (bU32Eq := 8000) (bU32OfNat := 5000)
    (bJoint := 1377 * ((wLen + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
      qb.qMacBase + qb.qAesDecBase + 180000)
    (OuterDFPrngOps.qb_bytesLit1_le qb _) (OuterDFPrngOps.qb_bytesLit1_le qb _)
    (fun ck s hs => qb.ok_hmac1 ck s hs.le)
    (fun p => OuterDFPrngOps.qb_bv256Eq_le qb p)
    (OuterDFPrngOps.qb_bytesLit8_le qb)
    (fun ser hser => OuterDFPrngOps.qb_bytesAppend8_le qb ser (List.replicate 8 0#8) hser List.length_replicate)
    (fun ser hser => OuterDFPrngOps.qb_signalMsgParse_le qb ser hser)
    (OuterDFPrngOps.qb_u32Lit0_le qb)
    (fun x => qb.ok_derive x)
    (fun tag => OuterDFPrngOps.qb_u64LeBytes_le qb tag)
    (fun ser tag hser => OuterDFPrngOps.qb_bytesAppend8_le qb ser (toLEBytes 8 tag) hser
      (Computational.Proofs.ReductionDsl.Fig8Atomic.toLEBytes8_length tag))
    (OuterDFPrngOps.qb_pbytesLit32_le qb _ dummyKey_vecU8_len)
    (OuterDFPrngOps.qb_pkOfPbytes_le qb _ dummyKey_vecU8_len)
    (fun p _ => qb.ok_ptEnc p)
    (OuterDFPrngOps.qb_u8Lit_le qb currentVersion)
    (fun p => OuterDFPrngOps.qb_u8Eq_le qb p)
    (fun p => OuterDFPrngOps.qb_pkEq_le qb p)
    (fun p => OuterDFPrngOps.qb_u32Eq_le qb p)
    (fun n hn => by
      have hn192 : n < 2 ^ 192 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw192)
      have hbt : ReductionDsl.bits n ≤ 192 := by
        dsimp only [ReductionDsl.bits]; by_cases h0 : n = 0
        · subst h0; simp
        · have := Nat.log_lt_of_lt_pow h0 hn192; omega
      have h := qb.ok_pure .u32OfNat n
      have hc : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
      have hs : compSz ℓ Pt w .u32OfNat n = ReductionDsl.bits n / 256 + 2 := rfl
      have hdiv : ReductionDsl.bits n / 256 = 0 := by omega
      rw [hc, hs, hdiv] at h; exact h.trans (by omega))
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum _ _ =>
      OuterDFPrngOps.qb_aeadDec_joint_le qb ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum)).conseq
    (fun _ h => h) (fun _ _ _ h => h) ?_
  have hJ : maxForwardJumps + 1 = 25001 := rfl
  rw [hJ]; omega

end FsQCOps

end Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire
