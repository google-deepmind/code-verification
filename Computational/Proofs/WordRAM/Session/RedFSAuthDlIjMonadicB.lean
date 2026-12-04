/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import FsAnsPred, FsSiteD, Fs*Raw, and fsMapSamp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicA  -- proof-setup: allow-public-import sibling shard of RedFSAuthDlIj; shared definitions appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import LocalRouterIn and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK appears in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# `#47 redFSAuth` Monadic `SubstSrcOK` Part B (`Session/RedFSAuthDlIjMonadicB`, C7C)

**Not trusted.** §3b Part B (`fsRecv`, `vRecvC_ok`, `commitEC_ok`) for `#47 redFSAuth` (Shard 4/5 of `RedFSAuthDlIj`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE maxAccGet maxAccSet maxN pGet pSet posEpoch posIdx posTy)
open CryptoGames.SM.Engine (cAcceptE cDeleteE cGsEpoch cGsMaxAcc cGsSt cGsTL cGsTrans cGsTy
  cGsWin commitEC esAbort esG esH esMk esTy vRecvC vpId vpMk vpRoot vpSetVR vpTcur vpTcurNat
  vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif Comp Env Expr IdKey PlainT Ty UniformSamplerTag Var
  atomicFig8Ops atomicSig fig8HdrT fsRecvStT fsaeadHeaderIface lctT lpubOfV lpubT)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicB

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsTransFilterBucketE fsTransFindBucketE hooksFSMultiBucketAuthC
  mbHsBook mbHsCache mbHsGetBookAt mbHsLfWin mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin
  mbHsTableTbl)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsaeadMultiAtomicIface liftEnv1 liftEnvFst routerQueryMacro
  routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsBookEntRaw FsCacheEntRaw
  FsGsRaw FsHsRaw FsRecRaw FsRecvTupRaw FsSiteD FsTblEntRaw FsTransEntRaw FsVpRaw fsMapSamp
  sBind sCaseOpt sCaseSum sIte sRet sRetSrc sWithFitsConseq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxAccSet_fst
  eval_maxAccSet_snd exprFitsW_cAcceptE exprFitsW_healedByE exprFitsW_orE exprFitsW_pSet
  exprFitsW_sendsInE foldr_filter_length_le foldr_filter_mem)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_pair liftReE_some liftReE_tset)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd fits_mono)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_of_noOps)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst noOpExpr noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicA (SrcOOM SrcSigM cGsSetStP_vp_mem
  cpa_maxAccSet env_cons_eta env_cons_get_succ env_cons_get_zero env_eta2 env_eta3
  evalEnvMap_liftEnv1_eq evalEnvMap_liftEnvFst_eq eval_cpa_bool eval_cpa_cGsFields eval_cpa_cGsMk
  eval_cpa_cGsSetStP eval_cpa_esMk eval_cpa_fst eval_cpa_inl eval_cpa_letE eval_cpa_maxAccGet
  eval_cpa_maxN eval_cpa_none eval_cpa_pGet eval_cpa_pSet eval_cpa_pair eval_cpa_snd eval_cpa_some
  eval_cpa_unit eval_cpa_v0 eval_cpa_v1 eval_cpa_v2 eval_cpa_v3 eval_cpa_v4 eval_cpa_v5
  eval_cpa_v7 eval_var0_snd_eq eval_wk1_var0_snd_eq eval_wk2_var0_snd_eq eval_wk3_var0_snd_eq
  exprFitsW_compile_wire exprFitsW_mbHsGetBookAt fsRecvBudget fsRecv_cs_some_post
  fsRecv_lfWin_post isWireOnly_exprWk1 matchedBucket_ok mbHsGetBookAt_eval_bounds
  query_router_fsBnd sessOK_noOp_const startRecvBudget vRecvStep1C_ok)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure (FsAuthStepBudget FsGsTy FsHsTy
  FsVpTy GsInv MbHsInv MsgOutOK SrcOO VpInv fsBnd fsReceiveOp_ok fsTransFilterBucketE_ok
  mkFsBundle msgOutOK_of_trans nodup_map_sum_update_le on_mkFsBundle)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (EnvOfHenv SubstSrcOK.caseOpt_src
  SubstSrcOK.ite_src SubstSrcOK.of_pre_le SubstSrcOK.ret_src SubstSrcOK.withValFitsW envMapOfHenv
  henv_after intro_henv1 intro_henvFst isWireOnly_wk_var0_snd)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv le_maxWNat_of_fits maxWNat
  ofCaps wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)

section MonadicCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

attribute [local simp] env_cons_get_zero env_cons_get_succ

/-- Bundled router-query contract hypotheses shared across `fsRecv`, `vRecvC`, `deliverEC`, and
`injectEC` (shard-internal helper bundle). -/
structure RouterDlIjCert (n q qep' qR sIdxTarget : ℕ) (stage la : Bool)
    (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0)
    (Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop)
    (QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop)
    (QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop)
    (qB : FSHdrTag → ℕ) where
  hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdxTarget qR RInv QPre QPost qB
  hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r
  hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r
  hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
    x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x
  hQPre_dl : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote,
    x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 →
    Fits w x.2.1.1 → (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl x.2 → QPre .dl u x
  hQPre_ij : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote,
    x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 →
    Fits w x.2.1.1 → (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij x.2 → QPre .ij u x
  hQPost_dl : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) y1,
    (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
    QPost .dl u x y1 →
    ∀ idx mo, y1 = some (.inr (idx, mo)) →
      idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
      (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg)
  hQPost_ij : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) y1,
    (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
    QPost .ij u x y1 →
    ∀ idx mo, y1 = some (.inr (idx, mo)) →
      idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
      (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg)

private theorem ser_len_of_sessQueryMaxF8 {ℓ n : ℕ} (ser : Bytes)
    (hser : (BitCodec.encode ser).length ≤ sessQueryMaxF8 ℓ n) :
    ser.length ≤ n + 4 * ℓ + 2 ^ 20 := by
  rw [bv8List_encode_length] at hser
  dsimp only [sessQueryMaxF8] at hser
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [hc22] at hser; rw [hc20]; omega

private abbrev MbHsRawInv (ℓ q qep' uTbl uSess uBk : ℕ) (Pt : Type) [BitCodec Pt]
    (h : (FsHsTy ℓ Pt).denote) : Prop :=
  (∀ e ce sIdx, h.1 e = some ce → ce.2.2.2 = some sIdx →
    sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
  (∀ e, (h.2.1 e).length ≤ uTbl) ∧
  (∀ e, (h.2.2.1 e).length ≤ uSess) ∧
  (∀ s bk, h.2.2.2.1 s = some bk →
    bk.2.1 ≤ uBk ∧ bk.2.2.length ≤ uBk ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)

private abbrev InrOutOK (ℓ n q qep' : ℕ) (Pt : Type) [BitCodec Pt]
    (vOut : Option (Option (((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) ×
      (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))))) : Prop :=
  ∀ v' idx mOut, vOut = some (some (v', (idx, mOut))) →
    idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    MsgOutOK ℓ n Pt mOut ∧
    (∀ sIdx'', v' = .inr sIdx'' → sIdx'' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
    (∀ rs', v' = .inl rs' → False)

private abbrev FsInrPre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ2 : Env (mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let sIdx' := envHd ρ2
  let tup := (envHd (envTl ρ2)).1
  let r1 := (envHd (envTl ρ2)).2
  MbHsInv (w := w) q qep' (used + 1) (used + 1) used tup.1 ∧
  (∀ x, tup.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
  sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧
  Fits w tup.2.2.2.2.1.1 ∧
  (BitCodec.encode tup.2.2.2.2.2.1.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
  Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) tup.2.2.2.2.2.1 ∧
  (∀ r, tup.2.2.2.2.2.2 = some r →
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
  RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) r1

private abbrev FsAfter1Pre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ3 : Env (.prod (mapTy (fSortCKA ℓ Pt) (.prod .bool (FsHsRaw ℓ Pt) : Ty (SrcSigM ℓ Pt)))
        (routerStTy ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let h1 := (envHd ρ3).1.2
  let r2 := (envHd ρ3).2
  let sIdx' := envHd (envTl ρ3)
  let tup := (envHd (envTl (envTl ρ3))).1
  MbHsInv (ℓ := ℓ) (Pt := Pt) (w := w) q qep' (used + 1) (used + 1) used tup.1 ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) (w := w) q qep' (used + 1) (used + 1) used h1 ∧
  RouterStInv (fsAuthCapK ℓ) (2 * used + 1) (maxWNat w) r2 ∧
  sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧
  Fits w tup.2.2.2.2.1.1 ∧
  (BitCodec.encode tup.2.2.2.2.2.1.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
  Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) tup.2.2.2.2.2.1 ∧
  (∀ r, tup.2.2.2.2.2.2 = some r →
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ)

private abbrev FsAfter2Pre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ6 : Env (mapTy (fSortCKA ℓ Pt) (.prod .nat (.opt (.base .msg)) : Ty (SrcSigM ℓ Pt)) ::
      mapTy (fSortCKA ℓ Pt) (.sum .unit (.prod .nat (.opt (.base .msg))) : Ty (SrcSigM ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt)
        (.opt (.sum .unit (.prod .nat (.opt (.base .msg)))) : Ty (SrcSigM ℓ Pt)))
        (routerStTy ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (.prod .bool (FsHsRaw ℓ Pt) : Ty (SrcSigM ℓ Pt)))
        (routerStTy ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let msgIdx := (envHd ρ6).1
  let mo' := (envHd ρ6).2
  let r3 := (envHd (envTl (envTl ρ6))).2
  let h1 := (envHd (envTl (envTl (envTl ρ6)))).1.2
  let sIdx' := envHd (envTl (envTl (envTl (envTl ρ6))))
  let tup := (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1
  MbHsInv (w := w) q qep' (used + 1) (used + 1) used tup.1 ∧
  MbHsInv (w := w) q qep' (used + 1) (used + 1) used h1 ∧
  RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r3 ∧
  sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧
  (BitCodec.encode tup.2.2.2.2.2.1.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
  msgIdx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
  (∀ msg, mo' = some msg → MsgOutOK ℓ n Pt msg) ∧
  (∀ r, tup.2.2.2.2.2.2 = some r →
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ)

private theorem fsRecv_inr_outE_eval {n q qep' qR B0 : ℕ}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (msgIdx : ℕ)
    (mo' : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (v1 : Unit ⊕ (ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))
    (v2 : Option (Unit ⊕ (ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))))
    (v3 : Bool × (FsHsTy ℓ Pt).denote)
    (sIdx' : ℕ)
    (hsIdx : sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (hIdxB : msgIdx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat)
    (hMoPost : ∀ msg, mo' = some msg → MsgOutOK ℓ n Pt msg) :
    let inrCtx : List (Ty (SrcSigM ℓ Pt)) :=
      .prod .nat (.opt (.base .msg)) ::
        .sum .unit (.prod .nat (.opt (.base .msg))) ::
        .opt (.sum .unit (.prod .nat (.opt (.base .msg)))) ::
        .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let outE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) inrCtx
        (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) :=
      .caseOpt (.snd .v0)
        (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))
          .none (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (CryptoGames.SM.Engine.cRecMsg .v0))))))
        (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0))))
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    ∀ (tup : (mapTy M.fSort (FsRecvTupRaw ℓ Pt)).denote)
      (ρ_rest : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ)),
      (∀ r, tup.2.2.2.2.2.2 = some r →
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) →
      InrOutOK ℓ n q qep' Pt
        ((compilePureAuxExpr M outE).eval
          (.cons (msgIdx, mo') (.cons v1 (.cons v2 (.cons v3 (.cons sIdx' (.cons tup ρ_rest))))))) := by
  intro inrCtx outE M tup ρ_rest hrec v' idx mOut hOutEq
  cases hMo : mo' with
  | none =>
    cases hRec : tup.2.2.2.2.2.2 with
    | none =>
      simp [outE, M, hMo, hRec, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux,
        Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
    | some r =>
      have hrecR := hrec r hRec
      simp [outE, M, hMo, hRec, CryptoGames.SM.Engine.cRecMsg, compilePureAuxExpr,
        ReductionDsl.MacroLift.mapVarAux, Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
      obtain ⟨rfl, rfl, rfl⟩ := hOutEq
      exact ⟨hIdxB, msgOutOK_of_trans hrecR, fun _ hs => by cases hs; exact hsIdx, fun _ hs => nomatch hs⟩
  | some msg =>
    have hMoM := hMoPost msg hMo
    simp [outE, M, hMo, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux,
      Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
    obtain ⟨rfl, rfl, rfl⟩ := hOutEq
    exact ⟨hIdxB, hMoM, fun _ hs => by cases hs; exact hsIdx, fun _ hs => nomatch hs⟩

private theorem fsRecv_inr_step4_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    let inrCtx : List (Ty (SrcSigM ℓ Pt)) :=
      .prod .nat (.opt (.base .msg)) ::
        .sum .unit (.prod .nat (.opt (.base .msg))) ::
        .opt (.sum .unit (.prod .nat (.opt (.base .msg)))) ::
        .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let envInr :=
      liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.prod .nat (.opt (.base .msg)) : Ty (SrcSigM ℓ Pt)))
        (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum .unit (.prod .nat (.opt (.base .msg))) : Ty (SrcSigM ℓ Pt)))
          (liftEnvFst
            (a := mapTy (fSortCKA ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.base .msg)))) : Ty (SrcSigM ℓ Pt)))
            (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod .bool (FsHsRaw ℓ Pt) : Ty (SrcSigM ℓ Pt)))
              (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)))
                (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt))
                  (rStTy := routerStTy ℓ Pt) envMap)))))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := inrCtx)
      (t := .prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) (FsHsRaw ℓ Pt))
      envInr (exprWk1 (exprWk1 (.snd (.var .zero)))) (FsAfter2Pre w ℓ n q qep' used Pt)
      (.ret
        (.pair
          (.caseOpt (.snd .v0)
            (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))
              .none
              (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (CryptoGames.SM.Engine.cRecMsg .v0))))))
            (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0)))))
          (mbHsSetBookAt (.snd .v3) .v4
            (.pair (.fst (mbHsGetBookAt (.snd .v3) .v4))
              (.pair (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4)))
                (fsTransFilterBucketE (q + 1)
                  (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4)))
                  (.caseOpt
                    (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
                      (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
                        (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
                    (.fst .v0) (.fst .v0))))))))
      (fun _ yh =>
        (∀ e ce sIdx, yh.1.2.1 e = some ce → ce.2.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
        (∀ e, (yh.1.2.2.1 e).length ≤ (used + 1) + 1) ∧
        (∀ e, (yh.1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
        (∀ s bk, yh.1.2.2.2.2.1 s = some bk →
          bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
          ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) yh.2 ∧
        (∀ v' idx mOut, yh.1.1 = some (some (v', (idx, mOut))) →
          idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
          MsgOutOK ℓ n Pt mOut ∧
          (∀ sIdx'', v' = .inr sIdx'' → sIdx'' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
          (∀ rs', v' = .inl rs' → False)))
      (used * (qb.qPtEq + 370000000)) := by
  dsimp only
  let inrCtx : List (Ty (SrcSigM ℓ Pt)) :=
    .prod .nat (.opt (.base .msg)) ::
      .sum .unit (.prod .nat (.opt (.base .msg))) ::
      .opt (.sum .unit (.prod .nat (.opt (.base .msg)))) ::
      .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ
  let envInr : ∀ ⦃u⦄,
      Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) inrCtx) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ u :=
    liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.prod .nat (.opt (.base .msg)) : Ty (SrcSigM ℓ Pt)))
      (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum .unit (.prod .nat (.opt (.base .msg))) : Ty (SrcSigM ℓ Pt)))
        (liftEnvFst
          (a := mapTy (fSortCKA ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.base .msg)))) : Ty (SrcSigM ℓ Pt)))
          (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod .bool (FsHsRaw ℓ Pt) : Ty (SrcSigM ℓ Pt)))
            (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)))
              (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt))
                (rStTy := routerStTy ℓ Pt) envMap)))))
  let henvInr : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) inrCtx) u),
      isWireOnly (envInr v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)))))
  let P2 : EnvOfHenv henvInr → Prop := FsAfter2Pre w ℓ n q qep' used Pt (Δ := Δ)
  let bFind := used * (qb.qPtEq + 370000000)
  have hEnvInr : ∀ ρ6, evalEnvMap envInr ρ6 =
      .cons (envHd ρ6) (.cons (envHd (envTl ρ6))
        (.cons (envHd (envTl (envTl ρ6))).1
          (.cons (envHd (envTl (envTl (envTl ρ6)))).1
            (.cons (envHd (envTl (envTl (envTl (envTl ρ6)))))
              (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1
                (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))))))))) :=
    fun ρ6 => by
      dsimp only [envInr]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
        evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]
  exact SubstSrcOK.ret_src
    (M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
    (Γ := inrCtx)
    (t := .prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) (FsHsRaw ℓ Pt))
    (P₀ := fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
    (Q₀ := fun _ y1 =>
      (∀ e ce sIdx, y1.2.1 e = some ce → ce.2.2.2 = some sIdx →
        sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
      (∀ e, (y1.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ e, (y1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ s bk, y1.2.2.2.2.1 s = some bk →
        bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
        ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
      (∀ v' idx mOut, y1.1 = some (some (v', (idx, mOut))) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        MsgOutOK ℓ n Pt mOut ∧
        (∀ sIdx'', v' = .inr sIdx'' → sIdx'' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
        (∀ rs', v' = .inl rs' → False)))
    henvInr (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
      let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
      let outE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) inrCtx
          (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) :=
        .caseOpt (.snd .v0)
          (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))
            .none (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (CryptoGames.SM.Engine.cRecMsg .v0))))))
          (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0))))
      have hOut : SessOK w (aEnc ℓ Pt) Ans Wd
          (fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M₀ outE))
          (fun _ vOut =>
            ∀ v' idx mOut, vOut = some (some (v', (idx, mOut))) →
              idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
              MsgOutOK ℓ n Pt mOut ∧
              (∀ sIdx'', v' = .inr sIdx'' → sIdx'' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
              (∀ rs', v' = .inl rs' → False)) 0 :=
        sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (envMap := envInr) (P := P2)
          sampM queryM outE rfl
          (fun ρ6 _ _ => exprFitsW_compile_wire (w := w) (fsBnd qep' qR B0) outE rfl (evalEnvMap envInr ρ6))
          (fun ρ6 hp6 v' idx mOut hOutEq => by
            obtain ⟨_, _, _, hsIdx, _, hIdxB, hMoPost, hrec⟩ := hp6
            rw [hEnvInr ρ6] at hOutEq
            exact fsRecv_inr_outE_eval (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
              (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR) (B0 := B0) (Γ := Γ)
              (envHd ρ6).1 (envHd ρ6).2 (envHd (envTl ρ6)) (envHd (envTl (envTl ρ6))).1
              (envHd (envTl (envTl (envTl ρ6)))).1 (envHd (envTl (envTl (envTl (envTl ρ6)))))
              hsIdx hIdxB hMoPost (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1
              (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))))
              hrec v' idx mOut hOutEq)
      have hCa := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .tbl (.opt (FsCacheEntRaw ℓ Pt)))
        (envMap := envInr) (P := P2)
        (Q := fun c => ∀ e ce sIdx, c e = some ce → ce.2.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
        sampM queryM (mbHsCache (.snd .v3)) rfl (fun _ _ _ => trivial)
        (fun ρ6 hp6 => by dsimp only [mbHsCache]; rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1.cache_ok)
      have hTb := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .tbl (.list (FsTblEntRaw ℓ Pt)))
        (envMap := envInr) (P := P2) (Q := fun tb => ∀ e, (tb e).length ≤ (used + 1) + 1)
        sampM queryM (mbHsTableTbl (.snd .v3)) rfl (fun _ _ _ => trivial)
        (fun ρ6 hp6 => by dsimp only [mbHsTableTbl]; rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1.tbl_len)
      have hSe := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .tbl (.list (.base .i)))
        (envMap := envInr) (P := P2) (Q := fun se => ∀ e, (se e).length ≤ (used + 1) + 1)
        sampM queryM (mbHsSessionsTbl (.snd .v3)) rfl (fun _ _ _ => trivial)
        (fun ρ6 hp6 => by dsimp only [mbHsSessionsTbl]; rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1.sess_len)
      have hBkTbl := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .tbl (.opt (FsBookEntRaw ℓ Pt)))
        (envMap := envInr) (P := P2)
        (Q := fun bkt => ∀ s bk, bkt s = some bk →
          bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
          ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
        sampM queryM (mbHsBook (.snd .v3)) rfl (fun _ _ _ => trivial)
        (fun ρ6 hp6 (s : ℕ) bk (hbk : _ = some bk) => by
          dsimp only [mbHsBook] at hbk
          rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v3] at hbk
          obtain ⟨b1, b2, b3⟩ := hp6.2.1.book_ok s bk hbk
          exact ⟨b1.trans (Nat.le_succ _), b2.trans (Nat.le_succ _), b3⟩)
      have hSIdx := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx)
        (envMap := envInr) (P := P2) (Q := fun _ => True) sampM queryM .v4 rfl (fun _ _ _ => trivial) (fun _ _ => trivial)
      have hSCorr := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .bool)
        (envMap := envInr) (P := P2) (Q := fun _ => True)
        sampM queryM (.fst (mbHsGetBookAt (.snd .v3) .v4)) rfl
        (fun ρ6 _ _ => exprFitsW_mbHsGetBookAt (idOf := idOf) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx)
          (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6))
        (fun _ _ => trivial)
      have hCnt := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .nat)
        (envMap := envInr) (P := P2) (Q := fun c => c ≤ used + 1)
        sampM queryM (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) rfl
        (fun ρ6 _ _ => exprFitsW_mbHsGetBookAt (idOf := idOf) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx)
          (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6))
        (fun ρ6 hp6 =>
          (mbHsGetBookAt_eval_bounds (w := w) (qep' := qep') (qR := qR) (B0 := B0)
            (.snd .v3) .v4 (evalEnvMap envInr ρ6)
            (by rw [hEnvInr ρ6, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1)).1.trans (Nat.le_succ _))
      have hTrs1 := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (t := .list (FsTransEntRaw ℓ Pt))
        (envMap := envInr) (P := P2)
        (Q := fun (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
          l.length ≤ used + 1 ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
        sampM queryM (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) rfl
        (fun ρ6 _ _ => exprFitsW_mbHsGetBookAt (idOf := idOf) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx)
          (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6))
        (fun ρ6 hp6 => by
          have hbnd := mbHsGetBookAt_eval_bounds (w := w) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR) (B0 := B0)
            (Γ := inrCtx) (.snd .v3) .v4 (evalEnvMap envInr ρ6)
            (by rw [hEnvInr ρ6, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1)
          exact ⟨hbnd.2.1.trans (Nat.le_succ _), hbnd.2.2⟩)
      have hMatched := matchedBucket_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
        (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
        (uTbl := used + 1) (uSess := used + 1) (uBk := used)
        (Γ := inrCtx) (envMap := envInr) (P := P2) sampM queryM hb qb
        (.fst .v5) .v4 (.fst (.snd (.snd (.snd (.snd .v5)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
        rfl rfl rfl rfl
        (fun ρ6 hp6 => by rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_v5]; exact hp6.1)
        (fun ρ6 hp6 => by
          rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd,
            eval_cpa_snd, eval_cpa_snd, eval_cpa_v5]
          exact ser_len_of_sessQueryMaxF8 _ hp6.2.2.2.2.1)
      let dropE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) inrCtx .nat :=
        .caseOpt
          (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
            (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
          (.fst .v0) (.fst .v0)
      have hDrop : SessOK w (aEnc ℓ Pt) Ans Wd
          (fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M₀ dropE))
          (fun _ _ => True) bFind :=
        (liftReE_caseOpt hMatched (Qa := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial)
          (liftReE_of_noOps (compilePureAuxExpr M₀ (.fst .v0 : Expr _ inrCtx .nat))
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (liftReE_of_noOps (compilePureAuxExpr M₀ (.fst .v0 : Expr _ (FsTransEntRaw ℓ Pt :: inrCtx) .nat))
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bFind).le
      have hTrs' := fsTransFilterBucketE_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
        (Ans := Ans) (Wd := Wd) (B0 := B0) (uBk := used + 1) (Bdrop := bFind) (Γ := inrCtx) hb
        (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) dropE hTrs1 hDrop
      have hLw := sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx) (envMap := envInr) (P := P2) (Q := fun _ => True)
        sampM queryM (mbHsLfWin (.snd .v3)) rfl (fun _ _ _ => trivial) (fun _ _ => trivial)
      have hBkNew := (liftReE_tset hBkTbl hSIdx
        (liftReE_some (liftReE_pair hSCorr (liftReE_pair hCnt hTrs')))).conseq
        (Q' := fun _
            (bkTbl' : ℕ → Option (Bool × (ℕ × List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)))) =>
          ∀ s bk, bkTbl' s = some bk →
            bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
            ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
        (B' := bFind) (fun _ h => h)
        (fun _ bkTbl' _ ⟨tbl0, idx0, optEnt, htbl0, _, ⟨ent, ⟨_, hcnt, hlen, hel⟩, hsome⟩, hset⟩ => by
          subst hset hsome; intro s bk hbk
          by_cases hs : s = idx0
          · subst hs; rw [Function.update_self] at hbk; cases hbk; exact ⟨hcnt, hlen, hel⟩
          · rw [Function.update_of_ne hs] at hbk; exact htbl0 s bk hbk)
        (by omega)
      exact (liftReE_pair hOut
        (liftReE_pair hCa (liftReE_pair hTb (liftReE_pair hSe (liftReE_pair hBkNew hLw))))).conseq
        (fun _ h => h) (fun _ _ _ ⟨hout, hca, htb, hse, hbk, _⟩ => ⟨hca, htb, hse, hbk, hout⟩)
        (by omega))
    (fun ρ6 hp6 => ⟨ρ6, hp6, rfl⟩)
    (fun ρ6 y1 hp6 ⟨hca, htb, hse, hbk, hout⟩ => by
      rw [eval_wk2_var0_snd_eq]
      exact ⟨hca, htb, hse, hbk, hp6.2.2.1, hout⟩)

private theorem fsRecv_inr_step1_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (rc : RouterDlIjCert n q qep' qR sIdxTarget stage la idOf hw0 Ans Wd RInv QPre QPost qB)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    let rCtx : List (Ty (SrcSigM ℓ Pt)) := .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let envR :=
      liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)))
        (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt)) (rStTy := routerStTy ℓ Pt) envMap)
    let bFind := used * (qb.qPtEq + 370000000)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := rCtx) envR (exprWk1 (.snd (.var .zero))) (FsInrPre w ℓ n q qep' used Pt)
      (.caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v1) .v0)))
                  (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + 1) (.fst (.snd (.snd .v1)))))
                (.not (.fst (mbHsGetBookAt (.fst .v1) .v0))))
          (.bind (.query FSHdrTag.cs (.pair .v0 .unit))
            (.caseOpt .v0 (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true)
                (mbHsSetBookAt (.fst .v3) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v3) .v2))))))))
          (.ret (.pair (.bool true) (.fst .v1))))
        (.ret (.pair (.bool true) (.fst .v2))))
      (fun _ yh =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) used yh.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used + 1) (maxWNat w) yh.2)
      (bFind + max (qB .cs) 0) := by
  intro rCtx envR bFind
  let henvR : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) rCtx) u),
      isWireOnly (envR v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)
  have h3Fit : Fits w 3 := fits_mono (by omega) hb.fitQep
  refine SubstSrcOK.caseOpt_src (M := fsBnd qep' qR B0) (Γ := rCtx) (a := FsTransEntRaw ℓ Pt)
    (Be := bFind) (Bn := qB .cs) (Bs := 0) henvR
    (P₀ := fun ρ₀ => ∃ ρ2, FsInrPre w ℓ n q qep' used Pt ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvR) ρ2)
    (Qe₀ := fun _ _ => True) (Qe := fun _ _ => True)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM =>
      matchedBucket_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (qep' := qep') (qR := qR) (uTbl := used + 1) (uSess := used + 1) (uBk := used)
        (Γ := rCtx) (envMap := envMapOfHenv henvR) (P := FsInrPre w ℓ n q qep' used Pt)
        sampM queryM hb qb
        (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
        rfl rfl rfl rfl
        (fun ρ2 hp2 => by
          dsimp only [envMapOfHenv, envR]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v1]; exact hp2.1)
        (fun ρ2 hp2 => by
          dsimp only [envMapOfHenv, envR]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_snd,
            eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v1]
          exact ser_len_of_sessQueryMaxF8 _ hp2.2.2.2.2.1))
    (fun ρ2 hp2 => ⟨ρ2, hp2, rfl⟩) (fun _ _ _ _ => trivial)
    ?_
    (sRet (isWireOnly_liftEnv1 henvR) (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ3 hp3 => by
        rw [env_eta3 ρ3]
        exact ⟨hp3.1.1, hp3.1.2.2.2.2.2.2.2.mono le_rfl (Nat.le_succ _) le_rfl⟩))
  refine sIte (Bc := qB .cs) (Bd := 0) henvR rfl
    (fun ρ2 hp2 _ =>
      ⟨exprFitsW_healedByE trivial trivial (fun x hx => by
          dsimp only [envMapOfHenv, envR] at hx
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq] at hx
          exact ⟨h3Fit, fits_mono (Nat.add_le_add_right (hp2.1.2.1 x hx) 3) (fits_mono (by omega) hb.fitQep)⟩),
       exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0) (.fst .v1) .v0 rfl rfl (evalEnvMap _ ρ2)⟩)
    ?_
    (sRet henvR (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 => by
        dsimp only [envMapOfHenv, envR]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
        simp only [eval_cpa_pair, eval_cpa_bool, eval_cpa_fst, eval_cpa_v1]
        exact ⟨hp2.1.1.1, hp2.1.1.2.2.2.2.2.2.2.mono le_rfl (Nat.le_succ _) le_rfl⟩))
    (Nat.max_eq_left (Nat.zero_le _)).le
  apply SubstSrcOK.of_pre_le (FsInrPre w ℓ n q qep' used Pt) (fun _ hp2 => hp2.1.1) le_rfl
  have hCsQ := query_router_fsBnd (qep' := qep') (B0 := B0) rc.hc .cs (2 * used)
    (Γ := rCtx) envR (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit)
    henvR rfl (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)
    (P := FsInrPre w ℓ n q qep' used Pt)
    (Q := fun _ y => RouterStInv (fsAuthCapK ℓ) (2 * used + 1) (maxWNat w) y.2)
    (fun ρ2 hp2 => by
      dsimp only [envR]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
      simp only [eval_cpa_pair, eval_cpa_unit, eval_cpa_v0]
      exact ⟨rc.hQPre_cs (2 * used) (by omega) (envHd ρ2, ()) hp2.2.2.1,
        rc.hRInv_of (2 * used) (by omega) (envHd (envTl ρ2)).2 hp2.2.2.2.2.2.2.2⟩)
    (fun _ y _ _ hri => rc.hRInv_to (2 * used + 1) (by omega) y.2 hri)
  refine sBind (Bk := 0) hCsQ ?_ (Nat.add_zero _).le
  have henvCs := henv_after hCsQ henvR
  refine sCaseOpt (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial)
    (sRet henvCs isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ3 hp3 => by
        dsimp only [envMapOfHenv, envR]
        rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
        simp only [eval_cpa_pair, eval_cpa_bool, eval_cpa_fst, eval_cpa_v2]
        exact ⟨hp3.1.1.1, hp3.1.2⟩))
    ?_ (Nat.max_self _).le
  refine sWithFitsConseq (M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
    (Qraw := fun (y : (Bool × (FsHsTy ℓ Pt).denote) × (routerStTy ℓ Pt).denote) =>
      MbHsRawInv ℓ q qep' ((used + 1) + 1) ((used + 1) + 1) used Pt y.1.2 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used + 1) (maxWNat w) y.2)
    ?_ (fun _ ⟨⟨hca, htb, hse, hbk⟩, hr2⟩ hvf => ⟨⟨hvf.1.2, hca, htb, hse, hbk⟩, hr2⟩)
  exact sRet (isWireOnly_liftEnv1 henvCs) (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl
    (fun ρ4 _ _ =>
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, ⟨trivial,
        exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0) (.fst .v3) .v2 rfl rfl (evalEnvMap _ ρ4)⟩⟩, trivial⟩⟩⟩⟩⟩)
    (fun ρ4 hp4 => by
      dsimp only [envMapOfHenv, envR]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
        evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
      obtain ⟨hca, htb, hse, hbk⟩ :=
        fsRecv_cs_some_post (w := w) (q := q) (qep' := qep') (qR := qR) (B0 := B0)
          (used := used) (envHd ρ4) (envHd (envTl ρ4)).1
          (envHd (envTl (envTl ρ4))) (envHd (envTl (envTl (envTl ρ4)))).1.1
          (envHd (envTl (envTl (envTl ρ4)))).1.2
          (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4))))) hp4.1.1.1
      exact ⟨⟨hca, htb, hse, hbk⟩, hp4.1.2⟩)

private theorem fsRecv_inr_afterStep1_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (rc : RouterDlIjCert n q qep' qR sIdxTarget stage la idOf hw0 Ans Wd RInv QPre QPost qB)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    let okCtx : List (Ty (SrcSigM ℓ Pt)) := .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let envOk :=
      liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod .bool (FsHsRaw ℓ Pt) : Ty (SrcSigM ℓ Pt)))
        (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.nat : Ty (SrcSigM ℓ Pt)))
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (FsRecvTupRaw ℓ Pt)) (rStTy := routerStTy ℓ Pt) envMap))
    let bFind := used * (qb.qPtEq + 370000000)
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let srcI := CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
      (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := okCtx)
      (t := .prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) (FsHsRaw ℓ Pt))
      envOk (.snd (.var .zero)) (FsAfter1Pre w ℓ n q qep' used Pt)
      (.bind
        (.caseOpt
          (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v2) .v1)))
            (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
          (.query (I := srcI) FSHdrTag.ij
            (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
          (.query (I := srcI) FSHdrTag.dl
            (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))))))
        (.caseOpt .v0
          (.ret (.pair .none (.snd .v1)))
          (.caseSum .v0
            (.ret (.pair (.some .none) (.snd .v3)))
            (.ite (.and (.bool la)
                    (.caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
                                (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
                      (.and (.not (.fst (mbHsGetBookAt (.snd .v3) .v4)))
                        (.lt (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) (.fst .v0)))
                      (.bool false)))
              (.ret (.pair .none (mbHsSetLfWin (.snd .v3) (.bool true))))
              (.ret (.pair
                (.caseOpt (.snd .v0)
                  (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))
                    .none
                    (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (CryptoGames.SM.Engine.cRecMsg .v0))))))
                  (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0)))))
                (mbHsSetBookAt (.snd .v3) .v4
                  (.pair (.fst (mbHsGetBookAt (.snd .v3) .v4))
                    (.pair (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4)))
                      (fsTransFilterBucketE (q + 1)
                        (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4)))
                        (.caseOpt
                          (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
                            (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
                              (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
                          (.fst .v0) (.fst .v0))))))))))))
      (fun _ y =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
        InrOutOK ℓ n q qep' Pt y.1.1)
      (bFind + max (qB .ij) (qB .dl) + (bFind + bFind)) := by
  intro okCtx envOk bFind M srcI
  let henvOk : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) okCtx) u),
      isWireOnly (envOk v) = true :=
    isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))
  let P1 := FsAfter1Pre w ℓ n q qep' used Pt (Δ := Δ)
  have hHdrSat : ∀ (hdr : ℕ × Option Pt), Fits w hdr.1 →
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) hdr := by
    intro ⟨ep, optPt⟩ hep
    refine ⟨le_maxWNat_of_fits hep, ?_⟩
    cases optPt with
    | none => exact trivial
    | some p =>
      exact Computational.Proofs.WordRAM.Session.SlotOtccaSessOK.sat_pt_of_len
        (fun q' => (hPt q').trans (by dsimp only [fsAuthCapK]; have : (2 : ℕ) ^ 23 = 8388608 := (by norm_num); omega)) p
  refine sBind (Bc := bFind + max (qB .ij) (qB .dl)) (Bk := bFind + bFind)
    (Qc := fun _ (yr : (((fsaeadHeaderIface ℓ Pt).cod .dl).denote × (routerStTy ℓ Pt).denote)) =>
      RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) yr.2 ∧
      (∀ idx mo, yr.1 = some (.inr (idx, mo)) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg))) ?_ ?_ le_rfl
  · refine SubstSrcOK.caseOpt_src (M := fsBnd qep' qR B0) (Γ := okCtx) (a := FsTransEntRaw ℓ Pt)
      (Be := bFind) (Bn := qB .ij) (Bs := qB .dl) henvOk
      (P₀ := fun ρ₀ => ∃ ρ3, P1 ρ3 ∧ ρ₀ = evalEnvMap envOk ρ3)
      (Qe₀ := fun _ _ => True) (Qe := fun _ _ => True)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM =>
        matchedBucket_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (qep' := qep') (qR := qR) (B0 := B0) (uTbl := used + 1) (uSess := used + 1) (uBk := used)
          (Γ := okCtx) (envMap := envOk) (P := P1) sampM queryM hb qb
          (.fst .v2) .v1 (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
          rfl rfl rfl rfl
          (fun ρ3 hp3 => by
            dsimp only [envOk]
            rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v2]
            exact hp3.1)
          (fun ρ3 hp3 => by
            dsimp only [envOk]
            rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
              eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v2]
            exact ser_len_of_sessQueryMaxF8 _ hp3.2.2.2.2.2.1))
      (fun ρ3 hp3 => ⟨ρ3, hp3, rfl⟩) (fun _ _ _ _ => trivial) ?_ ?_
    · apply SubstSrcOK.of_pre_le P1 (fun _ hp3 => hp3.1) le_rfl
      exact query_router_fsBnd (qep' := qep') (B0 := B0) rc.hc .ij (2 * used + 1)
        (Γ := okCtx) envOk (.snd (.var .zero))
        (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
        henvOk rfl isWireOnly_wk_var0_snd
        (fun ρ3 hp3 => by
          dsimp only [envOk]
          rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_v1, eval_cpa_v2]
          obtain ⟨_, _, hr2, hsIdx, hhdrFit, heEnc, heSat, _⟩ := hp3
          exact ⟨rc.hQPre_ij (2 * used + 1) (by omega) _ hsIdx hhdrFit heEnc ⟨hHdrSat _ hhdrFit, heSat⟩,
            rc.hRInv_of (2 * used + 1) (by omega) _ hr2⟩)
        (fun ρ3 y hp3 hqp hri => by
          dsimp only [envOk] at hqp
          rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq] at hqp
          simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_v1, eval_cpa_v2] at hqp
          obtain ⟨_, _, _, _, _, heEnc, _, _⟩ := hp3
          exact ⟨(rc.hRInv_to ((2 * used + 1) + 1) (by omega) y.2 hri).mono le_rfl (by omega) le_rfl,
            rc.hQPost_ij (2 * used + 1) (by omega) _ y.1 heEnc hqp⟩)
    · apply intro_henv1 henvOk; intro henvOk1
      apply SubstSrcOK.of_pre_le (fun ρ4 => P1 (envTl ρ4)) (fun _ hp4 => hp4.1) le_rfl
      exact query_router_fsBnd (qep' := qep') (B0 := B0) rc.hc .dl (2 * used + 1)
        (Γ := FsTransEntRaw ℓ Pt :: okCtx) (liftEnv1 envOk) (exprWk1 (.snd (.var .zero)))
        (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))))
        henvOk1 rfl (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)
        (fun ρ4 hp4 => by
          dsimp only [envOk]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
            evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_v2, eval_cpa_v3]
          obtain ⟨_, _, hr2, hsIdx, hhdrFit, heEnc, heSat, _⟩ := hp4
          exact ⟨rc.hQPre_dl (2 * used + 1) (by omega) _ hsIdx hhdrFit heEnc ⟨hHdrSat _ hhdrFit, heSat⟩,
            rc.hRInv_of (2 * used + 1) (by omega) _ hr2⟩)
        (fun ρ4 y hp4 hqp hri => by
          dsimp only [envOk] at hqp
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
            evalEnvMap_liftEnvFst_eq] at hqp
          simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_v2, eval_cpa_v3] at hqp
          obtain ⟨_, _, _, _, _, heEnc, _, _⟩ := hp4
          exact ⟨(rc.hRInv_to ((2 * used + 1) + 1) (by omega) y.2 hri).mono le_rfl (by omega) le_rfl,
            rc.hQPost_dl (2 * used + 1) (by omega) _ y.1 heEnc hqp⟩)
  · apply intro_henvFst henvOk; intro henvRes
    refine sCaseOpt (Bn := 0) (Bs := bFind + bFind) henvRes rfl (fun _ _ _ => trivial)
      (sRet henvRes isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ4 hp4 => by
          dsimp only [envMapOfHenv, envOk]
          rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq,
            eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v1]
          exact ⟨hp4.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _), hp4.1.2.1, fun _ _ _ h => nomatch h⟩))
      ?_
    apply intro_henv1 henvRes; intro henvResS
    refine sCaseSum (Bl := 0) (Br := bFind + bFind) henvResS rfl (fun _ _ _ => trivial)
      (sRet (isWireOnly_liftEnv1 henvResS) (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ6 hp6 => by
          dsimp only [envMapOfHenv, envOk]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
            evalEnvMap_liftEnvFst_eq, eval_wk2_var0_snd_eq,
            eval_cpa_pair, eval_cpa_some, eval_cpa_none, eval_cpa_snd, eval_cpa_v3]
          exact ⟨hp6.1.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _), hp6.1.1.2.1, fun _ _ _ h => nomatch h⟩))
      ?_
    apply intro_henv1 henvResS; intro henvInr
    let P2 := FsAfter2Pre w ℓ n q qep' used Pt (Δ := Δ)
    apply SubstSrcOK.of_pre_le P2
      (fun ρ6 hp6 => by
        obtain ⟨⟨⟨hpA1, hr3, hResPost⟩, hSomeEq⟩, hInrEq⟩ := hp6
        have hSome : (envHd (envTl (envTl ρ6))).1 = some (envHd (envTl ρ6)) := by
          rw [evalEnvMap_liftEnvFst_eq, eval_cpa_v0] at hSomeEq; exact hSomeEq
        have hInr : envHd (envTl ρ6) = Sum.inr ((envHd ρ6).1, (envHd ρ6).2) := by
          rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hInrEq; exact hInrEq
        obtain ⟨hIdxB, hMoPost⟩ := hResPost (envHd ρ6).1 (envHd ρ6).2 (hSome.trans (congrArg some hInr))
        exact ⟨hpA1.1, hpA1.2.1, hr3, hpA1.2.2.2.1, hpA1.2.2.2.2.2.1, hIdxB, hMoPost, hpA1.2.2.2.2.2.2.2⟩)
      (show bFind + max 0 bFind ≤ bFind + bFind by omega)
    let inrCtx : List (Ty (SrcSigM ℓ Pt)) :=
      .prod .nat (.opt (.base .msg)) :: .sum .unit (.prod .nat (.opt (.base .msg))) ::
        .opt (.sum .unit (.prod .nat (.opt (.base .msg)))) :: okCtx
    let envInr := envMapOfHenv henvInr
    have hEnvInr : ∀ ρ6, evalEnvMap envInr ρ6 =
        .cons (envHd ρ6) (.cons (envHd (envTl ρ6))
          (.cons (envHd (envTl (envTl ρ6))).1
            (.cons (envHd (envTl (envTl (envTl ρ6)))).1
              (.cons (envHd (envTl (envTl (envTl (envTl ρ6)))))
                (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1
                  (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))))))))) :=
      fun ρ6 => by
        dsimp only [envInr, envMapOfHenv, envOk]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
          evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]
    refine SubstSrcOK.ite_src (M := fsBnd qep' qR B0) (Γ := inrCtx)
      (Bb := bFind) (Bc := 0) (Bd := bFind) henvInr
      (P₀ := fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
      (Qb₀ := fun _ _ => True) (Qb := fun _ _ => True)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        have hMatched := matchedBucket_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
          (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
          (uTbl := used + 1) (uSess := used + 1) (uBk := used)
          (Γ := inrCtx) (envMap := envInr) (P := P2) sampM queryM hb qb
          (.fst .v5) .v4 (.fst (.snd (.snd (.snd (.snd .v5)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
          rfl rfl rfl rfl
          (fun ρ6 hp6 => by rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_v5]; exact hp6.1)
          (fun ρ6 hp6 => by
            rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd,
              eval_cpa_snd, eval_cpa_snd, eval_cpa_v5]
            exact ser_len_of_sessQueryMaxF8 _ hp6.2.2.2.2.1)
        have hNoneLa : SessOK w (aEnc ℓ Pt) Ans Wd
            (fun ρ₀ => (∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6) ∧ True)
            (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
              (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM)
                (.and (.not (.fst (mbHsGetBookAt (.snd .v3) .v4)))
                  (.lt (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) (.fst .v0)))))
            (fun _ _ => True) 0 :=
          (sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans)
            (Wd := Wd) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := inrCtx)
            (envMap := envInr) (P := P2) (Q := fun _ => True) sampM queryM
            (.and (.not (.fst (mbHsGetBookAt (.snd .v3) .v4)))
              (.lt (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) (.fst .v0)))
            rfl
            (fun ρ6 _ _ =>
              ⟨exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
                 (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6),
               ⟨exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
                 (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6), trivial⟩⟩)
            (fun _ _ => trivial)).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl
        have hIsLa := (liftReE_caseOpt hMatched (Qa := fun _ _ => True) (Q := fun _ _ => True)
          (fun _ _ _ _ => trivial) hNoneLa
          ((liftReE_bool _ false).conseq (Q' := fun _ _ => True) (B' := 0)
            (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
          (Q' := fun _ _ => True) (B' := bFind) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bFind).le
        exact (liftReE_and (liftReE_bool _ la) hIsLa).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bFind).le)
      (fun ρ6 hp6 => ⟨ρ6, hp6, rfl⟩) (fun _ _ _ _ => trivial) ?_ ?_
    · refine sWithFitsConseq (M := M)
        (Qraw := fun (yh : ((Option (Option (((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) ×
            (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) × (FsHsTy ℓ Pt).denote) ×
            (routerStTy ℓ Pt).denote)) =>
          MbHsRawInv ℓ q qep' ((used + 1) + 1) ((used + 1) + 1) (used + 1) Pt yh.1.2 ∧
          RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) yh.2 ∧
          yh.1.1 = none)
        ?_ (fun _ ⟨⟨hca, htb, hse, hbk⟩, hr3, hnone⟩ hvf =>
          ⟨⟨hvf.1.2, hca, htb, hse, hbk⟩, hr3, fun _ _ _ ho => by rw [hnone] at ho; cases ho⟩)
      exact sRet henvInr (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩)
        (fun ρ6 hp6 => by
          have hh1 := hp6.1.2.1.mono le_rfl le_rfl (Nat.le_succ _)
          rw [hEnvInr ρ6, eval_wk2_var0_snd_eq]
          obtain ⟨hca, htb, hse, hbk, hnone⟩ :=
            fsRecv_lfWin_post (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
              (idOf := idOf) (lam := lam) (w := w) (q := q) (qep' := qep') (qR := qR) (B0 := B0) (used := used)
              (a1 := .prod .nat (.opt (.base .msg)))
              (a2 := .sum .unit (.prod .nat (.opt (.base .msg))))
              (a3 := .opt (.sum .unit (.prod .nat (.opt (.base .msg)))))
              (a4 := .bool) (Γ := .nat :: FsRecvTupRaw ℓ Pt :: Γ)
              (envHd ρ6) (envHd (envTl ρ6)) (envHd (envTl (envTl ρ6))).1
              (envHd (envTl (envTl (envTl ρ6)))).1.1 (envHd (envTl (envTl (envTl ρ6)))).1.2
              (.cons (envHd (envTl (envTl (envTl (envTl ρ6)))))
                (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1
                  (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl ρ6))))))))) hh1
          exact ⟨⟨hca, htb, hse, hbk⟩, hp6.1.2.2.1, hnone⟩)
    · exact sWithFitsConseq
        ((fsRecv_inr_step4_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
          (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
          (sIdxTarget := sIdxTarget) (used := used) (stage := stage) (la := la) hb qb henv).conseq
          (fun _ hp6 => hp6.1) (fun _ _ _ h => h) le_rfl)
        (fun _ ⟨hca, htb, hse, hbk, hr3, hout⟩ hvf => ⟨⟨hvf.1.2, hca, htb, hse, hbk⟩, hr3, hout⟩)

private theorem fsMultiBucketAuthFsRecvC_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (rc : RouterDlIjCert n q qep' qR sIdxTarget stage la idOf hw0 Ans Wd RInv QPre QPost qB)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsHsRaw ℓ Pt))
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (rsvE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (FsRecRaw ℓ Pt)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true)
    (htW : isWireOnly tE = true) (hrsvW : isWireOnly rsvE = true)
    (hhdrW : isWireOnly hdrE = true) (heW : isWireOnly eE = true) (hrecW : isWireOnly recE = true)
    (hPreIn : ∀ ρ, P ρ →
      let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
      let ρm := evalEnvMap envMap ρ
      MbHsInv (w := w) q qep' (used + 1) (used + 1) used ((compilePureAuxExpr M hE).eval ρm) ∧
      (∀ x, ((compilePureAuxExpr M ctxE).eval ρm).2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      (∀ rs, (compilePureAuxExpr M rsvE).eval ρm = .inl rs →
        rs.2.1 ≤ used * (maxForwardJumps + 1)) ∧
      (∀ sIdx', (compilePureAuxExpr M rsvE).eval ρm = .inr sIdx' →
        sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
      (BitCodec.encode (((compilePureAuxExpr M eE).eval ρm).2.1.1)).length ≤ sessQueryMaxF8 ℓ n ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n))
        ((compilePureAuxExpr M eE).eval ρm) ∧
      (∀ r, (compilePureAuxExpr M recE).eval ρm = some r →
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (rExpr.eval ρ)) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (fsMultiBucketAuthFsRecvC (q + 1) B0 la 1 hE ctxE pE tE rsvE hdrE eE recE)
      (fun ρ y =>
        let rsv0 := (compilePureAuxExpr M rsvE).eval (evalEnvMap envMap ρ)
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
        (∀ v' idx mOut, y.1.1 = some (some (v', (idx, mOut))) →
          idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
          MsgOutOK ℓ n Pt mOut ∧
          (∀ sIdx', v' = .inr sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
          (∀ rs', v' = .inl rs' → ∃ rs, rsv0 = .inl rs ∧
            rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
            rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps)))
      (fsRecvBudget n used qb qB) := by
  intro M
  have _ := pE
  let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  let bLocal := 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
    (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
    25001 * (2 * qb.qHmac1 + 20000) +
    qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000
  let bFind := used * (qb.qPtEq + 370000000)
  let bExt := 4 * bFind + qB .cs + max (qB .ij) (qB .dl)
  have heLen_wLen : ∀ (ser : Bytes), (BitCodec.encode ser).length ≤ sessQueryMaxF8 ℓ n → ser.length ≤ wLen := by
    intro ser hser
    rw [bv8List_encode_length] at hser
    dsimp only [sessQueryMaxF8, wLen] at hser ⊢
    have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
    rw [hc22] at hser ⊢; omega
  let tupE := Expr.pair hE (.pair ctxE (.pair tE (.pair rsvE (.pair hdrE (.pair eE recE)))))
  have htupW : isWireOnly tupE = true := by
    simp [tupE, isWireOnly, hhW, hctxW, htW, hrsvW, hhdrW, heW, hrecW]
  have hRet0Pre : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P (.ret tupE)
      (fun ρ v =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) used v.1.1 ∧
        (∀ x, v.1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
        v.1.2.2.2.1 = (compilePureAuxExpr M rsvE).eval (evalEnvMap envMap ρ) ∧
        (∀ rs, v.1.2.2.2.1 = .inl rs → rs.2.1 ≤ used * (maxForwardJumps + 1)) ∧
        (∀ sIdx', v.1.2.2.2.1 = .inr sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
        (BitCodec.encode v.1.2.2.2.2.2.1.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) v.1.2.2.2.2.2.1 ∧
        (∀ r, v.1.2.2.2.2.2.2 = some r →
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) v.2) 0 :=
    sRet henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ))
      (fun ρ hp => by
        obtain ⟨hh, htl, hrs, hsIdx, heEnc, heSat, hrec, hrInv⟩ := hPreIn ρ hp
        exact ⟨hh, htl, rfl, hrs, hsIdx, heEnc, heSat, hrec, hrInv⟩)
  have hRet0 := SubstSrcOK.withValFitsW hRet0Pre
  dsimp only [fsMultiBucketAuthFsRecvC]
  refine sBind (Bk := max bLocal bExt) hRet0 ?_
    (by dsimp only [fsRecvBudget, wLen, bLocal, bExt, bFind]; omega)
  have henv1 := henv_after hRet0 henv
  refine sCaseSum (Bl := bLocal) (Br := bExt) henv1 rfl (fun _ _ _ => trivial) ?_ ?_
  · apply intro_henv1 henv1; intro henvL
    apply SubstSrcOK.of_pre_le _ (fun _ h => h) (Nat.add_zero bLocal).le
    let P_inl : EnvOfHenv henvL → Prop := fun ρ2 =>
      (envHd ρ2).2.1 ≤ used * (maxForwardJumps + 1) ∧
      (envHd (envTl ρ2)).1.2.2.2.2.2.1.2.1.1.length ≤ wLen
    refine SubstSrcOK.caseOpt_src (M := M) (Γ := .base .rs :: FsRecvTupRaw ℓ Pt :: Γ)
      (a := .prod (.base .rs) (.prod .nat (.base .msg)))
      (Be := bLocal) (Bn := 0) (Bs := 0) henvL
      (P₀ := fun ρ₀ => ∃ ρ2, P_inl ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvL) ρ2)
      (Qe₀ := fun ρ₀ (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
          (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) =>
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ (envHd ρ₀).2.2.length + maxForwardJumps ∧
          i' ≤ B0 ∧ MsgOutOK ℓ n Pt mOut)
      (Qe := fun ρ2 (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
          (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) =>
        let rs2 : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote := envHd ρ2
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ rs2.2.2.length + maxForwardJumps ∧
          i' ≤ B0 ∧ MsgOutOK ℓ n Pt mOut)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
        let rsVar : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
            (.base CryptoGames.CKA.CKASort.rs :: FsRecvTupRaw ℓ Pt :: Γ)
            (.base CryptoGames.CKA.CKASort.rs) := .v0
        have hrsS : SessOK w (aEnc ℓ Pt) Ans Wd
            (fun ρ₀ => ∃ ρ2, P_inl ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvL) ρ2)
            (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M₀ rsVar))
            (fun ρ₀ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
              rs = (compilePureAuxExpr M₀ rsVar).eval ρ₀ ∧ rs.2.1 ≤ used * (maxForwardJumps + 1)) 0 :=
          SessOK.liftRe_ret _ rfl (fun _ _ _ => trivial)
            (fun _ ⟨ρ2, hp2, hEq⟩ _ => by subst hEq; rw [env_eta2 ρ2]; exact ⟨rfl, hp2.1⟩)
            (fun _ _ _ => le_rfl)
        have hhdrS := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (w := w) (qep' := qep') (qR := qR) (Γ := .base CryptoGames.CKA.CKASort.rs :: FsRecvTupRaw ℓ Pt :: Γ)
          (envMap := envMapOfHenv henvL) (P := P_inl) (Q := fun _ => True)
          sampM queryM (.fst (.snd (.snd (.snd (.snd .v1))))) rfl
          (fun ρ2 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap (envMapOfHenv henvL) ρ2))
          (fun _ _ => trivial)
        have heS := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (w := w) (qep' := qep') (qR := qR) (Γ := .base CryptoGames.CKA.CKASort.rs :: FsRecvTupRaw ℓ Pt :: Γ)
          (envMap := envMapOfHenv henvL) (P := P_inl)
          (Q := fun (e0 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => e0.2.1.1.length ≤ wLen)
          sampM queryM (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl
          (fun ρ2 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap (envMapOfHenv henvL) ρ2))
          (fun ρ2 hp2 => by rw [env_eta2 ρ2]; exact hp2.2)
        exact (fsReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          hb hused hB0Eq hPt qb rsVar (.fst (.snd (.snd (.snd (.snd .v1)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) hrsS hhdrS heS).conseq
          (fun _ h => h) (fun ρ₀ _ _ h rs' i' mOut hEq => by rw [env_cons_eta ρ₀] at h; exact h rs' i' mOut hEq) le_rfl)
      (fun ρ2 hp2 => ⟨ρ2, by
        rw [env_eta2 ρ2] at hp2
        obtain ⟨⟨_, ⟨_, _, _, hrs, _, heEnc, _⟩, _⟩, hrsvEq⟩ := hp2
        exact ⟨hrs (envHd ρ2) hrsvEq, heLen_wLen _ heEnc⟩, rfl⟩)
      (fun ρ2 _ _ h => by rw [env_eta2 ρ2] at h; exact h)
      (sRet henvL (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 => by
          rw [env_eta2 ρ2] at hp2 ⊢
          obtain ⟨⟨⟨_, ⟨hh0, _, _, _, _, _, _, _, hr1⟩, _⟩, _⟩, _⟩ := hp2
          exact ⟨hh0.mono le_rfl le_rfl (Nat.le_succ _), hr1.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩))
      (sRet (isWireOnly_liftEnv1 henvL) (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
        (fun ρ3 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap _ ρ3))
        (fun ρ3 hp3 => by
          let rs' := (envHd ρ3).1; let i' := (envHd ρ3).2.1; let mOut := (envHd ρ3).2.2
          let rs := envHd (envTl ρ3)
          rw [env_eta3 ρ3] at hp3 ⊢
          obtain ⟨⟨⟨_, ⟨hh0, _, hrsv0Eq, _, _, _, _, _, hr1⟩, _⟩, hrsvInl⟩, hPost⟩ := hp3
          obtain ⟨h1, h2, h3, h4⟩ := hPost rs' i' mOut rfl
          have hrsvGoalInl : (compilePureAuxExpr M rsvE).eval
              (evalEnvMap envMap (envTl (envTl (envTl ρ3)))) = Sum.inl rs := hrsv0Eq.symm.trans hrsvInl
          dsimp only [envMapOfHenv, henvL, henv1]
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_fst, eval_cpa_snd,
            eval_cpa_v0, eval_cpa_v2, exprWk1]
          refine ⟨hh0.mono le_rfl le_rfl (Nat.le_succ _), hr1.mono le_rfl (by omega) le_rfl, fun v' idx mOut' ho => ?_⟩
          have ho2 := Prod.mk.inj (Option.some.inj (Option.some.inj ho))
          have ho3 := Prod.mk.inj ho2.2
          have hiB : i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat :=
            (h3.trans (by rw [hB0Eq]; exact Nat.mul_le_mul_right _ (by omega))).trans (le_max_left _ _)
          exact ⟨ho3.1 ▸ hiB, ho3.2 ▸ h4, (fun _ h => nomatch (ho2.1.trans h)),
            fun rs'' hrs'' => by
              have hEqRs := Sum.inl.inj (ho2.1.trans hrs'')
              exact ⟨rs, hrsvGoalInl, hEqRs ▸ h1, hEqRs ▸ h2⟩⟩))
  · apply intro_henv1 henv1; intro henvR
    refine SubstSrcOK.conseq (M := M) (P := FsInrPre w ℓ n q qep' used Pt)
      (Q := fun _ (y : ((Option (Option (((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) ×
          (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) × (FsHsTy ℓ Pt).denote) ×
          (routerStTy ℓ Pt).denote)) =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
        InrOutOK ℓ n q qep' Pt y.1.1)
      ?_
      (fun ρ2 hp2 => by
        rw [env_eta2 ρ2] at hp2
        obtain ⟨⟨_, ⟨hh0, htl, _, _, hsIdx, heEnc, heSat, hrec, hr1⟩, hvf⟩, hrsvInr⟩ := hp2
        exact ⟨hh0, htl, hsIdx (envHd ρ2) hrsvInr, hvf.1.2.2.2.2.1.1, heEnc, heSat, hrec, hr1⟩)
      (fun _ _ _ ⟨hh, hr, hout⟩ =>
        ⟨hh, hr, fun v' idx mOut ho =>
          let ⟨h1, h2, h3, h4⟩ := hout v' idx mOut ho
          ⟨h1, h2, h3, fun rs' hrs' => nomatch (h4 rs' hrs')⟩⟩)
      (show (bFind + max (qB .cs) 0) + (bFind + max (qB .ij) (qB .dl) + (bFind + bFind)) ≤ bExt by
        dsimp only [bExt]; omega)
    refine sBind (Bk := bFind + max (qB .ij) (qB .dl) + (bFind + bFind)) (fsRecv_inr_step1_ok (B0 := B0) hb hused qb rc henv) ?_ le_rfl
    apply intro_henvFst henvR; intro henvOk
    refine sIte (Bc := 0) (Bd := bFind + max (qB .ij) (qB .dl) + (bFind + bFind))
      henvOk rfl (fun _ _ _ => trivial)
      (sRet henvOk isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ3 hp3 => by
          dsimp only [envMapOfHenv]
          rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq, eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v0]
          exact ⟨hp3.1.2.1.mono le_rfl le_rfl (Nat.le_succ _), hp3.1.2.2.mono le_rfl (by omega) le_rfl,
            fun _ _ _ h => nomatch h⟩))
      ?_ (Nat.max_eq_right (Nat.zero_le _)).le
    apply SubstSrcOK.of_pre_le (FsAfter1Pre w ℓ n q qep' used Pt)
      (fun _ hp3 =>
        ⟨hp3.1.1.1, hp3.1.2.1, hp3.1.2.2, hp3.1.1.2.2.1, hp3.1.1.2.2.2.1,
          hp3.1.1.2.2.2.2.1, hp3.1.1.2.2.2.2.2.1, hp3.1.1.2.2.2.2.2.2.1⟩) le_rfl
    exact fsRecv_inr_afterStep1_ok (B0 := B0) hb hused hPt qb rc henv

private theorem vRecv_final_post {n q qep' qR B0 used : ℕ}
    {a2 a5 a6 cRestT ctT recT ctxT pT : Ty (SrcSigM ℓ Pt)}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (vim : (mapTy (fSortCKA ℓ Pt)
      ((.prod (.sum (.base CryptoGames.CKA.CKASort.rs) .nat)
        (.prod .nat (.base CryptoGames.CKA.CKASort.msg))) : Ty (SrcSigM ℓ Pt))).denote)
    (resInner : (mapTy (fSortCKA ℓ Pt)
      ((.opt (.prod (.sum (.base CryptoGames.CKA.CKASort.rs) .nat)
        (.prod .nat (.base CryptoGames.CKA.CKASort.msg)))) : Ty (SrcSigM ℓ Pt))).denote)
    (yr2 : (mapTy (fSortCKA ℓ Pt) (.prod a2 (FsHsRaw ℓ Pt))).denote × (routerStTy ℓ Pt).denote)
    (v : (mapTy (fSortCKA ℓ Pt) ((.sum (.base CryptoGames.CKA.CKASort.rs) .nat) : Ty (SrcSigM ℓ Pt))).denote)
    (s1 : (mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt : Ty (SrcSigM ℓ Pt))).denote)
    (x5 : (mapTy (fSortCKA ℓ Pt) a5).denote)
    (x6 : (mapTy (fSortCKA ℓ Pt) a6).denote × (routerStTy ℓ Pt).denote)
    (tupR0 : (mapTy (fSortCKA ℓ Pt)
      (.prod (FsHsRaw ℓ Pt)
        (.prod ctxT (.prod pT (.prod (FsVpRaw ℓ Pt)
          (.prod (.prod (.prod .nat cRestT) ctT) recT)))))).denote × (routerStTy ℓ Pt).denote)
    (ρ_rest : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hs1 : VpInv q qep' (used + 1) used s1)
    (hvEq : s1.2.2.2.1 tupR0.1.2.2.2.2.1.1.1 = some v)
    (ht0Le : tupR0.1.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2)
    (hh2 : MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) yr2.1.2)
    (hIdxB : vim.2.1 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat)
    (hMsgOK : MsgOutOK ℓ n Pt vim.2.2)
    (hvInr : ∀ sIdx', vim.1 = Sum.inr sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (hvInl : ∀ (rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), vim.1 = Sum.inl rs' →
      ∃ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), v = Sum.inl rs ∧
        rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
        rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps) :
    let vrElemT : Ty (SrcSigM ℓ Pt) := .sum (.base CryptoGames.CKA.CKASort.rs) .nat
    let mT : Ty (SrcSigM ℓ Pt) := .base CryptoGames.CKA.CKASort.msg
    let Γ8 : List (Ty (SrcSigM ℓ Pt)) :=
      .prod vrElemT (.prod .nat mT) :: .opt (.prod vrElemT (.prod .nat mT)) ::
        .prod a2 (FsHsRaw ℓ Pt) :: vrElemT :: FsVpRaw ℓ Pt :: a5 :: a6 ::
        .prod (FsHsRaw ℓ Pt) (.prod ctxT (.prod pT (.prod (FsVpRaw ℓ Pt)
          (.prod (.prod (.prod .nat cRestT) ctT) recT)))) :: Γ
    let eV : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ8
        (.prod (.opt (.opt (.prod (FsVpRaw ℓ Pt) (.prod .nat (.prod .nat mT))))) (FsHsRaw ℓ Pt)) :=
      .pair (.some (.some (.pair
        (vpSetVR .v4 (.tset (vpVR .v4) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
          (.some (.fst .v0))))
        (.pair (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
          (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))
        (.snd .v2)
    let ρ8 : Env (mapCtx (fsBnd qep' qR B0).fSort (.prod IdKey IdKey) Γ8) :=
      Env.cons vim (.cons resInner (.cons yr2.1 (.cons v (.cons s1 (.cons x5 (.cons x6.1 (.cons tupR0.1 ρ_rest)))))))
    MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1)
      ((compilePureAuxExpr (fsBnd qep' qR B0) eV).eval ρ8).2 ∧
    (∀ (s2 : (mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)).denote) (t0' idx' : ℕ)
        (mOut' : (mapTy (fSortCKA ℓ Pt) mT).denote),
      ((compilePureAuxExpr (fsBnd qep' qR B0) eV).eval ρ8).1 =
        some (some (s2, (t0', (idx', mOut')))) →
      VpInv q qep' (used + 1) (used + 1) s2 ∧ t0' ≤ used + 1 ∧
      idx' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧ MsgOutOK ℓ n Pt mOut') := by
  intro vrElemT mT Γ8 eV ρ8
  have hEq : (compilePureAuxExpr (fsBnd qep' qR B0) eV).eval ρ8 =
      (some (some
        ((s1.1, s1.2.1, s1.2.2.1,
          (fun i => if i = tupR0.1.2.2.2.2.1.1.1 then some vim.1 else s1.2.2.2.1 i),
          s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2),
         (tupR0.1.2.2.2.2.1.1.1, (vim.2.1, vim.2.2)))), yr2.1.2) := by
    dsimp only [vrElemT, mT, Γ8, eV, ρ8]
    simp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
      compilePureAuxExpr, Expr.eval, ReductionDsl.MacroLift.mapVarAux, Expr.v0, Expr.v2, Expr.v4, Expr.v7,
      env_cons_get_zero, env_cons_get_succ]
  rw [hEq]
  refine ⟨hh2, fun s2 t0' idx' mOut' hRet => ?_⟩
  cases hRet
  refine ⟨⟨hs1.1, hs1.2.1, hs1.2.2.1,
    (fun e he => by
      have hne : e ≠ tupR0.1.2.2.2.2.1.1.1 := Nat.ne_of_gt (Nat.lt_of_le_of_lt ht0Le he)
      simp only [hne, ↓reduceIte]; exact hs1.2.2.2.1 e he),
    (fun e sIdx'' hs => by
      by_cases he : e = tupR0.1.2.2.2.2.1.1.1
      · simp only [he, ↓reduceIte, Option.some.injEq] at hs; exact hvInr sIdx'' hs
      · simp only [he, ↓reduceIte] at hs; exact hs1.2.2.2.2.1 e sIdx'' hs),
    (fun e rs' hrs' => by
      by_cases he : e = tupR0.1.2.2.2.2.1.1.1
      · simp only [he, ↓reduceIte, Option.some.injEq] at hrs'
        obtain ⟨rs, hrsV, h1, h2⟩ := hvInl rs' hrs'
        subst hrsV
        have hrs0 := hs1.2.2.2.2.2.1 tupR0.1.2.2.2.2.1.1.1 rs hvEq
        exact ⟨h1, by have := hrs0.2; nlinarith⟩
      · simp only [he, ↓reduceIte] at hrs'
        have hrs0 := hs1.2.2.2.2.2.1 e rs' hrs'
        exact ⟨hrs0.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
          hrs0.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩),
    ?_⟩, ht0Le.trans hs1.1, hIdxB, hMsgOK⟩
  have hUpd := nodup_map_sum_update_le
    (List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
    (fun e => match s1.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0)
    (fun e => match (if e = tupR0.1.2.2.2.2.1.1.1 then some vim.1 else s1.2.2.2.1 e) with
      | some (.inl rs) => rs.2.2.length | _ => 0)
    tupR0.1.2.2.2.2.1.1.1 maxForwardJumps
    (fun e hne => by simp only [hne, ↓reduceIte]; exact le_rfl)
    (by
      simp only [↓reduceIte]
      cases hv' : vim.1 with
      | inr _ => exact Nat.zero_le _
      | inl rs' => obtain ⟨rs, hrsV, _, h2⟩ := hvInl rs' hv'; subst hrsV; rw [hvEq]; exact h2)
  exact (hUpd.trans (Nat.add_le_add_right hs1.2.2.2.2.2.2 _)).trans (by rw [Nat.add_one_mul])

private abbrev VRecvTupRaw (ℓ : ℕ) (Pt : Type) : Ty (SrcSigM ℓ Pt) :=
  .prod (FsHsRaw ℓ Pt) (.prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt)
    (.prod (.prod (.prod .nat (.opt (.base .t))) (.base .ct)) (.opt (FsRecRaw ℓ Pt))))))

private abbrev VRecvPVPre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ5 : Env (mapTy (fSortCKA ℓ Pt) (.sum (.base .rs) .nat : Ty (SrcSigM ℓ Pt)) ::
      mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (.opt (FsVpRaw ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt)))
        (routerStTy ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (VRecvTupRaw ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let v := envHd ρ5
  let s1 := envHd (envTl ρ5)
  let h1 := (envHd (envTl (envTl (envTl ρ5)))).1.2
  let r1 := (envHd (envTl (envTl (envTl ρ5)))).2
  let tup := (envHd (envTl (envTl (envTl (envTl ρ5))))).1
  let t0 := tup.2.2.2.2.1.1.1
  VpInv q qep' (used + 1) used s1 ∧ s1.2.2.2.1 t0 = some v ∧ t0 ≤ s1.2.2.2.2.2.2 ∧
  MbHsInv (w := w) q qep' (used + 1) (used + 1) used h1 ∧
  (∀ x, tup.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
  (BitCodec.encode tup.2.2.2.2.1.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
  Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) tup.2.2.2.2.1.2 ∧
  (∀ r, tup.2.2.2.2.2 = some r →
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
  RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) r1

private theorem vRecvC_afterPV_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (rc : RouterDlIjCert n q qep' qR sIdxTarget stage la idOf hw0 Ans Wd RInv QPre QPost qB)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    let vCtx5 : List (Ty (SrcSigM ℓ Pt)) :=
      .sum (.base .rs) .nat :: FsVpRaw ℓ Pt :: .opt (FsVpRaw ℓ Pt) ::
        .prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt) :: VRecvTupRaw ℓ Pt :: Γ
    let env5 :=
      liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.base .rs) .nat : Ty (SrcSigM ℓ Pt)))
        (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt))
          (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt (FsVpRaw ℓ Pt)))
            (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt)))
              (rStTy := routerStTy ℓ Pt)
              (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (VRecvTupRaw ℓ Pt))
                (rStTy := routerStTy ℓ Pt) envMap))))
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := vCtx5) env5 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero)))))
      (VRecvPVPre w ℓ n q qep' used Pt)
      (.bind (fsMultiBucketAuthFsRecvC (q + 1) B0 la 1 (.snd .v3) (.fst (.snd .v4))
                (.fst (.snd (.snd .v4))) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))))
                .v0 (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
                (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
                (.snd (.snd (.snd (.snd (.snd .v4))))))
        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
          (.caseOpt .v0 (.ret (.pair (.some .none) (.snd .v1)))
            (.ret (.pair (.some (.some (.pair
                (vpSetVR .v4 (.tset (vpVR .v4) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7))))))) (.some (.fst .v0))))
                (.pair (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
                  (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))
              (.snd .v2))))))
      (fun _ y =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
        (∀ s2 t0 idx mOut, y.1.1 = some (some (s2, (t0, (idx, mOut)))) →
          VpInv q qep' (used + 1) (used + 1) s2 ∧ t0 ≤ used + 1 ∧
          idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧ MsgOutOK ℓ n Pt mOut))
      (fsRecvBudget n used qb qB) := by
  intro vCtx5 env5 M
  let henv5 : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) vCtx5) u),
      isWireOnly (env5 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1
      (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst henv))))
  have hFsRecv := fsMultiBucketAuthFsRecvC_ok (P := VRecvPVPre w ℓ n q qep' used Pt)
    hb hused hB0Eq hPt qb rc henv5
    (isWireOnly_exprWk1 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)))
    (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
    (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
    (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
    (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
    (.snd (.snd (.snd (.snd (.snd .v4)))))
    rfl rfl rfl rfl rfl rfl rfl
    (fun ρ5 hp5 => by
      obtain ⟨hs1, hvEq, _, hh1, htl, heEnc, heSat, hrec, hr1⟩ := hp5
      dsimp only [envMapOfHenv]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq,
        evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq, eval_wk3_var0_snd_eq]
      simp only [eval_cpa_fst, eval_cpa_snd, eval_cpa_v0, eval_cpa_v3, eval_cpa_v4]
      exact ⟨hh1, htl,
        fun rs hrs => (hs1.2.2.2.2.2.1 _ rs (hvEq.trans (congrArg some hrs))).1,
        fun sIdx' hsIdx => hs1.2.2.2.2.1 _ sIdx' (hvEq.trans (congrArg some hsIdx)),
        heEnc, heSat, hrec, hr1⟩)
  refine sBind (Bk := 0) hFsRecv ?_
  have henv6 := henv_after hFsRecv henv5
  refine sCaseOpt (Bn := 0) (Bs := 0) henv6 rfl (fun _ _ _ => trivial)
    (sRet henv6 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ6 hp6 => by
        dsimp only [envMapOfHenv]
        rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq, eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v0]
        exact ⟨hp6.1.2.1, hp6.1.2.2.1, fun _ _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv6; intro henv7
  refine sCaseOpt (Bn := 0) (Bs := 0) henv7 rfl (fun _ _ _ => trivial)
    (sRet henv7 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ7 hp7 => by
        dsimp only [envMapOfHenv]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq,
          eval_cpa_pair, eval_cpa_some, eval_cpa_none, eval_cpa_snd, eval_cpa_v1]
        exact ⟨hp7.1.1.2.1, hp7.1.1.2.2.1, fun _ _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv7; intro henv8
  exact sRet henv8 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
    (fun _ _ _ =>
      ⟨⟨⟨⟨trivial, ⟨trivial, trivial, trivial⟩⟩,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩)
    (fun ρ8 hp8 => by
      let vim := envHd ρ8; let resInner := envHd (envTl ρ8); let yr2 := envHd (envTl (envTl ρ8))
      let v := envHd (envTl (envTl (envTl ρ8))); let s1 := envHd (envTl (envTl (envTl (envTl ρ8))))
      let x5 := envHd (envTl (envTl (envTl (envTl (envTl ρ8)))))
      let x6 := envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ8))))))
      let tupR0 := envHd (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ8)))))))
      let ρ := envTl (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ8)))))))
      obtain ⟨⟨⟨hpV, hh2, hr2, hResPost⟩, hSome1⟩, hSome2⟩ := hp8
      dsimp only [envMapOfHenv] at hSome1 hSome2 ⊢
      rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSome1
      rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hSome2
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
        evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq,
        evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq, eval_wk2_var0_snd_eq]
      obtain ⟨hIdxB, hMsgOK, hvInr, hvInl⟩ := hResPost vim.1 vim.2.1 vim.2.2 (hSome1.trans (congrArg some hSome2))
      have hvInl' : ∀ rs', vim.1 = Sum.inl rs' →
          ∃ rs, v = Sum.inl rs ∧ rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
            rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps := by
        intro rs' hv'
        obtain ⟨rs, hEq0, h1, h2⟩ := hvInl rs' hv'
        dsimp only [env5] at hEq0; rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hEq0
        exact ⟨rs, hEq0, h1, h2⟩
      obtain ⟨hh2', hPost⟩ := vRecv_final_post (w := w) (n := n) (q := q) (qep' := qep')
        (qR := qR) (used := used) vim resInner yr2 v s1 x5 x6 tupR0 (evalEnvMap envMap ρ)
        hpV.1 hpV.2.1 hpV.2.2.1 hh2 hIdxB hMsgOK hvInr hvInl'
      exact ⟨hh2', hr2, hPost⟩)

/-- `SubstSrcOK` for `vRecvC (hooksFSMultiBucketAuthC ...)`: combines `vRecvStep1C_ok` and
`fsMultiBucketAuthFsRecvC_ok`, stepping `VpInv q qep' used used` → `VpInv q qep' (used + 1) (used + 1)`
and `MbHsInv q qep' used used used` → `MbHsInv q qep' (used + 1) (used + 1) (used + 1)`. -/
theorem vRecvC_ok {n q qep' qR B0 sIdxTarget used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    (rc : RouterDlIjCert n q qep' qR sIdxTarget stage la idOf hw0 Ans Wd RInv QPre QPost qB)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsHsRaw ℓ Pt))
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsVpRaw ℓ Pt))
    (cE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (recE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (FsRecRaw ℓ Pt)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true)
    (hpW : isWireOnly pE = true) (hsW : isWireOnly sE = true)
    (hcW : isWireOnly cE = true) (hrecW : isWireOnly recE = true)
    (hPre : ∀ ρ, P ρ →
      let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
      let ρm := evalEnvMap envMap ρ
      MbHsInv (w := w) q qep' used used used ((compilePureAuxExpr M hE).eval ρm) ∧
      VpInv q qep' used used ((compilePureAuxExpr M sE).eval ρm) ∧
      (∀ x, ((compilePureAuxExpr M ctxE).eval ρm).2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      (BitCodec.encode (((compilePureAuxExpr M cE).eval ρm).2.2.1.1)).length ≤ sessQueryMaxF8 ℓ n ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n))
        ((compilePureAuxExpr M cE).eval ρm).2 ∧
      (∀ r, (compilePureAuxExpr M recE).eval ρm = some r →
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (rExpr.eval ρ)) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (vRecvC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE cE recE)
      (fun _ y =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
        (∀ s2 t0 idx mOut, y.1.1 = some (some (s2, (t0, (idx, mOut)))) →
          VpInv q qep' (used + 1) (used + 1) s2 ∧ t0 ≤ used + 1 ∧
          idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧ MsgOutOK ℓ n Pt mOut))
      (startRecvBudget q Bbv qb + fsRecvBudget n used qb qB) := by
  intro M
  have h1Fit : Fits w 1 := fits_mono (by omega) hb.fit2
  let b1 := startRecvBudget q Bbv qb; let b2 := fsRecvBudget n used qb qB
  let tupE := Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))
  have htupW : isWireOnly tupE = true := by simp [tupE, isWireOnly, hhW, hctxW, hpW, hsW, hcW, hrecW]
  have hRet0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P (.ret tupE)
      (fun _ v =>
        MbHsInv (w := w) q qep' used used used v.1.1 ∧ VpInv q qep' used used v.1.2.2.2.1 ∧
        (∀ x, v.1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
        (BitCodec.encode v.1.2.2.2.2.1.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) v.1.2.2.2.2.1.2 ∧
        (∀ r, v.1.2.2.2.2.2 = some r →
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) v.2) 0 :=
    sRet henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ)) hPre
  dsimp only [vRecvC, hooksFSMultiBucketAuthC]
  refine sBind (Bk := b1 + b2) hRet0 ?_
  have henv1 := henv_after hRet0 henv
  refine sIte (Bc := 0) (Bd := b1 + b2) henv1 rfl
    (fun ρ1 hp1 _ => by
      have hs0 : ((envHd ρ1).1.2.2.2.1.2.2.2.2.2.2 : ℕ) ≤ used := hp1.2.2.1.1
      rw [env_cons_eta ρ1]
      exact exprFitsW_orE (exprFitsW_sendsInE hb.fit2 trivial trivial)
        ⟨⟨trivial, h1Fit, fits_mono ((Nat.succ_le_succ hs0).trans (Nat.le_trans hused (Nat.le_add_right q 3))) hb.fitL1⟩, trivial⟩)
    (sRet henv1 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        dsimp only [envMapOfHenv]
        rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq, eval_cpa_pair, eval_cpa_some, eval_cpa_none,
          eval_cpa_fst, eval_cpa_v0]
        exact ⟨hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          hp1.1.2.2.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩))
    ?_
  have hStep1 := vRecvStep1C_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (sIdx := sIdxTarget) (stage := stage) (la := la) (gMain := gMain) (par := par)
    (P := fun (ρ1 : EnvOfHenv henv1) =>
      MbHsInv (w := w) q qep' used used used (envHd ρ1).1.1 ∧
      VpInv q qep' used used (envHd ρ1).1.2.2.2.1 ∧
      (∀ x, (envHd ρ1).1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      (BitCodec.encode (envHd ρ1).1.2.2.2.2.1.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) (envHd ρ1).1.2.2.2.2.1.2 ∧
      (∀ r, (envHd ρ1).1.2.2.2.2.2 = some r →
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r.2.1.1, r.2.1.2)).length ≤ sessSendMaxF8 ℓ) ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (envHd ρ1).2)
    hb hused hPt qb hBv henv1 isWireOnly_wk_var0_snd
    (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd (.snd .v0)))))
    rfl rfl rfl rfl rfl
    (fun ρ1 hp1 => by dsimp only [envMapOfHenv]; rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0]; exact hp1.1)
    (fun ρ1 hp1 => by dsimp only [envMapOfHenv]; rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v0]; exact hp1.2.1)
  apply SubstSrcOK.of_pre_le _ (fun _ hp1 => hp1.1.2) le_rfl
  refine sBind (Bk := b2) hStep1 ?_
  have henv2 := henv_after hStep1 henv1
  refine sCaseOpt (Bn := 0) (Bs := b2) henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 => by
        dsimp only [envMapOfHenv, henv2]
        rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq, eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v0]
        have hrEq : (envHd ρ2).2 = (envHd (envTl ρ2)).2 := by simpa only [eval_var0_snd_eq] using hp2.1.2.2.1
        exact ⟨hp2.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
          (hrEq.symm ▸ hp2.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv2; intro henv3
  refine sCaseOpt (Bn := 0) (Bs := b2) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ3 hp3 => by
        dsimp only [envMapOfHenv, henv3, henv2]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq,
          eval_cpa_pair, eval_cpa_some, eval_cpa_none, eval_cpa_snd, eval_cpa_v1]
        have hrEq : (envHd (envTl ρ3)).2 = (envHd (envTl (envTl ρ3))).2 := by
          simpa only [eval_var0_snd_eq] using hp3.1.1.2.2.1
        exact ⟨hp3.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
          (hrEq.symm ▸ hp3.1.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv3; intro henv4
  refine sCaseOpt (Bn := 0) (Bs := b2) henv4 rfl (fun _ _ _ => ⟨trivial, trivial⟩)
    (sRet henv4 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, henv4, henv3, henv2]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
          eval_wk2_var0_snd_eq, eval_cpa_pair, eval_cpa_some, eval_cpa_none, eval_cpa_snd, eval_cpa_v2]
        have hrEq : (envHd (envTl (envTl ρ4))).2 = (envHd (envTl (envTl (envTl ρ4)))).2 := by
          simpa only [eval_var0_snd_eq] using hp4.1.1.1.2.2.1
        exact ⟨hp4.1.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
          (hrEq.symm ▸ hp4.1.1.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv4; intro henv5
  apply SubstSrcOK.of_pre_le (VRecvPVPre w ℓ n q qep' used Pt)
    (fun ρ5 hp5 => by
      obtain ⟨⟨⟨⟨hp1Pre, hh1, hrEq, hs1Post⟩, hSome1⟩, hSome2⟩, hVrEq⟩ := hp5
      dsimp only [envMapOfHenv, henv4, henv3, henv2, vpVR] at hSome1 hSome2 hVrEq
      rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSome1
      rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hSome2
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
        evalEnvMap_liftEnvFst_eq] at hVrEq
      simp only [compilePureAuxExpr, Expr.eval, ReductionDsl.MacroLift.mapVarAux, Expr.v0, Expr.v3,
        env_cons_get_zero, env_cons_get_succ] at hVrEq
      rw [eval_var0_snd_eq] at hrEq
      have hs1 := hs1Post (envHd (envTl ρ5)) (hSome1.trans (congrArg some hSome2))
      have ht0Le : (envHd (envTl (envTl (envTl (envTl ρ5))))).1.2.2.2.2.1.1.1 ≤
          (envHd (envTl ρ5)).2.2.2.2.2.2 := by
        by_contra hgt; have hnone := hs1.2.2.2.1 _ (Nat.lt_of_not_ge hgt); rw [hnone] at hVrEq; cases hVrEq
      exact ⟨hs1, hVrEq, ht0Le, hh1, hp1Pre.2.2.1, hp1Pre.2.2.2.1, hp1Pre.2.2.2.2.1,
        hp1Pre.2.2.2.2.2.1, hrEq.symm ▸ hp1Pre.2.2.2.2.2.2⟩) le_rfl
  exact vRecvC_afterPV_ok hb hused hB0Eq hPt qb rc henv

abbrev GsAcceptProps {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q qep' u : ℕ) (s_acc : (FsGsTy ℓ Pt).denote) : Prop :=
  (∀ vp, (vp = s_acc.1.1 ∨ vp = s_acc.1.2) → VpInv q qep' u u vp) ∧
  (s_acc.2.2.2.1.1 ≤ qep' + 2 ∧ s_acc.2.2.2.1.2 ≤ qep' + 2) ∧
  (s_acc.2.2.2.2.1.1 ≤ u ∧ s_acc.2.2.2.2.1.2 ≤ u) ∧
  (∀ x, s_acc.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
  s_acc.2.2.2.2.2.2.1.length ≤ u ∧
  (∀ rec ∈ s_acc.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ u ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
  s_acc.2.2.2.2.2.2.2.1.length ≤ u ∧
  (∀ e,
    s_acc.2.2.2.2.2.2.2.2.2.1.1 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    s_acc.2.2.2.2.2.2.2.2.2.1.2 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) ∧
  s_acc.2.2.2.2.2.2.2.2.2.2.1.length ≤ u ∧
  s_acc.2.2.2.2.2.2.2.2.2.2.2.length ≤ u

private theorem gsAcceptProps_cAcceptBody (qep' qR B0 : ℕ) {q u : ℕ}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (ρm : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (delv : (FsGsTy ℓ Pt).denote) (p0v : Bool)
    (new0v : (FsVpTy ℓ Pt).denote) (pos0v : Bool × ℕ × ℕ)
    (hdel : GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' u delv)
    (hnew : VpInv q qep' u u new0v)
    (hposEp : pos0v.2.1 ≤ qep' + 2)
    (hposIdx : pos0v.2.2 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) :
    let Γ₁ : List (Ty (SrcSigM ℓ Pt)) :=
      .prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt) posTy)) :: Γ
    let M₀ := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let ρ₁ : Env (mapCtx M₀.fSort (.prod IdKey IdKey) Γ₁) :=
      Env.cons (t := mapTy M₀.fSort (.prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt) posTy))))
        (delv, p0v, new0v, pos0v) ρm
    let s1E : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (FsGsRaw ℓ Pt) := .fst .v0
    let p0E : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ .bool := .fst (.snd .v0)
    let st0E : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (FsVpRaw ℓ Pt) := .fst (.snd (.snd .v0))
    let pos0E : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ posTy := .snd (.snd (.snd .v0))
    let body : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (FsGsRaw ℓ Pt) :=
      CryptoGames.SM.Engine.cGsMk
        (pSet (cGsSt s1E) p0E st0E) (CryptoGames.SM.Engine.cGsB s1E) (cGsWin s1E)
        (pSet (cGsEpoch s1E) p0E (maxN (pGet (cGsEpoch s1E) p0E) (posEpoch pos0E)))
        (CryptoGames.SM.Engine.cGsIdx s1E) (cGsTL s1E) (cGsTrans s1E)
        (CryptoGames.SM.Engine.cGsChall s1E) (CryptoGames.SM.Engine.cGsComp s1E)
        (maxAccSet (cGsMaxAcc s1E) p0E (posEpoch pos0E)
          (maxN (maxAccGet (cGsMaxAcc s1E) p0E (posEpoch pos0E)) (posIdx pos0E)))
        (CryptoGames.SM.Engine.cGsLeaks s1E) (CryptoGames.SM.Engine.cGsCorrs s1E)
    GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' u ((compilePureAuxExpr M₀ body).eval ρ₁) := by
  intro Γ₁ M₀ ρ₁ s1E p0E st0E pos0E body
  have hs1Eq : (compilePureAuxExpr M₀ s1E).eval ρ₁ = delv := by dsimp only [s1E, ρ₁]; rw [eval_cpa_fst, eval_cpa_v0]
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12⟩ := eval_cpa_cGsFields M₀ s1E ρ₁
  rw [hs1Eq] at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12
  dsimp only [body]; rw [eval_cpa_cGsMk]; dsimp only [GsAcceptProps]; rw [hf5, hf6, hf7, hf8, hf11, hf12]
  obtain ⟨hdVp, hdEp, hdIdx, hdTL, hdTrL, hdTrOk, hdChL, hdMa, hdLkL, hdCrL⟩ := hdel
  have hp0Eq : (compilePureAuxExpr M₀ p0E).eval ρ₁ = p0v := by
    dsimp only [p0E, ρ₁]; rw [eval_cpa_fst, eval_cpa_snd, eval_cpa_v0]
  have hst0Eq : (compilePureAuxExpr M₀ st0E).eval ρ₁ = new0v := by
    dsimp only [st0E, ρ₁]; rw [eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_v0]
  have hpe : (compilePureAuxExpr M₀ (posEpoch pos0E)).eval ρ₁ = pos0v.2.1 := by
    dsimp only [posEpoch, pos0E, ρ₁]; rw [eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v0]
  have hpi : (compilePureAuxExpr M₀ (posIdx pos0E)).eval ρ₁ = pos0v.2.2 := by
    dsimp only [posIdx, pos0E, ρ₁]; rw [eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v0]
  refine ⟨?_, ?_, hdIdx, hdTL, hdTrL, hdTrOk, hdChL, ?_, hdLkL, hdCrL⟩
  · intro vp hvp
    rw [eval_cpa_pSet, hf1, hp0Eq, hst0Eq] at hvp
    cases hp0 : p0v <;> simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hvp
    · rcases hvp with rfl | rfl <;> [exact hnew; exact hdVp _ (Or.inr rfl)]
    · rcases hvp with rfl | rfl <;> [exact hdVp _ (Or.inl rfl); exact hnew]
  · rw [eval_cpa_pSet, hf4, hp0Eq]
    have hmEp : (compilePureAuxExpr M₀ (maxN (pGet (cGsEpoch s1E) p0E) (posEpoch pos0E))).eval ρ₁ ≤ qep' + 2 := by
      rw [eval_cpa_maxN, eval_cpa_pGet, hp0Eq, hf4, hpe]
      refine max_le ?_ hposEp; split_ifs <;> [exact hdEp.2; exact hdEp.1]
    cases p0v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨hmEp, hdEp.2⟩; exact ⟨hdEp.1, hmEp⟩]
  · intro e
    let valE := maxN (maxAccGet (cGsMaxAcc s1E) p0E (posEpoch pos0E)) (posIdx pos0E)
    have hmMa : (compilePureAuxExpr M₀ valE).eval ρ₁ ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat := by
      dsimp only [valE]; rw [eval_cpa_maxN, eval_cpa_maxAccGet, hp0Eq, hf10, hpe, hpi]
      refine max_le ?_ hposIdx; split_ifs <;> [exact (hdMa _).2; exact (hdMa _).1]
    rw [cpa_maxAccSet]
    refine ⟨?_, ?_⟩
    · rw [eval_maxAccSet_fst]; split_ifs <;> [exact hmMa; exact (hdMa e).1]
    · rw [eval_maxAccSet_snd]; split_ifs <;> [exact hmMa; exact (hdMa e).2]

private theorem cAcceptE_gsAcceptProps {q qep' qR B0 u : ℕ}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (newE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsVpRaw ℓ Pt))
    (posE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ posTy)
    (ρm : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hs0 : GsInv (w := w) q qep' u ((compilePureAuxExpr (fsBnd qep' qR B0) sE).eval ρm))
    (hnew : VpInv q qep' u u ((compilePureAuxExpr (fsBnd qep' qR B0) newE).eval ρm))
    (hposEp : ((compilePureAuxExpr (fsBnd qep' qR B0) posE).eval ρm).2.1 ≤ qep' + 2)
    (hposIdx : ((compilePureAuxExpr (fsBnd qep' qR B0) posE).eval ρm).2.2 ≤
        max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) :
    GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' u
      ((compilePureAuxExpr (fsBnd qep' qR B0) (cAcceptE (q + 1) sE pE newE posE)).eval ρm) := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have hdel : GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' u
      ((compilePureAuxExpr M (cDeleteE (q + 1) sE posE)).eval ρm) := by
    dsimp only [cDeleteE]; rw [eval_cpa_letE, eval_cpa_pair]
    let ρd := Env.cons (t := mapTy M.fSort (.prod (FsGsRaw ℓ Pt) posTy)) ((compilePureAuxExpr M sE).eval ρm, (compilePureAuxExpr M posE).eval ρm) ρm
    obtain ⟨hd1, _, _, hd4, hd5, hd6, hd7, hd8, _, hd10, hd11, hd12⟩ := eval_cpa_cGsFields M (.fst .v0) ρd
    have hsFst : (compilePureAuxExpr M (.fst .v0)).eval ρd = (compilePureAuxExpr M sE).eval ρm := by
      rw [eval_cpa_fst, eval_cpa_v0]
    rw [hsFst] at hd1 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12
    rw [eval_cpa_cGsMk]; dsimp only [GsAcceptProps]; rw [hd1, hd4, hd5, hd6, hd10, hd11, hd12]
    refine ⟨hs0.vp_ok, hs0.ep_le, hs0.idx_le, hs0.tL_le, ?_, ?_, ?_, hs0.maxAcc_le, hs0.leaks_len, hs0.corrs_len⟩
    · change (List.foldr _ [] (((compilePureAuxExpr M (cGsTrans (.fst .v0))).eval ρd).take (q + 1))).length ≤ u
      rw [hd7]; exact (foldr_filter_length_le _ _).trans (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs0.trans_len)
    · intro rec hrec
      change rec ∈ List.foldr _ [] (((compilePureAuxExpr M (cGsTrans (.fst .v0))).eval ρd).take (q + 1)) at hrec
      rw [hd7] at hrec; exact hs0.trans_ok rec (List.mem_of_mem_take (foldr_filter_mem _ _ hrec))
    · change (List.foldr _ [] (((compilePureAuxExpr M (CryptoGames.SM.Engine.cGsChall (.fst .v0))).eval ρd).take (q + 1))).length ≤ u
      rw [hd8]; exact (foldr_filter_length_le _ _).trans (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs0.chall_len)
  dsimp only [cAcceptE]; rw [eval_cpa_letE, eval_cpa_pair, eval_cpa_pair, eval_cpa_pair]
  exact gsAcceptProps_cAcceptBody (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) (idOf := idOf) qep' qR B0 ρm _ _ _ _ hdel hnew hposEp hposIdx

/-- `SubstSrcOK` for `commitEC (hooksFSMultiBucketAuthC ...) (q + 1)`: **`0` dynamic cost**,
preserving `GsInv (w := w) q qep' (used + 1)` and `MbHsInv`. -/
theorem commitEC_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (esE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (oldE newE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsVpRaw ℓ Pt))
    (posE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ posTy)
    (hesW : isWireOnly esE = true) (hsW : isWireOnly sE = true)
    (hpW : isWireOnly pE = true) (holdW : isWireOnly oldE = true)
    (hnewW : isWireOnly newE = true) (hposW : isWireOnly posE = true)
    (hPre : ∀ ρ, P ρ →
      let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
      let ρm := evalEnvMap envMap ρ
      GsInv (w := w) q qep' (used + 1) ((compilePureAuxExpr M esE).eval ρm).1 ∧
      MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) ((compilePureAuxExpr M esE).eval ρm).2.1 ∧
      GsInv (w := w) q qep' (used + 1) ((compilePureAuxExpr M sE).eval ρm) ∧
      VpInv q qep' (used + 1) (used + 1) ((compilePureAuxExpr M newE).eval ρm) ∧
      ((compilePureAuxExpr M posE).eval ρm).2.1 ≤ qep' + 2 ∧
      ((compilePureAuxExpr M posE).eval ρm).2.2 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (commitEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1)
        esE sE pE oldE newE posE)
      (fun ρ y =>
        GsInv (w := w) q qep' (used + 1) y.1.2.1 ∧
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
        y.2 = rExpr.eval ρ ∧
        (∀ s_acc, y.1.1 = some s_acc → GsInv (w := w) q qep' (used + 1) s_acc))
      0 := by
  intro M
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  have hL2 : Fits w ((q + 1) + 1) := fits_mono (by omega) hb.fitL1
  have hRaw : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (commitEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1)
        esE sE pE oldE newE posE)
      (fun ρ y =>
        GsInv (w := w) q qep' (used + 1) y.1.2.1 ∧
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
        y.2 = rExpr.eval ρ ∧
        (∀ s_acc, y.1.1 = some s_acc → GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) s_acc)) 0 := by
    dsimp only [commitEC, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC]
    have hStep0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
        (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
        envMap rExpr P
        (.ret (.pair esE (.pair (cAcceptE (q + 1) sE pE newE posE) (.pair pE (.pair oldE newE)))))
        (fun ρ v =>
          GsInv (w := w) q qep' (used + 1) v.1.1.1 ∧
          MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) v.1.1.2.1 ∧
          VpInv q qep' (used + 1) (used + 1) v.1.2.2.2.2 ∧
          GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) v.1.2.1 ∧
          v.2 = rExpr.eval ρ) 0 :=
      sRet henv hr
        (by
          simp [cAcceptE, cDeleteE, CryptoGames.SM.Engine.cCompDeleteE,
            CryptoGames.SM.Engine.cCompSetE, CryptoGames.SM.Engine.cGsMk, cGsSt,
            CryptoGames.SM.Engine.cGsB, cGsWin, cGsEpoch, CryptoGames.SM.Engine.cGsIdx, cGsTL,
            cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, cGsMaxAcc,
            CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, pSet, pGet, maxAccSet,
            maxAccGet, maxN, CryptoGames.SM.leN, CryptoGames.SM.posEq, CryptoGames.SM.boolEq,
            CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.posSender, posEpoch, posIdx, noOpExpr,
            Expr.v0, Expr.v1, Expr.v2, noOpExpr_of_isWireOnly _ hesW, noOpExpr_of_isWireOnly _ hsW,
            noOpExpr_of_isWireOnly _ hpW, noOpExpr_of_isWireOnly _ holdW,
            noOpExpr_of_isWireOnly _ hnewW, noOpExpr_of_isWireOnly _ hposW])
        (fun ρ _ _ =>
          let ρm := evalEnvMap envMap ρ
          ⟨exprFitsW_compile_wire M esE hesW ρm,
           ⟨exprFitsW_cAcceptE M (q + 1) hL hL2 sE pE newE posE ρm
              (exprFitsW_compile_wire M sE hsW ρm) (exprFitsW_compile_wire M pE hpW ρm)
              (exprFitsW_compile_wire M newE hnewW ρm) (exprFitsW_compile_wire M posE hposW ρm),
            ⟨exprFitsW_compile_wire M pE hpW ρm,
             ⟨exprFitsW_compile_wire M oldE holdW ρm, exprFitsW_compile_wire M newE hnewW ρm⟩⟩⟩⟩)
        (fun ρ hp => by
          obtain ⟨hesG, hesH, hs0, hnew, hposEp, hposIdx⟩ := hPre ρ hp
          rw [eval_cpa_pair, eval_cpa_pair, eval_cpa_pair, eval_cpa_pair]
          exact ⟨hesG, hesH, hnew,
            cAcceptE_gsAcceptProps (w := w) (q := q) (qep' := qep') (qR := qR) (B0 := B0)
              (u := used + 1) sE pE newE posE (evalEnvMap envMap ρ) hs0 hnew hposEp hposIdx, rfl⟩)
    refine sBind (Bk := 0) hStep0 ?_
    have henv1 := henv_after hStep0 henv
    have hStep1 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
        (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
        (envMapOfHenv henv1) (.snd (.var .zero))
        (fun ρ1 => P (envTl ρ1) ∧
          (GsInv (w := w) q qep' (used + 1) (envHd ρ1).1.1.1 ∧
           MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) (envHd ρ1).1.1.2.1 ∧
           VpInv q qep' (used + 1) (used + 1) (envHd ρ1).1.2.2.2.2 ∧
           GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) (envHd ρ1).1.2.1 ∧
           (envHd ρ1).2 = rExpr.eval (envTl ρ1)))
        (.ret (.pair (.some (.snd (.snd (.snd (.snd .v0))))) (esH (.fst .v0))))
        (fun ρ1 w1 =>
          GsInv (w := w) q qep' (used + 1) (envHd ρ1).1.1.1 ∧
          MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) (envHd ρ1).1.1.2.1 ∧
          VpInv q qep' (used + 1) (used + 1) (envHd ρ1).1.2.2.2.2 ∧
          GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) (envHd ρ1).1.2.1 ∧
          w1.2 = rExpr.eval (envTl ρ1) ∧
          w1.1.1 = some (envHd ρ1).1.2.2.2.2 ∧ w1.1.2 = (envHd ρ1).1.1.2.1) 0 :=
      sRet henv1 isWireOnly_wk_var0_snd (by simp [esH, noOpExpr, Expr.v0])
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 => by
          dsimp only [esH]
          rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0]
          exact ⟨hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, hp1.2.2.2.2.2, trivial, trivial⟩)
    refine sBind (Bk := 0) hStep1 ?_
    have henv2 := henv_after hStep1 henv1
    refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial)
      (sRet henv2 isWireOnly_wk_var0_snd (by simp [esMk, esG, noOpExpr, Expr.v0, Expr.v1])
        (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
        (fun ρ2 hp2 => by
          obtain ⟨hesG, hesH, _, _, hr2Eq, _, hh'Eq⟩ := hp2.1.2
          dsimp only [envMapOfHenv, esG]
          rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_none, eval_cpa_esMk, eval_cpa_bool, eval_cpa_fst,
            eval_cpa_snd, eval_cpa_v0, eval_cpa_v1]
          exact ⟨hesG, hh'Eq.symm ▸ hesH, hr2Eq, fun _ h => nomatch h⟩))
      (sRet (isWireOnly_liftEnv1 henv2) (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl
        (fun _ _ _ =>
          ⟨⟨⟨trivial, trivial, trivial⟩,
            ⟨exprFitsW_pSet trivial trivial trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
              ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
           ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
        (fun ρ3 hp3 => by
          obtain ⟨hesG, hesH, hnew, hs1P, hr2Eq, hresEq, hh'Eq⟩ := hp3.1.2
          have hSomeEq : (envHd (envTl ρ3)).1.1 = some (envHd ρ3) := by
            have h := hp3.2
            rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at h; exact h
          have hnewEq : envHd ρ3 = (envHd (envTl (envTl ρ3))).1.2.2.2.2 :=
            Option.some.inj (hSomeEq.symm.trans hresEq)
          dsimp only [envMapOfHenv, esG, esAbort]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_cGsSetStP, eval_cpa_esMk,
            eval_cpa_fst, eval_cpa_snd, eval_cpa_v0, eval_cpa_v1, eval_cpa_v2]
          refine ⟨hesG, hh'Eq.symm ▸ hesH, hr2Eq, fun s_acc hsAcc => ?_⟩
          rw [← Option.some.inj hsAcc]
          refine ⟨fun vp hvp => ?_, hs1P.2.1, hs1P.2.2.1, hs1P.2.2.2.1, hs1P.2.2.2.2.1,
            hs1P.2.2.2.2.2.1, hs1P.2.2.2.2.2.2.1, hs1P.2.2.2.2.2.2.2.1, hs1P.2.2.2.2.2.2.2.2.1,
            hs1P.2.2.2.2.2.2.2.2.2⟩
          rcases cGsSetStP_vp_mem (envHd (envTl (envTl ρ3))).1.2.1 (envHd ρ3) vp hvp with hOld | rfl
          · exact hs1P.1 vp hOld
          · exact hnewEq ▸ hnew))
  exact (SubstSrcOK.withValFitsW hRaw).conseq (fun _ h => h)
    (fun _ y _ ⟨⟨hg, hh, hrEq, hsAcc⟩, hvf⟩ =>
      ⟨hg, hh, hrEq, fun s_acc hs => by
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hsAcc s_acc hs
        have hvfOpt : ValFitsW w (aEnc ℓ Pt) (.opt (FsGsTy ℓ Pt)) y.1.1 := hvf.1.1
        rw [hs] at hvfOpt
        exact ⟨hvfOpt, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩⟩) le_rfl

end MonadicCerts

end Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicB
