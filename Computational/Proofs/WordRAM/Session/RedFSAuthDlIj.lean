/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import FsAnsPred, FsSiteD, Fs*Raw, and fsMapSamp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, and RedFSAuth4ArmCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicB  -- proof-setup: allow-public-import sibling shard of RedFSAuthDlIj; shared definitions appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import FsAuthReach and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps

/-!
# `#47 redFSAuth` Receive-Side `.dl` & `.ij` Arms (`Session/RedFSAuthDlIj`, C7C)

**Not trusted.** §3c (`deliverEC_ok`, `injectEC_ok`) and §4 (`redFSAuth_hDlIj_of_router`,
`FsAuthBext`/`FsAuthQPre`/`FsAuthQPost`, `redFSAuthDlIjRecvB`) closing the `.dl` and `.ij` arms
of `#47 redFSAuth` (Shard 5/5 of `RedFSAuthDlIj`).

LEAVES: `#47` (`redFSAuth`, `.dl`/`.ij` arms).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses otherE pGet posEpoch posIdx posTy
  validGuessE)
open CryptoGames.SM.Construction (Header bucketAuthCfgEC healEpoch)
open CryptoGames.SM.Engine (cChallContainsE cGsSt cGsSetWin cGsTy cGsWin cMustBeCorrectE cRecMsg
  cRecPos cTrivialE commitEC deliverEC esAbort esG esH esMk esSetG esSetH esTy injectEC optNatLit
  vpTcurNat)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp Env Expr IdKey Ops PlainT Ty UniformSamplerTag Var
  atomicFig8Ops atomicSig fig8CtV fig8SmCodec fsRrDec fsaeadHeaderIface lctT lpubOfV lpubT
  partyToBool)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthDlIj

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (hooksFSMultiBucketAuthC
  redFSAuthMultiBucketProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 evalEnvMap exprWk1
  fsMultiPureAuxBundle liftEnv1 liftEnvFst routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsGsRaw FsHsRaw FsRecRaw
  FsSiteD FsVpRaw fsMapSamp sBind sCaseOpt sIte sRet sRetSrc sWithFitsConseq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_sat_ofCapAndNat
  fsQC_dl_XQ_le fsQC_ij_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (exprFitsW_healedByE exprFitsW_leN
  exprFitsW_maxAccGet exprFitsW_minN exprFitsW_orE exprFitsW_pGet exprFitsW_posEq)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_ite liftReE_letE liftReE_not liftReE_pair)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd aEnc_bv_len_bv256 fits_mono)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst noOpExpr noOpExpr_of_isWireOnly sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicA (SrcOOM SrcSigM env_cons_eta
  env_cons_get_succ env_cons_get_zero env_eta2 env_eta3 evalEnvMap_liftEnv1_eq
  evalEnvMap_liftEnvFst_eq eval_cpa_and eval_cpa_bool eval_cpa_cGsFields eval_cpa_cGsMk
  eval_cpa_esSetG eval_cpa_esSetH eval_cpa_fst eval_cpa_inl eval_cpa_inr eval_cpa_ite
  eval_cpa_letE eval_cpa_lt eval_cpa_nat eval_cpa_none eval_cpa_pGet eval_cpa_pair eval_cpa_snd
  eval_cpa_some eval_cpa_unit eval_cpa_v0 eval_cpa_v1 eval_cpa_v2 eval_cpa_v3 eval_cpa_v4
  eval_cpa_v5 eval_cpa_v6 eval_var0_snd_eq eval_wk1_var0_snd_eq eval_wk2_var0_snd_eq
  eval_wk3_var0_snd_eq exprFitsW_compile_wire exprFitsW_validGuessE_tL fits_cpa_and fits_cpa_bool
  fits_cpa_cGsMk fits_cpa_fst fits_cpa_inl fits_cpa_inr fits_cpa_ite fits_cpa_letE fits_cpa_pair
  fits_cpa_snd fits_cpa_some fits_cpa_unit fits_cpa_v2 fits_cpa_var fsRecvBudget
  isWireOnly_exprWk1 sessOK_noOp_const startRecvBudget)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicB (GsAcceptProps RouterDlIjCert
  commitEC_ok vRecvC_ok)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure (FsAuthStepBudget FsGsTy FsHsTy GsInv
  MbHsInv MsgOutOK VpInv cInTransitE_fs_ok eqMOp_deliver_ok fsAuthStepBudget_of_fig8 fsBnd
  isHonestHdrMultiBucketE_ok on_mkFsBundle)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (EnvOfHenv SubstSrcOK.caseOpt_src
  SubstSrcOK.ite_src SubstSrcOK.of_pre_le envMapOfHenv henv_after intro_henv1
  isWireOnly_wk_var0_snd primQueryBnd_fsQC)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_nat_length_le_of_lt_pow
  encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  LocalRouterOut fig8Ct_in_unpack fsAuthCapIn fsAuthCapK isWireOnly_envTop3
  mkHandle5Arm_dl_substOK mkHandle5Arm_ij_substOK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv maxWNat wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

section DlIjHelpers

section MonadicCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

attribute [local simp] env_cons_get_zero env_cons_get_succ

/-! ### §3c. `deliverEC_ok`, `injectEC_ok`, & Full `.dl` / `.ij` Arm Discharges -/

private abbrev DlIjTup4Ty (ℓ : ℕ) (Pt : Type) : Ty (SrcSigM ℓ Pt) :=
  .prod (FsVpRaw ℓ Pt) (.prod .nat (.prod .nat (.base .msg)))

private abbrev DlIjArgTy (ℓ : ℕ) (Pt : Type) : Ty (SrcSigM ℓ Pt) :=
  .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))

private abbrev DlIjRetTy (ℓ : ℕ) (Pt : Type) : Ty (SrcSigM ℓ Pt) :=
  .prod (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt))

private abbrev DlIjPost (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    (y : ((Option (Unit ⊕ (ℕ × (ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) ×
      ((FsGsTy ℓ Pt).denote × (FsHsTy ℓ Pt).denote × Bool)) × (routerStTy ℓ Pt).denote)) : Prop :=
  GsInv (w := w) q qep' (used + 1) y.1.2.1 ∧
  MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
  RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧
  (∀ t' i' mOut, y.1.1 = some (.inr (t', (i', mOut))) →
    t' ≤ used + 1 ∧ i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))

private abbrev DlIjStep0Post (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (mapTy (fSortCKA ℓ Pt) (DlIjArgTy ℓ Pt)).denote × (routerStTy ℓ Pt).denote) : Prop :=
  GsInv (w := w) q qep' used v.1.1.1 ∧
  MbHsInv (w := w) q qep' used used used v.1.1.2.1 ∧
  (BitCodec.encode v.1.2.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
  v.1.2.2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20 ∧
  Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) v.1.2.2.2 ∧
  RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) v.2

private abbrev DeliverAccPre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ5 : Env (mapTy (fSortCKA ℓ Pt) (DlIjTup4Ty ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (.opt (DlIjTup4Ty ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt))) (routerStTy ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (FsRecRaw ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (DlIjArgTy ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let tup4 := envHd ρ5
  let h' := (envHd (envTl (envTl ρ5))).1.2
  let r' := (envHd (envTl (envTl ρ5))).2
  let r1 := envHd (envTl (envTl (envTl ρ5)))
  let es0 := (envHd (envTl (envTl (envTl (envTl ρ5))))).1.1
  GsInv (w := w) q qep' (used + 1) es0.1 ∧
  MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) h' ∧
  RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r' ∧
  VpInv q qep' (used + 1) (used + 1) tup4.1 ∧
  tup4.2.1 ≤ used + 1 ∧ tup4.2.2.1 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
  MsgOutOK ℓ n Pt tup4.2.2.2 ∧
  r1.1.2.1 ≤ qep' + 2 ∧ r1.1.2.2 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r1.2.1.1, r1.2.1.2)).length ≤ sessSendMaxF8 ℓ

private abbrev InjectVRPre (w ℓ n q qep' used : ℕ) (Pt : Type) [BitCodec Pt]
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ4 : Env (mapTy (fSortCKA ℓ Pt) (DlIjTup4Ty ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (.opt (DlIjTup4Ty ℓ Pt)) ::
      .prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt))) (routerStTy ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (DlIjArgTy ℓ Pt)) (routerStTy ℓ Pt) :: Δ)) : Prop :=
  let tup4 := envHd ρ4
  let h' := (envHd (envTl (envTl ρ4))).1.2
  let r' := (envHd (envTl (envTl ρ4))).2
  let es0 := (envHd (envTl (envTl (envTl ρ4)))).1.1
  GsInv (w := w) q qep' (used + 1) es0.1 ∧
  MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) h' ∧
  RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r' ∧
  VpInv q qep' (used + 1) (used + 1) tup4.1 ∧
  tup4.2.1 ≤ used + 1 ∧ tup4.2.2.1 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
  MsgOutOK ℓ n Pt tup4.2.2.2

private theorem exprFitsW_cMustBeCorrectE_fs {n q qep' qR B0 used : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {Γ : List (Ty (SrcSigM ℓ Pt))}
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (rE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsRecRaw ℓ Pt))
    (hsW : isWireOnly sE = true) (hpW : isWireOnly pE = true) (hrW : isWireOnly rE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hs : GsInv (w := w) q qep' used
      ((compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) sE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (cMustBeCorrectE (q + 1) maxForwardJumps sE pE rE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have h1 : Fits w 1 := fits_mono (by omega) hb.fit2
  have hms : Fits w maxForwardJumps := fits_mono (by omega) hb.fitMaxAcc
  have hma_le :
      (if (compilePureAuxExpr M pE).eval ρ
        then ((compilePureAuxExpr M sE).eval ρ).2.2.2.2.2.2.2.2.2.1.2
        else ((compilePureAuxExpr M sE).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
        ((compilePureAuxExpr M rE).eval ρ).1.2.1 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat := by
    cases (compilePureAuxExpr M pE).eval ρ <;> [exact (hs.maxAcc_le _).1; exact (hs.maxAcc_le _).2]
  exact ⟨⟨exprFitsW_compile_wire M sE hsW ρ, exprFitsW_compile_wire M pE hpW ρ,
      exprFitsW_compile_wire M rE hrW ρ⟩,
    ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩,
    exprFitsW_leN trivial
      ⟨⟨exprFitsW_maxAccGet trivial trivial trivial, hms,
          fits_mono (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.add_le_add_right hma_le maxForwardJumps))) hb.fitMaxAcc⟩,
        h1, fits_mono (Nat.le_succ_of_le (Nat.succ_le_succ (Nat.add_le_add_right hma_le maxForwardJumps))) hb.fitMaxAcc⟩⟩

private theorem exprFitsW_cTrivialE_fs {n q qep' qR B0 used : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {Γ : List (Ty (SrcSigM ℓ Pt))}
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsGsRaw ℓ Pt))
    (posE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ posTy)
    (hsW : isWireOnly sE = true) (hpW : isWireOnly posE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hs : GsInv (w := w) q qep' used
      ((compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) sE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (cTrivialE (q + 1) 3 sE posE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  exact ⟨⟨exprFitsW_compile_wire M sE hsW ρ, exprFitsW_compile_wire M posE hpW ρ⟩,
    exprFitsW_orE ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩
      ⟨⟨fits_mono (by omega) hb.fitL1, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩,
       exprFitsW_healedByE trivial trivial fun x hx =>
         ⟨fits_mono (by omega) hb.fitQep,
          fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) (fits_mono (by omega) hb.fitQep)⟩⟩⟩

private abbrev deliverBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (n q used Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  used * (qb.qPtEq + 370000000) +
  (startRecvBudget q Bbv qb + fsRecvBudget n used qb qB) +
  (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)

private theorem deliver_outE_fits {q qep' qR B0 : ℕ} (hL : Fits w (q + 1))
    {a b c d e g : Ty (SrcSigM ℓ Pt)} {Γ : List (Ty (SrcSigM ℓ Pt))} :
    let finCtx := a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: d :: e ::
      FsRecRaw ℓ Pt :: .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) g :: Γ
    let eOut : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) finCtx
        (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) :=
      .some (.inr (.pair (.fst (.snd .v2))
        (.pair (.fst (.snd (.snd .v2)))
          (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
            .none (.some (.snd (.snd (.snd .v2))))))))
    ∀ ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) finCtx),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsBnd qep' qR B0) eOut) ρ₀ := by
  intro finCtx eOut ρ₀
  dsimp only [eOut]
  rw [fits_cpa_some, fits_cpa_inr, fits_cpa_pair, fits_cpa_pair, fits_cpa_ite]
  refine ⟨by rw [fits_cpa_fst, fits_cpa_snd, fits_cpa_v2]; trivial,
    by rw [fits_cpa_fst, fits_cpa_snd, fits_cpa_snd, fits_cpa_v2]; trivial, ?_, ?_⟩
  · dsimp only [cChallContainsE, CryptoGames.SM.Engine.cGsChall, cRecPos, esG,
      Expr.v0, Expr.v1, Expr.v5, Expr.v6, compilePureAuxExpr, exprFitsW]
    exact ⟨⟨trivial, trivial⟩, hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩
  · split_ifs
    · trivial
    · rw [fits_cpa_some, fits_cpa_snd, fits_cpa_snd, fits_cpa_snd, fits_cpa_v2]; trivial

omit [BitCodec Pt] in
private theorem deliver_outE_eval {qep' qR B0 : ℕ}
    {a b c : Ty (SrcSigM ℓ Pt)} {Γ : List (Ty (SrcSigM ℓ Pt))}
    (chE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0)
      (a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: Γ) .bool)
    (s_acc : (mapTy (fSortCKA ℓ Pt) a).denote)
    (accYr_1 : (mapTy (fSortCKA ℓ Pt) b).denote)
    (tup4 : (mapTy (fSortCKA ℓ Pt) (.prod c (.prod .nat (.prod .nat (.base .msg))))).denote)
    (ρ_rest : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    let Γ3 : List (Ty (SrcSigM ℓ Pt)) := a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: Γ
    let eOut : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ3
        (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) :=
      .some (.inr (.pair (.fst (.snd .v2))
        (.pair (.fst (.snd (.snd .v2))) (.ite chE .none (.some (.snd (.snd (.snd .v2))))))))
    let ρ3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ3) := Env.cons s_acc (.cons accYr_1 (.cons tup4 ρ_rest))
    ∀ (t'' i'' : ℕ) (mOut : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)),
      (compilePureAuxExpr (fsBnd qep' qR B0) eOut).eval ρ3 = some (Sum.inr (t'', (i'', mOut))) →
      t'' = tup4.2.1 ∧ i'' = tup4.2.2.1 ∧
        (∀ (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ), mOut = some m → m = tup4.2.2.2) := by
  intro Γ3 eOut ρ3 t'' i'' mOut hEq
  dsimp only [Γ3, eOut, ρ3] at hEq
  simp only [eval_cpa_some, eval_cpa_inr, eval_cpa_pair, eval_cpa_ite, eval_cpa_none,
    eval_cpa_fst, eval_cpa_snd, eval_cpa_v2, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
  obtain ⟨ht, hi, hmOut⟩ := hEq
  refine ⟨ht.symm, hi.symm, fun m hm => ?_⟩
  by_cases hch : (compilePureAuxExpr (fsBnd qep' qR B0) chE).eval (.cons s_acc (.cons accYr_1 (.cons tup4 ρ_rest))) = true
  · simp only [hch] at hmOut; subst hmOut; cases hm
  · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hmOut; subst hmOut; cases hm; rfl

private theorem deliverEC_afterAcc_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    let accCtx : List (Ty (SrcSigM ℓ Pt)) :=
      DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
        .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) :: FsRecRaw ℓ Pt :: DlIjArgTy ℓ Pt :: Γ
    let env5 :=
      liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (DlIjTup4Ty ℓ Pt))
        (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt (DlIjTup4Ty ℓ Pt)))
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))
            (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (FsRecRaw ℓ Pt))
              (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (DlIjArgTy ℓ Pt))
                (rStTy := routerStTy ℓ Pt) envMap))))
    let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let hk := hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la
    let bEqM := 1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := accCtx) (t := DlIjRetTy ℓ Pt) env5 (exprWk1 (exprWk1 (.snd (.var .zero))))
      (DeliverAccPre w ℓ n q qep' used Pt)
      (.bind (commitEC hk (q + 1) (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4))
                (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
                (.fst .v0) (cRecPos .v3))
        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
          (.ret (.pair
            (.some (.inr (.pair (.fst (.snd .v2))
              (.pair (.fst (.snd (.snd .v2)))
                (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
                  .none (.some (.snd (.snd (.snd .v2)))))))))
            (esSetG (.snd .v1)
              (.ite (.and (.and (.bool false)
                      (cMustBeCorrectE (q + 1) maxForwardJumps (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                    (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                      (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                        (.op (O := SrcOOM ℓ Pt C Dh encPt encT idOf lam B0)
                          CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                (cGsSetWin .v0 (.bool true)) .v0))))))
      (fun _ => DlIjPost w ℓ n q qep' used Pt) (0 + bEqM) := by
  intro accCtx env5 M hk bEqM
  let henv5 : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) accCtx) u),
      isWireOnly (env5 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))))
  have hCommit := commitEC_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
    (Ans := Ans) (Wd := Wd) (qR := qR) (B0 := B0) (sIdxTarget := sIdxTarget) (stage := stage)
    (la := la) (gMain := gMain) (par := par) (P := DeliverAccPre w ℓ n q qep' used Pt)
    hb henv5 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))
    (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
    (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3)
    (by simp [esSetH, esMk, esG, esAbort, isWireOnly, Expr.v0, Expr.v2, Expr.v4])
    rfl rfl (by simp [pGet, cGsSt, esG, isWireOnly, Expr.v0, Expr.v4]) rfl rfl
    (fun ρ5 hp5 => by
      dsimp only [envMapOfHenv, cGsSt, esG, cRecPos]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
        evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]
      simp only [eval_cpa_esSetH, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0, eval_cpa_v2, eval_cpa_v3, eval_cpa_v4]
      exact ⟨hp5.1, hp5.2.1, hp5.1, hp5.2.2.2.1, hp5.2.2.2.2.2.2.2.1, hp5.2.2.2.2.2.2.2.2.1⟩)
  refine sBind (Bk := bEqM) hCommit ?_
  have henv6 := henv_after hCommit henv5
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv6 rfl (fun _ _ _ => trivial)
    (sRet henv6 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ6 hp6 => by
        have hrEq : (envHd ρ6).2 = (envHd (envTl (envTl (envTl ρ6)))).2 := by
          have h := hp6.1.2.2.2.1; rw [eval_wk2_var0_snd_eq] at h; exact h
        rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
        simp only [eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v0]
        exact ⟨hp6.1.2.1, hp6.1.2.2.1, hrEq ▸ hp6.1.1.2.2.1, fun _ _ _ h => nomatch h⟩))
    ?_
  apply intro_henv1 henv6; intro henv7
  let P_fin : EnvOfHenv henv7 → Prop := fun ρ7 =>
    let s_acc := envHd ρ7; let es_acc := (envHd (envTl ρ7)).1.2; let r'' := (envHd (envTl ρ7)).2
    let tup4 := envHd (envTl (envTl ρ7)); let r1 := envHd (envTl (envTl (envTl (envTl (envTl ρ7)))))
    let es0 := (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))).1.1
    GsInv (w := w) q qep' (used + 1) es0.1 ∧ GsInv (w := w) q qep' (used + 1) s_acc ∧
    MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) es_acc.2.1 ∧
    RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r'' ∧
    tup4.2.1 ≤ used + 1 ∧ tup4.2.2.1 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    MsgOutOK ℓ n Pt tup4.2.2.2 ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r1.2.1.1, r1.2.1.2)).length ≤ sessSendMaxF8 ℓ
  apply SubstSrcOK.of_pre_le P_fin
    (fun ρ7 hp7 => by
      obtain ⟨⟨hpAcc, _, hhAcc, hrEq, hsAccPost⟩, hSomeEq⟩ := hp7
      have hSome : (envHd (envTl ρ7)).1.1 = some (envHd ρ7) := by
        rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSomeEq; exact hSomeEq
      have hrE : (envHd (envTl ρ7)).2 = (envHd (envTl (envTl (envTl (envTl ρ7))))).2 := by
        rw [eval_wk2_var0_snd_eq] at hrEq; exact hrEq
      exact ⟨hpAcc.1, hsAccPost (envHd ρ7) hSome, hhAcc, hrE ▸ hpAcc.2.2.1,
        hpAcc.2.2.2.2.1, hpAcc.2.2.2.2.2.1, hpAcc.2.2.2.2.2.2.1, hpAcc.2.2.2.2.2.2.2.2.2⟩) le_rfl
  let finCtx : List (Ty (SrcSigM ℓ Pt)) :=
    FsGsRaw ℓ Pt :: .prod (.opt (FsGsRaw ℓ Pt)) (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) :: accCtx
  have hEnv7 : ∀ ρ7, evalEnvMap (envMapOfHenv henv7) ρ7 =
      .cons (envHd ρ7) (.cons (envHd (envTl ρ7)).1 (.cons (envHd (envTl (envTl ρ7)))
        (.cons (envHd (envTl (envTl (envTl ρ7)))) (.cons (envHd (envTl (envTl (envTl (envTl ρ7))))).1
          (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ7))))))
            (.cons (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))).1
              (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ7)))))))))))))) :=
    fun ρ7 => by
      dsimp only [envMapOfHenv]
      rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
        evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]
  refine sRetSrc (Pe := fun ρe => ∃ ρ7, P_fin ρ7 ∧ ρe = evalEnvMap (envMapOfHenv henv7) ρ7)
    (Qe := fun _ (y : (mapTy (fSortCKA ℓ Pt) (DlIjRetTy ℓ Pt)).denote) =>
      GsInv (w := w) q qep' (used + 1) y.2.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.2.2.1 ∧
      (∀ t' i' mOut, y.1 = some (.inr (t', (i', mOut))) →
        t' ≤ used + 1 ∧ i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))) (Be := bEqM)
    henv7 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) (fun ρ7 hp7 => ⟨ρ7, hp7, rfl⟩)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
      let noOp {t : Ty (SrcSigM ℓ Pt)} {Q : (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
          (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) finCtx t) (he : noOpExpr e = true)
          (hf : ∀ ρ7, P_fin ρ7 → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap (envMapOfHenv henv7) ρ7) →
            exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) (evalEnvMap (envMapOfHenv henv7) ρ7))
          (hq : ∀ ρ7, P_fin ρ7 → Q ((compilePureAuxExpr M e).eval (evalEnvMap (envMapOfHenv henv7) ρ7))) :=
        sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans)
          (Wd := Wd) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := finCtx) (t := t)
          (envMap := envMapOfHenv henv7) (P := P_fin) (Q := Q) sampM queryM e he hf hq
      have hOutE := noOp (t := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))))
        (Q := fun out => ∀ t' i' mOut, out = some (.inr (t', (i', mOut))) →
          t' ≤ used + 1 ∧ i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
          (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))
        (.some (.inr (.pair (.fst (.snd .v2))
          (.pair (.fst (.snd (.snd .v2)))
            (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
              .none (.some (.snd (.snd (.snd .v2))))))))) rfl
        (fun ρ7 _ _ => deliver_outE_fits (qep' := qep') (qR := qR) (B0 := B0)
          (fits_mono (by omega) hb.fitL1) (evalEnvMap (envMapOfHenv henv7) ρ7))
        (fun ρ7 hp7 t'' i'' mOut hEq => by
          rw [hEnv7 ρ7] at hEq
          obtain ⟨ht'', hi'', hmEq⟩ :=
            deliver_outE_eval (qep' := qep') (qR := qR) (B0 := B0)
              (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
              (envHd ρ7) (envHd (envTl ρ7)).1 (envHd (envTl (envTl ρ7)))
              (.cons (envHd (envTl (envTl (envTl ρ7)))) (.cons (envHd (envTl (envTl (envTl (envTl ρ7))))).1
                (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ7))))))
                  (.cons (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))).1
                    (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))))))))
              t'' i'' mOut hEq
          exact ⟨ht'' ▸ hp7.2.2.2.2.1, hi'' ▸ hp7.2.2.2.2.2.1, fun m hm => hmEq m hm ▸ hp7.2.2.2.2.2.2.1⟩)
      have hMust := noOp (Q := fun _ => True)
        (.and (.bool false) (cMustBeCorrectE (q + 1) maxForwardJumps (esG (.fst .v6)) (.fst (.snd .v6)) .v5)) rfl
        (fun ρ7 hp7 _ => by
          rw [fits_cpa_and, fits_cpa_bool]
          exact ⟨trivial, exprFitsW_cMustBeCorrectE_fs (idOf := idOf) (qR := qR) (B0 := B0)
            (used := used + 1) hb (esG (.fst .v6)) (.fst (.snd .v6)) .v5 rfl rfl rfl
            (evalEnvMap (envMapOfHenv henv7) ρ7)
            (by dsimp only [esG]; rw [hEnv7 ρ7, eval_cpa_fst, eval_cpa_fst, eval_cpa_v6]; exact hp7.1)⟩)
        (fun _ _ => trivial)
      have hEqT := noOp (Q := fun _ => True) (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5))) rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial)
      have hEqI := noOp (Q := fun _ => True) (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5))) rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial)
      have hM1 := noOp (t := .base .msg) (Q := MsgOutOK ℓ n Pt) (.snd (.snd (.snd .v2))) rfl
        (fun ρ7 _ _ => exprFitsW_compile_wire (w := w) M (.snd (.snd (.snd .v2)) : Expr _ finCtx _) rfl
          (evalEnvMap (envMapOfHenv henv7) ρ7))
        (fun ρ7 hp7 => by rw [hEnv7 ρ7, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v2]; exact hp7.2.2.2.2.2.2.1)
      have hM2 := noOp (t := .base .msg)
        (Q := fun (m2 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) =>
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m2.1, m2.2)).length ≤ sessSendMaxF8 ℓ)
        (cRecMsg .v5) rfl
        (fun ρ7 _ _ => exprFitsW_compile_wire (w := w) M (cRecMsg .v5 : Expr _ finCtx _) rfl
          (evalEnvMap (envMapOfHenv henv7) ρ7))
        (fun ρ7 hp7 => by dsimp only [cRecMsg]; rw [hEnv7 ρ7, eval_cpa_fst, eval_cpa_snd, eval_cpa_v5]; exact hp7.2.2.2.2.2.2.2)
      have hEqM := eqMOp_deliver_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
        (Ans := Ans) (Wd := Wd) (B0 := B0) hb qb (.snd (.snd (.snd .v2))) (cRecMsg .v5) hM1 hM2
      have hBad := (liftReE_and hMust (liftReE_not (liftReE_and hEqT (liftReE_and hEqI hEqM)))).conseq
        (B' := bEqM) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      have hSetWinTrue := noOp (t := FsGsRaw ℓ Pt) (Q := GsInv (w := w) q qep' (used + 1))
        (cGsSetWin .v0 (.bool true)) rfl
        (fun _ _ _ => ⟨⟨trivial, trivial⟩,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
            ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (fun ρ7 hp7 => by
          have hs := hp7.2.1
          dsimp only [cGsSetWin]
          rw [hEnv7 ρ7, eval_cpa_letE, eval_cpa_pair, eval_cpa_v0, eval_cpa_bool, eval_cpa_cGsMk]
          obtain ⟨f1, f2, _, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
            eval_cpa_cGsFields M (.fst .v0 : Expr _ (.prod (FsGsRaw ℓ Pt) .bool :: finCtx) _)
              (.cons (envHd ρ7, true) (.cons (envHd ρ7) (.cons (envHd (envTl ρ7)).1
                (.cons (envHd (envTl (envTl ρ7))) (.cons (envHd (envTl (envTl (envTl ρ7))))
                  (.cons (envHd (envTl (envTl (envTl (envTl ρ7))))).1
                    (.cons (envHd (envTl (envTl (envTl (envTl (envTl ρ7))))))
                      (.cons (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))).1
                        (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))))))))))))
          rw [eval_cpa_fst, eval_cpa_v0] at f1 f2 f4 f5 f6 f7 f8 f9 f10 f11 f12
          dsimp only at f1 f2 f4 f5 f6 f7 f8 f9 f10 f11 f12
          rw [f1, f2, eval_cpa_snd, eval_cpa_v0, f4, f5, f6, f7, f8, f9, f10, f11, f12]
          exact { hs with fits := ⟨hs.fits.1, hs.fits.2.1, trivial, hs.fits.2.2.2⟩ })
      have hSAcc := noOp (t := FsGsRaw ℓ Pt) (Q := GsInv (w := w) q qep' (used + 1)) .v0 rfl
        (fun _ _ _ => trivial) (fun ρ7 hp7 => by rw [hEnv7 ρ7, eval_cpa_v0]; exact hp7.2.1)
      have hGFinal := (liftReE_ite hBad hSetWinTrue hSAcc).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bEqM).le
      have hEs1 := noOp (t := esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt))
        (Q := fun es => MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) es.2.1)
        (.snd .v1) rfl (fun _ _ _ => trivial)
        (fun ρ7 hp7 => by rw [hEnv7 ρ7, eval_cpa_snd, eval_cpa_v1]; exact hp7.2.2.1)
      have hSetG := liftReE_letE
        (Qb := fun _ (es : (FsGsTy ℓ Pt).denote × (FsHsTy ℓ Pt).denote × Bool) =>
          GsInv (w := w) q qep' (used + 1) es.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) es.2.1)
        (liftReE_pair hEs1 hGFinal)
        (SessOK.liftRe_ret (B := 0)
          (.pair (.snd (.var .zero)) (.pair (.fst (.snd (.fst (.var .zero)))) (.snd (.snd (.fst (.var .zero))))))
          rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ' hp' _ => by rw [env_cons_eta ρ']; exact ⟨hp'.2.2, hp'.2.1⟩) (fun _ _ _ => le_rfl))
      exact (liftReE_pair hOutE hSetG).conseq (fun _ h => h)
        (fun _ _ _ ⟨hout, hg, hh⟩ => ⟨hg, hh, hout⟩) (by dsimp only [bEqM]; omega))
    (fun ρ7 y1 hp7 ⟨hg, hh, hout⟩ => by rw [eval_wk1_var0_snd_eq]; exact ⟨hg, hh, hp7.2.2.2.1, hout⟩)

private theorem deliverEC_ok {n q qep' qR B0 sIdxTarget used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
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
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (esE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (hesW : isWireOnly esE = true) (hargW : isWireOnly argE = true)
    (hPre : ∀ ρ, P ρ →
      let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
      let ρm := evalEnvMap envMap ρ
      GsInv (w := w) q qep' used ((compilePureAuxExpr M esE).eval ρm).1 ∧
      MbHsInv (w := w) q qep' used used used ((compilePureAuxExpr M esE).eval ρm).2.1 ∧
      (BitCodec.encode (((compilePureAuxExpr M argE).eval ρm).2.2.2.1.1)).length ≤ sessQueryMaxF8 ℓ n ∧
      (((compilePureAuxExpr M argE).eval ρm).2.2.2.1.1).length ≤ n + 4 * ℓ + 2 ^ 20 ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) ((compilePureAuxExpr M argE).eval ρm).2.2 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (rExpr.eval ρ)) :
    let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (deliverEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1)
        maxForwardJumps (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ => DlIjPost w ℓ n q qep' used Pt) (deliverBudget n q used Bbv qb qB) := by
  intro M
  let bTr := used * (qb.qPtEq + 370000000)
  let bVR := startRecvBudget q Bbv qb + fsRecvBudget n used qb qB
  let bEqM := 1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000
  have hStep0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P (.ret (.pair esE argE)) (fun _ => DlIjStep0Post w ℓ n q qep' used Pt) 0 :=
    sRet henv hr (by simp [noOpExpr, noOpExpr_of_isWireOnly _ hesW, noOpExpr_of_isWireOnly _ hargW])
      (fun ρ _ _ => ⟨exprFitsW_compile_wire M esE hesW (evalEnvMap envMap ρ),
        exprFitsW_compile_wire M argE hargW (evalEnvMap envMap ρ)⟩) hPre
  dsimp only [deliverEC, bucketAuthCfgEC]
  refine sBind (Bk := bTr + bVR + bEqM) hStep0 ?_
    (by dsimp only [deliverBudget, bTr, bVR, bEqM]; omega)
  have henv1 := henv_after hStep0 henv
  refine sIte (Bc := 0) (Bd := bTr + bVR + bEqM) henv1 rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        rw [env_cons_eta ρ1]
        exact ⟨hp1.1.2.1.mono (Nat.le_succ _), hp1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          hp1.1.2.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  let P1 : EnvOfHenv henv1 → Prop := fun ρ1 => DlIjStep0Post w ℓ n q qep' used Pt (envHd ρ1)
  apply SubstSrcOK.of_pre_le P1 (fun _ hp1 => hp1.1.2) (show bTr + max 0 (bVR + bEqM) ≤ bTr + bVR + bEqM by omega)
  refine SubstSrcOK.caseOpt_src (M := M) (Γ := DlIjArgTy ℓ Pt :: Γ) (a := FsRecRaw ℓ Pt)
    (Be := bTr) (Bn := 0) (Bs := bVR + bEqM) henv1
    (P₀ := fun ρ₀ => ∃ ρ1, P1 ρ1 ∧ ρ₀ = evalEnvMap _ ρ1)
    (Qe₀ := fun _ rOpt => ∀ rec, rOpt = some rec →
      rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
      (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (Qe := fun _ rOpt => ∀ rec, rOpt = some rec →
      rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
      (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (on_mkFsBundle _ fun sampM queryM =>
      cInTransitE_fs_ok hb qb (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
        (sessOK_noOp_const (w := w) (qep' := qep') (qR := qR) (P := P1) sampM queryM (esG (.fst .v0)) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap _ ρ1))
          (fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.1))
        (sessOK_noOp_const (w := w) (qep' := qep') (qR := qR) (P := P1) sampM queryM (otherE (.fst (.snd .v0))) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap _ ρ1)) (fun _ _ => trivial))
        (sessOK_noOp_const (w := w) (qep' := qep') (qR := qR) (P := P1) sampM queryM (.snd (.snd .v0)) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M _ rfl (evalEnvMap _ ρ1))
          (fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.2.2.2.1)))
    (fun ρ1 hp1 => ⟨ρ1, hp1, rfl⟩) (fun _ _ _ h => h)
    (sRet henv1 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        rw [env_cons_eta ρ1]
        exact ⟨hp1.1.1.mono (Nat.le_succ _), hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          hp1.1.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv1; intro henv2
  let P_r1 : EnvOfHenv henv2 → Prop := fun ρ2 =>
    let r1 := envHd ρ2; let es0 := (envHd (envTl ρ2)).1.1; let c0 := (envHd (envTl ρ2)).1.2.2; let r0 := (envHd (envTl ρ2)).2
    GsInv (w := w) q qep' used es0.1 ∧ MbHsInv (w := w) q qep' used used used es0.2.1 ∧
    r1.1.2.1 ≤ qep' + 2 ∧ r1.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r1.2.1.1, r1.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode c0.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
    Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) c0.2 ∧
    RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) r0
  apply SubstSrcOK.of_pre_le P_r1
    (fun ρ2 hp2 => by
      obtain ⟨rEp, rIdx, rMsg, _⟩ := hp2.2 (envHd ρ2) rfl
      exact ⟨hp2.1.1, hp2.1.2.1, rEp, rIdx, rMsg, hp2.1.2.2.1, hp2.1.2.2.2.2.1, hp2.1.2.2.2.2.2⟩) le_rfl
  have hVR := vRecvC_ok (sIdxTarget := sIdxTarget) (stage := stage) (la := la)
    (gMain := gMain) (par := par) (P := P_r1) hb hused hB0Eq hPt qb hBv rc
    henv2 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)
    (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
    (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    rfl rfl rfl (by simp [pGet, cGsSt, esG, isWireOnly, Expr.v0, Expr.v1]) rfl rfl
    (fun ρ2 hp2 => by
      obtain ⟨hg0, hh0, _, _, rMsg, heEnc, heSat, hr0⟩ := hp2
      have hvp0 : VpInv q qep' used used (if (envHd (envTl ρ2)).1.2.1 then (envHd (envTl ρ2)).1.1.1.1.2 else (envHd (envTl ρ2)).1.1.1.1.1) := by
        cases (envHd (envTl ρ2)).1.2.1 <;> [exact hg0.vp_ok _ (Or.inl rfl); exact hg0.vp_ok _ (Or.inr rfl)]
      rw [env_eta2 ρ2]
      exact ⟨hh0, hvp0, hg0.tL_le, heEnc, heSat, fun r hr => by cases hr; exact rMsg, hr0⟩)
  refine sBind (Bk := bEqM) hVR ?_
  have henv3 := henv_after hVR henv2
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
      (fun ρ3 hp3 => by
        rw [env_eta3 ρ3]; exact ⟨hp3.1.1.1.mono (Nat.le_succ _), hp3.1.2.1, hp3.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv3; intro henv4
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv4 rfl (fun _ _ _ => trivial)
    (sRet henv4 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl
      (fun ρ4 hp4 _ => by
        refine ⟨trivial, ⟨⟨⟨trivial, exprFitsW_cMustBeCorrectE_fs (qR := qR) (used := used) hb
          (esG (.fst .v3)) (.fst (.snd .v3)) .v2 rfl rfl rfl _
          (by dsimp only [envMapOfHenv, esG]
              rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
                evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_fst, eval_cpa_v3]; exact hp4.1.1.1.1)⟩, ?_⟩,
          ⟨trivial, trivial⟩⟩⟩
        split_ifs
        · exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
            ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · exact trivial)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, henv4, henv3, henv2, henv1, esMk, esG, esAbort]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq,
          evalEnvMap_liftEnvFst_eq, eval_wk1_var0_snd_eq]
        simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_unit, eval_cpa_ite,
          eval_cpa_and, eval_cpa_bool, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          eval_cpa_fst, eval_cpa_snd, eval_cpa_v1, eval_cpa_v3]
        exact ⟨hp4.1.1.1.1.mono (Nat.le_succ _), hp4.1.1.2.1, hp4.1.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv4; intro henv5
  apply SubstSrcOK.of_pre_le (DeliverAccPre w ℓ n q qep' used Pt)
    (fun ρ5 hp5 => by
      obtain ⟨⟨⟨hpR1, hh', hr', hVRPost⟩, hSome1⟩, hSome2⟩ := hp5
      dsimp only [envMapOfHenv] at hSome1 hSome2
      rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSome1
      rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hSome2
      obtain ⟨hst', ht', hi', hm'⟩ :=
        hVRPost (envHd ρ5).1 (envHd ρ5).2.1 (envHd ρ5).2.2.1 (envHd ρ5).2.2.2 (hSome1.trans (congrArg some hSome2))
      have hrIdxMax : (envHd (envTl (envTl (envTl ρ5)))).1.2.2 ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat :=
        (hpR1.2.2.2.1.trans ((Nat.le_of_lt hused).trans ((Nat.le_mul_of_pos_right q (Nat.succ_pos _)).trans
          (Nat.mul_le_mul_right _ (by omega))))).trans (le_max_left _ _)
      exact ⟨hpR1.1.mono (Nat.le_succ _), hh', hr', hst', ht', hi', hm', hpR1.2.2.1, hrIdxMax, hpR1.2.2.2.2.1⟩)
    (Nat.zero_add bEqM).le
  exact deliverEC_afterAcc_ok (sIdxTarget := sIdxTarget) (stage := stage) (la := la)
    (gMain := gMain) (par := par) (qR := qR) (B0 := B0) hb qb henv

private abbrev injectBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (n q used Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  used * (qb.qPtEq + 370000000) + (startRecvBudget q Bbv qb + fsRecvBudget n used qb qB)

private theorem inject_nontrivial_fits_and_eval {q qep' qR B0 used : ℕ}
    {a b c d : Ty (SrcSigM ℓ Pt)} {Γ : List (Ty (SrcSigM ℓ Pt))}
    (vgE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod a (.prod .nat b) :: .opt (.prod a (.prod .nat b)) ::
        .prod c (FsHsRaw ℓ Pt) :: .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) d :: Γ) .bool)
    (tup4 : (mapTy (fSortCKA ℓ Pt) (.prod a (.prod .nat b))).denote)
    (resInner : (mapTy (fSortCKA ℓ Pt) (.opt (.prod a (.prod .nat b)))).denote)
    (yr3 : (mapTy (fSortCKA ℓ Pt) (.prod c (FsHsRaw ℓ Pt))).denote × (routerStTy ℓ Pt).denote)
    (esPcR0 : (mapTy (fSortCKA ℓ Pt) (.prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) d)).denote × (routerStTy ℓ Pt).denote)
    (ρ_rest : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    let Γ4 : List (Ty (SrcSigM ℓ Pt)) :=
      .prod a (.prod .nat b) :: .opt (.prod a (.prod .nat b)) :: .prod c (FsHsRaw ℓ Pt) ::
        .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) d :: Γ
    let eInj : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ4 (DlIjRetTy ℓ Pt) :=
      .pair (.some (.inl .unit))
        (esSetG (esSetH (.fst .v3) (.snd .v2))
          (.ite vgE (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))
    let ρm := Env.cons tup4 (.cons resInner (.cons yr3.1 (.cons esPcR0.1 ρ_rest)))
    (exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsBnd qep' qR B0) vgE) ρm →
     exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsBnd qep' qR B0) eInj) ρm) ∧
    (GsInv (w := w) q qep' (used + 1) esPcR0.1.1.1 →
     MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) yr3.1.2 →
     GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) ((compilePureAuxExpr (fsBnd qep' qR B0) eInj).eval ρm).2.1 ∧
     MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) ((compilePureAuxExpr (fsBnd qep' qR B0) eInj).eval ρm).2.2.1 ∧
     ((compilePureAuxExpr (fsBnd qep' qR B0) eInj).eval ρm).1 = some (.inl ())) := by
  intro Γ4 eInj ρm
  refine ⟨fun hVg => ?_, fun hs0 hh0 => ?_⟩
  · dsimp only [eInj, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin,
      cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
      CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall,
      CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc,
      CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, Expr.v0, Expr.v2, Expr.v3]
    simp only [fits_cpa_letE, fits_cpa_pair, fits_cpa_some, fits_cpa_inl, fits_cpa_unit,
      fits_cpa_ite, fits_cpa_cGsMk, fits_cpa_bool, fits_cpa_fst, fits_cpa_snd, fits_cpa_var,
      and_self, and_true, true_and, ite_self]
    exact hVg
  · have hEq : ∃ win' : Bool, (compilePureAuxExpr (fsBnd qep' qR B0) eInj).eval ρm =
        (some (.inl ()), (((esPcR0.1.1.1.1, esPcR0.1.1.1.2.1, win', esPcR0.1.1.1.2.2.2), yr3.1.2, esPcR0.1.1.2.2))) := by
      dsimp only [Γ4, eInj, ρm, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin,
        cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
        CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall,
        CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc,
        CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs]
      simp only [eval_cpa_letE, eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_unit,
        eval_cpa_ite, eval_cpa_cGsMk, eval_cpa_bool, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0, eval_cpa_v2, eval_cpa_v3]
      split_ifs <;> [exact ⟨true, rfl⟩; exact ⟨esPcR0.1.1.1.2.2.1, rfl⟩]
    obtain ⟨win', hwEq⟩ := hEq; rw [hwEq]
    exact ⟨⟨hs0.vp_ok, hs0.ep_le, hs0.idx_le, hs0.tL_le, hs0.trans_len,
      hs0.trans_ok, hs0.chall_len, hs0.maxAcc_le, hs0.leaks_len, hs0.corrs_len⟩, hh0, rfl⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noOpExpr_inject_nontrivial {O : Ops (SrcSigM ℓ Pt)} (tL : Option ℕ)
    {vpT hsT a b c d : Ty (SrcSigM ℓ Pt)} {Γ : List (Ty (SrcSigM ℓ Pt))} :
    let ctx4 : List (Ty (SrcSigM ℓ Pt)) :=
      .prod vpT (.prod .nat a) :: b :: .prod c hsT :: .prod (esTy vpT hsT) d :: Γ
    noOpExpr (O := O) (Γ := ctx4)
      (.pair (.some (.inl .unit : Expr O ctx4 (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))))
        (esSetG (esSetH (.fst .v3) (.snd .v2))
          (.ite (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
            (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))) = true := by
  cases tL <;> rfl

private theorem injectEC_afterVR_ok {n q qep' qR B0 sIdxTarget used : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) :
    let injCtx4 : List (Ty (SrcSigM ℓ Pt)) :=
      DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
        .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) :: DlIjArgTy ℓ Pt :: Γ
    let env4 :=
      liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (DlIjTup4Ty ℓ Pt))
        (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt (DlIjTup4Ty ℓ Pt)))
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))
            (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (DlIjArgTy ℓ Pt)) (rStTy := routerStTy ℓ Pt) envMap)))
    let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let hk := hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      (Γ := injCtx4) env4 (exprWk1 (exprWk1 (.snd (.var .zero)))) (InjectVRPre w ℓ n q qep' used Pt)
      (.ite (.lt (.nat (qep' + 1)) (.fst (.snd .v0)))
        (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v2))))
        (.ite (cTrivialE (q + 1) 3 (esG (.fst .v3))
                (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
          (.bind (commitEC hk (q + 1) (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3))
                    (.fst (.snd .v3)) (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3)))
                    (.fst .v0)
                    (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
            (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
              (.ret (.pair
                (.some (.inr (.pair (.fst (.snd .v2))
                  (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                (esSetG (.snd .v1) .v0)))))
          (.ret (.pair (.some (.inl .unit))
            (esSetG (esSetH (.fst .v3) (.snd .v2))
              (.ite (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
                (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))))))
      (fun _ => DlIjPost w ℓ n q qep' used Pt) 0 := by
  intro injCtx4 env4 M hk
  let henv4 : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) injCtx4) u), isWireOnly (env4 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst henv)))
  refine sIte (Bc := 0) (Bd := 0) henv4 rfl (fun _ _ _ => ⟨fits_mono (by omega) hb.fitQep, trivial⟩)
    (sRet henv4 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)) rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
      (fun ρ4 hp4 => by
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
          evalEnvMap_liftEnvFst_eq, eval_wk2_var0_snd_eq]
        simp only [eval_cpa_pair, eval_cpa_esSetH, eval_cpa_fst, eval_cpa_snd, eval_cpa_v2, eval_cpa_v3]
        exact ⟨hp4.1.1, hp4.1.2.1, hp4.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  refine sIte (Bc := 0) (Bd := 0) henv4 rfl
    (fun ρ4 hp4 _ => exprFitsW_cTrivialE_fs (idOf := idOf) (B0 := B0) (used := used + 1) hb
      (esG (.fst .v3)) (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      rfl rfl (evalEnvMap (envMapOfHenv henv4) ρ4)
      (by dsimp only [envMapOfHenv, esG]
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq,
            evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_fst, eval_cpa_v3]; exact hp4.1.1)) ?_ ?_
  · have hCommit := commitEC_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
      (Ans := Ans) (Wd := Wd) (qR := qR) (B0 := B0) (sIdxTarget := sIdxTarget) (stage := stage)
      (la := la) (gMain := gMain) (par := par)
      (P := fun ρ4 => InjectVRPre w ℓ n q qep' used Pt ρ4 ∧
        (compilePureAuxExpr M (.lt (.nat (qep' + 1)) (.fst (.snd .v0)) : Expr _ injCtx4 .bool)).eval
          (evalEnvMap (envMapOfHenv henv4) ρ4) = false)
      hb henv4 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))
      (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3)) (.fst (.snd .v3))
      (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3))) (.fst .v0)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (by simp [esSetH, esMk, esG, esAbort, isWireOnly, Expr.v0, Expr.v2, Expr.v3])
      rfl rfl (by simp [pGet, cGsSt, esG, isWireOnly, Expr.v0, Expr.v3]) rfl rfl
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, cGsSt, esG, otherE]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq]
        simp only [eval_cpa_esSetH, eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0, eval_cpa_v2, eval_cpa_v3]
        have hltF : decide (qep' + 1 < (envHd ρ4).2.1) = false := by
          have h2 := hp4.2; dsimp only [envMapOfHenv] at h2
          rw [evalEnvMap_liftEnv1_eq, eval_cpa_lt, eval_cpa_nat, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0] at h2; exact h2
        exact ⟨hp4.1.1, hp4.1.2.1, hp4.1.1, hp4.1.2.2.2.1,
          Nat.le_succ_of_le (Nat.not_lt.mp (of_decide_eq_false hltF)), hp4.1.2.2.2.2.2.1⟩)
    apply SubstSrcOK.of_pre_le _ (fun _ hp4 => hp4.1) le_rfl
    refine sBind (Bk := 0) hCommit ?_
    have henv5 := henv_after hCommit henv4
    refine sCaseOpt (Bn := 0) (Bs := 0) henv5 rfl (fun _ _ _ => trivial)
      (sRet henv5 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ5 hp5 => by
          have hrEq : (envHd ρ5).2 = (envHd (envTl (envTl (envTl ρ5)))).2 := by
            have h := hp5.1.2.2.2.1; rw [eval_wk2_var0_snd_eq] at h; exact h
          rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_none, eval_cpa_snd, eval_cpa_v0]
          exact ⟨hp5.1.2.1, hp5.1.2.2.1, hrEq ▸ hp5.1.1.1.2.2.1, fun _ _ _ h => nomatch h⟩))
      (sRet (isWireOnly_liftEnv1 henv5) (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl
        (fun _ _ _ => ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
        (fun ρ6 hp6 => by
          obtain ⟨⟨⟨hpIj4, _⟩, _, hhAcc, hrEq0, hsAccPost⟩, hSomeEq0⟩ := hp6
          have hSome : (envHd (envTl ρ6)).1.1 = some (envHd ρ6) := by
            rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSomeEq0; exact hSomeEq0
          have hrE : (envHd (envTl ρ6)).2 = (envHd (envTl (envTl (envTl (envTl ρ6))))).2 := by
            rw [eval_wk2_var0_snd_eq] at hrEq0; exact hrEq0
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, eval_wk1_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_inr, eval_cpa_esSetG, eval_cpa_fst,
            eval_cpa_snd, eval_cpa_v0, eval_cpa_v1, eval_cpa_v2]
          refine ⟨hsAccPost (envHd ρ6) hSome, hhAcc, hrE ▸ hpIj4.2.2.1, fun t'' i'' mOut hRet => ?_⟩
          have h1 := Prod.mk.inj (Sum.inr.inj (Option.some.inj hRet)); have h2 := Prod.mk.inj h1.2
          exact ⟨h1.1 ▸ hpIj4.2.2.2.2.1, h2.1 ▸ hpIj4.2.2.2.2.2.1,
            fun m hm => Option.some.inj (h2.2.trans hm) ▸ hpIj4.2.2.2.2.2.2⟩))
  · refine sWithFitsConseq
      (Qraw := fun (y : (Ty.prod (mapTy (fSortCKA ℓ Pt) (DlIjRetTy ℓ Pt)) (routerStTy ℓ Pt)).denote) =>
        GsAcceptProps (ℓ := ℓ) (Pt := Pt) q qep' (used + 1) y.1.2.1 ∧
        MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) y.2 ∧ y.1.1 = some (.inl ()))
      ?_ (fun _ ⟨hgP, hh, hr, hInl⟩ hvf =>
        ⟨⟨hvf.1.2.1, hgP.1, hgP.2.1, hgP.2.2.1, hgP.2.2.2.1, hgP.2.2.2.2.1, hgP.2.2.2.2.2.1,
          hgP.2.2.2.2.2.2.1, hgP.2.2.2.2.2.2.2.1, hgP.2.2.2.2.2.2.2.2.1, hgP.2.2.2.2.2.2.2.2.2⟩,
         hh, hr, fun _ _ _ ho => by rw [hInl] at ho; cases ho⟩)
    exact sRet henv4 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))
      (noOpExpr_inject_nontrivial tL)
      (fun ρ4 _ _ => by
        have hFit := exprFitsW_validGuessE_tL (idOf := idOf) (qR := qR) (B0 := B0) (Γ := injCtx4)
          hb (.fst (.snd .v0) : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) injCtx4 .nat)
          rfl (evalEnvMap (envMapOfHenv henv4) ρ4)
        dsimp only [envMapOfHenv] at hFit ⊢
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq] at hFit ⊢
        exact (inject_nontrivial_fits_and_eval (w := w) (q := q) (qep' := qep') (qR := qR) (used := used)
          (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
          (envHd ρ4) (envHd (envTl ρ4)) (envHd (envTl (envTl ρ4))) (envHd (envTl (envTl (envTl ρ4))))
          (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4)))))).1 hFit)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv]
        rw [eval_wk2_var0_snd_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq,
          evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnvFst_eq]
        obtain ⟨hgP, hhP, hInl⟩ :=
          (inject_nontrivial_fits_and_eval (w := w) (q := q) (qep' := qep') (qR := qR) (used := used)
            (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
            (envHd ρ4) (envHd (envTl ρ4)) (envHd (envTl (envTl ρ4))) (envHd (envTl (envTl (envTl ρ4))))
            (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4)))))).2 hp4.1.1.1 hp4.1.1.2.1
        exact ⟨hgP, hhP, hp4.1.1.2.2.1, hInl⟩)

private theorem injectEC_ok {n q qep' qR B0 sIdxTarget used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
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
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (esE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (hesW : isWireOnly esE = true) (hargW : isWireOnly argE = true)
    (hPre : ∀ ρ, P ρ →
      let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
      let ρm := evalEnvMap envMap ρ
      GsInv (w := w) q qep' used ((compilePureAuxExpr M esE).eval ρm).1 ∧
      MbHsInv (w := w) q qep' used used used ((compilePureAuxExpr M esE).eval ρm).2.1 ∧
      (BitCodec.encode (((compilePureAuxExpr M argE).eval ρm).2.2.2.1.1)).length ≤ sessQueryMaxF8 ℓ n ∧
      (((compilePureAuxExpr M argE).eval ρm).2.2.2.1.1).length ≤ n + 4 * ℓ + 2 ^ 20 ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n)) ((compilePureAuxExpr M argE).eval ρm).2.2 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (rExpr.eval ρ)) :
    let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P
      (injectEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) (q + 1)
        3 qep' (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ => DlIjPost w ℓ n q qep' used Pt) (injectBudget n q used Bbv qb qB) := by
  intro M
  have h3Fit : Fits w 3 := fits_mono (by omega) hb.fitQep
  let bTr := used * (qb.qPtEq + 370000000)
  let bVR := startRecvBudget q Bbv qb + fsRecvBudget n used qb qB
  have hStep0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdxTarget qR)
      envMap rExpr P (.ret (.pair esE argE)) (fun _ => DlIjStep0Post w ℓ n q qep' used Pt) 0 :=
    sRet henv hr (by simp [noOpExpr, noOpExpr_of_isWireOnly _ hesW, noOpExpr_of_isWireOnly _ hargW])
      (fun ρ _ _ => ⟨exprFitsW_compile_wire M esE hesW (evalEnvMap envMap ρ),
        exprFitsW_compile_wire M argE hargW (evalEnvMap envMap ρ)⟩) hPre
  dsimp only [injectEC, bucketAuthCfgEC]
  refine sBind (Bk := bTr + max 0 bVR) hStep0 ?_ (by dsimp only [injectBudget, bTr, bVR]; omega)
  have henv1 := henv_after hStep0 henv
  let P1 : EnvOfHenv henv1 → Prop := fun ρ1 => DlIjStep0Post w ℓ n q qep' used Pt (envHd ρ1)
  let injCtx1 : List (Ty (SrcSigM ℓ Pt)) := DlIjArgTy ℓ Pt :: Γ
  apply SubstSrcOK.of_pre_le P1 (fun _ hp1 => hp1.2) le_rfl
  refine SubstSrcOK.ite_src (M := M) (Γ := injCtx1) (Bb := bTr) (Bc := 0) (Bd := bVR) henv1
    (P₀ := fun ρ₀ => ∃ ρ1, P1 ρ1 ∧ ρ₀ = evalEnvMap (envMapOfHenv henv1) ρ1)
    (Qb₀ := fun _ _ => True) (Qb := fun _ _ => True)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
      let noOp {t : Ty (SrcSigM ℓ Pt)} {Q : (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
          (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) injCtx1 t) (he : noOpExpr e = true)
          (hf : ∀ ρ1, P1 ρ1 → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap (envMapOfHenv henv1) ρ1) →
            exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) (evalEnvMap (envMapOfHenv henv1) ρ1))
          (hq : ∀ ρ1, P1 ρ1 → Q ((compilePureAuxExpr M e).eval (evalEnvMap (envMapOfHenv henv1) ρ1))) :=
        sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans)
          (Wd := Wd) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := injCtx1) (t := t)
          (envMap := envMapOfHenv henv1) (P := P1) (Q := Q) sampM queryM e he hf hq
      have hAbort := noOp (Q := fun _ => True) (esAbort (.fst .v0)) rfl
        (fun ρ1 _ _ => exprFitsW_compile_wire M (esAbort (.fst .v0) : Expr _ injCtx1 _) rfl (evalEnvMap (envMapOfHenv henv1) ρ1))
        (fun _ _ => trivial)
      have hWin := noOp (Q := fun _ => True) (cGsWin (esG (.fst .v0))) rfl
        (fun ρ1 _ _ => exprFitsW_compile_wire M (cGsWin (esG (.fst .v0)) : Expr _ injCtx1 _) rfl (evalEnvMap (envMapOfHenv henv1) ρ1))
        (fun _ _ => trivial)
      have hInTr := cInTransitE_fs_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        hb qb (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
        (noOp (esG (.fst .v0)) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M (esG (.fst .v0) : Expr _ injCtx1 _) rfl (evalEnvMap (envMapOfHenv henv1) ρ1))
          (fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.1))
        (noOp (Q := fun _ => True) (otherE (.fst (.snd .v0))) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M (otherE (.fst (.snd .v0)) : Expr _ injCtx1 _) rfl (evalEnvMap (envMapOfHenv henv1) ρ1))
          (fun _ _ => trivial))
        (noOp (.snd (.snd .v0)) rfl
          (fun ρ1 _ _ => exprFitsW_compile_wire M (.snd (.snd .v0) : Expr _ injCtx1 _) rfl (evalEnvMap (envMapOfHenv henv1) ρ1))
          (fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.2.2.2.1))
      have hIsSome := (liftReE_caseOpt hInTr (Qa := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial)
        ((liftReE_bool _ false).conseq (Q' := fun _ _ => True) (B' := 0) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        ((liftReE_bool _ true).conseq (Q' := fun _ _ => True) (B' := 0) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (Q' := fun _ _ => True) (B' := bTr) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bTr).le
      have hNotSafe := noOp (Q := fun _ => True) (.not (CryptoGames.SM.Engine.cSafeInjE 3 (esG (.fst .v0)))) rfl
        (fun ρ1 hp1 _ => ⟨trivial, exprFitsW_healedByE trivial (exprFitsW_minN trivial trivial) fun x hx => by
          rw [env_cons_eta ρ1] at hx
          exact ⟨h3Fit, fits_mono (Nat.add_le_add_right (hp1.1.tL_le x hx) 3) (fits_mono (by omega) hb.fitQep)⟩⟩)
        (fun _ _ => trivial)
      have hOr3 := (liftReE_ite hIsSome
        ((liftReE_bool _ true).conseq (Q' := fun _ _ => True) (B' := 0) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        hNotSafe).conseq (Q' := fun _ _ => True) (B' := bTr) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bTr).le
      have hOr2 := (liftReE_ite hWin
        ((liftReE_bool _ true).conseq (Q' := fun _ _ => True) (B' := bTr) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le bTr))
        hOr3).conseq (Q' := fun _ _ => True) (B' := bTr) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bTr).le
      exact (liftReE_ite hAbort
        ((liftReE_bool _ true).conseq (Q' := fun _ _ => True) (B' := bTr) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le bTr))
        hOr2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bTr).le)
    (fun ρ1 hp1 => ⟨ρ1, hp1, rfl⟩) (fun _ _ _ _ => trivial)
    (sRet henv1 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        rw [env_cons_eta ρ1]
        exact ⟨hp1.1.1.mono (Nat.le_succ _), hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          hp1.1.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  have hVR := vRecvC_ok (sIdxTarget := sIdxTarget) (stage := stage) (la := la)
    (gMain := gMain) (par := par) (P := P1) hb hused hB0Eq hPt qb hBv rc
    henv1 isWireOnly_wk_var0_snd
    (esH (.fst .v0)) (esG (.fst .v0)) (.fst (.snd .v0))
    (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    rfl rfl rfl (by simp [pGet, cGsSt, esG, isWireOnly, Expr.v0]) rfl rfl
    (fun ρ1 hp1 => by
      obtain ⟨hg0, hh0, heEnc, _, heSat, hr0⟩ := hp1
      have hvp0 : VpInv q qep' used used (if (envHd ρ1).1.2.1 then (envHd ρ1).1.1.1.1.2 else (envHd ρ1).1.1.1.1.1) := by
        cases (envHd ρ1).1.2.1 <;> [exact hg0.vp_ok _ (Or.inl rfl); exact hg0.vp_ok _ (Or.inr rfl)]
      rw [env_cons_eta ρ1]; exact ⟨hh0, hvp0, hg0.tL_le, heEnc, heSat, (fun _ h => nomatch h), hr0⟩)
  apply SubstSrcOK.of_pre_le _ (fun _ hp1 => hp1.1) (Nat.add_zero bVR).le
  refine sBind (Bk := 0) hVR ?_
  have henv2 := henv_after hVR henv1
  refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
      (fun ρ2 hp2 => by
        rw [env_eta2 ρ2]; exact ⟨hp2.1.1.1.mono (Nat.le_succ _), hp2.1.2.1, hp2.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv2; intro henv3
  refine sCaseOpt (Bn := 0) (Bs := 0) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
      (fun ρ3 hp3 => by
        rw [env_eta3 ρ3]; exact ⟨hp3.1.1.1.1.mono (Nat.le_succ _), hp3.1.1.2.1, hp3.1.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv3; intro henv4
  apply SubstSrcOK.of_pre_le (InjectVRPre w ℓ n q qep' used Pt)
    (fun ρ4 hp4 => by
      obtain ⟨⟨⟨hp1, hh', hr', hVRPost⟩, hSome1⟩, hSome2⟩ := hp4
      dsimp only [envMapOfHenv] at hSome1 hSome2
      rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSome1
      rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hSome2
      obtain ⟨hst', ht', hi', hm'⟩ :=
        hVRPost (envHd ρ4).1 (envHd ρ4).2.1 (envHd ρ4).2.2.1 (envHd ρ4).2.2.2 (hSome1.trans (congrArg some hSome2))
      exact ⟨hp1.1.mono (Nat.le_succ _), hh', hr', hst', ht', hi', hm'⟩) le_rfl
  exact injectEC_afterVR_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
    (Ans := Ans) (Wd := Wd) (qR := qR) (B0 := B0) (sIdxTarget := sIdxTarget)
    (stage := stage) (la := la) (gMain := gMain) (par := par) hb henv

end MonadicCerts

end DlIjHelpers

/-! ## §4. `SrcROutOK`, `fsQC` `.dl`/`.ij` Weights, `FsAuthQPost` Bounds, & **`redFSAuth_hDlIj`** -/

section DlIjClosure

/-- `SrcROutOK` discharge on `.dl` for any `rr?` whose `.inr (t', i', mOut)` satisfies `t' < 2 ^ 192`,
`i' < 2 ^ 192`, and `MsgOutOK ℓ n Pt`. -/
theorem srcROutOK_dl_of_msgOutOK {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (rr? : Option (Unit ⊕ (ℕ × ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))))
    (hrr : ∀ t' i' mOut, rr? = some (.inr (t', (i', mOut))) →
      t' < 2 ^ 192 ∧ i' < 2 ^ 192 ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m)) :
    SrcROutOK (ℓ := ℓ) (Pt := Pt)
      (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
      (.inl (.inl (.inr (p, c)))) (.inl (.inl (.inr rr?))) := by
  intro rr hEq; subst hEq
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
  · change (BitCodec.encode (some (RecvResult.rejected : RecvResult (LibsignalMsgPublicPart × Plain ℓ)))).length ≤ _
    rw [encode_option_some_length]; change 1 + 1 ≤ _; omega
  · obtain ⟨ht, hi, hmOut⟩ := hrr t' i' mOut rfl
    have htL := encode_nat_length_le_of_lt_pow ht; have hiL := encode_nat_length_le_of_lt_pow hi
    cases mOut with
    | none =>
      change (BitCodec.encode (some (RecvResult.accepted t' i' (none : Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤ _
      rw [encode_option_some_length]
      have hAcc : (BitCodec.encode (RecvResult.accepted t' i' (none : Option (LibsignalMsgPublicPart × Plain ℓ)))).length =
          1 + (BitCodec.encode t').length + (BitCodec.encode i').length + 1 := by
        change (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ [false]))).length = _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [hAcc, hc26]; omega
    | some m =>
      have hm := hmOut m rfl; unfold MsgOutOK at hm
      change (BitCodec.encode (some (RecvResult.accepted t' i' (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2))))).length ≤ _
      rw [encode_option_some_length]
      have hAcc : (BitCodec.encode (RecvResult.accepted t' i' (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)))).length =
          1 + (BitCodec.encode t').length + (BitCodec.encode i').length +
          (1 + (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length) := by
        change (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ (true :: BitCodec.encode (lpubOfV m.1, m.2))))).length = _
        simp only [List.length_cons, List.length_append]; omega
      rw [hAcc, hc26]; rw [hc25] at hm; omega

/-- `SrcROutOK` discharge on `.ij` for any `rr?` whose `.inr (t', i', mOut)` satisfies `t' < 2 ^ 192`,
`i' < 2 ^ 192`, and `MsgOutOK ℓ n Pt`. -/
theorem srcROutOK_ij_of_msgOutOK {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (rr? : Option (Unit ⊕ (ℕ × ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))))
    (hrr : ∀ t' i' mOut, rr? = some (.inr (t', (i', mOut))) →
      t' < 2 ^ 192 ∧ i' < 2 ^ 192 ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m)) :
    SrcROutOK (ℓ := ℓ) (Pt := Pt)
      (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
      (.inl (.inr (p, c))) (.inl (.inr rr?)) :=
  srcROutOK_dl_of_msgOutOK (q := q) p c rr? hrr

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.cs ()` (`≤ 68 * 2 ^ 12 + w + 6485`). -/
theorem fsAuth_wd_cs_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.q (.inr (.inr .cs)) () ≤
      68 * 2 ^ 12 + w + 6485 :=
  Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts.fsQC_cs_XQ_le (pos_of_ramWordWindow hWin) n q

private theorem fsAuth_dlIj_payload_len_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    (hhdr : Fits w x2.1.1) (hi : x2.2.1 ≤ maxWNat w)
    (hser : (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n) :
    (BitCodec.encode ((x2.1.1, x2.1.2), (x2.2.1, ((x2.2.2.1.1, x2.2.2.1.2),
      ReductionDsl.salt32OfV x2.2.2.2)))).length ≤
      386 + 769 + 386 + sessQueryMaxF8 ℓ n + 64 + 256 := by
  have hH1 := encode_nat_length_le_of_lt_pow (lt_of_lt_of_le hhdr (Nat.pow_le_pow_right (by decide) hWin.2))
  have hH2 : (BitCodec.encode x2.1.2).length ≤ 768 + 1 := encode_option_length_le x2.1.2 fun p _ => hPt p
  have hI := encode_nat_length_le_of_lt_pow (lt_of_le_of_lt hi
    (lt_of_lt_of_le (by dsimp only [maxWNat]; have := Nat.two_pow_pos w; omega) (Nat.pow_le_pow_right (by decide) hWin.2)))
  have hTag : (BitCodec.encode x2.2.2.1.2).length = 64 := encode_bitVec_length (x2.2.2.1.2 : BitVec 64)
  have hSalt : (BitCodec.encode (ReductionDsl.salt32OfV x2.2.2.2)).length = 256 := by
    rw [encode_salt32OfV]; exact aEnc_bv_len_bv256 (ℓ := ℓ) (Pt := Pt) x2.2.2.2
  simp only [encode_prod_length]; omega

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.dl x2` (`≤ 400 * n + 10000 * ℓ + w + 2 ^ 32`). -/
theorem fsAuth_wd_dl_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    (hhdr : Fits w x2.1.1) (hi : x2.2.1 ≤ maxWNat w)
    (hser : (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.q (.inr (.inr .dl)) x2 ≤
      400 * n + 10000 * ℓ + w + 2 ^ 32 := by
  intro hw0 Ans hfin qc
  have hdl := fsQC_dl_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x2
  have hPay := fsAuth_dlIj_payload_len_le hWin hPt x2 hhdr hi hser
  have hDomLen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl x2) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
      6 + 386 + 769 + 386 + sessQueryMaxF8 ℓ n + 64 + 256 := by
    rw [encode_sum_inr, List.length_cons]
    change (BitCodec.encode (Sum.inl (Sum.inr ((x2.1.1, x2.1.2), (x2.2.1, ((x2.2.2.1.1, x2.2.2.1.2),
      ReductionDsl.salt32OfV x2.2.2.2)))) : (FsG Pt ℓ).Domain)).length + 1 ≤ _
    rw [encode_sum_inl, List.length_cons, encode_sum_inr, List.length_cons]; omega
  dsimp only [sessQueryMaxF8] at hDomLen
  have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  exact hdl.trans (by omega)

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.ij x2` (`≤ 400 * n + 10000 * ℓ + w + 2 ^ 32`). -/
theorem fsAuth_wd_ij_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    (hhdr : Fits w x2.1.1) (hi : x2.2.1 ≤ maxWNat w)
    (hser : (BitCodec.encode x2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.q (.inr (.inr .ij)) x2 ≤
      400 * n + 10000 * ℓ + w + 2 ^ 32 := by
  intro hw0 Ans hfin qc
  have hij := fsQC_ij_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x2
  have hPay := fsAuth_dlIj_payload_len_le hWin hPt x2 hhdr hi hser
  have hDomLen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij x2) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
      6 + 386 + 769 + 386 + sessQueryMaxF8 ℓ n + 64 + 256 := by
    rw [encode_sum_inr, List.length_cons]
    change (BitCodec.encode (Sum.inr ((x2.1.1, x2.1.2), (x2.2.1, ((x2.2.2.1.1, x2.2.2.1.2),
      ReductionDsl.salt32OfV x2.2.2.2))) : (FsG Pt ℓ).Domain)).length + 1 ≤ _
    rw [encode_sum_inr, List.length_cons]; omega
  dsimp only [sessQueryMaxF8] at hDomLen
  have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  exact hij.trans (by omega)

private theorem msgOutOK_of_fsRrDec_len {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {idx : ℕ} {msg : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod lpubT PlainT)
      (fun (pv, m) => (lpubOfV (ℓ := ℓ) (Pt := Pt) pv, m)) (.inr (idx, some msg))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) :
    MsgOutOK ℓ n Pt msg := by
  rw [encode_option_some_length] at hlen
  have hAcc : (BitCodec.encode (fsRrDec (msgT := .prod lpubT PlainT)
      (fun (pv, m) => (lpubOfV (ℓ := ℓ) (Pt := Pt) pv, m)) (.inr (idx, some msg)))).length =
      1 + (BitCodec.encode idx).length + (1 + (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) msg.1, msg.2)).length) := by
    change (true :: (BitCodec.encode idx ++ BitCodec.encode (some (lpubOfV (ℓ := ℓ) (Pt := Pt) msg.1, msg.2)))).length = _
    rw [List.length_cons, List.length_append, encode_option_some_length]; omega
  rw [hAcc] at hlen; unfold MsgOutOK; omega

/-- Extracts `idx ≤ fsCapNat` and `MsgOutOK ℓ n Pt msg` from `fsCertAns` on `.dl` and `.ij`. -/
theorem fsCertAns_dl_bounds {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q (.inr (.inr .dl)) x2 (some (.inr (idx, mo)))) :
    idx ≤ fsCapNat ∧ ∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg :=
  ⟨(fsCertAns_sat_ofCapAndNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .dl x2 (some (.inr (idx, mo))) hy).1,
   fun msg hmsg => by subst hmsg; exact msgOutOK_of_fsRrDec_len hy.1⟩

theorem fsCertAns_ij_bounds {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q (.inr (.inr .ij)) x2 (some (.inr (idx, mo)))) :
    idx ≤ fsCapNat ∧ ∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg :=
  ⟨(fsCertAns_sat_ofCapAndNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .ij x2 (some (.inr (idx, mo))) hy).1,
   fun msg hmsg => by subst hmsg; exact msgOutOK_of_fsRrDec_len hy.1⟩

/-- Concrete external-session `Wd.q` budget map (matching `RedFSAuthInitTrCr.FsAuthBext` by `rfl`). -/
@[expose] def FsAuthBext (ℓ w n q : ℕ) : FSHdrTag → ℕ
  | .cs => 68 * 2 ^ 12 + w + 6485
  | .tr | .ch => 6756 * ℓ + w + 2 ^ 32
  | .cr => 2 ^ 36 * (q + 2)
  | .dl | .ij => 400 * n + 10000 * ℓ + w + 2 ^ 32

/-- Concrete `QPre` (matching `RedFSAuthInitTrCr.FsAuthQPre` by `rfl`). -/
@[expose] def FsAuthQPre {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} (Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0)
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u < 2 * q ∧
  (x.1 = sIdx → Wd.q (.inr (.inr (toFsTag g))) x.2 ≤ FsAuthBext ℓ w n q g) ∧
  (x.1 ≠ sIdx → LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x.2)

/-- Concrete `QPost` (matching `RedFSAuthInitTrCr.FsAuthQPost` by `rfl`). -/
@[expose] def FsAuthQPost {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
  ((x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr (toFsTag g))) x.2 y1) ∨
   (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u g x.2 y1))

/-- Concrete unified dynamic step budget of `deliverEC` and `injectEC + qPtEq` for `#47 redFSAuth`
at `fsQC` (`opCap`). -/
@[expose] def redFSAuthDlIjRecvB (ℓ w n q : ℕ) (qB : FSHdrTag → ℕ) : ℕ :=
  let qPtEq := 3002 * 1024 + w + 162000
  let qPtEnc := 3002 * 1024 + w + 90000
  let qHmac1 := 3002 * 1024 + w + 40000
  let qDerive := 3002 * 1024 + w + 66000
  let qMacBase := 3002 * 1024 + w + 90000
  let qAesDecBase := 3002 * (18 * ℓ + 2 ^ 14) + w + 50000
  let qPtBase := 3002 * 1024 + w + 13000
  let qPtDh := 3002 * 1024 + w + 112000
  let qExtractPrf := 3002 * 1024 + w + 112000
  let qRootExpand := 3002 * 1024 + w + 38000
  let bStart := qPtEq + 5 * max qPtBase qPtDh + 2 * (qExtractPrf + qRootExpand) + 5 * ((q + 1) * qPtEq) + 6
  let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  let bLocal := 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
    1746 * (wLen + 8) + 25001 * (2 * qHmac1 + 20000) +
    qDerive + max 160000 qPtEnc + qMacBase + qAesDecBase + 650000
  let bExt := 4 * (q * (qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl)
  q * (qPtEq + 370000000) + (bStart + max bLocal bExt) +
    max (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000) qPtEq

private theorem redFSAuth_dlIj_arms_of_abstract {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (rc : RouterDlIjCert n q qep' (min (2 * q) (q + 2)) ((q + 1) * (t - healEpoch tL) + j)
      stage la (idsOf idA idB) hw0 Ans Wd RInv QPre QPost qB)
    {k xS : ℕ} (hk : k < q)
    (hxS_dl : deliverBudget n q (q - (k + 1)) 6 qb qB ≤ xS)
    (hxS_ij : injectBudget n q (q - (k + 1)) 6 qb qB + qb.qPtEq ≤ xS)
    (tq : (Fig8G Pt ℓ).Domain) (hQin : fig8QinOf Pt ℓ w n tq)
    (hArm : (∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0) qImpl
      env3 (.snd (.var .zero))
      (fun ρ =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp M R.handle))
      (fun _ v =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
          ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt)
          (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          tq v.1.1) xS := by
  intro B0 sIdx qR idOf gMain par M R qImpl env3
  let used := q - (k + 1)
  have hused : used < q := by dsimp only [used]; omega
  have huEq : q - k = used + 1 := by dsimp only [used]; omega
  have hReachToGsMb : ∀ (st : (FsAuthStTy ℓ Pt).denote) (r0 : (routerStTy ℓ Pt).denote),
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1) ((st, (idOf .A, idOf .B)), r0) →
      GsInv (w := w) q qep' used st.1.1 ∧ MbHsInv (w := w) q qep' used used used st.1.2.1 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) r0 := by
    intro st r0 hR; obtain ⟨u0, hu0, hr0⟩ := hR.router_inv
    exact ⟨⟨hR.valFits_s.1.1, hR.vp_ok, hR.ep_le, hR.idx_le, hR.tL_le, hR.trans_len,
      hR.trans_ok, hR.chall_len, hR.maxAcc_le, hR.leaks_len, hR.corrs_len⟩,
      ⟨hR.valFits_s.1.2.1, hR.cache_ok, hR.tbl_len, hR.sess_len, hR.book_ok⟩,
      hr0.mono le_rfl hu0 le_rfl⟩
  have hGsMbToReach : ∀ (st' : (FsAuthStTy ℓ Pt).denote) (r' : (routerStTy ℓ Pt).denote),
      ValFitsW w (aEnc ℓ Pt) (FsAuthStTy ℓ Pt) st' → ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r' →
      GsInv (w := w) q qep' (used + 1) st'.1.1 → MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) st'.1.2.1 →
      RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r' →
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k ((st', (idOf .A, idOf .B)), r') :=
    fun st' r' hfs hfr hg hh hr' =>
      { valFits_s := hfs, valFits_r := hfr, aux_eq := rfl, router_inv := ⟨2 * (used + 1), by omega, hr'⟩,
        vp_ok := fun vp hvp => huEq ▸ hg.vp_ok vp hvp, ep_le := hg.ep_le, idx_le := huEq ▸ hg.idx_le,
        tL_le := hg.tL_le, trans_len := huEq ▸ hg.trans_len,
        trans_ok := fun rec hrec => let ⟨a, b, c, d⟩ := hg.trans_ok rec hrec; ⟨a, huEq ▸ b, c, d⟩,
        chall_len := huEq ▸ hg.chall_len, maxAcc_le := hg.maxAcc_le, leaks_len := huEq ▸ hg.leaks_len,
        corrs_len := huEq ▸ hg.corrs_len, cache_ok := hh.cache_ok,
        tbl_len := fun e => huEq ▸ hh.tbl_len e, sess_len := fun e => huEq ▸ hh.sess_len e,
        book_ok := fun s bk hbk => huEq ▸ hh.book_ok s bk hbk }
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hOutBounds : ∀ {t' i' : ℕ}, t' ≤ used + 1 →
      i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat → t' < 2 ^ 192 ∧ i' < 2 ^ 192 :=
    fun ht' hi' =>
      ⟨lt_of_lt_of_le (fits_mono (ht'.trans (Nat.le_trans hused (Nat.le_add_right q 3))) hb.fitL1) hPow192,
       lt_of_lt_of_le (fits_mono (hi'.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) hb.fitMaxAcc) hPow192⟩
  let esT0 : Ty (SrcSigM ℓ Pt) := esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)
  let q0T0 : Ty (SrcSigM ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let q1T0 : Ty (SrcSigM ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let q2T0 : Ty (SrcSigM ℓ Pt) := .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let q3T0 : Ty (SrcSigM ℓ Pt) := .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let q4T0 : Ty (SrcSigM ℓ Pt) := .bool
  let qSumT0 : Ty (SrcSigM ℓ Pt) := .sum (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0) q4T0
  let r0T0 : Ty (SrcSigM ℓ Pt) := .opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let r1T0 : Ty (SrcSigM ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let r2T0 : Ty (SrcSigM ℓ Pt) := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))
  let r3T0 : Ty (SrcSigM ℓ Pt) := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))
  let r4T0 : Ty (SrcSigM ℓ Pt) := .opt (@CryptoGames.CKA.ckaPsTy (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
  let rSumT0 : Ty (SrcSigM ℓ Pt) := .sum (.sum (.sum (.sum r0T0 (.opt r1T0)) r2T0) r3T0) r4T0
  let adσ0 := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ
  rcases hArm with ⟨p, c, rfl⟩ | ⟨p, c, rfl⟩
  · have hqH := fig8QinOf_hQin _ hQin
    have hcLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hlen := hqH.2
      rw [encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
        encode_sum_inr, List.length_cons, encode_prod_length] at hlen; dsimp only at hlen; omega
    obtain ⟨hserEnc, hserBytes, hlctSat⟩ := fig8Ct_in_unpack hb.fitCapIn c hqH.1.2.1.1 hqH.1.2.2.1 hcLen
    refine mkHandle5Arm_dl_substOK (adσ := adσ0) (bQ := (fig8SmCodec ℓ Pt).Q)
      (esT := esT0) (q0T := q0T0) (q1T := q1T0) (q2T := q2T0) (q3T := q3T0) (q4T := q4T0)
      (r0T := r0T0) (r1T := r1T0) (r2T := r2T0) (r3T := r3T0) (r4T := r4T0)
      M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0) qImpl _ _ _ _
      (idOf .A, idOf .B) (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
      (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
        (.inl (.inl (.inr (p, c))))) xS ?_
    have henvArm :=
      isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) q2T0)
        (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum q0T0 q1T0) q2T0))
          (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0))
            (isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod esT0 (.prod (.opt .nat) qSumT0)))
              (rStTy := routerStTy ℓ Pt)
              (isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                (a := FsAuthStTy ℓ Pt) (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey)
                (x := adσ0) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)))))
    let P_dlArm : EnvOfHenv henvArm → Prop := fun ρ4 =>
      let ρ1 := envTl (envTl (envTl ρ4))
      GsInv (w := w) q qep' used (envHd ρ1).1.1.1 ∧ MbHsInv (w := w) q qep' used used used (envHd ρ1).1.1.2.1 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (envHd ρ1).2 ∧
      envHd ρ4 = (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
    have hDlStep := deliverEC_ok (gMain := gMain) (par := par)
      (Γ := [q2T0, .sum (.sum q0T0 q1T0) q2T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0])
      (P := P_dlArm) hb hused rfl hPt qb hBv rc henvArm
      (isWireOnly_exprWk1 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)))
      (.fst .v3) .v0 rfl rfl
      (fun ρ4 hp4 => by
        obtain ⟨hg0, hh0, hr0, hxEq⟩ := hp4; dsimp only [henvArm]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq,
          evalEnvMap_liftEnvFst_eq, eval_wk3_var0_snd_eq]
        simp only [eval_cpa_fst, eval_cpa_v0, eval_cpa_v3, hxEq]
        exact ⟨hg0, hh0, hserEnc, hserBytes, hlctSat, hr0⟩)
    refine sWithFitsConseq
      (Qraw := fun (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) =>
        GsInv (w := w) q qep' (used + 1) v.1.2.1.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) v.1.2.1.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) v.2 ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inl (.inl (.inr (p, c)))) v.1.1)
      ?_ (fun v ⟨hg', hh', hr', hsrc⟩ ⟨⟨_, hfs⟩, hfr⟩ => ⟨hGsMbToReach v.1.2 v.2 hfs hfr hg' hh' hr', hsrc⟩)
    refine sBind (Bk := 0)
      (hDlStep.conseq
        (fun ρ4 hp4 => let ρ1 := envTl (envTl (envTl ρ4))
          let ⟨hg0, hh0, hr0⟩ := hReachToGsMb ((envHd ρ1).1.1, (envHd ρ1).1.2.1) (envHd ρ1).2 hp4.1
          ⟨hg0, hh0, hr0, hp4.2.1⟩) (fun _ _ _ h => h) le_rfl)
      (sRet (henv_after hDlStep henvArm) isWireOnly_wk_var0_snd rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ5 hp5 => by
          obtain ⟨_, hg', hh', hr', hout⟩ := hp5
          have hsrc := srcROutOK_dl_of_msgOutOK (q := q) p c (envHd ρ5).1.1 fun t' i' mOut hEq =>
            let ⟨ht', hi', hm'⟩ := hout t' i' mOut hEq
            let ⟨htF, hiF⟩ := hOutBounds ht' hi'; ⟨htF, hiF, hm'⟩
          dsimp only [envMapOfHenv, henv_after]
          rw [evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq]
          simp only [eval_cpa_pair, eval_cpa_inl, eval_cpa_inr, eval_cpa_fst, eval_cpa_snd, eval_cpa_v0]
          exact ⟨hg', hh', hr', hsrc⟩)) ((Nat.add_zero _).le.trans hxS_dl)
  · have hqH := fig8QinOf_hQin _ hQin
    have hcLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hlen := hqH.2
      rw [encode_sum_inl, List.length_cons, encode_sum_inr, List.length_cons, encode_prod_length] at hlen
      dsimp only at hlen; omega
    obtain ⟨hserEnc, hserBytes, hlctSat⟩ := fig8Ct_in_unpack hb.fitCapIn c hqH.1.2.1.1 hqH.1.2.2.1 hcLen
    refine mkHandle5Arm_ij_substOK (adσ := adσ0) (bQ := (fig8SmCodec ℓ Pt).Q)
      (esT := esT0) (q0T := q0T0) (q1T := q1T0) (q2T := q2T0) (q3T := q3T0) (q4T := q4T0)
      (r0T := r0T0) (r1T := r1T0) (r2T := r2T0) (r3T := r3T0) (r4T := r4T0)
      M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0) qImpl _ _ _ _
      (idOf .A, idOf .B) (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
      (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
        (.inl (.inr (p, c)))) xS ?_
    have henvArm :=
      isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) q3T0)
        (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0))
          (isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod esT0 (.prod (.opt .nat) qSumT0)))
            (rStTy := routerStTy ℓ Pt)
            (isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (a := FsAuthStTy ℓ Pt) (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey)
              (x := adσ0) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))))
    let P_ijArm : EnvOfHenv henvArm → Prop := fun ρ3 =>
      let ρ1 := envTl (envTl ρ3)
      GsInv (w := w) q qep' used (envHd ρ1).1.1.1 ∧ MbHsInv (w := w) q qep' used used used (envHd ρ1).1.1.2.1 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (envHd ρ1).2 ∧
      envHd ρ3 = (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
    have hInjStep := injectEC_ok (gMain := gMain) (par := par)
      (Γ := [q3T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0])
      (P := P_ijArm) hb hused rfl hPt qb hBv rc henvArm
      (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))
      (.fst .v2) .v0 rfl rfl
      (fun ρ3 hp3 => by
        obtain ⟨hg0, hh0, hr0, hxEq⟩ := hp3; dsimp only [henvArm]
        rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_wk2_var0_snd_eq]
        simp only [eval_cpa_fst, eval_cpa_v0, eval_cpa_v2, hxEq]
        exact ⟨hg0, hh0, hserEnc, hserBytes, hlctSat, hr0⟩)
    have henvAfter := henv_after hInjStep henvArm
    let P_afterInj : EnvOfHenv henvAfter → Prop := fun ρ4 =>
      let out := (envHd ρ4).1.1; let es' := (envHd ρ4).1.2; let r' := (envHd ρ4).2
      let es0 := (envHd (envTl (envTl (envTl ρ4)))).1.1
      GsInv (w := w) q qep' used es0.1 ∧ GsInv (w := w) q qep' (used + 1) es'.1 ∧
      MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) es'.2.1 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r' ∧
      (∀ t' i' mOut, out = some (.inr (t', (i', mOut))) →
        t' ≤ used + 1 ∧ i' ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))
    let ijRetCtx : List (Ty (SrcSigM ℓ Pt)) :=
      [.prod r3T0 esT0, q3T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0]
    refine sWithFitsConseq
      (Qraw := fun (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) =>
        GsInv (w := w) q qep' (used + 1) v.1.2.1.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) v.1.2.1.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) v.2 ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inl (.inr (p, c))) v.1.1)
      ?_ (fun v ⟨hg', hh', hr', hsrc⟩ ⟨⟨_, hfs⟩, hfr⟩ => ⟨hGsMbToReach v.1.2 v.2 hfs hfr hg' hh' hr', hsrc⟩)
    refine sBind (Bk := qb.qPtEq)
      (hInjStep.conseq
        (fun ρ3 hp3 => let ρ1 := envTl (envTl ρ3)
          let ⟨hg0, hh0, hr0⟩ := hReachToGsMb ((envHd ρ1).1.1, (envHd ρ1).1.2.1) (envHd ρ1).2 hp3.1
          ⟨hg0, hh0, hr0, hp3.2.1⟩) (fun _ _ _ h => h) le_rfl) ?_ hxS_ij
    apply SubstSrcOK.of_pre_le P_afterInj
      (fun ρ4 hp4 =>
        let ρ1 := envTl (envTl (envTl ρ4))
        let ⟨hg0, _, _⟩ := hReachToGsMb ((envHd ρ1).1.1, (envHd ρ1).1.2.1) (envHd ρ1).2 hp4.1.1
        ⟨hg0, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2⟩) le_rfl
    refine sRetSrc (Pe := fun ρe => ∃ ρ4, P_afterInj ρ4 ∧ ρe = evalEnvMap (envMapOfHenv henvAfter) ρ4)
      (Qe := fun _ (v : (Ty.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)).denote) =>
        GsInv (w := w) q qep' (used + 1) v.2.1.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) v.2.1.2.1 ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inl (.inr (p, c))) v.1) (Be := qb.qPtEq)
      henvAfter isWireOnly_wk_var0_snd (fun ρ4 hp4 => ⟨ρ4, hp4, rfl⟩)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        let noOp {t : Ty (SrcSigM ℓ Pt)} {Q : (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
            (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) ijRetCtx t) (he : noOpExpr e = true)
            (hf : ∀ ρ4, P_afterInj ρ4 → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap (envMapOfHenv henvAfter) ρ4) →
              exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) (evalEnvMap (envMapOfHenv henvAfter) ρ4))
            (hq : ∀ ρ4, P_afterInj ρ4 → Q ((compilePureAuxExpr M e).eval (evalEnvMap (envMapOfHenv henvAfter) ρ4))) :=
          sessOK_noOp_const (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans)
            (Wd := Wd) (w := w) (qep' := qep') (qR := qR) (B0 := B0) (Γ := ijRetCtx) (t := t)
            (envMap := envMapOfHenv henvAfter) (P := P_afterInj) (Q := Q) sampM queryM e he hf hq
        have hOutE := noOp (Q := SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
            (48 * ℓ + 2 ^ 28 * (q + 2)) (.inl (.inr (p, c))))
          (.inl (.inr (.fst .v0)) : Expr _ ijRetCtx rSumT0) rfl (fun _ _ _ => trivial)
          (fun ρ4 hp4 => by
            dsimp only [envMapOfHenv, henvAfter]; rw [evalEnvMap_liftEnvFst_eq]
            simp only [eval_cpa_inl, eval_cpa_inr, eval_cpa_fst, eval_cpa_v0]
            exact srcROutOK_ij_of_msgOutOK (q := q) p c (envHd ρ4).1.1 fun t' i' mOut hEq =>
              let ⟨ht', hi', hm'⟩ := hp4.2.2.2.2 t' i' mOut hEq
              let ⟨htF, hiF⟩ := hOutBounds ht' hi'; ⟨htF, hiF, hm'⟩)
        have hEs' := noOp (t := esT0)
          (Q := fun es1 => GsInv (w := w) q qep' (used + 1) es1.1 ∧ MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) es1.2.1)
          (.snd .v0 : Expr _ ijRetCtx esT0) rfl (fun _ _ _ => trivial)
          (fun ρ4 hp4 => by
            dsimp only [envMapOfHenv, henvAfter]; rw [evalEnvMap_liftEnvFst_eq, eval_cpa_snd, eval_cpa_v0]
            exact ⟨hp4.2.1, hp4.2.2.1⟩)
        have hW1 := noOp (Q := fun _ => True) (.and (.not (cGsWin (esG (.fst .v3)))) (cGsWin (esG (.snd .v0)))) rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial)
        have hEpChk := noOp (Q := fun _ => True)
          (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v3))) (.fst .v1))) (.nat 1)))
          (by simp [vpTcurNat, pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v1, Expr.v3])
          (fun ρ4 hp4 _ => by
            dsimp only [envMapOfHenv, henvAfter, henvArm, vpTcurNat, cGsSt, esG]
            rw [evalEnvMap_liftEnvFst_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]
            have htcur : ((if (envHd (envTl ρ4)).1 then (envHd (envTl (envTl (envTl ρ4)))).1.1.1.1.2
                else (envHd (envTl (envTl (envTl ρ4)))).1.1.1.1.1).2.2.2.2.2.2 : ℕ) ≤ used := by
              cases (envHd (envTl ρ4)).1 <;> [exact (hp4.1.vp_ok _ (Or.inl rfl)).1; exact (hp4.1.vp_ok _ (Or.inr rfl)).1]
            refine ⟨trivial, ⟨exprFitsW_pGet trivial trivial, fits_mono (by omega) hb.fit2, ?_⟩⟩
            change Fits w (((compilePureAuxExpr M (pGet (.fst (.fst (.fst (.v3 : Expr _ ijRetCtx _)))) (.fst .v1))).eval _).2.2.2.2.2.2 + 1)
            rw [eval_cpa_pGet, eval_cpa_fst, eval_cpa_v1, eval_cpa_fst, eval_cpa_fst, eval_cpa_fst, eval_cpa_v3]
            exact fits_mono ((Nat.succ_le_succ htcur).trans (Nat.le_trans hused (Nat.le_add_right q 3))) hb.fitL1)
          (fun _ _ => trivial)
        have hHon := isHonestHdrMultiBucketE_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0)
          (Ans := Ans) (Wd := Wd) (B0 := B0) qb (esH (.fst .v3)) (.fst (.snd .v1))
          (noOp (Q := fun _ => True) (esH (.fst .v3)) rfl (fun _ _ _ => trivial) (fun _ _ => trivial))
          (noOp (Q := fun _ => True) (.fst (.snd .v1)) rfl (fun _ _ _ => trivial) (fun _ _ => trivial))
        have hNewF := (liftReE_and hEpChk (liftReE_not hHon)).conseq (B' := qb.qPtEq)
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add qb.qPtEq).le
        have hOrG := (liftReE_ite (liftReE_bool _ gMain)
          ((liftReE_bool _ true).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le qb.qPtEq)) hNewF).conseq
          (B' := qb.qPtEq) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add qb.qPtEq).le
        have hWinCond := (liftReE_and hW1 hOrG).conseq (B' := qb.qPtEq)
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add qb.qPtEq).le
        have hSomeEp := noOp (Q := fun _ => True) (.some (.fst (.fst (.snd .v1)))) rfl (fun _ _ _ => trivial) (fun _ _ => trivial)
        have hKeepEp := noOp (Q := fun _ => True) (.fst (.snd .v3)) rfl (fun _ _ _ => trivial) (fun _ _ => trivial)
        have hWinEp' := (liftReE_ite hWinCond hSomeEp hKeepEp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero qb.qPtEq).le
        exact (liftReE_pair hOutE (liftReE_pair hEs' hWinEp')).conseq (fun _ h => h)
          (fun _ _ _ ⟨hsrc, ⟨hg', hh'⟩, _⟩ => ⟨hg', hh', hsrc⟩) (by omega))
      (fun ρ4 y1 hp4 ⟨hg', hh', hsrc⟩ => by rw [eval_var0_snd_eq]; exact ⟨hg', hh', hp4.2.2.2.1, hsrc⟩)

/-- Polymorphic **`.dl` + `.ij`** (`hDlIj`) combiner over arbitrary `(RInv, QPre, QPost, qB)`
matching `RedFSAuthReach.redFSAuth4ArmCert_of_arms`'s `hDlIj` premise verbatim! -/
theorem redFSAuth_hDlIj_of_router {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert (idsOf idA idB) (pos_of_ramWordWindow hWin)
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
          C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      stage la ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2))
      RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_dl : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 →
      Fits w x.2.1.1 → (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl x.2 → QPre .dl u x)
    (hQPre_ij : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 →
      Fits w x.2.1.1 → (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij x.2 → QPre .ij u x)
    (hQPost_dl : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) y1,
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      QPost .dl u x y1 →
      ∀ idx mo, y1 = some (.inr (idx, mo)) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg))
    (hQPost_ij : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) y1,
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      QPost .ij u x y1 →
      ∀ idx mo, y1 = some (.inr (idx, mo)) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg))
    {xS : ℕ} (hxS : redFSAuthDlIjRecvB ℓ w n q qB ≤ xS) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) →
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
            (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ v =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
            ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt)
            (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
            tq v.1.1) xS := by
  intro hw0 Ans hfin qc Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl env3 k hk tq hQin hArm
  have hb := fsAuthStepBudget_of_fig8 hWin hℓ hW hqep' htL
  let qb := primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  have hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 :=
    le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2 hfin qc (UniformSamplerTag.base AtomicBaseUnif.bv256) ())
  let used := q - (k + 1)
  have hUsedFind : used * (qb.qPtEq + 370000000) ≤ q * (qb.qPtEq + 370000000) :=
    Nat.mul_le_mul_right _ (by dsimp only [used]; omega)
  have hFsRecvLe : fsRecvBudget n used qb qB ≤
      max (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) / 32)) +
          1377 * ((((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) / w) +
          1746 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) +
          25001 * (2 * qb.qHmac1 + 20000) +
          qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000)
        (4 * (q * (qb.qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) := by
    dsimp only [fsRecvBudget, qb, primQueryBnd_fsQC]
    exact max_le (le_max_left _ _) (le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hUsedFind) _) _) (le_max_right _ _))
  have hxS_dl : deliverBudget n q used 6 qb qB ≤ xS :=
    le_trans (by dsimp only [deliverBudget, startRecvBudget, redFSAuthDlIjRecvB, qb, primQueryBnd_fsQC] at hUsedFind hFsRecvLe ⊢
                 exact Nat.add_le_add (Nat.add_le_add hUsedFind (Nat.add_le_add le_rfl hFsRecvLe)) (le_max_left _ _)) hxS
  have hxS_ij : injectBudget n q used 6 qb qB + qb.qPtEq ≤ xS :=
    le_trans (by dsimp only [injectBudget, startRecvBudget, redFSAuthDlIjRecvB, qb, primQueryBnd_fsQC] at hUsedFind hFsRecvLe ⊢
                 exact Nat.add_le_add (Nat.add_le_add hUsedFind (Nat.add_le_add le_rfl hFsRecvLe)) (le_max_right _ _)) hxS
  exact redFSAuth_dlIj_arms_of_abstract hWin.2 hPt stage la j qep' tL t hb qb hBv
    ⟨hc, hRInv_of, hRInv_to, hQPre_cs, hQPre_dl, hQPre_ij, hQPost_dl, hQPost_ij⟩ hk hxS_dl hxS_ij tq hQin hArm

end DlIjClosure

end Computational.Proofs.WordRAM.Session.RedFSAuthDlIj
