/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsVpInv, FsRecOK, FsSendMsgOK, FsSendCtOK, FsRecvMsgOK, FsMultiOpCerts, and SubstSrcOK appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim  -- proof-setup: allow-public-import injectECB1 and deliverForgeECB1 appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

/-!
# Multi-Session Outer `DeliverForge` FS-AEAD Engine Subroutines (`OuterDFFsSubroutinesSOK`)

**Not trusted.** Proves `SubstSrcOK` certificates for the shared multi-session engine subroutines
(`vSendStep1C`, `vSendC`, `vRecvStep1C`, `vRecvC`, `commitEC`, `transmitEC`, `challEC` on
no-challenge configs, `deliverEC`, `injectEC`, `injectECB1`, `injectECGen`, `deliverForgeEC`,
`deliverForgeECB1`, `deliverForgeECGen`, `corrECShiftedPaper`, and bucket-mode `corrupt`) over a
shared hook certificate interface `FsHooksSubstSOK`, feeding both `#56` (`SESS-ODF-6`) and
`#59` (`SESS-ODF-9`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE orE otherE pGet pSet posEpoch posIdx posTy sendsInE)
open CryptoGames.SM.Construction (fsMultiVpTy unliftMultiDFVRE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAfterCorrShiftedE
  cChallContainsE cCompContainsE cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsChall cGsComp
  cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans
  cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE
  cTrivialB1E cTrivialE challEC commitEC corrDoomE corrECShiftedPaper deliverEC deliverForgeEC
  deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esSetG esSetH esTy hdrEqE
  injectEC injectECB1 injectECGen leakDoomE realPartyE transmitEC vRecvC vRecvStep1C vSendC
  vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTblTy vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr IdKey Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps
  atomicSig ckaStT fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst evalEnvMap_wk1 exprWk1 exprWk1_eval fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (fig8DFROutBound_arm1_rejected
  sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  fig8DFROutBound_inl_none fig8DFROutBound_inr_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK cInTransitE_sessOK
  exprFitsW_cAcceptE exprFitsW_cAfterCorrShiftedE exprFitsW_cChallContainsE
  exprFitsW_cCompContainsE exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cMustBeCorrectE
  exprFitsW_cRecordE exprFitsW_cTrivialB1E exprFitsW_cTrivialE exprFitsW_corrDoomE
  exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leakDoomE exprFitsW_orE exprFitsW_otherE
  exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE exprOps_false_cAcceptE
  exprOps_false_cAfterCorrShiftedE exprOps_false_cChallContainsE exprOps_false_cCompContainsE
  exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cMustBeCorrectE
  exprOps_false_cRecordE exprOps_false_cTrivialB1E exprOps_false_cTrivialE exprOps_false_corrDoomE
  exprOps_false_leakDoomE gsOK_cAcceptE hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (exprFitsW_cGsSetWin
  exprFitsW_cSafeInjE exprOps_false_cGsSetWin exprOps_false_cSafeInjE gsOK_cGsSetWin)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cAfterCorrShiftedE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.ret_noOp
  prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsRecOK FsRecvMsgOK FsSendCtOK
  FsSendMsgOK FsVpInv SubstSrcOK.caseOpt_fsPure SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.ite_fsPure
  SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.pointwise SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure fig8DFROutBound_arm0_of_fsSendCtOK
  fig8DFROutBound_arm1_of_fsRecvMsgOK fig8DFROutBound_arm2_fs fsRecvByteCap fsRecvMsgOK_bytes_le
  fsSendByteCap unliftMultiDFVRE_eval_props)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_ite liftReE_not liftReE_pair liftReE_some liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

/-! ## §1. Pure Helpers (`noOpExpr_of_exprOps_false`, `evalEnvMap_fitsW`, `FsVpInv` Updates) -/

section PureAndVpUpdates

/-- Any expression satisfying `ExprOps (fun _ => False)` is syntactically `noOpExpr = true`. -/
theorem noOpExpr_of_exprOps_false {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun _ => False) e → noOpExpr e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _
  | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      noOpExpr_of_exprOps_false a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .letE a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .tget a b, h => by
      simp only [noOpExpr, Bool.and_eq_true]
      exact ⟨noOpExpr_of_exprOps_false a h.1, noOpExpr_of_exprOps_false b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noOpExpr, Bool.and_eq_true]
      exact ⟨⟨noOpExpr_of_exprOps_false a h.1, noOpExpr_of_exprOps_false b h.2.1⟩,
        noOpExpr_of_exprOps_false c h.2.2⟩

/-- Converse of `noOpExpr_of_exprOps_false`: any expression with `noOpExpr e = true` satisfies
`ExprOps (fun _ => False) e` (proved polymorphically over `{S} {O}` to avoid concrete `O` whnf). -/
theorem exprOps_false_of_noOpExpr {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noOpExpr e = true → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _
  | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_false_of_noOpExpr a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .letE a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .tget a b, h => by
      simp only [noOpExpr, Bool.and_eq_true] at h
      exact ⟨exprOps_false_of_noOpExpr a h.1, exprOps_false_of_noOpExpr b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noOpExpr, Bool.and_eq_true] at h
      exact ⟨exprOps_false_of_noOpExpr a h.1.1, exprOps_false_of_noOpExpr b h.1.2, exprOps_false_of_noOpExpr c h.2⟩

private theorem eop {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : noOpExpr e = true := by
      simp [esG, esH, esAbort, otherE, isSomeE, pGet, cGsEpoch, cGsIdx, cGsSt, cGsWin,
        vpTcurNat, vpTcur, cRecPos, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        noOpExpr]) : ExprOps (fun _ => False) e :=
  exprOps_false_of_noOpExpr e h

abbrev fsHdrAdIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
    ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

def fsOpMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    (o : (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).Op) → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro

def fsSampMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : (s : (fsHdrAdIface ℓ Pt).smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).smp.sTy s)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro

def fsQueryMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : (g : (fsHdrAdIface ℓ Pt).Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).cod g)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro

/-- Lightweight alias of `fsPureAuxBundle` with locally irreducible macro fields so `whnf` on
`compilePureAuxExpr` over op-free ASTs projects `.fSort` in O(1) without constructing `ckaOpMacro`. -/
@[expose, reducible] def fsPureLite (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsHdrAdIface ℓ Pt) (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := fsOpMacroHide ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := fsSampMacroHide ℓ Pt C Dh encPt encT idOf lam B0
  queryMacro := fsQueryMacroHide ℓ Pt C Dh encPt encT idOf lam B0

theorem compilePureAuxExpr_fsLite_eq_fsPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) :
    compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e =
      compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e := by
  unfold fsPureLite fsOpMacroHide fsSampMacroHide fsQueryMacroHide
  rfl

attribute [local irreducible] fsOpMacroHide fsSampMacroHide fsQueryMacroHide

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` from `exprFitsW` and `eval` on `fsPureAuxBundle`. -/
theorem SubstSrcOK.ret_noOp_fs_mp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap ρ),
        rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ret e) Q 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact SubstSrcOK.ret_noOp _ hwEnv hwR e hNo
    (fun ρ hp hρ => by rw [hEq]; exact hFit ρ hp hρ) (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` evaluated over `fsPureLite`. -/
theorem SubstSrcOK.ret_noOp_fs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e)
        (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval (evalEnvMap envMap ρ),
        rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ret e) Q 0 :=
  SubstSrcOK.ret_noOp_fs_mp hwEnv hwR e hNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hFit ρ hp hρ)
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hPost ρ hp hρ)

/-- `0`-work `SubstSrcOK.ite` on `fsMultiPureAuxBundle` evaluated over `fsPureLite`. -/
theorem SubstSrcOK.ite_noOp_fs' {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (b : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    {c' d' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bc Bd : ℕ}
    (hbNo : noOpExpr b = true) (hbFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) b)
        (evalEnvMap envMap ρ))
    (hc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) b).eval
        (evalEnvMap envMap ρ) = true) c' Q Bc)
    (hd : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) b).eval
        (evalEnvMap envMap ρ) = false) d' Q Bd) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ite b c' d') Q (max Bc Bd) := by
  refine SubstSrcOK.ite_noOp_fs hwEnv b hbNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hbFit ρ hp hρ)
    (hc.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h) (fun _ _ _ h => h) le_rfl)
    (hd.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h) (fun _ _ _ h => h) le_rfl)

/-- `SubstSrcOK.bind` specialized to `fsMultiPureAuxBundle`, keeping `mapTy (fSortCKA ℓ Pt) a`
and `mapCtx (fSortCKA ℓ Pt)` in all continuation environments so `(fsMultiPureAuxBundle …).fSort`
is never unfolded inside nested proofs. -/
theorem SubstSrcOK.bind_fs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ a}
    {k : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ Pt) ($ᵗ (BitVec 256))) (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bc Bk : ℕ}
    (Qa : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt)).denote → Prop)
    (hc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P c Qa Bc)
    (hk : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ) (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a) envMap) (.snd (.var .zero))
      (fun ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt) :: Δ) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) Bk) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.bind c k) Q (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

/-- `SubstSrcOK.caseOpt_noOp_fs` with `liftEnv1`'s implicit head type pinned to
`mapTy (fSortCKA ℓ Pt) a` so `(fsMultiPureAuxBundle …).fSort` never enters `envMap`. -/
theorem SubstSrcOK.caseOpt_noOp_fs' {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt a))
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
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bn Bs : ℕ}
    (heNo : noOpExpr e = true) (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e)
        (evalEnvMap envMap ρ))
    (hn : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval
        (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ) (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) =>
        P (envTl ρ') ∧ (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval
          (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) :=
  SubstSrcOK.caseOpt_noOp_fs hwEnv e heNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact heFit ρ hp hρ)
    (hn.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun ρ' h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h) (fun _ _ _ h => h) le_rfl)

/-- `SubstSrcOK.caseOpt_fsPure` with `liftEnv1`'s implicit head type pinned to
`mapTy (fSortCKA ℓ Pt) a`. -/
theorem SubstSrcOK.caseOpt_fsPure' {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt a)}
    {Qe₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {P : Env Δ → Prop} {n : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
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
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Be Bn Bs : ℕ}
    (he : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e))
      Qe₀ Be)
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ))
    (hn : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr (fun ρ => P ρ ∧ Qe₀ (evalEnvMap envMap ρ) none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ) (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) =>
        P (envTl ρ') ∧ Qe₀ (evalEnvMap envMap (envTl ρ')) (some (envHd ρ')))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseOpt e n s) Q (Be + max Bn Bs) :=
  SubstSrcOK.caseOpt_fsPure hwEnv he hPre hn hs

/-- Monotonicity of work bound on `SubstSrcOK` keeping `P` and `Q` fixed. -/
theorem SubstSrcOK.le_work {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B B' : ℕ} (hB : B ≤ B')
    (h : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem auxVar_liftEnv1 {S₁ S₂ : Sig} {O₂ : Ops S₂} {f : S₁.Base → Ty S₂} {auxT : Ty S₂}
    {a : Ty S₁} {Γ : List (Ty S₁)} {Δ : List (Ty S₂)} (envMap : ∀ ⦃u⦄, Var (mapCtx f auxT Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy f a :: Δ)) : (evalEnvMap (liftEnv1 envMap) ρ').get (auxVar f auxT (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar f auxT Γ) := by
  rcases ρ' with _ | ⟨x, ρ⟩
  rw [evalEnvMap_liftEnv1]; rfl

theorem auxVar_liftEnvFst {S₁ S₂ : Sig} {O₂ : Ops S₂} {f : S₁.Base → Ty S₂}
    {auxT rStTy : Ty S₂} {a : Ty S₁} {Γ : List (Ty S₁)} {Δ : List (Ty S₂)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx f auxT Γ) u → Expr O₂ Δ u) (ρ' : Env (.prod (mapTy f a) rStTy :: Δ)) :
    (evalEnvMap (liftEnvFst envMap) ρ').get (auxVar f auxT (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar f auxT Γ) := by
  rcases ρ' with _ | ⟨⟨x, r⟩, ρ⟩
  rw [evalEnvMap_liftEnvFst]; rfl

theorem auxVar_fs1 {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ)) :
    (evalEnvMap (liftEnv1 envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) :=
  auxVar_liftEnv1 envMap ρ'

theorem auxVar_fsFst {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)} {rStTy : Ty (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) rStTy :: Δ)) :
    (evalEnvMap (liftEnvFst envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) :=
  auxVar_liftEnvFst envMap ρ'

private theorem ite_of_both {p : Prop} [Decidable p] {a b : Prop} (ha : a) (hb : b) :
    if p then a else b := by
  split_ifs <;> assumption

private theorem nodup_map_sum_update_le : ∀ (xs : List ℕ), xs.Nodup → ∀ (f g : ℕ → ℕ) (t0 d : ℕ),
      (∀ x, x ≠ t0 → g x = f x) → g t0 ≤ f t0 + d →
      (xs.map g).sum ≤ (xs.map f).sum + d
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | a :: l, hnd, f, g, t0, d, hEq, hAt => by
      obtain ⟨hnotmem, hndl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      by_cases hat : a = t0
      · subst hat
        have hMapEq : l.map g = l.map f := List.map_congr_left fun y hy => hEq y (fun h => hnotmem (h ▸ hy))
        rw [hMapEq]
        omega
      · rw [hEq a hat]
        have ih := nodup_map_sum_update_le l hndl f g t0 d hEq hAt
        omega

/-- `FsVpInv` preservation across `vSendStep1C`'s `vpMk` update (`tcur := tcur + 1`, `vS := some ss`). -/
theorem fsVpInv_startSend {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 : ℕ} {s0 : Bool × BitVec 256 ×
      Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ}
    {γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {T' : Pt} {σ' : BitVec 256}
    {ss : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 s0)
    (htc : s0.2.2.2.2.2.2 + 1 ≤ tc2) (hsk : sk1 ≤ sk2) (hss : ∀ x, ss = .inl x → x.2 ≤ sc2) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2
      (s0.1, (σ', (some ss, (s0.2.2.2.1, (γ', (some T', s0.2.2.2.2.2.2 + 1)))))) := by
  refine ⟨htc, fun x hx => ?_, hv.2.2.1, fun e he => by
    dsimp only at he
    exact hv.2.2.2.1 e (by omega), ?_⟩
  · injection hx with hEq
    exact hss x hEq
  · dsimp only
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hv.2.2.2.1 (s0.2.2.2.2.2.2 + 1) (Nat.lt_succ_self _)]
    exact (Nat.add_zero _).le.trans (hv.2.2.2.2.trans hsk)

/-- `FsVpInv` preservation across `vSendC`'s `vpSetVS` update (`vS := some v'`). -/
theorem fsVpInv_fsSend {ℓ : ℕ} {Pt : Type} {tc sc1 sc2 sk1 sk2 : ℕ} {s1 : Bool × BitVec 256 ×
      Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ}
    {v' : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc1 sk1 s1)
    (hsk : sk1 ≤ sk2) (hv' : ∀ x, v' = .inl x → x.2 ≤ sc2) : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc2 sk2
      (s1.1, (s1.2.1, (some v', (s1.2.2.2.1, (s1.2.2.2.2.1, (s1.2.2.2.2.2.1, s1.2.2.2.2.2.2)))))) :=
  ⟨hv.1, fun x hx => by injection hx with hEq; exact hv' x hEq, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.trans hsk⟩

/-- `FsVpInv` preservation across `vRecvStep1C`'s `vpMk` update at `t0 = s0.tcur + 1`
(fresh receiver entry has `sk.length = 0`). -/
theorem fsVpInv_startRecv {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 t0 : ℕ} {s0 : Bool × BitVec 256 ×
      Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ}
    {γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {σ' : BitVec 256}
    {rs : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 s0)
    (ht0Eq : t0 = s0.2.2.2.2.2.2 + 1) (ht0Le : t0 ≤ tc2) (hsc : sc1 ≤ sc2) (hsk : sk1 ≤ sk2)
    (hrs : ∀ x, rs = .inl x → x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2
      (s0.1, (σ', (s0.2.2.1, ((fun e => if e = t0 then some rs else s0.2.2.2.1 e),
          (γ', (s0.2.2.2.2.2.1, t0)))))) := by
  refine ⟨ht0Le, fun ss hss => (hv.2.1 ss hss).trans hsc, ?_, ?_, ?_⟩
  · intro e x hx
    dsimp only at hx
    split_ifs at hx with het
    · injection hx with hEq
      obtain ⟨h1, h2, _⟩ := hrs x hEq
      exact ⟨h1, h2⟩
    · exact hv.2.2.1 e x hx
  · intro e he
    dsimp only at he ⊢
    simp only [show e ≠ t0 by omega, ↓reduceIte]
    exact hv.2.2.2.1 e (by omega)
  · dsimp only
    subst ht0Eq
    refine le_trans ?_ (hv.2.2.2.2.trans hsk)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine le_trans (Nat.add_le_add ?_ ?_) (Nat.add_zero _).le
    · exact le_of_eq (congrArg List.sum (List.map_congr_left fun e he => by
        have hlt := List.mem_range.mp he
        simp only [show e ≠ s0.2.2.2.2.2.2 + 1 by omega, ↓reduceIte]))
    · simp only [↓reduceIte]
      cases rs with
      | inl r => exact (hrs r rfl).2.2.le
      | inr _ => exact le_rfl

/-- `FsVpInv` preservation across `vRecvC`'s `vpSetVR` update (`sk` grows by at most `maxForwardJumps`). -/
theorem fsVpInv_fsRecv {ℓ : ℕ} {Pt : Type} {tc sc1 sc2 sk1 sk2 t0 : ℕ} {s1 : Bool × BitVec 256 ×
      Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ}
    {v v' : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv'Len : (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
      (match v with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc1 sk1 s1)
    (ht0Le : t0 ≤ s1.2.2.2.2.2.2) (hv0 : s1.2.2.2.1 t0 = some v)
    (hsc : sc1 ≤ sc2) (hsk : sk1 + maxForwardJumps ≤ sk2)
    (hv'Nat : ∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc2 sk2
      (s1.1, (s1.2.1, (s1.2.2.1, ((fun e => if e = t0 then some v' else s1.2.2.2.1 e),
          (s1.2.2.2.2.1, (s1.2.2.2.2.2.1, s1.2.2.2.2.2.2)))))) := by
  refine ⟨hv.1, fun ss hss => (hv.2.1 ss hss).trans hsc, ?_, ?_, ?_⟩
  · intro e x hx
    dsimp only at hx
    split_ifs at hx with het
    · injection hx with hEq; exact hv'Nat x hEq
    · exact hv.2.2.1 e x hx
  · intro e he
    dsimp only at he ⊢
    simp only [show e ≠ t0 by omega, ↓reduceIte]
    exact hv.2.2.2.1 e he
  · dsimp only
    have hUpd := nodup_map_sum_update_le (List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
      (fun e => match s1.2.2.2.1 e with | some (.inl r) => r.2.2.length | _ => 0)
      (fun e => match (if e = t0 then some v' else s1.2.2.2.1 e) with
        | some (.inl r) => r.2.2.length | _ => 0)
      t0 maxForwardJumps
      (fun x hx => by simp only [hx, ↓reduceIte])
      (by
        simp only [↓reduceIte, hv0]
        cases v <;> cases v' <;> exact hv'Len)
    have hLhsEq : ((List.range (s1.2.2.2.2.2.2 + 1)).map fun e =>
        match (if e = t0 then some v' else s1.2.2.2.1 e) with
        | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
      ((List.range (s1.2.2.2.2.2.2 + 1)).map fun e =>
        match (if e = t0 then some v' else s1.2.2.2.1 e) with
        | some (.inl r) => r.2.2.length | _ => 0).sum :=
      le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => by
        rcases (if e = t0 then some v' else s1.2.2.2.1 e) with _ | (_ | _) <;> rfl))
    have hRhsEq : ((List.range (s1.2.2.2.2.2.2 + 1)).map fun e =>
        match s1.2.2.2.1 e with
        | some (.inl r) => r.2.2.length | _ => 0).sum ≤ sk1 :=
      (le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => by
        rcases s1.2.2.2.1 e with _ | (_ | _) <;> rfl))).trans hv.2.2.2.2
    exact hLhsEq.trans (hUpd.trans ((Nat.add_le_add_right hRhsEq maxForwardJumps).trans hsk))

end PureAndVpUpdates

/-! ## §2. `.op`-Containing Engine Expression `SessOK` Helpers -/

section EngineOpExprs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam

private theorem vSendDefaultRet_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {AuxOK : auxT.denote → Prop} {DefPost : (mapTy M.fSort (.base .ct)).denote → Prop}
    {Qs1 : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort vpT).denote → Prop} {Qhdr : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop}
    {Qh1 : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort hsT).denote → Prop}
    (s1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ vpT)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (h1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (hAux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (hDef : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.unit, auxT] => AuxOK (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro .defaultE))
      (fun _ e => DefPost e) 65000)
    (hs1 : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M s1E)) Qs1 0)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M hdrE)) Qhdr 0)
    (hh1 : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M h1E)) Qh1 0) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (.pair (.some (.pair s1E (.pair hdrE
              (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.defaultE .unit))))
            h1E)))
      (fun ρ y => Qh1 ρ y.2 ∧ ∃ s1 hdr ct,
        y.1 = some (s1, hdr, ct) ∧ Qs1 ρ s1 ∧ Qhdr ρ hdr ∧ DefPost ct) 65000 := by
  have hOp := pureAux_op M CKAOp.defaultE (P := P) (Pop := fun ρ => AuxOK (envHd (envTl ρ)))
    (Qop := fun _ e => DefPost e)
    (a := (.unit : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .unit))
    (liftReE_unit P) (fun ρ _ hp _ => hAux ρ hp) hDef
  refine (liftReE_pair (liftReE_some (liftReE_pair hs1 (liftReE_pair hhdr hOp))) hh1).conseq (fun _ h => h)
    (fun ρ y _ hy => by
      rcases hy with ⟨⟨⟨s1, hdr, ct⟩, ⟨hs1Q, hhdrQ, _, _, hctQ⟩, hy1⟩, hy2⟩
      exact ⟨hy2, s1, hdr, ct, hy1, hs1Q, hhdrQ, hctQ⟩)
    ?_
  omega

/-- `SessOK` for `vSendC`'s `vpVS = none` fallback `(some (s1, hdr, defaultE ()), h1)` (`65000` work). -/
theorem vSendDefaultRet_sessOK {q n B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qs1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {Qhdr : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (ℕ × Option Pt) → Prop}
    {Qh1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
    (s1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ vpT)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (h1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hs1 : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) s1E))
      Qs1 0)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE))
      Qhdr 0)
    (hh1 : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h1E))
      Qh1 0) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0
            ($ᵗ (BitVec 256) : ProbComp (BitVec 256)))
          (.pair (.some (.pair s1E (.pair hdrE (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.defaultE .unit))))
            h1E)))
      (fun ρ (y : Option ((mapTy (fSortCKA ℓ Pt) vpT).denote ×
          (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) ×
          (mapTy (fSortCKA ℓ Pt) hsT).denote) =>
        Qh1 ρ y.2 ∧ ∃ s1 hdr ct,
          y.1 = some (s1, hdr, ct) ∧ Qs1 ρ s1 ∧ Qhdr ρ hdr ∧ FsSendCtOK ℓ q n Pt ct) 65000 := by
  refine (vSendDefaultRet_sessOK_gen (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (AuxOK := fun aux => aux = (idOf .A, idOf .B))
    (DefPost := fun (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => e.1 = 0 ∧ e.2.1.1 = [])
    s1E hdrE h1E hAux hOps.defaultE hs1 hhdr hh1).conseq
    (fun _ h => h) (fun ρ y _ ⟨hh, s1, hdr, ct, hy, hs1Q, hhdrQ, hct0, hctNil⟩ =>
      ⟨hh, s1, hdr, ct, hy, hs1Q, hhdrQ, ⟨by rw [hctNil]; exact Nat.zero_le _,
          Or.inl ⟨by rw [hct0]; norm_num, by rw [hctNil]; exact Nat.zero_le _⟩⟩⟩)
    le_rfl

/-- `cInTransitE` specialized to `fsPureAuxBundle`, `FsRecOK`, and `fsRecvByteCap ℓ n`
(`used * 375000000` work, **`0 * n` wire slope!**). -/
theorem cInTransitE_fs_sessOK {q n B0 L epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {VpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (qpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hs : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sE))
      (fun _ st => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) st) 0)
    (hqp : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) qpE))
      (fun _ _ => True) 0)
    (hc : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) cE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cInTransitE L sE qpE cE)))
      (fun _ y => ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r)
      (used * 375000000) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hInTr := cInTransitE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (Γ := Γ) (P := P) L hL
    (s := sE) (qp := qpE) (c := cE)
    (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (VpOK := VpOK)
    (RecOK := FsRecOK ℓ q n Pt)
    (Qc := fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
      cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (EqTPre := fun _ _ aux => aux = (idOf .A, idOf .B))
    (EqEPre := fun (ct1 ct2 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) _ =>
      min ct1.2.1.1.length ct2.2.1.1.length ≤ 2 ^ 24 ∧
      ct1.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24 ∧
      ct2.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24)
    hs hqp hc
    (fun ρ _ _ _ _ hp _ _ _ _ => hAux ρ hp) (fun _ r cval _ hr hcval => by
      have ha := hr.2.1
      have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      have ha24 : r.2.2.2.2.1.1.length ≤ 2 ^ 24 := by rw [hc23] at ha; rw [hc24]; omega
      exact ⟨(Nat.min_le_left _ _).trans ha24, by omega, by omega⟩)
    hOps.eqT hOps.eqE
  refine hInTr.conseq (fun _ h => h) (fun _ _ _ h => h) ?_
  have hd : (2 : ℕ) ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hw64 (by norm_num)
  have hc64 : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
  have hper : 3250000 + (1377 * (2 ^ 24 / w) + 120000) ≤ 375000000 := by rw [hc64] at hd; omega
  have hmul := Nat.mul_le_mul_left used hper
  omega

/-- `SessOK` for `injectEC`/`injectECB1`'s `refuse` guard (`used * 375000000` work,
**`0 * n` wire slope!**). -/
theorem injectRefuse_fs_sessOK {q n B0 L Δ epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hEpD : Fits w (epCap + Δ))
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {VpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy vpT hsT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true) (hcNo : noOpExpr cE = true)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hesFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) esE) ρ)
    (hpFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE) ρ)
    (hcFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) cE) ρ)
    (hGs : ∀ ρ, P ρ → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) ((compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) esE).eval ρ).1)
    (hcLen : ∀ ρ, P ρ → ((compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) cE).eval
        ρ).2.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (orE (esAbort esE)
            (orE (cGsWin (esG esE)) (orE (isSomeE (cInTransitE L (esG esE) (otherE pE) cE))
                (.not (cSafeInjE Δ (esG esE))))))))
      (fun _ _ => True)
      (used * 375000000) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hesOp : ExprOps (fun _ => False) esE := exprOps_false_of_noOpExpr esE hesNo
  have hpOp : ExprOps (fun _ => False) pE := exprOps_false_of_noOpExpr pE hpNo
  have hcOp : ExprOps (fun _ => False) cE := exprOps_false_of_noOpExpr cE hcNo
  have hInTr := cInTransitE_fs_sessOK hw64 hℓ hL hOps (esG esE) (otherE pE) cE hAux
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (esG esE) hesOp
      (fun ρ hp hρ => hesFit ρ hp hρ) (fun ρ hp _ => hGs ρ hp))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (otherE pE) hpOp
      (fun ρ hp hρ => hpFit ρ hp hρ) (fun _ _ _ => trivial))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP cE hcOp
      (fun ρ hp hρ => hcFit ρ hp hρ) (fun ρ hp _ => hcLen ρ hp))
  have hIsSome : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (isSomeE (cInTransitE L (esG esE) (otherE pE) cE))))
      (fun _ _ => True) (used * 375000000) :=
    (liftReE_caseOpt hInTr (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hSafe : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.not (cSafeInjE Δ (esG esE)))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (.not (cSafeInjE Δ (esG esE)))
      (exprOps_false_cSafeInjE Δ hesOp)
      (fun ρ hp hρ => exprFitsW_cSafeInjE MP Δ hEpD (esG esE) ρ (hGs ρ hp) (hesFit ρ hp hρ))
      (fun _ _ _ => trivial)
  have hInner : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (orE (isSomeE (cInTransitE L (esG esE) (otherE pE) cE)) (.not (cSafeInjE Δ (esG esE))))))
      (fun _ _ => True) (used * 375000000) :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hIsSome
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hSafe).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hWin : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (cGsWin (esG esE))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (cGsWin (esG esE)) hesOp
      (fun ρ hp hρ => hesFit ρ hp hρ) (fun _ _ _ => trivial)
  have hAb : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP (esAbort esE)))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (esAbort esE) hesOp
      (fun ρ hp hρ => hesFit ρ hp hρ) (fun _ _ _ => trivial)
  have hMid : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (orE (cGsWin (esG esE)) (orE (isSomeE (cInTransitE L (esG esE) (otherE pE) cE))
              (.not (cSafeInjE Δ (esG esE)))))))
      (fun _ _ => True)
      (used * 375000000) :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hWin
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      hInner).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hAb
    ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) hMid).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

/-- `SessOK` for `deliverForgeEC`/`deliverForgeECB1`'s `bad1` guard
(`used * 375000000 + 3250000` work, **`0 * n` wire slope!**). -/
theorem dfBad1_fs_sessOK {q n B0 L epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {VpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (c0E c'0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (r1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ cRecTy)
    (hsNo : noOpExpr sE = true) (hpNo : noOpExpr pE = true)
    (hc0No : noOpExpr c0E = true) (hc'0No : noOpExpr c'0E = true) (hr1No : noOpExpr r1E = true)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hsFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sE) ρ)
    (hpFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE) ρ)
    (hc0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) c0E) ρ)
    (hc'0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) c'0E) ρ)
    (hr1Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) r1E) ρ)
    (hGs : ∀ ρ, P ρ → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) ((compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sE).eval ρ))
    (hc'0Len : ∀ ρ, P ρ → ((compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) c'0E).eval
        ρ).2.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (orE (isSomeE (cInTransitE L sE (otherE pE) c'0E)) (orE (cCompContainsE L sE (cRecPos r1E))
              (.not (hdrEqE c0E c'0E))))))
      (fun _ _ => True) (used * 375000000 + 3250000) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hInTr := cInTransitE_fs_sessOK hw64 hℓ hL hOps sE (otherE pE) c'0E hAux
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP sE (exprOps_false_of_noOpExpr sE hsNo)
      (fun ρ hp hρ => hsFit ρ hp hρ) (fun ρ hp _ => hGs ρ hp))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (otherE pE)
      (exprOps_false_of_noOpExpr pE hpNo)
      (fun ρ hp hρ => hpFit ρ hp hρ) (fun _ _ _ => trivial))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP c'0E (exprOps_false_of_noOpExpr c'0E hc'0No)
      (fun ρ hp hρ => hc'0Fit ρ hp hρ) (fun ρ hp _ => hc'0Len ρ hp))
  have hIsSome : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (isSomeE (cInTransitE L sE (otherE pE) c'0E))))
      (fun _ _ => True) (used * 375000000) :=
    (liftReE_caseOpt hInTr (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hComp : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (cCompContainsE L sE (cRecPos r1E))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (cCompContainsE L sE (cRecPos r1E))
      (exprOps_false_cCompContainsE L (exprOps_false_of_noOpExpr sE hsNo) (exprOps_false_of_noOpExpr r1E hr1No))
      (fun ρ hp hρ => exprFitsW_cCompContainsE MP L sE (cRecPos r1E) ρ (hsFit ρ hp hρ) (hr1Fit ρ hp hρ))
      (fun _ _ _ => trivial)
  have hHdrEq : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.not (hdrEqE c0E c'0E))))
      (fun _ _ => True) 3250000 :=
    (liftReE_not (hdrEqE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
      (Γ := Γ) (P := P) (c₁ := c0E) (c₂ := c'0E)
      (Q₁ := fun _ _ => True) (Q₂ := fun _ _ => True)
      (EqTPre := fun _ _ aux => aux = (idOf .A, idOf .B))
      (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP c0E (exprOps_false_of_noOpExpr c0E hc0No)
        (fun ρ hp hρ => hc0Fit ρ hp hρ) (fun _ _ _ => trivial))
      (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP c'0E
        (exprOps_false_of_noOpExpr c'0E hc'0No)
        (fun ρ hp hρ => hc'0Fit ρ hp hρ) (fun _ _ _ => trivial))
      (fun ρ _ _ _ _ hp _ _ _ _ => hAux ρ hp)
      hOps.eqT)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hOr2 : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (orE (cCompContainsE L sE (cRecPos r1E)) (.not (hdrEqE c0E c'0E)))))
      (fun _ _ => True) 3250000 :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hComp
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      hHdrEq).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hIsSome
    ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) hOr2).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  omega

private theorem deliverAcceptRet_sessOK_gen
    {B0 : ℕ} {I₁ : Iface (prngSigAt ℓ Pt) (unifSpec + FsG Pt ℓ)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) auxT)
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {L maxSkip epCap idxCap maxAccCap used B_eqM : ℕ} (deliverWin : Bool)
    (hLFit : Fits w L) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {VpPre VpPost : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort (cRecTy (KC := BitVec 256)
      (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt) (CCoins := BitVec 256) (T := Pt) (I := Pt)
      (KR := BitVec 256) (RSt := BitVec 256) (K := BitVec 256)
      (SS := RatchetSenderState (BitVec 256))
      (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
      (M := LibsignalMsgPublicPart × Plain ℓ)
      (E := ℕ × LibsignalCiphertextWithSalt32))).denote → Prop}
    {OutMsgOK : (mapTy M.fSort (.base .msg)).denote → Prop} {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (s0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (p0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (r1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ cRecTy)
    (t'E i'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (m'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (sAccE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (esAccE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy vpT hsT))
    (hs0Op : ExprOps (fun _ => False) s0E) (hp0Op : ExprOps (fun _ => False) p0E)
    (hr1Op : ExprOps (fun _ => False) r1E) (ht'Op : ExprOps (fun _ => False) t'E)
    (hi'Op : ExprOps (fun _ => False) i'E) (hm'Op : ExprOps (fun _ => False) m'E)
    (hsAccOp : ExprOps (fun _ => False) sAccE) (hesAccOp : ExprOps (fun _ => False) esAccE)
    (hs0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M s0E) ρ)
    (hp0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M p0E) ρ)
    (hr1Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M r1E) ρ)
    (ht'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M t'E) ρ)
    (hi'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M i'E) ρ)
    (hm'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M m'E) ρ)
    (hsAccFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M sAccE) ρ)
    (hesAccFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M esAccE) ρ)
    (hPre : ∀ ρ, P ρ → GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M s0E).eval ρ) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK ((compilePureAuxExpr M sAccE).eval ρ) ∧
      HsOK ((compilePureAuxExpr M esAccE).eval ρ).2.1 ∧
      (compilePureAuxExpr M t'E).eval ρ < 2 ^ 60 ∧
      (compilePureAuxExpr M i'E).eval ρ < 2 ^ 192 ∧
      OutMsgOK ((compilePureAuxExpr M m'E).eval ρ) ∧
      EqMPre ((compilePureAuxExpr M m'E).eval ρ) ((compilePureAuxExpr M r1E).eval ρ).2.1
        (ρ.get (auxVar M.fSort auxT Γ)))
    (heqM : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod (mapTy M.fSort (.base .msg)) (mapTy M.fSort (.base .msg)), auxT] =>
        EqMPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro .eqM))
      (fun _ _ => True) B_eqM) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (.pair
            (.some (.inr (t := .unit) (.pair t'E (.pair i'E
              (.ite (cChallContainsE L s0E (cRecPos r1E)) .none (.some m'E))))))
            (esSetG esAccE (.ite (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
                  (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                      (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                        CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
                (cGsSetWin sAccE (.bool true)) sAccE)))))
      (fun _ y =>
        GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1 ∧
        ∃ t' i' mOut, y.1 = some (.inr (t', i', mOut)) ∧ t' < 2 ^ 60 ∧ i' < 2 ^ 192 ∧
          ∀ m, mOut = some m → OutMsgOK m)
      B_eqM := by
  let lhsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.opt (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :=
    .some (.inr (t := .unit) (.pair t'E (.pair i'E
      (.ite (cChallContainsE L s0E (cRecPos r1E)) .none (.some m'E)))))
  have hlhs : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M lhsE))
      (fun _ y => ∃ t' i' mOut, y = some (.inr (t', i', mOut)) ∧ t' < 2 ^ 60 ∧ i' < 2 ^ 192 ∧
        ∀ m, mOut = some m → OutMsgOK m) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M lhsE
      ⟨ht'Op, hi'Op, exprOps_false_cChallContainsE L hs0Op hr1Op, trivial, hm'Op⟩
      (fun ρ hp hρ => ⟨ht'Fit ρ hp hρ, hi'Fit ρ hp hρ, exprFitsW_cChallContainsE M L hLFit s0E (cRecPos r1E) ρ
          (hs0Fit ρ hp hρ) (hr1Fit ρ hp hρ),
        ite_of_both trivial (hm'Fit ρ hp hρ)⟩)
      (fun ρ hp _ => by
        obtain ⟨_, _, _, ht60, hi192, hmOK, _⟩ := hPre ρ hp
        refine ⟨(compilePureAuxExpr M t'E).eval ρ, (compilePureAuxExpr M i'E).eval ρ, _,
          rfl, ht60, hi192, fun m hm => ?_⟩
        dsimp only [compilePureAuxExpr, Expr.eval] at hm
        split_ifs at hm
        injection hm with hEq; subst hEq; exact hmOK)
  have hMust : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M _
      ⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip hs0Op hp0Op hr1Op⟩
      (fun ρ hp hρ => ⟨trivial, exprFitsW_cMustBeCorrectE M L maxSkip s0E p0E r1E ρ
        hSkipFit (hPre ρ hp).1 (hs0Fit ρ hp hρ) (hp0Fit ρ hp hρ) (hr1Fit ρ hp hρ)⟩)
      (fun _ _ _ => trivial)
  have hEqM := pureAux_op M CKAOp.eqM (P := P) (Pop := fun ρ => EqMPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
    (Qop := fun _ _ => True)
    (a := .pair m'E (cRecMsg r1E))
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P) M (.pair m'E (cRecMsg r1E))
      ⟨hm'Op, hr1Op⟩
      (fun ρ hp hρ => ⟨hm'Fit ρ hp hρ, hr1Fit ρ hp hρ⟩)
      (fun _ _ _ => rfl))
    (fun ρ p hp hpEq => by subst hpEq; exact (hPre ρ hp).2.2.2.2.2.2) heqM
  have hEqT : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.eqN t'E (posEpoch (cRecPos r1E)))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M _ ⟨ht'Op, hr1Op⟩
      (fun ρ hp hρ => ⟨ht'Fit ρ hp hρ, hr1Fit ρ hp hρ⟩) (fun _ _ _ => trivial)
  have hEqI : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.eqN i'E (posIdx (cRecPos r1E)))))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M _ ⟨hi'Op, hr1Op⟩
      (fun ρ hp hρ => ⟨hi'Fit ρ hp hρ, hr1Fit ρ hp hρ⟩) (fun _ _ _ => trivial)
  have hBad : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
            (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                  CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))))
      (fun _ _ => True) B_eqM := by
    dsimp only [compilePureAuxExpr]
    refine (liftReE_and hMust (liftReE_not (liftReE_and hEqT (liftReE_and hEqI hEqM)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) ?_
    omega
  have hgFinal : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (.ite
            (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
              (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                  (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                    CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
            (cGsSetWin sAccE (.bool true)) sAccE)))
      (fun _ g => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK g) B_eqM :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hBad
      (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P) M (cGsSetWin sAccE (.bool true))
        (exprOps_false_cGsSetWin hsAccOp trivial)
        (fun ρ hp hρ => exprFitsW_cGsSetWin M (hsAccFit ρ hp hρ) trivial)
        (fun ρ hp _ => gsOK_cGsSetWin M sAccE (.bool true) ρ (hPre ρ hp).2.1))
      (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P) M sAccE hsAccOp
        (fun ρ hp hρ => hsAccFit ρ hp hρ)
        (fun ρ hp _ => (hPre ρ hp).2.1))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hesAcc : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M esAccE))
      (fun _ esv => HsOK esv.2.1) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M esAccE hesAccOp
      (fun ρ hp hρ => hesAccFit ρ hp hρ)
      (fun ρ hp _ => (hPre ρ hp).2.2.1)
  let Γ_es := mapCtx M.fSort auxT (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ)
  let P_es : Env Γ_es → Prop := fun ρ' =>
    P (envTl ρ') ∧ HsOK (envHd ρ').1.2.1 ∧ GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK (envHd ρ').2
  have hSetBody : SessOK w (aEnc ℓ Pt) Ans Wd P_es (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
          (esMk (.snd .v0) (esH (.fst .v0)) (esAbort (.fst .v0)) :
            Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ) (esTy vpT hsT))))
      (fun _ es' => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK es'.1 ∧ HsOK es'.2.1) 0 :=
    pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) M _
      (by dsimp [esMk, esH, esAbort, ExprOps]; repeat constructor)
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨esv, gv⟩, ρ⟩
        exact ⟨hp'.2.2, hp'.2.1⟩)
  have hrhs : SessOK w (aEnc ℓ Pt) Ans Wd P (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (esSetG esAccE
            (.ite (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
                (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                    (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                      CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
              (cGsSetWin sAccE (.bool true)) sAccE))))
      (fun _ es' => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK es'.1 ∧ HsOK es'.2.1)
      B_eqM := by
    refine (OuterDFPrngLiftE.liftReE_letE
      (Qb := fun _ (es' : (mapTy M.fSort (esTy vpT hsT)).denote) =>
        GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK es'.1 ∧ HsOK es'.2.1)
      (liftReE_pair hesAcc hgFinal) hSetBody).conseq
      (fun _ h => h) (fun _ _ _ h => h) ?_
    omega
  refine (liftReE_pair hlhs hrhs).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩) ?_
  omega

/-- `deliverAcceptRet_sessOK` on `fsPureAuxBundle` (`400 * ℓ + 12000000` work, **`0 * n` slope!**). -/
theorem deliverAcceptRet_fs_sessOK {q n B0 L maxSkip epCap idxCap maxAccCap used : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (deliverWin : Bool) (hLFit : Fits w L) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {VpPre VpPost : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop} {HsOK : (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (s0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (p0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (r1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ cRecTy)
    (t'E i'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (m'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (sAccE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy vpT))
    (esAccE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy vpT hsT))
    (hs0No : noOpExpr s0E = true) (hp0No : noOpExpr p0E = true)
    (hr1No : noOpExpr r1E = true) (ht'No : noOpExpr t'E = true)
    (hi'No : noOpExpr i'E = true) (hm'No : noOpExpr m'E = true)
    (hsAccNo : noOpExpr sAccE = true) (hesAccNo : noOpExpr esAccE = true)
    (hs0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) s0E) ρ)
    (hp0Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) p0E) ρ)
    (hr1Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) r1E) ρ)
    (ht'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) t'E) ρ)
    (hi'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) i'E) ρ)
    (hm'Fit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) m'E) ρ)
    (hsAccFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sAccE) ρ)
    (hesAccFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) esAccE) ρ)
    (hPre : ∀ ρ, P ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP s0E).eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP sAccE).eval ρ) ∧
      HsOK ((compilePureAuxExpr MP esAccE).eval ρ).2.1 ∧
      (compilePureAuxExpr MP t'E).eval ρ < 2 ^ 60 ∧
      (compilePureAuxExpr MP i'E).eval ρ < 2 ^ 192 ∧
      FsRecvMsgOK ℓ n Pt ((compilePureAuxExpr MP m'E).eval ρ) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP r1E).eval ρ).2.1) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0
            ($ᵗ (BitVec 256) : ProbComp (BitVec 256)))
          (.pair (.some (.inr (t := .unit) (.pair t'E (.pair i'E
              (.ite (cChallContainsE L s0E (cRecPos r1E)) .none (.some m'E))))))
            (esSetG esAccE (.ite (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
                  (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                      (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                        CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
                (cGsSetWin sAccE (.bool true)) sAccE)))))
      (fun _ (y : Option (Sum Unit (ℕ × ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))) ×
          (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) =>
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) y.2.1 ∧
        HsOK y.2.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y.1)))
      (400 * ℓ + 12000000) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  refine (deliverAcceptRet_sessOK_gen MP
    (P := P) (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used)
    (VpPre := VpPre) (VpPost := VpPost) (RecOK := FsRecOK ℓ q n Pt) (HsOK := HsOK)
    deliverWin hLFit hSkipFit
    (OutMsgOK := FsRecvMsgOK ℓ n Pt)
    (EqMPre := fun (m1 m2 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) _ =>
      min m1.1.2.1.length m2.1.2.1.length +
        min (optBytesLen m1.1.2.2.2) (optBytesLen m2.1.2.2.2) ≤ 2 * fsSendByteCap ℓ + 16 ∧
      m1.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
      m2.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
      optBytesLen m1.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
      optBytesLen m2.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)
    s0E p0E r1E t'E i'E m'E sAccE esAccE
    (exprOps_false_of_noOpExpr s0E hs0No) (exprOps_false_of_noOpExpr p0E hp0No)
    (exprOps_false_of_noOpExpr r1E hr1No) (exprOps_false_of_noOpExpr t'E ht'No)
    (exprOps_false_of_noOpExpr i'E hi'No) (exprOps_false_of_noOpExpr m'E hm'No)
    (exprOps_false_of_noOpExpr sAccE hsAccNo) (exprOps_false_of_noOpExpr esAccE hesAccNo)
    hs0Fit hp0Fit hr1Fit ht'Fit hi'Fit hm'Fit hsAccFit hesAccFit
    (fun ρ hp => by
      obtain ⟨h1, h2, h3, h4, h5, hmOut, hmSend⟩ := hPre ρ hp
      obtain ⟨ha1, ha2⟩ := fsRecvMsgOK_bytes_le hmOut
      obtain ⟨hb1, hb2⟩ := trans_msg_bytes_le hmSend
      have hcap : fsSendByteCap ℓ ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 := by
        dsimp only [fsSendByteCap, fsRecvByteCap]
        have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
        have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
        omega
      have hb1s : ((compilePureAuxExpr MP r1E).eval ρ).2.1.1.2.1.length ≤ fsSendByteCap ℓ :=
        hb1.trans (by dsimp only [fsSendByteCap]; omega)
      have hb2s : optBytesLen ((compilePureAuxExpr MP r1E).eval ρ).2.1.1.2.2.2 ≤ fsSendByteCap ℓ :=
        hb2.trans (by dsimp only [fsSendByteCap]; omega)
      refine ⟨h1, h2, h3, h4, h5, hmOut, ⟨?_, ha1, hb1s.trans hcap, ha2, hb2s.trans hcap⟩⟩
      have hm1 := Nat.min_le_right ((compilePureAuxExpr MP m'E).eval ρ).1.2.1.length
        ((compilePureAuxExpr MP r1E).eval ρ).2.1.1.2.1.length
      have hm2 := Nat.min_le_right (optBytesLen ((compilePureAuxExpr MP m'E).eval ρ).1.2.2.2)
        (optBytesLen ((compilePureAuxExpr MP r1E).eval ρ).2.1.1.2.2.2)
      omega)
    hOps.eqM).conseq (fun _ h => h)
    (fun _ y _ ⟨hGsPost, hHsPost, t', i', mOut, hy, ht60, hi192, hmOut⟩ => by
      rw [hy]
      exact ⟨hGsPost, hHsPost, fig8DFROutBound_arm1_of_fsRecvMsgOK ht60 hi192 hmOut⟩)
    ?_
  have hd : (2 * fsSendByteCap ℓ + 16) / w ≤ (2 * fsSendByteCap ℓ + 16) / 64 :=
    Nat.div_le_div_left hw64 (by norm_num)
  dsimp only [fsSendByteCap] at hd ⊢
  have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  rw [hc18] at hd ⊢
  omega

end EngineOpExprs

/-! ## §3. Shared Multi-Session Hook `SubstSrcOK` Bundle (`FsHooksSubstSOK`) -/

section HooksBundle

/-- Shared multi-session `HooksC` `SubstSrcOK` contract for `#56` (`hooksFSMultiC`) and
`#59` (`hooksFSMultiDFBucketPaperModeC`) across a single outer query step (`HR0 → HR1 → HR2`):
* `HR0 h r` holds at step entry, `HR1 h r` after `startSend`/`startRecv`, and `HR2 h r` at step exit;
* `VpPre := FsVpInv tcPre scPre skPre`, `VpMid := FsVpInv tcPost scPre skPre`,
  `VpPost := FsVpInv tcPost scPost skPost`;
* `hk.commit` is definitionally `.ret (.pair (.some newE) hE)` (`0` work!).

**Instantiation requirement:** `FsHooksSubstSOK` is instantiated for the concrete hooks
(`hooksFSMultiC` and the bucket-paper-mode hooks) at both Regime A (`w = 64, n = 2 ^ 20`) and
Regime B (`w = 192, n = 2 ^ 130`) via named witness theorems. -/
structure FsHooksSubstSOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hw0 : 0 < w) (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (n q stage_unused : ℕ) (stage la : Bool) (sIdx qep' qR B0 : ℕ) {hsT : Ty (prngSigAt ℓ Pt)}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT)
    (epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ)
    (HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop)
    (B_ss B_fs B_sr B_fr B_rv : ℕ) : Prop where
  hr01 : ∀ h r, HR0 h r → HR1 h r
  hr12 : ∀ h r, HR1 h r → HR2 h r
  tc_step : tcPre + 1 ≤ tcPost
  tc_le_ep : tcPost ≤ epCap
  sc_step : scPre + 1 ≤ scPost
  sc_lt60 : scPost < 2 ^ 60
  sk_step : skPre + maxForwardJumps ≤ skPost
  commit_eq : ∀ {Γ'} hE ctxE pE oldE newE,
    hk.commit (Γ' := Γ') hE ctxE pE oldE newE = .ret (.pair (.some newE) hE)
  startSend_ok :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
      (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
      (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (cGsTy (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
      (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
      (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
      (ccoinsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
      {P : Env Δ → Prop},
      (∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) →
      isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr γE = true → noOpExpr σE = true → noOpExpr ccoinsE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let ρM := evalEnvMap envMap ρ
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ccoinsE) ρM ∧
        HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr P (hk.startSend hE ctxE pE tE γE σE ccoinsE)
        (fun _ yr => HR1 yr.1.2 yr.2 ∧ ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → ∀ x, ss = .inl x → x.2 = 0)
        B_ss
  fsSend_ok :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
      (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
      (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (cGsTy (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
      (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
      (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
      (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (.opt (.prod (.base .msg) (.base .msg))))
      {P : Env Δ → Prop},
      (∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) →
      isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr vE = true → noOpExpr hdrE = true → noOpExpr mE = true → noOpExpr pairE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let ρM := evalEnvMap envMap ρ
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
        HR1 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
        FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
        (compilePureAuxExpr MP pairE).eval ρM = none) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr P (hk.fsSend hE ctxE pE tE vE hdrE mE pairE)
        (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ v' ct, yr.1.1 = some (v', ct) →
            (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
        B_fs
  startRecv_ok :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
      (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
      (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (cGsTy (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
      (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
      (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
      (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
      {P : Env Δ → Prop},
      (∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) →
      isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr γE = true → noOpExpr σE = true → noOpExpr tnE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let ρM := evalEnvMap envMap ρ
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tnE) ρM ∧
        HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP ctxE).eval ρM)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr P (hk.startRecv hE ctxE pE tE γE σE tnE)
        (fun _ yr => HR1 yr.1.2 yr.2 ∧ ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → ∀ x, rs = .inl x →
              x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
        B_sr
  fsRecv_ok :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
      (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
      (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (cGsTy (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
      (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
      (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
      (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy))
      {P : Env Δ → Prop},
      (∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) →
      isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr vE = true → noOpExpr hdrE = true → noOpExpr ctE = true → noOpExpr recE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let ρM := evalEnvMap envMap ρ
        let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
        let ctVal := (compilePureAuxExpr MP ctE).eval ρM
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
        HR1 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
        ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
        ctVal.1 < 2 ^ 60 ∧
        RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
          (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl (hdrVal, ctVal) ∧
        (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr P (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)
        (fun ρ yr =>
          let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
          let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
          HR2 yr.1.2 yr.2 ∧
          ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
            idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
            (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
            (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
              (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
        B_fr
  reveal_ok :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
      (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
      (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (cGsTy (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
      (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      {P : Env Δ → Prop},
      (∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) →
      isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr vpE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let ρM := evalEnvMap envMap ρ
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
        HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr P (hk.reveal hE ctxE pE vpE)
        (fun _ yr => HR2 yr.1.2 yr.2 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)))
        B_rv

end HooksBundle

/-! ## §4. Engine Subroutines (`vSendStep1C`..`corrECShiftedPaper`) -/

section EngineSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "SSOK" => SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

local notation "mVpT" => fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "mRecvInT" => Ty.prod mVpT (Ty.prod Ty.nat (Ty.prod Ty.nat (Ty.base CKASort.msg)))

local notation "ckaHdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "ckaHdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

omit [BitCodec Pt] in
private theorem gsOK_ite_setWin {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy (fSortCKA ℓ Pt) mVpT).denote → Prop} {RecOK : (mapTy (fSortCKA ℓ Pt) cRecTy).denote → Prop}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {B0 : ℕ}
    (c : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (s0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy mVpT))
    (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    (hs0 : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) s0).eval ρM)) :
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
        (.ite c (cGsSetWin s0 (.bool true)) s0)).eval ρM) := by
  let ML := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  change GsOK _ _ _ _ _ _ _
    (if (compilePureAuxExpr ML c).eval ρM = true then (compilePureAuxExpr ML (cGsSetWin s0 (.bool true))).eval ρM
     else (compilePureAuxExpr ML s0).eval ρM)
  cases (compilePureAuxExpr ML c).eval ρM
  · exact hs0
  · exact gsOK_cGsSetWin ML s0 (.bool true) ρM hs0

/-- `SubstSrcOK` for `vSendStep1C` (`B_ss` work). -/
theorem vSendStep1C_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy mVpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ mVpT)
    (ccoinsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ccoinsE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (vSendStep1C hk hE ctxE pE sE ccoinsE)
      (fun _ yr => HR1 yr.1.2 yr.2 ∧ ∀ s1, yr.1.1 = some s1 → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1)
      B_ss := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  dsimp only [vSendStep1C]
  refine SubstSrcOK.le_work (B := 0 + max (B_ss + max 0 0) 0) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1 tup.2 ∧ FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.1.2.2.2.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => by
        obtain ⟨f1, f2, f3, f4, f5, _⟩ := hPre ρ hp hρ
        exact ⟨f1, f2, f3, f4, f5⟩)
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).2.2.2.2.2.1, (hPre ρ hp hρ).2.2.2.2.2.2⟩))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl
    (fun ρ1 hp1 hfit_ => by
      clear hfit_
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      have htc1 : tup.2.2.2.1.2.2.2.2.2.2 + 1 ≤ tcPost := (Nat.add_le_add_right hp1.2.2.1 1).trans hHk.tc_step
      exact exprFitsW_sendsInE h2Fit trivial ⟨trivial, h1Fit, fits_mono htc1 hTcFit⟩)
    ?_ ?_
  · -- `sendsInE = true`: call `hk.startSend`
    refine SubstSrcOK.bind_fs
      (Qa := fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧
        ∀ γ' T' σ' ss, yr1.1.1 = some (γ', T', σ', ss) → ∀ x, ss = .inl x → x.2 = 0)
      (hHk.startSend_ok _ (.snd (.var .zero))
        _ _ _ _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl rfl rfl rfl
        (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          have htc1 : tup.2.2.2.1.2.2.2.2.2.2 + 1 ≤ tcPost :=
            (Nat.add_le_add_right hp1.1.2.2.1 1).trans hHk.tc_step
          exact ⟨trivial, trivial, trivial, ⟨trivial, h1Fit, fits_mono htc1 hTcFit⟩,
            trivial, trivial, trivial, hp1.1.2.1⟩))
      ?_
    refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 hfit_ => by
          clear hfit_
          rcases ρ2 with _ | ⟨⟨res1, r1⟩, _⟩
          exact ⟨hp2.1.2.1, fun _ h => nomatch h⟩)
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
        (fun ρ3 hp3 hfit_ => by
          clear hfit_
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, _⟩, _⟩⟩⟩
          have htc1 : tup.2.2.2.1.2.2.2.2.2.2 + 1 ≤ tcPost :=
            (Nat.add_le_add_right hp3.1.1.1.2.2.1 1).trans hHk.tc_step
          exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
            ⟨trivial, h1Fit, fits_mono htc1 hTcFit⟩⟩, trivial⟩)
        (fun ρ3 hp3 hfit_ => by
          clear hfit_
          rcases ρ3 with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨⟨res1, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
          obtain ⟨⟨⟨_, _, hv0⟩, _⟩, hHR1, hss0⟩ := hp3.1
          have hSome : res1.1 = some (γ', T', σ', ss) := hp3.2
          refine ⟨hHR1, fun s1 hs1 => ?_⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst] at hs1
          injection hs1 with hEq; subst hEq
          exact fsVpInv_startSend hv0 ((Nat.add_le_add_right hv0.1 1).trans hHk.tc_step) le_rfl
            (fun x hx => by rw [hss0 γ' T' σ' ss hSome x hx]; exact Nat.zero_le _))
  · -- `sendsInE = false`: return `(some s0, h0)`
    exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        refine ⟨hHk.hr01 _ _ hp1.1.2.1, fun s1 hs1 => ?_⟩
        injection hs1 with hEq; subst hEq
        exact hp1.1.2.2.mono (Nat.le_of_succ_le hHk.tc_step) le_rfl le_rfl)

private theorem vSendC_afterFsSend {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    {Γ4 : List (Ty (prngSigAt ℓ Pt))} {Δ4 : List (Ty (sSig))} {envMap4 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.sum (.base CKASort.ss) .nat :: mVpT :: .prod (.opt mVpT) hsT :: Γ4)) u →
      Expr (aFig8Ops) Δ4 u}
    {rExpr4 : Expr (aFig8Ops) Δ4 (routerStTy ℓ Pt)} {P4 : Env Δ4 → Prop}
    {cFs : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.sum (.base CKASort.ss) .nat :: mVpT :: .prod (.opt mVpT) hsT :: Γ4)
      (.prod (.opt (.prod (.sum (.base CKASort.ss) .nat) (.base CKASort.ct))) hsT)}
    (hcFs : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap4 rExpr4 P4 cFs
      (fun _ yr2 => HR2 yr2.1.2 yr2.2 ∧ ∀ v' ct, yr2.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      B_fs)
    (hwEnv4 : ∀ ⦃u⦄ v, isWireOnly (envMap4 (u := u) v) = true)
    (hs1Inv4 : ∀ ρ4, P4 ρ4 → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre
        ((evalEnvMap envMap4 ρ4).get (.succ .zero))) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap4 rExpr4 P4
      (.bind cFs (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
            (.some (.pair (vpSetVS .v3 (.some (.fst .v0)))
              (.pair (.pair (vpTcurNat .v3) (vpTcur .v3)) (.snd .v0))))
            (.snd .v1)))))
      (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 hdr ct, yr.1.1 = some (s2, hdr, ct) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct)
      (B_fs + max 0 0) := by
  refine SubstSrcOK.bind_fs
    (Qa := fun _ yr2 => HR2 yr2.1.2 yr2.2 ∧ ∀ v' ct, yr2.1.1 = some (v', ct) →
        (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
    hcFs ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv4) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv4) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr2, r2⟩, _⟩
        exact ⟨hp1.1.2.1, fun _ _ _ h => nomatch h⟩)
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv4)) rfl _ rfl
      (fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, trivial⟩, trivial⟩)
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨⟨v', ct⟩, _ | ⟨⟨yr2, r2⟩, ρ4⟩⟩
        have hs1Inv := hs1Inv4 ρ4 hp2.1.1
        obtain ⟨hv'Post, hctOK⟩ := hp2.1.2.2 v' ct hp2.2
        refine ⟨hp2.1.2.1, fun s2 hdr ct' hEq => ?_⟩
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hEq
        injection hEq with hInj
        rcases Prod.mk.inj hInj with ⟨rfl, hRest⟩
        rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
        exact ⟨fsVpInv_fsSend hs1Inv ((Nat.le_add_right _ _).trans hHk.sk_step) hv'Post, hs1Inv.1, hctOK⟩)

/-- `SubstSrcOK` for `vSendC` (`B_ss + max 65000 B_fs` work). -/
theorem vSendC_substSrcOK
    {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy mVpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ mVpT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    (ccoinsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pairE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ccoinsE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (vSendC hk hE ctxE pE sE mE pairE ccoinsE)
      (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 hdr ct, yr.1.1 = some (s2, hdr, ct) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct)
      (B_ss + max 65000 B_fs) := by
  dsimp only [vSendC]
  refine SubstSrcOK.le_work (B := 0 + (B_ss + max 0 (max 65000 (B_fs + max 0 0)))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.2.1 ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.1.2.2.2.1 ∧
      FsSendMsgOK ℓ Pt tup.1.2.2.2.2.1 ∧
      tup.1.2.2.2.2.2.1 = none)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _
      (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hmNo, hpairNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => by
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
        exact ⟨f1, f2, f3, f4, f5, f6, f7⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
    ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧
      ∀ s1, yr1.1.1 = some s1 → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1)
    (vSendStep1C_substSrcOK hHk h2Fit hTcFit _ (.snd (.var .zero))
      _ _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl rfl
      (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        exact ⟨trivial, trivial, trivial, trivial, trivial, hp1.2.1, hp1.2.2.2.1⟩))
    ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 hfit_ => by
        clear hfit_
        rcases ρ2 with _ | ⟨⟨yr1, r1⟩, _⟩
        exact ⟨hHk.hr12 _ _ hp2.1.2.1, fun _ _ _ h => nomatch h⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · -- `vpVS s1 = none`: `defaultE ()` (`65000` work)
      refine SubstSrcOK.pointwise _ fun ρ3 hp3 _ => ?_
      rcases ρ3 with _ | ⟨s1, _ | ⟨⟨step1Res, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
      have hs1Inv : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 := hp3.1.1.2.2 s1 hp3.1.2
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      exact SubstSrcOK.ret_fsPure (ℓ := ℓ) (w := w) (Pt := Pt)
        (Γ := mVpT :: .prod (.opt mVpT) hsT :: .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT
            (.prod (.base .msg) (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins))))))) :: Γ)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))
        (rExpr := .snd (.var (.succ .zero))) rfl
        (P₀ := fun ρM =>
          ρM = Env.cons s1 (Env.cons step1Res (Env.cons tup (evalEnvMap envMap ρ))))
        (vSendDefaultRet_sessOK (q := q) (n := n) hOps (Qs1 := fun _ x => x = s1)
          (Qhdr := fun _ (hdr : ℕ × Option Pt) => hdr.1 = s1.2.2.2.2.2.2)
          (Qh1 := fun _ h => h = step1Res.2)
          .v0 (.pair (vpTcurNat .v0) (vpTcur .v0)) (.snd .v1)
          (fun _ hρEq => by
            subst hρEq
            exact hAux ρ hp3.1.1.1.1)
          (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP .v0 (exprOps_false_of_noOpExpr _ rfl)
            (fun _ _ _ => trivial)
            (fun _ hρEq _ => by subst hρEq; rfl))
          (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (.pair (vpTcurNat .v0) (vpTcur .v0))
            (exprOps_false_of_noOpExpr _ rfl)
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun _ hρEq _ => by subst hρEq; rfl))
          (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (.snd .v1)
            (exprOps_false_of_noOpExpr _ rfl)
            (fun _ _ _ => trivial)
            (fun _ hρEq _ => by subst hρEq; rfl)))
        (fun _ hρEq _ => by
          subst hρEq
          simp only [evalEnvMap, liftEnv1, liftEnvFst, evalEnvMap_wk1]; rfl)
        (fun _ y hρEq _ ⟨hh, s2, hdr, ct, hy, hs2Eq, hhdrEq, hctOK⟩ => by
          subst hρEq; subst hs2Eq
          refine ⟨hh.symm ▸ hHk.hr12 _ _ hp3.1.1.2.1, fun s2' hdr' ct' hEq => ?_⟩
          have hInj := Option.some.inj (hy.symm.trans hEq)
          rcases Prod.mk.inj hInj with ⟨rfl, hRest⟩
          rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
          exact ⟨hs1Inv.mono le_rfl (Nat.le_of_succ_le hHk.sc_step) ((Nat.le_add_right _ _).trans hHk.sk_step),
            hhdrEq ▸ hs1Inv.1, hctOK⟩)
    · -- `vpVS s1 = some v`: call `hk.fsSend` via depth-2 `vSendC_afterFsSend`
      exact vSendC_afterFsSend hHk
        (hHk.fsSend_ok _ (exprWk1 (exprWk1 (.snd (.var .zero)))) _ _ _ _ _ _ _ _
          (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun ρ4 hp4 =>
            (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
              ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1)))))
          (fun ρ4 hp4 hfit_ => by
            clear hfit_
            rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨⟨step1Res, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
            have hs1Inv : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 := hp4.1.1.2.2 s1 hp4.1.2
            have hvEq : s1.2.2.1 = some v := hp4.2
            exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩,
              trivial, trivial, hp4.1.1.2.1, hp4.1.1.1.2.2.1,
              fun x hx => hs1Inv.2.1 x (hvEq.trans (congrArg some hx)),
              hp4.1.1.1.2.2.2.2.1, hp4.1.1.1.2.2.2.2.2⟩))
        (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))))
        (fun ρ4 hp4 => by
          rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨⟨step1Res, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]
          exact hp4.1.1.2.2 s1 hp4.1.2)

private theorem vRecvStep1C_afterStart {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty (sSig))} {envMap2 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.t ::
          .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT ckaHdrCtT))) ::
          Γ2)) u →
      Expr (aFig8Ops) Δ2 u}
    {rExpr2 : Expr (aFig8Ops) Δ2 (routerStTy ℓ Pt)} {P2 : Env Δ2 → Prop}
    {cSr : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (.base CKASort.t ::
        .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT ckaHdrCtT))) ::
        Γ2)
      (.prod (.opt (.opt (.prod (.base CKASort.γ)
        (.prod (.base CKASort.sig) (.sum (.base CKASort.rs) .nat))))) hsT)}
    (hcSr : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2 cSr
      (fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧ ∀ γ' σ' rs, yr1.1.1 = some (some (γ', σ', rs)) → ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      B_sr)
    (hwEnv2 : ∀ ⦃u⦄ v, isWireOnly (envMap2 (u := u) v) = true)
    (t0Fn : Env Δ2 → ℕ) (hTup2 : ∀ ρ2, P2 ρ2 →
      let tup := (evalEnvMap envMap2 ρ2).get (.succ .zero)
      tup.2.2.2.2.1.1 = t0Fn ρ2 ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.2.2.2.1 ∧
      tup.2.2.2.2.1.1 = tup.2.2.2.1.2.2.2.2.2.2 + 1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2
      (.bind cSr (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
            (.ret (.pair (.some .none) (.snd .v1)))
            (.ret (.pair (.some (.some (vpMk (vpId (.fst (.snd (.snd (.snd .v4))))) (.fst (.snd .v0))
                  (vpVS (.fst (.snd (.snd (.snd .v4)))))
                  (.tset (vpVR (.fst (.snd (.snd (.snd .v4))))) (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
                    (.some (.snd (.snd .v0))))
                  (.fst .v0)
                  (vpTcur (.fst (.snd (.snd (.snd .v4)))))
                  (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))))))
              (.snd .v2))))))
      (fun ρ2 yr =>
        HR1 yr.1.2 yr.2 ∧
        ∀ s1, yr.1.1 = some (some s1) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 ∧ t0Fn ρ2 ≤ s1.2.2.2.2.2.2)
      (B_sr + max 0 (max 0 0)) := by
  refine SubstSrcOK.bind_fs
    (fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧ ∀ γ' σ' rs, yr1.1.1 = some (some (γ', σ', rs)) → ∀ x, rs = .inl x →
          x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
    hcSr ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv2) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv2) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr1, r1⟩, _⟩
        exact ⟨hp1.1.2.1, fun _ h => nomatch h⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2' hp2' _ => by
          rcases ρ2' with _ | ⟨_, _ | ⟨⟨yr1, r1⟩, _⟩⟩
          exact ⟨hp2'.1.1.2.1, fun _ h => nomatch h⟩)
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) rfl _ rfl
        (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩,
          trivial, trivial, trivial⟩, trivial⟩)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with _ | ⟨⟨γ', σ', rs⟩, _ | ⟨inner, _ | ⟨⟨yr1, r1⟩, ρ2⟩⟩⟩
          obtain ⟨ht0Fn, hv0, ht0Eq⟩ := hTup2 ρ2 hp3.1.1.1
          have hSome : yr1.1 = some (some (γ', σ', rs)) := hp3.1.2.trans (congrArg some hp3.2)
          refine ⟨hp3.1.1.2.1, fun s1 hs1 => ?_⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hs1
          injection hs1 with hs1'; injection hs1' with hEq; subst hEq
          exact ⟨fsVpInv_startRecv hv0 ht0Eq ((ht0Eq ▸ Nat.add_le_add_right hv0.1 1).trans hHk.tc_step)
            le_rfl le_rfl (hp3.1.1.2.2 γ' σ' rs hSome),
            by rw [envTl_cons, envTl_cons, envTl_cons, ← ht0Fn]; exact le_rfl⟩)

/-- `SubstSrcOK` for `vRecvStep1C` (`B_sr` work). -/
theorem vRecvStep1C_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy mVpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ mVpT)
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrCtT) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr cE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP cE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM) ∧
      ((compilePureAuxExpr MP cE).eval ρM).1.1 ≤
        ((compilePureAuxExpr MP sE).eval ρM).2.2.2.2.2.2 + 1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (vRecvStep1C hk hE ctxE pE sE cE)
      (fun ρ yr =>
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let t0 := ((compilePureAuxExpr MP cE).eval (evalEnvMap envMap ρ)).1.1
        HR1 yr.1.2 yr.2 ∧
        ∀ s1, yr.1.1 = some (some s1) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 ∧ t0 ≤ s1.2.2.2.2.2.2)
      B_sr := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  dsimp only [vRecvStep1C]
  refine SubstSrcOK.le_work (B := 0 + max (max 0 (B_sr + max 0 (max 0 0))) 0) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (fun ρ tup =>
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      tup.1.2.2.2.2 = (compilePureAuxExpr MP cE).eval (evalEnvMap envMap ρ) ∧
      HR0 tup.1.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.2.1 ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.1.2.2.2.1 ∧
      tup.1.2.2.2.2.1.1 ≤ tup.1.2.2.2.1.2.2.2.2.2.2 + 1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => by
        obtain ⟨f1, f2, f3, f4, f5, _⟩ := hPre ρ hp hρ
        exact ⟨f1, f2, f3, f4, f5⟩)
      (fun ρ hp hρ => ⟨rfl, (hPre ρ hp hρ).2.2.2.2.2⟩))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl
    (fun ρ1 hp1 hfit_ => by
      clear hfit_
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      have htc1 : tup.2.2.2.1.2.2.2.2.2.2 + 1 ≤ tcPost :=
        (Nat.add_le_add_right hp1.2.2.2.2.1.1 1).trans hHk.tc_step
      exact ⟨trivial, trivial, h1Fit, fits_mono htc1 hTcFit⟩)
    ?_ ?_
  · -- `t0 == vpTcurNat s0 + 1`
    refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr01 _ _ hp1.1.1.2.2.1, fun _ h => nomatch h⟩)
    · exact vRecvStep1C_afterStart hHk
        (hHk.startRecv_ok _ (exprWk1 (.snd (.var .zero)))
          _ _ _ _ _ _ _ (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl rfl rfl
          (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨Tn, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hp2.1.1.2.2.1, hp2.1.1.2.2.2.1⟩))
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
        (fun ρ2 =>
          ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) cE).eval
            (evalEnvMap envMap (envTl (envTl ρ2)))).1.1)
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨Tn, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨congrArg (fun x => x.1.1) hp2.1.1.2.1, hp2.1.1.2.2.2.2.1, of_decide_eq_true hp2.1.2⟩)
  · -- `t0 != vpTcurNat s0 + 1`: since `t0 ≤ s0.tcur + 1`, `t0 ≤ s0.tcur`!
    exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        obtain ⟨⟨_, hcEq, hHR0, _, hv0, htLe1⟩, htNeB⟩ := hp1
        have htNe : tup.2.2.2.2.1.1 ≠ tup.2.2.2.1.2.2.2.2.2.2 + 1 := of_decide_eq_false htNeB
        have ht0Le : tup.2.2.2.2.1.1 ≤ tup.2.2.2.1.2.2.2.2.2.2 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htLe1 htNe)
        refine ⟨hHk.hr01 _ _ hHR0, fun s1 hs1 => ?_⟩
        rw [evalEnvMap_liftEnvFst] at hs1
        injection hs1 with hs1'; injection hs1' with hEq; subst hEq
        exact ⟨hv0.mono (Nat.le_of_succ_le hHk.tc_step) le_rfl le_rfl, by rw [← hcEq]; exact ht0Le⟩)

private theorem vRecvC_afterFsRecv {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    {Γ5 : List (Ty (prngSigAt ℓ Pt))} {Δ5 : List (Ty (sSig))} {envMap5 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ5) u →
      Expr (aFig8Ops) Δ5 u}
    {rExpr5 : Expr (aFig8Ops) Δ5 (routerStTy ℓ Pt)} {P5 : Env Δ5 → Prop}
    {vE5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ5 (.sum (.base .rs) .nat)}
    {cFr : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ5
      (.prod (.opt (.opt (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg))))) hsT)}
    (hcFr : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap5 rExpr5 P5 cFr
      (fun ρ5 yr2 =>
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let v0 := (compilePureAuxExpr MP vE5).eval (evalEnvMap envMap5 ρ5)
        HR2 yr2.1.2 yr2.2 ∧
        ∀ v' idx mOut, yr2.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      B_fr)
    (hwEnv5 : ∀ ⦃u⦄ v, isWireOnly (envMap5 (u := u) v) = true)
    (s1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg)) ::
        .opt (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg))) ::
        .prod (.opt (.opt (.prod (.sum (.base CKASort.rs) .nat)
          (.prod .nat (.base CKASort.msg))))) hsT :: Γ5) mVpT)
    (t0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg)) ::
        .opt (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg))) ::
        .prod (.opt (.opt (.prod (.sum (.base CKASort.rs) .nat)
          (.prod .nat (.base CKASort.msg))))) hsT :: Γ5) .nat)
    (hs1No : noOpExpr s1E = true) (ht0No : noOpExpr t0E = true) (hs1Fit : ∀ ρM, exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) s1E) ρM)
    (ht0Fit : ∀ ρM, exprFitsW w (sEnc) (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) t0E) ρM)
    (s1Fn : Env Δ5 → (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) mVpT).denote)
    (t0Fn : Env Δ5 → ℕ) (hs1Eval : ∀ a b c ρ5,
      (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) s1E).eval
        (Env.cons a (Env.cons b (Env.cons c (evalEnvMap envMap5 ρ5)))) = s1Fn ρ5)
    (ht0Eval : ∀ a b c ρ5, P5 ρ5 → (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) t0E).eval
        (Env.cons a (Env.cons b (Env.cons c (evalEnvMap envMap5 ρ5)))) = t0Fn ρ5)
    (hInv5 : ∀ ρ5, P5 ρ5 → t0Fn ρ5 < 2 ^ 60 ∧ FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre (s1Fn ρ5) ∧
      t0Fn ρ5 ≤ (s1Fn ρ5).2.2.2.2.2.2 ∧
      (s1Fn ρ5).2.2.2.1 (t0Fn ρ5) =
        some ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) vE5).eval
          (evalEnvMap envMap5 ρ5))) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap5 rExpr5 P5
      (.bind cFr (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
            (.ret (.pair (.some .none) (.snd .v1)))
            (.ret (.pair (.some (.some (.pair (vpSetVR s1E (.tset (vpVR s1E) t0E (.some (.fst .v0))))
                (.pair t0E (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))
              (.snd .v2))))))
      (fun ρ5 yr =>
        HR2 yr.1.2 yr.2 ∧
        ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
          t' = t0Fn ρ5 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (B_fr + max 0 (max 0 0)) := by
  refine SubstSrcOK.bind_fs _ hcFr ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv5) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv5) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr2, r2⟩, _⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hp1.1.2.1, fun _ _ _ _ h => nomatch h⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv5)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv5)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨yr2, r2⟩, _⟩⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨hp2.1.1.2.1, fun _ _ _ _ h => nomatch h⟩)
    · exact SubstSrcOK.ret_noOp_fs
        (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv5))) rfl _
        (by
          simp only [noOpExpr, vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
            Expr.v0, Expr.v2, hs1No, ht0No, Bool.and_self])
        (fun ρ3 _ _ => by
          let ρM := evalEnvMap (liftEnv1 (liftEnv1 (liftEnvFst envMap5))) ρ3
          exact ⟨⟨⟨⟨hs1Fit ρM, ⟨hs1Fit ρM, ht0Fit ρM, trivial⟩⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
            ht0Fit ρM, trivial, trivial⟩, trivial⟩)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with _ | ⟨⟨v', idx, mOut⟩, _ | ⟨resIn, _ | ⟨⟨yr2, r2⟩, ρ5⟩⟩⟩
          have hp5 : P5 ρ5 := by
            have h0 := hp3.1.1.1
            rw [envTl_cons, envTl_cons, envTl_cons] at h0
            exact h0
          obtain ⟨ht60, hs1Inv, ht0LeS1, hv0Eq⟩ := hInv5 ρ5 hp5
          have hQa := hp3.1.1.2
          rw [envTl_cons, envTl_cons, envTl_cons, envHd_cons] at hQa
          have hp3_12 := hp3.1.2
          rw [envTl_cons, envTl_cons, envHd_cons, evalEnvMap_liftEnvFst] at hp3_12
          dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get] at hp3_12
          have hp3_2 := hp3.2
          rw [envTl_cons, envHd_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hp3_2
          dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get] at hp3_2
          have hSome2 : yr2.1 = some (some (v', idx, mOut)) := hp3_12.trans (congrArg some hp3_2)
          obtain ⟨hIdxMa, hIdx192, hmOK, hv'Nat, hv'Len⟩ := hQa.2 v' idx mOut hSome2
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval, exprWk1_eval]
          refine ⟨hQa.1, fun s2 t' i' m' hEq => ?_⟩
          dsimp only [vpSetVR, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
            compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v2, Env.get] at hEq
          rw [hs1Eval, ht0Eval _ _ _ _ hp5] at hEq
          have h2 := Option.some.inj (Option.some.inj hEq)
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
          rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
          rw [envTl_cons, envTl_cons, envTl_cons]
          exact ⟨rfl, ht0LeS1.trans (hs1Inv.1.trans hHk.tc_le_ep), ht60, hIdxMa, hIdx192, fsVpInv_fsRecv
              (v := (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) vE5).eval
                (evalEnvMap envMap5 ρ5))
              (v' := v')
              (by
                generalize (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) vE5).eval
                    (evalEnvMap envMap5 ρ5) = v0 at hv'Len ⊢
                cases v' <;> cases v0 <;> exact hv'Len)
              hs1Inv ht0LeS1 hv0Eq
              (Nat.le_of_succ_le hHk.sc_step) hHk.sk_step hv'Nat,
            hmOK⟩)

private theorem vRecvC_afterStep1 {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    {Γ1 : List (Ty (prngSigAt ℓ Pt))} {Δ1 : List (Ty (sSig))} {envMap1 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (.opt (.opt mVpT)) hsT ::
          .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT (.prod ckaHdrCtT (.opt cRecTy))))) ::
          Γ1)) u →
      Expr (aFig8Ops) Δ1 u}
    {rExpr1 : Expr (aFig8Ops) Δ1 (routerStTy ℓ Pt)} {P1 : Env Δ1 → Prop}
    (hwEnv1 : ∀ ⦃u⦄ v, isWireOnly (envMap1 (u := u) v) = true)
    (hrWire1 : isWireOnly rExpr1 = true) (hAux1 : ∀ ρ1, P1 ρ1 → (evalEnvMap envMap1 ρ1).get
        (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (.opt (.opt mVpT)) hsT ::
            .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT (.prod ckaHdrCtT (.opt cRecTy))))) ::
            Γ1)) = (idOf .A, idOf .B))
    (t0Fn : Env Δ1 → ℕ) (hPre1 : ∀ ρ1, P1 ρ1 →
      let ρM1 := evalEnvMap envMap1 ρ1
      let yr1 := ρM1.get .zero
      let tup := ρM1.get (.succ .zero)
      tup.2.2.2.2.1.1.1 = t0Fn ρ1 ∧
      HR1 yr1.2 (rExpr1.eval ρ1) ∧
      (∀ s1, yr1.1 = some (some s1) →
        FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 ∧ tup.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.2.1 ∧
      tup.2.2.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.2.2.2.2.1.2.1 < 2 ^ 60 ∧ tup.2.2.2.2.1.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.2.2.2.2.1 ∧
      (∀ r, tup.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap1 rExpr1 P1
      (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0 (.ret (.pair (.some .none) (.snd .v1)))
          (.caseOpt (.tget (vpVR .v0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v3))))))))
            (.ret (.pair (.some .none) (.snd .v2)))
            (.bind (hk.fsRecv (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
                (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))))
                .v0
                (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
                (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
                (.snd (.snd (.snd (.snd (.snd .v4))))))
              (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
                  (.ret (.pair (.some .none) (.snd .v1)))
                  (.ret (.pair (.some (.some (.pair (vpSetVR .v4 (.tset (vpVR .v4)
                        (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
                        (.some (.fst .v0))))
                      (.pair (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
                        (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))
                    (.snd .v2)))))))))
      (fun ρ1 yr =>
        HR2 yr.1.2 yr.2 ∧
        ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
          t' = t0Fn ρ1 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (max 0 (max 0 (max 0 (B_fr + max 0 (max 0 0))))) := by
  refine SubstSrcOK.caseOpt_noOp_fs' hwEnv1 (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv1 hrWire1 _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => ⟨hHk.hr12 _ _ (hPre1 ρ1 hp1.1).2.1, fun _ _ _ _ h => nomatch h⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 hwEnv1) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 hwEnv1)
        (by simp [exprWk1, isWireOnly_renameM, hrWire1]) _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, ρ1⟩
          rw [evalEnvMap_liftEnv1, exprWk1_eval]
          exact ⟨hHk.hr12 _ _ (hPre1 ρ1 hp2.1.1).2.1, fun _ _ _ _ h => nomatch h⟩)
    · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv1))
        (.tget (vpVR .v0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v3)))))))) rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv1))
          (by simp [exprWk1, isWireOnly_renameM, hrWire1]) _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨s1, _ | ⟨_, ρ1⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, exprWk1_eval, exprWk1_eval]
            exact ⟨hHk.hr12 _ _ (hPre1 ρ1 hp3.1.1.1).2.1, fun _ _ _ _ h => nomatch h⟩)
      · let ctx4 : List (Ty (prngSigAt ℓ Pt)) :=
          .sum (.base CKASort.rs) .nat :: mVpT :: .opt mVpT :: .prod (.opt (.opt mVpT)) hsT ::
            .prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT (.prod ckaHdrCtT (.opt cRecTy))))) :: Γ1
        let env4 :=
          liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.sum (.base CKASort.rs) .nat))
            (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) mVpT)
              (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.opt mVpT)) envMap1))
        refine vRecvC_afterFsRecv (Γ5 := ctx4) (envMap5 := env4) (rExpr5 := exprWk1 (exprWk1 (exprWk1 rExpr1)))
          (vE5 := .v0)
          hHk ?_ ?_
          .v4
          (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
          rfl rfl
          ?_ ?_
          (fun ρ4 => envHd (envTl ρ4))
          (fun ρ4 => t0Fn (envTl (envTl (envTl ρ4))))
          ?_ ?_ ?_
        · refine hHk.fsRecv_ok (Γ := ctx4) env4
            (exprWk1 (exprWk1 (exprWk1 rExpr1)))
            (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))))
            .v0
            (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
            (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
            (.snd (.snd (.snd (.snd (.snd .v4)))))
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv1)))
            (by simp [exprWk1, isWireOnly_renameM, hrWire1])
            rfl rfl rfl rfl rfl rfl rfl rfl
            ?_ ?_
          · intro ρ4 hp4
            exact (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans (hAux1 _ hp4.1.1.1)))
          · intro ρ4 hp4 _
            rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨st1In, ρ1⟩⟩⟩
            have hp1 : P1 ρ1 := by
              have h0 := hp4.1.1.1
              rw [envTl_cons, envTl_cons, envTl_cons] at h0
              exact h0
            obtain ⟨_, hHR1, hs1Fn, hGs, hctLen, hctIdx60, _, hLocIn, hRec⟩ := hPre1 ρ1 hp1
            have hyr1_1 : ((evalEnvMap envMap1 ρ1).get .zero).1 = some st1In := by
              have h0 := hp4.1.1.2
              rw [envTl_cons, envTl_cons, envTl_cons, envHd_cons] at h0
              exact h0
            have hp4_12 : st1In = some s1 := by
              have h0 := hp4.1.2
              rw [envTl_cons, envTl_cons, envHd_cons, evalEnvMap_liftEnv1] at h0
              exact h0
            have hSome : ((evalEnvMap envMap1 ρ1).get .zero).1 = some (some s1) :=
              hyr1_1.trans (congrArg some hp4_12)
            obtain ⟨hs1Inv, _⟩ := hs1Fn s1 hSome
            have hv0Eq : s1.2.2.2.1 ((evalEnvMap envMap1 ρ1).get (.succ .zero)).2.2.2.2.1.1.1 = some v := by
              have h := hp4.2
              rw [envTl_cons, envHd_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1] at h
              exact h
            have hρ4 : evalEnvMap env4 (Env.cons v (Env.cons s1 (Env.cons st1In ρ1))) =
                Env.cons v (Env.cons s1 (Env.cons st1In (evalEnvMap envMap1 ρ1))) := by
              dsimp only [env4]
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]
            have hEv {u : Ty (prngSigAt ℓ Pt)}
                (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ctx4 u) :
                (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval
                  (evalEnvMap env4 (Env.cons v (Env.cons s1 (Env.cons st1In ρ1)))) =
                (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval
                  (Env.cons v (Env.cons s1 (Env.cons st1In (evalEnvMap envMap1 ρ1)))) :=
              congrArg ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e).eval) hρ4
            have hHdr := hEv (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
            have hCt := hEv (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
              by rw [hEv, exprWk1_eval, exprWk1_eval, exprWk1_eval]; exact hHR1,
              by rw [hEv]; exact hGs,
              fun x hx => hs1Inv.2.2.1 _ x (hv0Eq.trans (congrArg some ((hEv .v0).symm.trans hx))),
              hCt.symm ▸ hctLen,
              hCt.symm ▸ hctIdx60,
              @Eq.ndrec _ ((evalEnvMap envMap1 ρ1).get (.succ .zero)).2.2.2.2.1
                (fun p => RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt)
                  (RedFSAuthReach.fsAuthCapK ℓ) (RedFSAuthReach.fsAuthCapIn ℓ n)
                  (RouterMacroCerts.maxWNat w) .dl p)
                hLocIn _ (Prod.ext hHdr.symm hCt.symm),
              fun r hr => hRec r ((hEv _).symm.trans hr)⟩
        · exact isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv1))
        · exact fun _ => trivial
        · exact fun _ => trivial
        · intro a b c ρ4
          rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨st1In, ρ1⟩⟩⟩
          rw [envTl_cons, envHd_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]
          rfl
        · intro a b c ρ4 hp4
          rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨st1In, ρ1⟩⟩⟩
          have hp1 : P1 ρ1 := by
            have h0 := hp4.1.1.1
            rw [envTl_cons, envTl_cons, envTl_cons] at h0
            exact h0
          rw [envTl_cons, envTl_cons, envTl_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]
          exact (hPre1 ρ1 hp1).1
        · intro ρ4 hp4
          rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨st1In, ρ1⟩⟩⟩
          have hp1 : P1 ρ1 := by
            have h0 := hp4.1.1.1
            rw [envTl_cons, envTl_cons, envTl_cons] at h0
            exact h0
          obtain ⟨ht0Eq, _, hs1Fn, _, _, _, ht60, _, _⟩ := hPre1 ρ1 hp1
          have hyr1_1 : ((evalEnvMap envMap1 ρ1).get .zero).1 = some st1In := by
            have h0 := hp4.1.1.2
            rw [envTl_cons, envTl_cons, envTl_cons, envHd_cons] at h0
            exact h0
          have hp4_12 : st1In = some s1 := by
            have h0 := hp4.1.2
            rw [envTl_cons, envTl_cons, envHd_cons, evalEnvMap_liftEnv1] at h0
            exact h0
          have hSome : ((evalEnvMap envMap1 ρ1).get .zero).1 = some (some s1) :=
            hyr1_1.trans (congrArg some hp4_12)
          obtain ⟨hs1Inv, ht0LeS1⟩ := hs1Fn s1 hSome
          have hv0Eq : s1.2.2.2.1 ((evalEnvMap envMap1 ρ1).get (.succ .zero)).2.2.2.2.1.1.1 = some v := by
            have h := hp4.2
            rw [envTl_cons, envHd_cons, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1] at h
            exact h
          rw [envTl_cons, envTl_cons, envTl_cons, envHd_cons,
            evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]
          exact ⟨ht0Eq ▸ ht60, hs1Inv, ht0Eq ▸ ht0LeS1, ht0Eq ▸ hv0Eq⟩

/-- `SubstSrcOK` for `vRecvC` (`B_sr + B_fr` work). -/
theorem vRecvC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ} {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hTcFit : Fits w tcPost) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy mVpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ mVpT)
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrCtT)
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr cE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := (compilePureAuxExpr MP cE).eval ρM
      exprFitsW w (sEnc) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP cE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP recE) ρM ∧
      HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP sE).eval ρM) ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (vRecvC hk hE ctxE pE sE cE recE)
      (fun ρ yr =>
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let t0 := ((compilePureAuxExpr MP cE).eval (evalEnvMap envMap ρ)).1.1
        HR2 yr.1.2 yr.2 ∧
        ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
          t' = t0 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (B_sr + B_fr) := by
  have _ := hPt
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  dsimp only [vRecvC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (B_sr + max 0 (max 0 (max 0 (B_fr + max 0 (max 0 0)))))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun ρ tup =>
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      tup.1.2.2.2.2.1 = (compilePureAuxExpr MP cE).eval (evalEnvMap envMap ρ) ∧
      HR0 tup.1.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.2.1 ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.1.2.2.2.1 ∧
      tup.1.2.2.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.1.2.2.2.2.1.2.1 < 2 ^ 60 ∧ tup.1.2.2.2.2.1.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.1.2.2.2.2.1 ∧
      (∀ r, tup.1.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r))
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _
      (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, hrecNo, Bool.and_self])
      (fun ρ hp hρ => by
        obtain ⟨f1, f2, f3, f4, f5, f6, _⟩ := hPre ρ hp hρ
        exact ⟨f1, f2, f3, f4, f5, f6⟩)
      (fun ρ hp hρ => ⟨rfl, (hPre ρ hp hρ).2.2.2.2.2.2⟩))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl
    (fun ρ1 hp1 hfit_ => by
      clear hfit_
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      have htc1 : tup.2.2.2.1.2.2.2.2.2.2 + 1 ≤ tcPost :=
        (Nat.add_le_add_right hp1.2.2.2.2.1.1 1).trans hHk.tc_step
      exact exprFitsW_orE (exprFitsW_sendsInE h2Fit trivial trivial)
        ⟨⟨trivial, h1Fit, fits_mono htc1 hTcFit⟩, trivial⟩)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.2.1), fun _ _ _ _ h => nomatch h⟩)
  · refine SubstSrcOK.bind_fs
      (Qa := fun ρ1 yr1 =>
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let t0 := ((compilePureAuxExpr MP (.fst (.snd (.snd (.snd (.snd .v0)))))).eval
          (evalEnvMap (liftEnvFst envMap) ρ1)).1.1
        HR1 yr1.1.2 yr1.2 ∧
        ∀ s1, yr1.1.1 = some (some s1) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 ∧ t0 ≤ s1.2.2.2.2.2.2)
      (vRecvStep1C_substSrcOK hHk h2Fit hTcFit _ (.snd (.var .zero))
        _ _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl rfl
        (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          have hNotLt : ¬ (tup.2.2.2.1.2.2.2.2.2.2 + 1 < tup.2.2.2.2.1.1.1) := by
            have hb := hp1.2
            dsimp only [orE, compilePureAuxExpr, Expr.eval] at hb
            split_ifs at hb
            exact of_decide_eq_false hb
          exact ⟨trivial, trivial, trivial, trivial, trivial,
            hp1.1.2.2.1, hp1.1.2.2.2.1, hp1.1.2.2.2.2.1, Nat.le_of_not_lt hNotLt⟩))
      ?_
    exact vRecvC_afterStep1 hHk (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl
      (fun ρ2 hp2 =>
        (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
      (fun ρ2 =>
        ((compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) cE).eval
          (evalEnvMap envMap (envTl (envTl ρ2)))).1.1)
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨⟨yr1, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        obtain ⟨hcEq, _, hGs, _, hctLen, hctIdx60, hctEp60, hLocIn, hRec⟩ := hp2.1.1.2
        have hs1Fn : ∀ s1, yr1.1 = some (some s1) →
            FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPre skPre s1 ∧ tup.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 := by
          intro s1 hs1
          have h0 := hp2.2.2 s1 hs1
          rw [envTl_cons, evalEnvMap_liftEnvFst] at h0
          exact h0
        rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
        exact ⟨congrArg (fun x => x.1.1) hcEq, hp2.2.1, hs1Fn, hGs, hctLen, hctIdx60, hctEp60, hLocIn, hRec⟩)

/-- `SubstSrcOK` for `commitEC` (**`0`** work via `hHk.commit_eq`!). -/
theorem commitEC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hL1Fit : Fits w (L + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy mVpT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ mVpT)
    (posE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ posTy) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hsNo : noOpExpr sE = true) (hpNo : noOpExpr pE = true)
    (holdNo : noOpExpr oldE = true) (hnewNo : noOpExpr newE = true) (hposNo : noOpExpr posE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP sE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP oldE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP newE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP posE) ρM ∧
      HR2 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP sE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost ((compilePureAuxExpr MP newE).eval ρM) ∧
      ((compilePureAuxExpr MP posE).eval ρM).2.1 ≤ epCap ∧
      ((compilePureAuxExpr MP posE).eval ρM).2.2 ≤ maxAccCap) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (commitEC hk L esE sE pE oldE newE posE)
      (fun ρ yr =>
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
        let es0 := (compilePureAuxExpr MP esE).eval (evalEnvMap envMap ρ)
        HR2 yr.1.2.2.1 yr.2 ∧
        yr.1.2.2.2 = es0.2.2 ∧
        ∃ s_acc, yr.1.1 = some s_acc ∧ s_acc.2.2.1 = ((compilePureAuxExpr MP sE).eval (evalEnvMap envMap ρ)).2.2.1 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s_acc)
      0 := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ L) hL1Fit
  have hAccNo : noOpExpr (cAcceptE L sE pE newE posE) = true :=
    noOpExpr_of_exprOps_false _
      (exprOps_false_cAcceptE L (exprOps_false_of_noOpExpr sE hsNo) (exprOps_false_of_noOpExpr pE hpNo)
        (exprOps_false_of_noOpExpr newE hnewNo) (exprOps_false_of_noOpExpr posE hposNo))
  dsimp only [commitEC]
  rw [hHk.commit_eq]
  refine SubstSrcOK.le_work (B := 0 + (0 + max 0 0)) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun ρ tup =>
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      tup.1.1 = (compilePureAuxExpr MP esE).eval ρM ∧
      tup.1.2.1.2.2.1 = ((compilePureAuxExpr MP sE).eval ρM).2.2.1 ∧
      HR2 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) tup.1.2.1 ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost tup.1.2.2.2.2)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by
        dsimp only [fsMultiVpTy] at hAccNo ⊢; simp only [noOpExpr, hesNo, hpNo, holdNo, hnewNo,
        Bool.true_and, Bool.and_true]; exact hAccNo)
      (fun ρ hp hρ => by
        obtain ⟨f1, f2, f3, f4, f5, f6, _⟩ := hPre ρ hp hρ
        exact ⟨f1, exprFitsW_cAcceptE _ L hLFit hL1Fit sE pE newE posE _ f2 f3 f5 f6, f3, f4, f5⟩)
      (fun ρ hp hρ => by
        obtain ⟨_, _, _, _, _, _, hHR2, hGs, hNew, hpEp, hpIdx⟩ := hPre ρ hp hρ
        exact ⟨rfl, rfl, hHR2, gsOK_cAcceptE _ L sE pE newE posE _ hGs hNew hpEp hpIdx, hNew⟩))
    ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun ρ1 yr1 =>
      yr1.1 = (some (envHd ρ1).1.2.2.2.2, (envHd ρ1).1.1.2.1) ∧
      yr1.2 = (envHd ρ1).2)
    (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 _ _ => by rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩; exact ⟨rfl, rfl⟩))
    ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.of_false _ fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨⟨yr1, r1⟩, _ | ⟨⟨tup, r0⟩, _⟩⟩
      have h1 : yr1 = (some tup.2.2.2.2, tup.1.2.1) := hp2.1.2.1
      have h2 : yr1.1 = none := hp2.2
      rw [h1] at h2; cases h2
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
      (fun _ _ _ => by
        dsimp [fsMultiVpTy, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux,
          cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
          cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
          esMk, esG, esAbort, exprFitsW]
        exact ⟨⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial trivial,
          by repeat constructor⟩, by repeat constructor⟩)
      (fun ρ3 hp3 hfit_ => by
        clear hfit_
        rcases ρ3 with _ | ⟨new', _ | ⟨⟨yr1, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨⟨_, hesEq, hsWinEq, hHR2, hGs1, hNewInv⟩, hyr1Eq, hr1Eq⟩, hSome⟩ := hp3
        have hyr1_1 : yr1.1 = some tup.2.2.2.2 := congrArg Prod.fst hyr1Eq
        have hNewEq : new' = tup.2.2.2.2 := Option.some.inj (hSome.symm.trans hyr1_1)
        subst hNewEq
        have hyr1_2 : yr1.2 = tup.1.2.1 := congrArg Prod.snd hyr1Eq
        have hr1Eq' : r1 = r0 := hr1Eq
        have hGsSt := hGs1.setStP tup.2.2.1 tup.2.2.2.2 hNewInv
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
        dsimp [compilePureAuxExpr, exprWk1, Expr.renameM, Expr.v0, Expr.v1, Expr.v2, mapVarAux,
          cGsSetStP, cGsMk, pSet, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
          cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, esMk, esG, esAbort, Expr.eval,
          Env.get, envHd, envTl]
        exact ⟨hyr1_2.symm ▸ (hr1Eq' ▸ hHR2), congrArg (fun x => x.2.2) hesEq, _, rfl, hsWinEq, hGsSt⟩)

private theorem transmitEC_afterSend {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (h1Fit : Fits w 1) (hEpDFit : Fits w (epCap + Δ)) (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
    (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty (sSig))} {envMap2 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (cGsTy mVpT ::
          .prod (esTy mVpT hsT) (.prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins)))) ::
          Γ2)) u →
      Expr (aFig8Ops) Δ2 u}
    {rExpr2 : Expr (aFig8Ops) Δ2 (routerStTy ℓ Pt)} {P2 : Env Δ2 → Prop}
    {cSend : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (cGsTy mVpT ::
        .prod (esTy mVpT hsT) (.prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins)))) ::
        Γ2)
      (.prod (.opt (.prod mVpT ckaHdrCtT)) hsT)}
    (hcSend : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2 cSend
      (fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ ∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) →
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct)
      (B_ss + max 65000 B_fs))
    (hwEnv2 : ∀ ⦃u⦄ v, isWireOnly (envMap2 (u := u) v) = true)
    (hInv2 : ∀ ρ2, P2 ρ2 →
      let ρM2 := evalEnvMap envMap2 ρ2
      let s1 := ρM2.get .zero
      let tup := ρM2.get (.succ .zero)
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s1 ∧
      FsSendMsgOK ℓ Pt tup.2.2.1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2
      (.bind cSend (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
          (.ret (.pair (.some (.snd .v0)) (esMk (cRecordE L Δ .v2 (.fst (.snd .v3)) (.fst .v0) (.pair
                  (.pair (.fst (.snd .v3)) (.pair (pGet (cGsEpoch .v2) (.fst (.snd .v3)))
                      (.add (pGet (cGsIdx .v2) (.fst (.snd .v3))) (.nat 1))))
                  (.pair (.fst (.snd (.snd .v3))) (.snd .v0)))
                (.bool false))
              (.snd .v1)
              (esAbort (.fst .v3)))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl yr.1.1))
      ((B_ss + max 65000 B_fs) + max 0 0) := by
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  refine SubstSrcOK.bind_fs
    (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ ∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) →
        FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
        hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct)
    hcSend ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv2) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv2) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr1, r1⟩, ρ2⟩
        obtain ⟨hGs0, _, _⟩ := hInv2 ρ2 hp1.1.1
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hp1.1.2.1, hGs0.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_add_right _ _) hVpMono,
          fig8DFROutBound_inl_none w n q⟩)
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) rfl _
      (by
        simp only [noOpExpr, esMk, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Bool.and_true, Bool.true_and]
        exact noOpExpr_of_exprOps_false _ (exprOps_false_cRecordE L Δ eop eop eop eop eop))
      (fun ρ2' hp2' _ => by
        rcases ρ2' with _ | ⟨⟨st', hdr, ct⟩, _ | ⟨⟨yr1, r1⟩, ρ2⟩⟩
        obtain ⟨_, hs1OK, _⟩ := hInv2 ρ2 hp2'.1.1
        let tup := (evalEnvMap envMap2 ρ2).get (.succ .zero)
        let s1 := (evalEnvMap envMap2 ρ2).get .zero
        have hIdxFit : Fits w ((if tup.2.1 then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1) :=
          fits_mono (Nat.succ_le_succ (hs1OK.idxP tup.2.1)) hIdx1Fit
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        exact ⟨trivial, exprFitsW_cRecordE _ L Δ _ _ _ _ _ _ trivial trivial trivial
            ⟨⟨trivial, exprFitsW_pGet trivial trivial,
              ⟨exprFitsW_pGet trivial trivial, h1Fit, hIdxFit⟩⟩, trivial, trivial⟩
            trivial hs1OK hEpDFit hU2Fit,
          trivial, trivial⟩)
      (fun ρ2' hp2' _ => by
        rcases ρ2' with _ | ⟨⟨st', ⟨ep0, t?⟩, ct⟩, _ | ⟨⟨yr1, r1⟩, ρ2⟩⟩
        obtain ⟨_, hs1OK, hmOK⟩ := hInv2 ρ2 hp2'.1.1
        obtain ⟨hst'Inv, hhdrLe, hctOK⟩ := hp2'.1.2.2 st' (ep0, t?) ct hp2'.2
        let tup := (evalEnvMap envMap2 ρ2).get (.succ .zero)
        let s1 := (evalEnvMap envMap2 ρ2).get .zero
        have hIdx1 : (if tup.2.1 then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ idxCap + 1 :=
          Nat.succ_le_succ (hs1OK.idxP tup.2.1)
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        refine ⟨hp2'.1.2.1, ?_, fig8DFROutBound_arm0_of_fsSendCtOK (Pt := Pt) t? hℓ
            (lt_of_le_of_lt (hhdrLe.trans hHk.tc_le_ep) hEpLt60) hPt hctOK⟩
        dsimp only [esMk, compilePureAuxExpr, Expr.eval]
        exact gsOK_cRecordE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) L Δ _ _ _ _ _ _ hs1OK hVpMono
          (Nat.le_succ _) hst'Inv ⟨hmOK, hctOK⟩
          (hs1OK.epP tup.2.1) hIdx1 (hIdx1.trans hIdxMa))

/-- `SubstSrcOK` for `transmitEC` (`B_ss + max 65000 B_fs` work, `idxCap → idxCap + 1`,
`used → used + 2`, `Fig8DFROutBound` arm 0). -/
theorem transmitEC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) {hsT : Ty (prngSigAt ℓ Pt)}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (π : Policy) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hQepFit : Fits w qep)
    (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ))
    (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x)
    (hQepCap : qep ≤ epCap) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP argE).eval ρM).2.1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (transmitEC hk L Δ qep π esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl yr.1.1))
      (B_ss + max 65000 B_fs) := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_succ _)) hEp1Fit
  have hU1Fit : Fits w (used + 1) := fits_mono (Nat.succ_le_succ (Nat.le_succ _)) hU2Fit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono
  dsimp only [transmitEC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (max 0 ((B_ss + max 65000 B_fs) + max 0 0)))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
      FsSendMsgOK ℓ Pt tup.1.2.2.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsIdle _ hp1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
      (by exact noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep eop eop eop))
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial)
          hp1.1.2.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1), hGsIdle _ hp1.1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
    · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _
        (by exact noOpExpr_of_exprOps_false _ (exprOps_false_leakDoomE L π eop eop))
        (fun _ _ _ => exprFitsW_leakDoomE _ L π _ _ _ hLFit hPiStarFit hPiTLFit trivial trivial)
        ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, _⟩⟩
            exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp2.1.1.1.2.1),
              hGsIdle _ hp2.1.1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
      · exact transmitEC_afterSend hHk hℓ hPt h1Fit hEpDFit hIdx1Fit hU2Fit hEpLt60 hIdxMa
          (vSendC_substSrcOK hOps hHk h2Fit hTcFit _ (exprWk1 (.snd (.var .zero)))
            _ _ _ _ _ _ _ (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl
            (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
            (fun ρ2 hp2 =>
              (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1)))
            (fun ρ2 hp2 hfit_ => by
              clear hfit_
              rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              have hGs0 := hp2.1.1.1.2.2.1
              have hs1Spec := gsOK_cEpMgmtE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
                Δ qep hQepCap _ _ _ _ hGs0 s1 hp2.1.2
              have hs1Vp : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre
                  (if tup.2.1 then s1.1.2 else s1.1.1) := hs1Spec.1.vpP tup.2.1
              exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
                trivial, trivial, trivial, hp2.1.1.1.2.1, hs1Spec.1, hs1Vp,
                hp2.1.1.1.2.2.2, rfl⟩))
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
          (fun ρ2 hp2 => by
            rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            have hGs0 := hp2.1.1.1.2.2.1
            have hs1Spec := gsOK_cEpMgmtE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
              Δ qep hQepCap _ _ _ _ hGs0 s1 hp2.1.2
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact ⟨hGs0, hs1Spec.1, hp2.1.1.1.2.2.2⟩)

/-- `SubstSrcOK` for `challEC` on any no-challenge config (`cfg.challOKE _ = .bool false`):
`orE (!(cSafeChE Δ s1 p0)) (!(.bool false))` always evaluates to `true`, so `challEC` takes **`0`**
work and never modifies engine or router state! -/
theorem challEC_noChall_substSrcOK {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT)
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)) (π : Policy)
    (hNoChall : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      cfg.challOKE e = .bool false)
    {epCap idxCap maxAccCap used tcPre scPre skPre : ℕ}
    {HR : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    (h2Fit : Fits w 2) (hQepFit : Fits w qep)
    (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ)) (hU1Fit : Fits w (used + 1))
    (hQepCap : qep ≤ epCap) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true) (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (challEC hk L Δ qep cfg π esE argE)
      (fun _ yr =>
        HR yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl yr.1.1))
      0 := by
  have hΔFit : Fits w Δ := fits_mono (by omega) hEpDFit
  dsimp only [challEC]
  simp only [hNoChall]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hp1.1.2.1, hp1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
      (by exact noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep eop eop eop))
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial)
          hp1.1.2.2 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hp1.1.1.2.1, hp1.1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
    · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _
        rfl
        (fun ρ2 hp2 hfit_ => by
          clear hfit_
          rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          have hs1Spec := gsOK_cEpMgmtE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
            Δ qep hQepCap _ _ _ _ hp2.1.1.2.2 s1 hp2.2
          exact exprFitsW_orE
            ⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
              fun x hx => ⟨hΔFit, fits_mono (Nat.add_le_add_right (hs1Spec.1.tL_le x hx) Δ) hEpDFit⟩⟩
            trivial)
        ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, r0⟩, _⟩⟩
            exact ⟨hp2.1.1.1.2.1, hp2.1.1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
      · exact SubstSrcOK.of_false _ fun ρ2 hp2 => by
          have hb : (_ : Bool) = false := hp2.2
          revert hb
          dsimp only [orE, compilePureAuxExpr, Expr.eval]
          split_ifs <;> intro hb <;> simp at hb

private theorem deliverEC_afterCommit {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L maxSkip : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    (hLFit : Fits w L) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {Γ5 : List (Ty (prngSigAt ℓ Pt))} {Δ5 : List (Ty (sSig))} {envMap5 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
          .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
            (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
            (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
          Γ5)) u →
      Expr (aFig8Ops) Δ5 u}
    {rExpr5 : Expr (aFig8Ops) Δ5 (routerStTy ℓ Pt)} {P5 : Env Δ5 → Prop}
    {cCom : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
        Γ5)
      (.prod (.opt (cGsTy mVpT)) (esTy mVpT hsT))}
    (hcCom : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap5 rExpr5 P5 cCom
      (fun _ yr2 =>
        HR2 yr2.1.2.2.1 yr2.2 ∧
        ∃ s_acc, yr2.1.1 = some s_acc ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s_acc)
      0)
    (hwEnv5 : ∀ ⦃u⦄ v, isWireOnly (envMap5 (u := u) v) = true)
    (hInv5 : ∀ ρ5, P5 ρ5 →
      let ρM5 := evalEnvMap envMap5 ρ5
      let dec := ρM5.get .zero
      let r1 := ρM5.get (.succ (.succ (.succ .zero)))
      let tup := ρM5.get (.succ (.succ (.succ (.succ .zero))))
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1 ∧
      dec.2.1 < 2 ^ 60 ∧ dec.2.2.1 < 2 ^ 192 ∧
      FsRecvMsgOK ℓ n Pt dec.2.2.2 ∧ FsSendMsgOK ℓ Pt r1.2.1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap5 rExpr5 P5
      (.bind cCom (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
            (.some (.inr (t := .unit) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                (.ite (cChallContainsE L (esG (.fst .v6)) (cRecPos .v5))
                  .none (.some (.snd (.snd (.snd .v2)))))))))
            (esSetG (.snd .v1) (.ite (.and (.and (.bool cfg.deliverWin)
                  (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                  (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                    (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                      (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                        CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                (cGsSetWin .v0 (.bool true))
                .v0))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (0 + max 0 (400 * ℓ + 12000000)) := by
  refine SubstSrcOK.bind_fs _ hcCom ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv5) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.of_false _ fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨yr2, r2⟩, _⟩
      obtain ⟨_, s_acc, hsEq, _⟩ := hp1.1.2
      rw [envHd_cons] at hsEq
      have hNone : yr2.1 = none := hp1.2
      rw [hsEq] at hNone; cases hNone
  · refine SubstSrcOK.pointwise _ fun ρ2 hp2 _ => ?_
    rcases ρ2 with _ | ⟨s_acc0, _ | ⟨⟨yr2, r2⟩, ρ5⟩⟩
    have hQa := hp2.1.2
    rw [envTl_cons, envHd_cons] at hQa
    obtain ⟨hHR2, s_acc1, hsEq1, hsOK1⟩ := hQa
    have hp2_2 := hp2.2
    rw [envTl_cons, envHd_cons, evalEnvMap_liftEnvFst] at hp2_2
    dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get] at hp2_2
    have hsAccEq : s_acc0 = s_acc1 := Option.some.inj (hp2_2.symm.trans hsEq1)
    subst hsAccEq
    have hp5 : P5 ρ5 := by
      have h0 := hp2.1.1
      rw [envTl_cons, envTl_cons] at h0
      exact h0
    obtain ⟨hGs0, ht60, hi192, hm'OK, hr1Msg⟩ := hInv5 ρ5 hp5
    exact SubstSrcOK.ret_fsPure (ℓ := ℓ) (w := w) (Pt := Pt)
      (Γ := cGsTy mVpT :: .prod (.opt (cGsTy mVpT)) (esTy mVpT hsT) ::
        mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ5)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv5)) rfl
      (P₀ := fun ρM => ρM = Env.cons s_acc0 (Env.cons yr2 (evalEnvMap envMap5 ρ5)))
      (deliverAcceptRet_fs_sessOK (q := q) (epCap := epCap) (idxCap := idxCap) (used := used)
        hw64 hOps cfg.deliverWin hLFit hSkipFit
        (VpPre := FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre)
        (VpPost := FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost)
        (HsOK := fun h => HR2 h r2)
        (esG (.fst .v6)) (.fst (.snd .v6)) .v5
        (.fst (.snd .v2)) (.fst (.snd (.snd .v2))) (.snd (.snd (.snd .v2)))
        .v0 (.snd .v1)
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ hρEq => by
          subst hρEq
          exact ⟨hGs0, hsOK1, hHR2, ht60, hi192, hm'OK, hr1Msg⟩))
      (fun _ hEq _ => by
        subst hEq
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst])
      (fun _ y hEq _ ⟨hGsF, hHRF, hOutF⟩ => by
        subst hEq
        exact ⟨hHRF, hGsF, hOutF⟩)

private theorem deliverEC_afterRecv {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L maxSkip : ℕ}
    (hw64 : 64 ≤ w) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hL1Fit : Fits w (L + 1)) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty (sSig))} {envMap2 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (cRecTy ::
          .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
            (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
            (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
          Γ2)) u →
      Expr (aFig8Ops) Δ2 u}
    {rExpr2 : Expr (aFig8Ops) Δ2 (routerStTy ℓ Pt)} {P2 : Env Δ2 → Prop}
    {cRecv : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
        Γ2)
      (.prod (.opt (.opt mRecvInT)) hsT)}
    (hcRecv : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2 cRecv
      (fun ρ2 yr1 =>
        let t0 := ((evalEnvMap envMap2 ρ2).get (.succ .zero)).2.2.1.1
        HR2 yr1.1.2 yr1.2 ∧
        ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) →
          t' = t0 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (B_sr + B_fr))
    (hwEnv2 : ∀ ⦃u⦄ v, isWireOnly (envMap2 (u := u) v) = true)
    (hInv2 : ∀ ρ2, P2 ρ2 →
      let ρM2 := evalEnvMap envMap2 ρ2
      let r1 := ρM2.get .zero
      let tup := ρM2.get (.succ .zero)
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1 ∧
      r1.1.2.1 ≤ epCap ∧ r1.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2
      (.bind cRecv (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
          (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esMk (.ite (.and (.bool cfg.deliverWin)
                  (cMustBeCorrectE L maxSkip (esG (.fst .v3)) (.fst (.snd .v3)) .v2))
                  (cGsSetWin (esG (.fst .v3)) (.bool true))
                  (esG (.fst .v3)))
                (.snd .v1)
                (esAbort (.fst .v3)))))
            (.bind (commitEC hk L (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
                (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
                (.fst .v0) (cRecPos .v3))
              (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                  (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                      (.ite (cChallContainsE L (esG (.fst .v6)) (cRecPos .v5))
                        .none (.some (.snd (.snd (.snd .v2)))))))))
                  (esSetG (.snd .v1) (.ite (.and (.and (.bool cfg.deliverWin)
                        (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                        (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                          (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                              CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                      (cGsSetWin .v0 (.bool true))
                      .v0)))))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      ((B_sr + B_fr) + max 0 (max 0 (0 + max 0 (400 * ℓ + 12000000)))) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  refine SubstSrcOK.bind_fs _ hcRecv ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv2) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv2) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr1, rOut⟩, ρ2⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hp1.1.2.1, hGsPost _ (hInv2 ρ2 hp1.1.1).1, fig8DFROutBound_inr_inl_none w n q⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) rfl _
        (by
          simp only [noOpExpr, esMk, esG, esAbort, Expr.v1, Expr.v2, Expr.v3,
            Bool.and_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_cMustBeCorrectE L maxSkip eop eop eop),
            noOpExpr_of_exprOps_false _ (exprOps_false_cGsSetWin eop eop)⟩)
        (fun ρ2' hp2' _ => by
          rcases ρ2' with _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩
          have hGs0 := (hInv2 ρ2 hp2'.1.1.1).1
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨trivial, ⟨⟨trivial, exprFitsW_cMustBeCorrectE _ L maxSkip _ _ _ _ hSkipFit hGs0
                trivial trivial trivial⟩,
              ite_of_both (exprFitsW_cGsSetWin _ trivial trivial) trivial⟩,
            trivial, trivial⟩)
        (fun ρ2' hp2' _ => by
          rcases ρ2' with _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩
          have hGs0 := hGsPost _ (hInv2 ρ2 hp2'.1.1.1).1
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          refine ⟨hp2'.1.1.2.1, ?_, fig8DFROutBound_arm1_rejected w n q⟩
          exact gsOK_ite_setWin _ (esG (.fst .v3)) _ hGs0)
    · exact deliverEC_afterCommit hw64 hOps cfg hLFit hSkipFit
        ((commitEC_substSrcOK (Γ := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
            .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
              (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
              (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
              (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ2)
          hHk hL1Fit
          (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) mRecvInT) (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt mRecvInT))
              (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt mRecvInT)) hsT)) envMap2)))
          (exprWk1 (exprWk1 (.snd (.var .zero))))
          _ _ _ _ _ _
          (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) rfl
          rfl rfl rfl rfl rfl rfl
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
            obtain ⟨hGs0, hr1Ep, hr1Idx, _⟩ := hInv2 ρ2 hp3.1.1.1
            have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.2.trans (congrArg some hp3.2)
            obtain ⟨_, _, _, _, _, hst'Inv, _⟩ := hp3.1.1.2.2 st' t' i' m' hSome
            dsimp only
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval, exprWk1_eval]
            exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
              trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
              hp3.1.1.2.1, hGsPost _ hGs0, hst'Inv, hr1Ep, hr1Idx⟩)).conseq
          (fun _ h => h)
          (fun _ yr2 _ ⟨hHR, _, s_acc, hsEq, _, hsOK⟩ => ⟨hHR, s_acc, hsEq, hsOK⟩)
          le_rfl)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)))
        (fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
          obtain ⟨hGs0, _, _, hr1OK⟩ := hInv2 ρ2 hp3.1.1.1
          have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.2.trans (congrArg some hp3.2)
          obtain ⟨_, _, ht60, _, hi192, _, hm'OK⟩ := hp3.1.1.2.2 st' t' i' m' hSome
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨hGs0, ht60, hi192, hm'OK, hr1OK.1⟩)

/-- `SubstSrcOK` for `deliverEC` (`used * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)` work,
**`0 * n` wire slope!**). -/
theorem deliverEC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L maxSkip : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hEpFit : Fits w epCap)
    (hSkipFit : Fits w (maxAccCap + maxSkip + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (deliverEC hk L maxSkip cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono hHk.tc_le_ep hEpFit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  dsimp only [deliverEC]
  refine SubstSrcOK.le_work
    (B := 0 + max 0 ((used * 375000000) + max 0 ((B_sr + B_fr) +
      max 0 (max 0 (0 + max 0 (400 * ℓ + 12000000)))))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
      tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.1.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.1.2.2)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsPost _ hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
  · let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let ctx1 : List (Ty (prngSigAt ℓ Pt)) :=
      .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ
    refine SubstSrcOK.caseOpt_fsPure' (ℓ := ℓ) (w := w) (Pt := Pt) (Γ := ctx1) (a := cRecTy)
      (isWireOnly_liftEnvFst hwEnv)
      (P₀ := fun (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1)) =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
        GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
        ((compilePureAuxExpr MP (Γ := ctx1) (.snd (.snd .v0))).eval ρM).2.2.1.1.length ≤
          fsRecvByteCap ℓ n)
      (Qe₀ := fun _ (y : Option ((Bool × ℕ × ℕ) × (lpubT.denote × Plain ℓ) ×
          (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r)
      ?_ ?_ ?_ ?_
    · exact cInTransitE_fs_sessOK hw64 hℓ hLFit hOps
        (Γ := ctx1)
        (P := fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
          GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
            ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
          ((compilePureAuxExpr MP (Γ := ctx1) (.snd (.snd .v0))).eval ρM).2.2.1.1.length ≤
            fsRecvByteCap ℓ n)
        (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
        (fun _ h => h.1)
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (esG (.fst .v0)) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ h _ => h.2.1))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (otherE (.fst (.snd .v0))) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (.snd (.snd .v0)) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ h _ => h.2.2))
    · intro ρ1 hp1 hρ1
      refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1), ?_⟩
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      rw [evalEnvMap_liftEnvFst]
      exact ⟨hp1.1.2.2.1, hp1.1.2.2.2.1⟩
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1),
            hGsPost _ hp1.1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
    · exact deliverEC_afterRecv hw64 hOps cfg hHk hL1Fit hSkipFit
        (vRecvC_substSrcOK (Γ := cRecTy :: ctx1) hHk h2Fit hTcFit hPt
          (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
          _ _ _ _ _ _ (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl rfl
          (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨r1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            obtain ⟨_, _, hr1OK⟩ := hp2.2 r1 rfl
            obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn⟩ := hp2.1.1.2
            exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
              hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn,
              fun r hr => by injection hr with hEq; subst hEq; exact hr1OK⟩))
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨r1, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          obtain ⟨hr1Ep, hr1Idx, hr1OK⟩ := hp2.2 r1 rfl
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨hp2.1.1.2.2.1, hr1Ep, hr1Idx, hr1OK⟩)

private theorem injTrivCommit_substSrcOK {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {epCap idxCap maxAccCap used tcPost scPost skPost : ℕ}
    {HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {Γc : List (Ty (prngSigAt ℓ Pt))} {Δc : List (Ty (sSig))} {envMapC : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γc)) u →
      Expr (aFig8Ops) Δc u}
    {rExprC : Expr (aFig8Ops) Δc (routerStTy ℓ Pt)} {PC : Env Δc → Prop}
    {cCom : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γc)
      (.prod (.opt (cGsTy mVpT)) (esTy mVpT hsT))}
    (hcCom : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMapC rExprC PC cCom
      (fun _ yr2 =>
        HR2 yr2.1.2.2.1 yr2.2 ∧
        ∃ s_acc, yr2.1.1 = some s_acc ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s_acc)
      0)
    (hwEnvC : ∀ ⦃u⦄ v, isWireOnly (envMapC (u := u) v) = true)
    (hDecC : ∀ ρc, PC ρc →
      let dec := (evalEnvMap envMapC ρc).get .zero
      dec.2.1 < 2 ^ 60 ∧ dec.2.2.1 < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt dec.2.2.2) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMapC rExprC PC
      (.bind cCom (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
            (.some (.inr (t := .unit) (.pair (.fst (.snd .v2))
              (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
            (esSetG (.snd .v1) .v0)))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (0 + max 0 0) := by
  refine SubstSrcOK.bind_fs _ hcCom ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnvC) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.of_false _ fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨yr2, r2⟩, _⟩
      obtain ⟨_, s_acc, hsEq, _⟩ := hp1.1.2
      rw [envHd_cons] at hsEq
      have hNone : yr2.1 = none := hp1.2
      rw [hsEq] at hNone; cases hNone
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnvC)) rfl _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩)
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨s_acc0, _ | ⟨⟨yr2, r2⟩, ρc⟩⟩
        have hQa := hp2.1.2
        rw [envTl_cons, envHd_cons] at hQa
        obtain ⟨hHR2, s_acc1, hsEq1, hsOK1⟩ := hQa
        have hp2_2 := hp2.2
        rw [envTl_cons, envHd_cons, evalEnvMap_liftEnvFst] at hp2_2
        dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get] at hp2_2
        have hsEq : s_acc0 = s_acc1 := Option.some.inj (hp2_2.symm.trans hsEq1)
        subst hsEq
        have hpc : PC ρc := by
          have h0 := hp2.1.1
          rw [envTl_cons, envTl_cons] at h0
          exact h0
        obtain ⟨ht60, hi192, hm'OK⟩ := hDecC ρc hpc
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        dsimp only [esSetG, esMk, esH, esAbort, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
        exact ⟨hHR2, hsOK1, fig8DFROutBound_arm1_of_fsRecvMsgOK
            (msg? := some ((evalEnvMap envMapC ρc).get .zero).2.2.2)
            ht60 hi192
            (fun m hm => Option.some.inj hm ▸ hm'OK)⟩)

private theorem injAfterRecv_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L qep : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    {Γ1 : List (Ty (prngSigAt ℓ Pt))} {Δ1 : List (Ty (sSig))} {envMap1 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
          Γ1)) u →
      Expr (aFig8Ops) Δ1 u}
    {rExpr1 : Expr (aFig8Ops) Δ1 (routerStTy ℓ Pt)} {P1 : Env Δ1 → Prop}
    {cRecv : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ1)
      (.prod (.opt (.opt mRecvInT)) hsT)}
    (hcRecv : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap1 rExpr1 P1 cRecv
      (fun ρ1 yr1 =>
        let t0 := ((evalEnvMap envMap1 ρ1).get .zero).2.2.1.1
        HR2 yr1.1.2 yr1.2 ∧
        ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) →
          t' = t0 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (B_sr + B_fr))
    (hwEnv1 : ∀ ⦃u⦄ v, isWireOnly (envMap1 (u := u) v) = true)
    (trivE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
        .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ1) .bool)
    (hTrivNo : noOpExpr trivE = true) (hTrivFit : ∀ ρM, GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        (ρM.get (.succ (.succ (.succ .zero)))).1.1 →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) trivE) ρM)
    (hGs1 : ∀ ρ1, P1 ρ1 → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((evalEnvMap envMap1 ρ1).get .zero).1.1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap1 rExpr1 P1
      (.bind cRecv (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v1)) (.snd .v0) (.bool true))))
          (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v2) (.snd .v1))))
            (.ite (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
              (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v2))))
              (.ite trivE (.bind (commitEC hk L (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3)) (.fst (.snd .v3))
                    (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3)))
                    (.fst .v0)
                    (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                  (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                      (.some (.inr (.pair (.fst (.snd .v2))
                        (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                      (esSetG (.snd .v1) .v0)))))
                (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v3) (.snd .v2))
                    (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin (esG (.fst .v3)) (.bool true))
                      (esG (.fst .v3)))))))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))) := by
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  refine SubstSrcOK.bind_fs _ hcRecv ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv1) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv1) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ1' hp1' _ => by
        rcases ρ1' with _ | ⟨⟨yr1, rOut⟩, ρ1⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hp1'.1.2.1, hGsPost _ (hGs1 ρ1 hp1'.1.1), fig8DFROutBound_inr_inl_none w n q⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨hp2.1.1.2.1, hGsPost _ (hGs1 ρ1 hp2.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
    · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) _ rfl
        (fun _ _ _ => ⟨hQep1Fit, trivial⟩) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) rfl _ rfl
          (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact ⟨hp3.1.1.1.2.1, hGsPost _ (hGs1 ρ1 hp3.1.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
      · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) _
          hTrivNo
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hTrivFit _ (hGs1 ρ1 hp3.1.1.1.1))
          ?_ ?_
        · exact injTrivCommit_substSrcOK
            ((commitEC_substSrcOK (Γ := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
                .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
                  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
                  (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
                  (RatchetReceiverState (BitVec 256) (BitVec 256))
                  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ1)
              hHk hL1Fit
              (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) mRecvInT)
                (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt mRecvInT))
                  (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt mRecvInT)) hsT)) envMap1)))
              (exprWk1 (exprWk1 (.snd (.var .zero))))
              _ _ _ _ _ _
              (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) rfl
              rfl rfl rfl rfl rfl rfl
              (fun ρ3 hp3 _ => by
                rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩⟩
                have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.1.1.2.trans (congrArg some hp3.1.1.2)
                obtain ⟨_, htEp, _, hiMa, _, hst'Inv, _⟩ := hp3.1.1.1.1.2.2 st' t' i' m' hSome
                dsimp only
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval, exprWk1_eval]
                exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
                  trivial, trivial, exprFitsW_pGet trivial trivial, trivial,
                  ⟨exprFitsW_otherE trivial, trivial, trivial⟩,
                  hp3.1.1.1.1.2.1, hGsPost _ (hGs1 ρ1 hp3.1.1.1.1.1), hst'Inv, htEp, hiMa⟩)).conseq
              (fun _ h => h)
              (fun _ yr2 _ ⟨hHR, _, s_acc, hsEq, _, hsOK⟩ => ⟨hHR, s_acc, hsEq, hsOK⟩)
              le_rfl)
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1)))
            (fun ρ3 hp3 => by
              rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩⟩
              have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.1.1.2.trans (congrArg some hp3.1.1.2)
              obtain ⟨_, _, ht60, _, hi192, _, hm'OK⟩ := hp3.1.1.1.1.2.2 st' t' i' m' hSome
              rw [evalEnvMap_liftEnv1]
              exact ⟨ht60, hi192, hm'OK⟩)
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv1))) rfl _
            (by
              have hFullNo := hInjNo
                (Γ' := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
                  .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
                    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
                    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
                    (RatchetReceiverState (BitVec 256) (BitVec 256))
                    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ1)
                (.fst (.snd (.var .zero))) rfl
              simp only [esSetG, esSetH, esMk, esG, esH, esAbort, noOpExpr,
                Expr.v0, Expr.v2, Expr.v3, hFullNo, Bool.and_true, Bool.true_and]
              exact noOpExpr_of_exprOps_false _ (exprOps_false_cGsSetWin eop eop))
            (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
                ⟨by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact hInjFit _ _ trivial,
                  ite_of_both (exprFitsW_cGsSetWin _ trivial trivial) trivial⟩⟩,
                trivial, trivial, trivial⟩⟩)
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ1⟩⟩⟩
              have hGs0 := hGsPost _ (hGs1 ρ1 hp3.1.1.1.1.1)
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              refine ⟨hp3.1.1.1.1.2.1, ?_, fig8DFROutBound_arm1_rejected w n q⟩
              exact gsOK_ite_setWin _ (esG (.fst .v3)) _ hGs0)

set_option maxHeartbeats 400000 in
/-- `SubstSrcOK` for `injectEC` (`used * 375000000 + (B_sr + B_fr)` work, **`0 * n` wire slope!**). -/
private theorem injectEC_shared_substSrcOK
    {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpRFit : Fits w (epCap + if b1 then 2 else Δ)) (htStarFit : b1 = true → Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (injectECGen b1 hk L Δ qep tStar cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpRFit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  have hIteCond : ∀ {α : Type} (b : Bool) (x y : α), (if b = true then x else y) = cond b x y :=
    fun b _ _ => by cases b <;> rfl
  dsimp only [injectECGen]
  rw [hIteCond]
  cases b1 <;> (
    dsimp only [cond, injectEC, injectECB1]
    refine SubstSrcOK.le_work
      (B := 0 + ((used * 375000000) + max 0 ((B_sr + B_fr) +
        max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))))) (by omega) ?_
    refine SubstSrcOK.bind_fs
      (Qa := fun _ tup =>
        HR0 tup.1.1.2.1 tup.2 ∧
        GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
        tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
        tup.1.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.1.1 < 2 ^ 60 ∧
        RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
          (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.1.2.2)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
        (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
      ?_
    let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let ctx1 : List (Ty (prngSigAt ℓ Pt)) :=
      .prod (esTy mVpT hsT) (.prod .bool (ckaHdrCtTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) :: Γ
    refine SubstSrcOK.ite_fsPure (ℓ := ℓ) (w := w) (Pt := Pt) (Γ := ctx1) (isWireOnly_liftEnvFst hwEnv)
      (P₀ := fun (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1)) =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
        GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP (Γ := ctx1) (.fst .v0)).eval ρM).1 ∧
        ((compilePureAuxExpr MP (Γ := ctx1) (.snd (.snd .v0))).eval ρM).2.2.1.1.length ≤
          fsRecvByteCap ℓ n)
      (Qb₀ := fun _ (_ : Bool) => True)
      ?_ ?_ ?_ ?_
    · exact injectRefuse_fs_sessOK hw64 hℓ hLFit hEpRFit hOps
        (Γ := ctx1)
        (P := fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
          GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
            ((compilePureAuxExpr MP (Γ := ctx1) (.fst .v0)).eval ρM).1 ∧
          ((compilePureAuxExpr MP (Γ := ctx1) (.snd (.snd .v0))).eval ρM).2.2.1.1.length ≤
            fsRecvByteCap ℓ n)
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl
        (fun _ h => h.1) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ h => h.2.1) (fun _ h => h.2.2)
    · intro ρ1 hp1 hρ1
      refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1), ?_⟩
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      rw [evalEnvMap_liftEnvFst]
      exact ⟨hp1.2.2.1, hp1.2.2.2.1⟩
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsPost _ hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
    · exact injAfterRecv_substSrcOK cfg hInjNo hInjFit hHk hL1Fit hQep1Fit
        (vRecvC_substSrcOK (Γ := ctx1) hHk h2Fit hTcFit hPt (liftEnvFst envMap) (.snd (.var .zero))
          _ _ _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl rfl rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
          (fun ρ1 hp1 hfit_ => by
            clear hfit_
            rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
            obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn⟩ := hp1.1.2
            exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
              hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn,
              fun _ h => nomatch h⟩))
        (isWireOnly_liftEnvFst hwEnv)
        _
        (by first | exact noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialE L Δ eop eop)
                  | exact noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialB1E L tStar eop eop))
        (fun _ hGs0 => by first
          | exact exprFitsW_cTrivialE _ L Δ hLFit hEpRFit _ _ _ hGs0 trivial ⟨exprFitsW_otherE trivial, trivial, trivial⟩
          | exact exprFitsW_cTrivialB1E _ L tStar hLFit hEpRFit (htStarFit rfl) _ _ _ hGs0 trivial ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          rw [evalEnvMap_liftEnvFst]
          exact hp1.1.2.2.1)
  
  )

theorem injectEC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1)) (hEpDFit : Fits w (epCap + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (injectEC hk L Δ qep cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr)) :=
  injectEC_shared_substSrcOK (tStar := 0) false hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEpDFit (fun h => nomatch h) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- `SubstSrcOK` for `injectECB1` (`used * 375000000 + (B_sr + B_fr)` work). -/
theorem injectECB1_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L qep tStar : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEp2Fit : Fits w (epCap + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (injectECB1 hk L qep tStar cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr)) :=
  injectEC_shared_substSrcOK (Δ := 0) true hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEp2Fit (fun _ => htStarFit) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- `SubstSrcOK` for `injectECGen b1` (`b1 = true → injectECB1`, `b1 = false → injectEC`). -/
theorem injectECGen_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let cVal := ((compilePureAuxExpr MP argE).eval ρM).2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl cVal) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (injectECGen b1 hk L Δ qep tStar cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr)) := by
  dsimp only [injectECGen]
  cases b1
  · exact injectEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
      (fits_mono (by omega) hEpD2Fit) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre
  · exact injectECB1_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
      (fits_mono (by omega) hEpD2Fit) htStarFit envMap rExpr esE argE hwEnv hrWire hesNo hargNo
      hAux hPre

private theorem dfAfterRecv_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L qep : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty (sSig))} {envMap2 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (cRecTy ::
          .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) ::
          Γ2)) u →
      Expr (aFig8Ops) Δ2 u}
    {rExpr2 : Expr (aFig8Ops) Δ2 (routerStTy ℓ Pt)} {P2 : Env Δ2 → Prop}
    {cRecv : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) ::
        Γ2)
      (.prod (.opt (.opt mRecvInT)) hsT)}
    (hcRecv : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2 cRecv
      (fun ρ2 yr1 =>
        let t0 := ((evalEnvMap envMap2 ρ2).get (.succ .zero)).2.2.2.1.1
        HR2 yr1.1.2 yr1.2 ∧
        ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) →
          t' = t0 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
          FsRecvMsgOK ℓ n Pt m')
      (B_sr + B_fr))
    (hwEnv2 : ∀ ⦃u⦄ v, isWireOnly (envMap2 (u := u) v) = true)
    (trivE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ2) .bool)
    (hTrivNo : noOpExpr trivE = true) (hTrivFit : ∀ ρM, GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1 →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) trivE) ρM)
    (hGs2 : ∀ ρ2, P2 ρ2 → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((evalEnvMap envMap2 ρ2).get (.succ .zero)).1.1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2
      (.bind cRecv (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
          (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v1))))
            (.ite (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
              (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
              (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v4) (.snd .v2))))
              (.ite trivE (.bind (commitEC hk L (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
                    (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
                    (.fst .v0)
                    (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                  (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                      (.some (.inr (.pair (.fst (.snd .v2))
                        (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                      (esSetG (.snd .v1) .v0)))))
                (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v4) (.snd .v2))
                    (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin (esG (.fst .v4)) (.bool true))
                      (esG (.fst .v4)))))))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))) := by
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  refine SubstSrcOK.bind_fs _ hcRecv ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst hwEnv2) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv2) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨yr1, rOut⟩, ρ2⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hp1.1.2.1, hGsPost _ (hGs2 ρ2 hp1.1.1), fig8DFROutBound_inr_inl_none w n q⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ2' hp2' _ => by
          rcases ρ2' with _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨hp2'.1.1.2.1, hGsPost _ (hGs2 ρ2 hp2'.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
    · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) _ rfl
        (fun _ _ _ => exprFitsW_orE ⟨hQep1Fit, trivial⟩ ⟨trivial, trivial⟩) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) rfl _ rfl
          (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact ⟨hp3.1.1.1.2.1, hGsPost _ (hGs2 ρ2 hp3.1.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
      · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) _
          hTrivNo
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hTrivFit _ (hGs2 ρ2 hp3.1.1.1.1))
          ?_ ?_
        · exact injTrivCommit_substSrcOK
            ((commitEC_substSrcOK (Γ := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
                .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ2)
              hHk hL1Fit
              (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) mRecvInT)
                (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.opt mRecvInT))
                  (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (.opt (.opt mRecvInT)) hsT)) envMap2)))
              (exprWk1 (exprWk1 (.snd (.var .zero))))
              _ _ _ _ _ _
              (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) rfl
              rfl rfl rfl rfl rfl rfl
              (fun ρ3 hp3 _ => by
                rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
                have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.1.1.2.trans (congrArg some hp3.1.1.2)
                obtain ⟨_, htEp, _, hiMa, _, hst'Inv, _⟩ := hp3.1.1.1.1.2.2 st' t' i' m' hSome
                dsimp only
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval, exprWk1_eval]
                exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
                  trivial, trivial, exprFitsW_pGet trivial trivial, trivial,
                  ⟨exprFitsW_otherE trivial, trivial, trivial⟩,
                  hp3.1.1.1.1.2.1, hGsPost _ (hGs2 ρ2 hp3.1.1.1.1.1), hst'Inv, htEp, hiMa⟩)).conseq
              (fun _ h => h)
              (fun _ yr2 _ ⟨hHR, _, s_acc, hsEq, _, hsOK⟩ => ⟨hHR, s_acc, hsEq, hsOK⟩)
              le_rfl)
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2)))
            (fun ρ3 hp3 => by
              rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨resIn, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
              have hSome : yr1.1 = some (some (st', t', i', m')) := hp3.1.1.1.2.trans (congrArg some hp3.1.1.2)
              obtain ⟨_, _, ht60, _, hi192, _, hm'OK⟩ := hp3.1.1.1.1.2.2 st' t' i' m' hSome
              rw [evalEnvMap_liftEnv1]
              exact ⟨ht60, hi192, hm'OK⟩)
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv2))) rfl _
            (by
              have hFullNo := hInjNo
                (Γ' := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
                  .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ2)
                (.fst (.snd (.var .zero))) rfl
              simp only [esSetG, esSetH, esMk, esG, esH, esAbort, noOpExpr,
                Expr.v0, Expr.v2, Expr.v4, hFullNo, Bool.and_true, Bool.true_and]
              exact noOpExpr_of_exprOps_false _ (exprOps_false_cGsSetWin eop eop))
            (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
                ⟨by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact hInjFit _ _ trivial,
                  ite_of_both (exprFitsW_cGsSetWin _ trivial trivial) trivial⟩⟩,
                trivial, trivial, trivial⟩⟩)
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨yr1, rOut⟩, ρ2⟩⟩⟩
              have hGs0 := hGsPost _ (hGs2 ρ2 hp3.1.1.1.1.1)
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              refine ⟨hp3.1.1.1.1.2.1, ?_, fig8DFROutBound_arm1_rejected w n q⟩
              exact gsOK_ite_setWin _ (esG (.fst .v4)) _ hGs0)

private theorem dfFromBad1_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1)) (hTcFit : Fits w tcPost)
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty (sSig))} (envMap2 : ∀ ⦃u⦄,
      Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (cRecTy ::
          .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) ::
          Γ2)) u →
      Expr (aFig8Ops) Δ2 u)
    (rExpr2 : Expr (aFig8Ops) Δ2 (routerStTy ℓ Pt)) {P2 : Env Δ2 → Prop}
    (hwEnv2 : ∀ ⦃u⦄ v, isWireOnly (envMap2 (u := u) v) = true)
    (hrWire2 : isWireOnly rExpr2 = true) (hAux2 : ∀ ρ2, P2 ρ2 → (evalEnvMap envMap2 ρ2).get
        (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (cRecTy ::
            .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) ::
            Γ2)) = (idOf .A, idOf .B))
    (trivE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ2) .bool)
    (hTrivNo : noOpExpr trivE = true) (hTrivFit : ∀ ρM, GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1 →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) trivE) ρM)
    (hPre2 : ∀ ρ2, P2 ρ2 →
      let tup := (evalEnvMap envMap2 ρ2).get (.succ .zero)
      HR0 tup.1.2.1 (rExpr2.eval ρ2) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1 ∧
      tup.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.2.2.2.2.1 < 2 ^ 60 ∧ tup.2.2.2.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.2.2.2) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap2 rExpr2 P2
      (.ite (orE (isSomeE (cInTransitE L (esG (.fst .v1)) (otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))))
          (orE (cCompContainsE L (esG (.fst .v1)) (cRecPos .v0))
            (.not (hdrEqE (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))))))
        (.ret (.pair .none (.fst .v1)))
        (.bind (vRecvC hk (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
            (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1)))
            (.snd (.snd (.snd .v1))) .none)
          (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true)))) (.caseOpt .v0
              (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v1))))
              (.ite (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
                (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v4) (.snd .v2))))
                (.ite trivE (.bind (commitEC hk L (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
                      (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
                      (.fst .v0)
                      (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                    (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                        (.some (.inr (.pair (.fst (.snd .v2))
                          (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                        (esSetG (.snd .v1) .v0)))))
                  (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v4) (.snd .v2))
                      (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin (esG (.fst .v4)) (.bool true))
                        (esG (.fst .v4))))))))))))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      ((used * 375000000 + 3250000) + max 0
        ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0))))) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let hdrCt := ckaHdrCtT
  let ctx2 : List (Ty (prngSigAt ℓ Pt)) := cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod hdrCt hdrCt)) :: Γ2
  refine SubstSrcOK.ite_fsPure (ℓ := ℓ) (w := w) (Pt := Pt) (Γ := ctx2) hwEnv2
    (P₀ := fun (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx2)) =>
      ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx2) = (idOf .A, idOf .B) ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP (Γ := ctx2) (esG (.fst .v1))).eval ρM) ∧
      ((compilePureAuxExpr MP (Γ := ctx2) (.snd (.snd (.snd .v1)))).eval ρM).2.2.1.1.length ≤
        fsRecvByteCap ℓ n)
    (Qb₀ := fun _ (_ : Bool) => True)
    ?_ ?_ ?_ ?_
  · exact dfBad1_fs_sessOK hw64 hℓ hLFit hOps
      (Γ := ctx2)
      (P := fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx2) = (idOf .A, idOf .B) ∧
        GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP (Γ := ctx2) (esG (.fst .v1))).eval ρM) ∧
        ((compilePureAuxExpr MP (Γ := ctx2) (.snd (.snd (.snd .v1)))).eval ρM).2.2.1.1.length ≤
          fsRecvByteCap ℓ n)
      (esG (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1))) .v0
      rfl rfl rfl rfl rfl
      (fun _ h => h.1) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ h => h.2.1) (fun _ h => h.2.2)
  · intro ρ2 hp2 _
    exact ⟨hAux2 ρ2 hp2, (hPre2 ρ2 hp2).2.1, (hPre2 ρ2 hp2).2.2.1⟩
  · exact SubstSrcOK.ret_noOp_fs hwEnv2 hrWire2 _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 _ =>
        ⟨hHk.hr12 _ _ (hHk.hr01 _ _ (hPre2 ρ2 hp2.1).1),
          hGsPost _ (hPre2 ρ2 hp2.1).2.1, fig8DFROutBound_inr_inl_none w n q⟩)
  · exact dfAfterRecv_substSrcOK cfg hInjNo hInjFit hHk hL1Fit hQep1Fit
      (vRecvC_substSrcOK (Γ := ctx2) hHk h2Fit hTcFit hPt envMap2 rExpr2
        (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
        (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1)))
        (.snd (.snd (.snd .v1))) .none
        hwEnv2 hrWire2 rfl rfl rfl rfl rfl rfl
        (fun ρ2 hp2 => hAux2 ρ2 hp2.1)
        (fun ρ2 hp2 _ => by
          obtain ⟨hHR0, hGs0, hct'Len, hct'Idx60, hct'Ep60, hLocIn⟩ := hPre2 ρ2 hp2.1
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
            hHR0, hGs0, hGs0.vpP ((evalEnvMap envMap2 ρ2).get (.succ .zero)).2.1,
            hct'Len, hct'Idx60, hct'Ep60, hLocIn, fun _ h => nomatch h⟩))
      hwEnv2 trivE hTrivNo hTrivFit
      (fun ρ2 hp2 => (hPre2 ρ2 hp2.1).2.1)

/-- `SubstSrcOK` for `deliverForgeEC` (`2 * (used * 375000000) + 3250000 + (B_sr + B_fr)` work,
**`0 * n` wire slope!**). -/
private theorem deliverForgeEC_shared_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hLFit : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl c'0Val)
    (fromBad1C : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ)
      (.prod (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) (esTy mVpT hsT)))
    (hFromBad1 : ∀ {P2 : Env _ → Prop}, (∀ ρ2, P2 ρ2 → (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2).get
          (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ)) =
          (idOf .A, idOf .B)) →
      (∀ ρ2, P2 ρ2 →
        let tup := (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2).get (.succ .zero)
        HR0 tup.1.2.1 ((exprWk1 (O := aFig8Ops) (.snd (.var .zero))).eval ρ2) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1 ∧
        tup.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
        tup.2.2.2.2.1 < 2 ^ 60 ∧ tup.2.2.2.1.1 < 2 ^ 60 ∧
        RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
          (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.2.2.2) →
      SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) P2 fromBad1C
        (fun _ yr =>
          HR2 yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
        ((used * 375000000 + 3250000) + max 0 ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))))) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P
      (.bind (.ret (.pair esE argE)) (.ite (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0))))
          (.ret (.pair .none (.fst .v0)))
          (.caseOpt (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))
            (.ret (.pair .none (.fst .v0)))
            fromBad1C)))
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) := by
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsPost : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl le_rfl hVpMono
  refine SubstSrcOK.le_work
    (B := 0 + max 0 ((used * 375000000) + max 0 ((used * 375000000 + 3250000) + max 0
        ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0))))))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1 ∧
      tup.1.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.1.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.1.2.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.2.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl tup.1.2.2.2)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _ rfl
    (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsPost _ hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
  · let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let hdrCt := ckaHdrCtT
    let ctx1 : List (Ty (prngSigAt ℓ Pt)) := .prod (esTy mVpT hsT) (.prod .bool (.prod hdrCt hdrCt)) :: Γ
    refine SubstSrcOK.caseOpt_fsPure' (ℓ := ℓ) (w := w) (Pt := Pt) (Γ := ctx1) (a := cRecTy)
      (isWireOnly_liftEnvFst hwEnv)
      (P₀ := fun (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1)) =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
        GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
        ((compilePureAuxExpr MP (Γ := ctx1) (.fst (.snd (.snd .v0)))).eval ρM).2.2.1.1.length ≤
          fsRecvByteCap ℓ n)
      (Qe₀ := fun _ (y : Option ((Bool × ℕ × ℕ) × (lpubT.denote × Plain ℓ) ×
          (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r)
      ?_ ?_ ?_ ?_
    · exact cInTransitE_fs_sessOK hw64 hℓ hLFit hOps
        (Γ := ctx1)
        (P := fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) ctx1) = (idOf .A, idOf .B) ∧
          GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
            ((compilePureAuxExpr MP (Γ := ctx1) (esG (.fst .v0))).eval ρM) ∧
          ((compilePureAuxExpr MP (Γ := ctx1) (.fst (.snd (.snd .v0)))).eval ρM).2.2.1.1.length ≤
            fsRecvByteCap ℓ n)
        (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
        (fun _ h => h.1)
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (esG (.fst .v0)) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ h _ => h.2.1))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (otherE (.fst (.snd .v0))) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP
          (.fst (.snd (.snd .v0))) (exprOps_false_of_noOpExpr _ rfl)
          (fun _ _ _ => trivial) (fun _ h _ => h.2.2))
    · intro ρ1 hp1 hρ1
      refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1), ?_⟩
      rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
      rw [evalEnvMap_liftEnvFst]
      exact ⟨hp1.1.2.2.1, hp1.1.2.2.2.1⟩
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1),
            hGsPost _ hp1.1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
    · exact hFromBad1
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨r1, _ | ⟨⟨tup, r0⟩, _⟩⟩
          obtain ⟨hHR0, hGs0, _, hct'Len, hct'Idx60, hct'Ep60, hLocIn⟩ := hp2.1.1.2
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          dsimp only [envHd, envTl, Env.get, Expr.eval] at hHR0 hGs0 hct'Len hct'Idx60 hct'Ep60 hLocIn ⊢
          exact ⟨hHR0, hGs0, hct'Len, hct'Idx60, hct'Ep60, hLocIn⟩)

theorem deliverForgeEC_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1)) (hEpDFit : Fits w (epCap + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl c'0Val) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (deliverForgeEC hk L Δ qep cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpDFit
  dsimp only [deliverForgeEC]
  exact deliverForgeEC_shared_substSrcOK hw64 hℓ hOps hHk hLFit envMap rExpr esE argE
    hwEnv hrWire hesNo hargNo hAux hPre _ fun hAux2 hPre2 =>
    dfFromBad1_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hTcFit
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl hAux2 _
      (noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialE L Δ eop eop))
      (fun _ hGs0 => exprFitsW_cTrivialE _ L Δ hLFit hEpDFit _ _ _ hGs0 trivial
        ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
      hPre2

/-- `SubstSrcOK` for `deliverForgeECB1` (`2 * (used * 375000000) + 3250000 + (B_sr + B_fr)` work). -/
theorem deliverForgeECB1_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L qep tStar : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEp2Fit : Fits w (epCap + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl c'0Val) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (deliverForgeECB1 hk L qep tStar cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEp2Fit
  dsimp only [deliverForgeECB1]
  exact deliverForgeEC_shared_substSrcOK hw64 hℓ hOps hHk hLFit envMap rExpr esE argE
    hwEnv hrWire hesNo hargNo hAux hPre _ fun hAux2 hPre2 =>
    dfFromBad1_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hTcFit
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl hAux2 _
      (noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialB1E L tStar eop eop))
      (fun _ hGs0 => exprFitsW_cTrivialB1E _ L tStar hLFit hEp2Fit htStarFit _ _ _ hGs0 trivial
        ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
      hPre2

/-- `SubstSrcOK` for `deliverForgeECGen b1` (`b1 = true → deliverForgeECB1`, `b1 = false → deliverForgeEC`). -/
theorem deliverForgeECGen_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep tStar : ℕ}
    (b1 : Bool) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM)
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      let c0Val := ((compilePureAuxExpr MP argE).eval ρM).2.1
      let c'0Val := ((compilePureAuxExpr MP argE).eval ρM).2.2
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP argE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1 ∧
      c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧
      RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
        (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl c'0Val) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
      (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) := by
  dsimp only [deliverForgeECGen]
  cases b1
  · exact deliverForgeEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
      (fits_mono (by omega) hEpD2Fit) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre
  · exact deliverForgeECB1_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
      (fits_mono (by omega) hEpD2Fit) htStarFit envMap rExpr esE argE hwEnv hrWire hesNo hargNo
      hAux hPre

/-- `SubstSrcOK` for `corrECShiftedPaper` (`B_rv` work, `used → used + 1`, `Fig8DFROutBound` arm 2). -/
theorem corrECShiftedPaper_substSrcOK {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 L l : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (π : Policy) {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
    {B_ss B_fs B_sr B_fr B_rv : ℕ} (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
    (hLFit : Fits w L) (hlFit : Fits w l) (hEp1Fit : Fits w (epCap + 1)) (hU1Fit : Fits w (used + 1))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x) (hlCap : l - 1 ≤ epCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δctx u)
    (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy mVpT hsT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (sEnc) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (sEnc) (compilePureAuxExpr MP pE) ρM ∧
      HR0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (corrECShiftedPaper hk L l π esE pE)
      (fun _ yr =>
        HR2 yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)))
      B_rv := by
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy mVpT)).denote),
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) hVpMono
  dsimp only [corrECShiftedPaper]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (B_rv + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpT) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hpNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
    (by
      simp only [orE, esAbort, cGsWin, noOpExpr, Expr.v0, Bool.and_true, Bool.true_and]
      exact noOpExpr_of_exprOps_false _
        (exprOps_false_cCorrAllowedPaperE L (s := esG (.fst .v0)) (p := .snd .v0)
          (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
    (fun _ _ _ => exprFitsW_orE trivial
      (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE _ L hLFit _ _ _ trivial trivial)))
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1), hGsIdle _ hp1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
  · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
      (by
        simp only [orE, noOpExpr, Bool.and_true, Bool.and_eq_true]
        exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_leakDoomE L π eop
              (exprOps_false_cAfterCorrShiftedE L l eop eop)),
          noOpExpr_of_exprOps_false _
            (exprOps_false_corrDoomE π eop eop)⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact exprFitsW_orE
          (exprFitsW_leakDoomE _ L π _ _ _ hLFit hPiStarFit hPiTLFit trivial
            (exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _ hp1.1.2.2 trivial trivial))
          (exprFitsW_corrDoomE _ π _ _ _ hPiStarFit hPiTLFit trivial trivial))
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1),
            hGsIdle _ hp1.1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
    · refine SubstSrcOK.bind_fs
        (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr1.1.1)))
        (hHk.reveal_ok _ (.snd (.var .zero)) _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl
          rfl rfl rfl rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1))
          (fun ρ1 hp1 hfit_ => by
            clear hfit_
            rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
            have hGs0 := hp1.1.1.2.2
            exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, hp1.1.1.2.1, hGs0, hGs0.vpP tup.2⟩))
        ?_
      refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, _⟩⟩
            exact ⟨hp2.1.2.1, hGsIdle _ hp2.1.1.1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) rfl _
          (by
            simp only [esMk, esAbort, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Bool.and_true, Bool.true_and]
            exact noOpExpr_of_exprOps_false _
              (exprOps_false_cAfterCorrShiftedE L l (s := esG (.fst .v2)) (p := .snd .v2)
                (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
          (fun ρ3 hp3 hfit_ => by
            clear hfit_
            rcases ρ3 with _ | ⟨stOut, _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
            exact ⟨trivial, exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _
                hp3.1.1.1.1.2.2 trivial trivial,
              trivial, trivial⟩)
          (fun ρ3 hp3 hfit_ => by
            clear hfit_
            rcases ρ3 with _ | ⟨stOut, _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            have hGs0 := hp3.1.1.1.1.2.2
            have hOut : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some stOut))) := by
              have h0 := hp3.1.2.2
              simp only [envHd_cons, envTl_cons] at h0
              have hEq : yr1.1 = some stOut := hp3.2
              rw [hEq] at h0; exact h0
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
            refine ⟨hp3.1.2.1, ?_, hOut⟩
            dsimp only [esMk, compilePureAuxExpr, Expr.eval]
            exact (gsOK_cAfterCorrShiftedE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
              L l hlCap _ _ _ hGs0).mono le_rfl le_rfl le_rfl le_rfl hVpMono)

end EngineSubroutines

/-! ## §5. `deliverEC` Operator-Cap Instantiation & Named Regime A / Regime B Witnesses -/

section DeliverECOpCertsAndWitnesses

open _root_.MainSecurity (RAMMacros)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (fsMultiOpCerts_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-- Parametric instantiation of `fsMultiOpCerts_opCap` at the exact `deliverEC` / `injectECGen` /
`deliverForgeECGen` cap tuple `(fsSendByteCap ℓ, fsSendByteCap ℓ, fsRecvByteCap ℓ n, 2 ^ 24,
fsRecvByteCap ℓ n + 2 ^ 24, 2 * fsSendByteCap ℓ + 16, fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)` with
**zero `ramWireMax` dependence**. -/
theorem fsMultiOpCerts_deliverEC {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (idOf : Party → IdentityKey) (B0 : ℕ) (hB0 : Fits w (B0 + maxForwardJumps))
    (hHead : 16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) < 2 ^ w) :
    FsMultiOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)).W
      idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
      (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
  have hbc := sessOpByteCap_eq ℓ
  have hB : Fits w B0 := fits_mono (Nat.le_add_right B0 maxForwardJumps) hB0
  have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine fsMultiOpCerts_opCap hw0 hw64 hw192 (fsAnsCap ℓ q n) hPt hfin idOf
    B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) hB0 hB ?_ ?_ ?_ ?_
  · dsimp only [FitsBytesHead, Fits]
    refine (Nat.mul_le_mul_left (16 * w) ?_).trans_lt hHead
    dsimp only [fsSendByteCap, fsRecvByteCap]
    rw [hbc, h18, h22, h24]; omega
  · dsimp only [FitsBytesHead, Fits]
    exact (Nat.mul_le_mul_left (16 * w) (by rw [h24]; omega)).trans_lt hHead
  · dsimp only [FitsBytesHead, Fits]
    exact (Nat.mul_le_mul_left (16 * w) (by omega)).trans_lt hHead
  · dsimp only [FitsBytesHead, Fits]
    exact (Nat.mul_le_mul_left (16 * w) (by rw [h23, h24]; omega)).trans_lt hHead

end DeliverECOpCertsAndWitnesses

end Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK
