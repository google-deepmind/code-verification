/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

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

public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure  -- proof-setup: allow-public-import sibling shard of RedFSAuthDlIj; shared definitions appear in shard theorem signatures

/-!
# `#47 redFSAuth` Monadic `SubstSrcOK` Part A (`Session/RedFSAuthDlIjMonadicA`, C7C)

**Not trusted.** §3b Part A (`lookupMultiBucketFC`, `startRecv`, `vRecvStep1C`, `GenericCPA`, `GenericCGs`) for `#47 redFSAuth` (Shard 3/5 of `RedFSAuthDlIj`, ≤3000 lines, 0 raises).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE leN ltOptE maxAccGet maxAccSet maxN pGet pSet posTy senderOfE validGuessE)
open CryptoGames.SM.Construction (healEpoch)
open CryptoGames.SM.Engine (cGsEpoch cGsLeaks cGsMaxAcc cGsSetStP cGsSt cGsTL cGsTrans cGsTy cGsWin
  cRecTy esMk esSetG esSetH esTy optNatLit vRecvStep1C vpId vpMk vpRoot vpTcur vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif B BV256 Comp Env Expr IdKey Iface Ops PtT Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSig fsRecvStT fsaeadHeaderIface lctT)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicA

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthStartRecvC
  fsTransFindBucketE hooksFSMultiBucketAuthC lookupMultiBucketFC mbHsBook mbHsCache mbHsGetBookAt
  mbHsLfWin mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin mbHsTableTbl postLeakBucketE
  regSessMultiBucketE validGuessBucketParAuthE)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsaeadMultiAtomicIface liftEnv1 liftEnvFst routerQueryMacro
  routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxN exprFitsW_ltOptE
  exprFitsW_validGuessE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_caseOpt liftReE_fst liftReE_inl
  liftReE_inr liftReE_pair liftReE_snd liftReE_some liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd fits_mono)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst
  isWireOnly_renameM liftQFree_of_noOpExpr noOpExpr noOpExpr_compilePureAuxExpr
  noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.query_router_noOp
  SubstSrcOK.sample_bv256_fsMulti fsMultiCodEq fsMultiDomEq)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstSrcOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (EnvOfHenv SubstSrcOK.caseOpt_noOp
  SubstSrcOK.caseOpt_src SubstSrcOK.ite_noOp SubstSrcOK.of_pre_le SubstSrcOK.ret_noOp
  SubstSrcOK.ret_src SubstSrcOK.withValFitsW isWireOnly_wk_var0_snd)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure (FsAuthStepBudget FsHsTy FsVpTy
  MbHsInv MbHsInv.mono SrcOO VpInv VpInv.mono ckaReceiveOp_ok env_var0 env_var1 fsBnd
  fsInitRecvOp_ok fsPureAux_of_noOps fsTransFindBucketE_ok mkFsBundle on_mkFsBundle
  on_mkFsBundle_expr prngUpOp_ok regSessMultiBucketE_ok startRecv_honest_ok)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsGsRaw FsHsRaw FsOO FsSig
  FsSiteD FsVpRaw fsMapSamp pbaTableLookupE_ok sBind sCaseOpt sIte sRet sRetSrc)
attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ### §3b. Monadic `SubstSrcOK` Certificates (`lookupMultiBucketFC`, `startRecv`, `vRecvStep1C`,
`fsRecv`, `vRecvC`, `commitEC`) -/

section MonadicCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

abbrev SrcSigM (ℓ : ℕ) (Pt : Type) : Sig := FsSig ℓ Pt
abbrev SrcOOM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) := FsOO ℓ Pt C Dh encPt encT idOf lam B0

theorem isWireOnly_exprWk1 {S : Sig} {O : Ops S} {a t : Ty S} {Δ : List (Ty S)}
    {rExpr : Expr O Δ t} (hr : isWireOnly rExpr = true) :
    isWireOnly (exprWk1 (a := a) rExpr) = true :=
  (isWireOnly_renameM _ rExpr).trans hr

theorem env_cons_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x :=
  (env_get_zero _).trans (envHd_cons _ _)

theorem env_cons_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v :=
  (env_get_succ _ _).trans (congrArg (Env.get · v) (envTl_cons _ _))

attribute [local simp] env_cons_get_zero env_cons_get_succ

theorem exprFitsW_senderOfE' {S : Sig} {O : Ops S}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    (h2 : Fits w 2) {e : Expr O Γ .nat} {ρ : Env Γ} (he : exprFitsW w enc e ρ) :
    exprFitsW w enc (senderOfE e) ρ :=
  ⟨⟨h2, he⟩, fits_mono (by omega) h2⟩

omit [BitCodec Pt] in
theorem compilePureAuxExpr_mkFsBundle_eq {qep' qR B0 : ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface (SrcSigM ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (SrcSigM ℓ Pt))} {t : Ty (SrcSigM ℓ Pt)}
    (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ t) :
    compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 (I₁ := I₁) (I₂ := I₂) sampM queryM) e =
      compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (idOf := idOf) (lam := lam) qep' qR B0) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    dsimp only [compilePureAuxExpr]
    rw [ih]
    rfl
  | mulK n a ih | divK n a ih | modK n a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    dsimp only [compilePureAuxExpr]; rw [ih]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL n a b iha ihb | findB n a b iha ihb | anyB n a b iha ihb | mapB n a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    dsimp only [compilePureAuxExpr]; rw [iha, ihb]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB n a b c iha ihb ihc | tset a b c iha ihb ihc =>
    dsimp only [compilePureAuxExpr]; rw [iha, ihb, ihc]

theorem sessOK_noOp_const {qep' qR B0 : ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface (SrcSigM ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (SrcSigM ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {P : Env Δ → Prop} {Q : (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) e)
        (evalEnvMap envMap ρ))
    (hePost : ∀ ρ, P ρ →
      Q ((compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) e).eval
        (evalEnvMap envMap ρ))) :
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e))
      (fun _ v => Q v) 0 := by
  let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
  have hCompEq := compilePureAuxExpr_mkFsBundle_eq (qep' := qep') (qR := qR) sampM queryM e
  exact SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr M₀ e heNo))
    (fun _ ⟨ρ, hp, hEq⟩ hρ₀ => by rw [hCompEq, hEq]; exact heFit ρ hp (hEq ▸ hρ₀))
    (fun _ ⟨ρ, hp, hEq⟩ _ => by rw [hCompEq, hEq]; exact hePost ρ hp)
    (fun ρ₀ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr M₀ e heNo) ρ₀))

/-- `SubstSrcOK` for `lookupMultiBucketFC (q + 1) hE tE ikE`: charges `Bik + ((q + 1) * qb.qPtEq + Bbv)`
and steps `MbHsInv q qep' uTbl uSess uBk` → `MbHsInv q qep' (uTbl + 1) uSess uBk` with `0` router
queries (`y.2 = rExpr.eval ρ`). -/
theorem lookupMultiBucketFC_ok {n q qep' qR B0 sIdx uTbl uSess uBk Bik Bbv : ℕ}
    {stage la : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (huTbl : uTbl ≤ q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true)
    (hhFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE)
        (evalEnvMap envMap ρ))
    (htFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) tE)
        (evalEnvMap envMap ρ))
    (hhInv : ∀ ρ, P ρ →
      MbHsInv (w := w) q qep' uTbl uSess uBk
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE).eval
          (evalEnvMap envMap ρ)))
    (hik : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
        {I₁ : Iface (SrcSigM ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      SessOK w (aEnc ℓ Pt) Ans Wd
        (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
        (fun _ _ => True) Bik) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P
      (lookupMultiBucketFC (q + 1) hE tE ikE)
      (fun ρ (y : (BitVec 256 × (FsHsTy ℓ Pt).denote) × (routerStTy ℓ Pt).denote) =>
        MbHsInv (w := w) q qep' (uTbl + 1) uSess uBk y.1.2 ∧ y.2 = rExpr.eval ρ)
      (Bik + ((q + 1) * qb.qPtEq + Bbv)) := by
  intro M mapSamp qImpl
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  have hRet0Pre : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P
      (.ret (.pair hE (.pair tE ikE)))
      (fun ρ (v : ((FsHsTy ℓ Pt).denote × (ℕ × Pt)) × (routerStTy ℓ Pt).denote) =>
        MbHsInv (w := w) q qep' uTbl uSess uBk v.1.1 ∧ v.2 = rExpr.eval ρ) Bik := by
    refine SubstSrcOK.ret_src henv hr
      (P₀ := fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (Q₀ := fun _ (tup : (FsHsTy ℓ Pt).denote × (ℕ × Pt)) =>
        MbHsInv (w := w) q qep' uTbl uSess uBk tup.1)
      (on_mkFsBundle (.pair hE (.pair tE ikE)) fun sampM queryM => by
        have hhS := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (qep' := qep') (qR := qR) sampM queryM hE hhNo hhFit hhInv
        have htS := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
          (qep' := qep') (qR := qR) (Q := fun _ => True) sampM queryM tE htNo htFit
          (fun _ _ => trivial)
        exact (liftReE_pair hhS (liftReE_pair htS (hik sampM queryM))).conseq
          (fun _ h => h) (fun _ _ _ h => h.1) (by omega))
      (fun ρ hp => ⟨ρ, hp, rfl⟩)
      (fun _ _ _ h => ⟨h, rfl⟩)
  have hRet0 := SubstSrcOK.withValFitsW hRet0Pre
  dsimp only [lookupMultiBucketFC]
  refine SubstSrcOK.bind _ hRet0 ?_
  refine (SubstSrcOK.caseOpt_src (Be := (q + 1) * qb.qPtEq) (Bn := Bbv) (Bs := 0)
    (isWireOnly_liftEnvFst henv)
    (P₀ := fun _ => True) (Qe₀ := fun _ _ => True) (Qe := fun _ _ => True)
    (on_mkFsBundle _ fun sampM queryM => by
      let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
      exact pbaTableLookupE_ok hL qb
        (.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
        (fsPureAux_of_noOps M₀ _ ⟨trivial, trivial⟩
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (fsPureAux_of_noOps M₀ _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · -- `none`: sample `.k`, then prepend `(ik0, kNew)` to `tb0`:
    let tupTy : Ty (SrcSigM ℓ Pt) :=
      .prod (FsHsRaw ℓ Pt)
        (.prod .nat (.base .i))
    have hSamp : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupTy :: Γ)
        (Δ := .prod (mapTy M.fSort tupTy) (routerStTy ℓ Pt) :: Δ)
        (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ1 =>
          (P (envTl ρ1) ∧
            (MbHsInv (w := w) q qep' uTbl uSess uBk (envHd ρ1).1.1 ∧
              (envHd ρ1).2 = rExpr.eval (envTl ρ1)) ∧
            ValFitsW w (aEnc ℓ Pt) _ (envHd ρ1)) ∧ True)
        (.sample CKASamp.k .unit)
        (fun ρ1 (kr : BitVec 256 × (routerStTy ℓ Pt).denote) =>
          ValFitsW w (aEnc ℓ Pt) BV256 kr.1 ∧ kr.2 = (envHd ρ1).2) Bbv :=
      SubstSrcOK.sample_bv256_fsMulti stage la sIdx qep' qR B0 (Γ := tupTy :: Γ)
        (Δ := .prod (mapTy M.fSort tupTy) (routerStTy ℓ Pt) :: Δ)
        (liftEnvFst envMap) (.snd (.var .zero)) rfl
        (fun _ _ => trivial)
        CKASamp.k (Or.inr (Or.inr (Or.inr rfl)))
        (fun _ _ _ => ⟨hBv, fun y _ => valFitsW_bv256 hb.hw64 y⟩)
        (fun ρ1 kr => ValFitsW w (aEnc ℓ Pt) BV256 kr.1 ∧ kr.2 = (envHd ρ1).2)
        (fun ρ1 y _ _ => by
          rcases ρ1 with _ | ⟨_, _⟩
          exact ⟨valFitsW_bv256 hb.hw64 y, rfl⟩)
        rfl
    refine (SubstSrcOK.bind _ hSamp ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bbv).le
    exact SubstSrcOK.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst henv)) rfl rfl
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨⟨kNew, r2⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r1⟩, ρ⟩⟩
        have hh0 : MbHsInv (w := w) q qep' uTbl uSess uBk h0 := hp2.1.1.2.1.1
        have hlen : (h0.2.1 t0).length ≤ uTbl + 1 := hh0.tbl_len t0
        have hlenFit : Fits w (((ik0, kNew) :: h0.2.1 t0).length) :=
          fits_mono
            ((Nat.succ_le_succ (hlen.trans (Nat.add_le_add_right huTbl 1))).trans
              (Nat.le_succ (q + 2)))
            hb.fitL1
        exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial,
          ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hlenFit⟩⟩,
          ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩)
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨⟨kNew, r2⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r1⟩, ρ⟩⟩
        obtain ⟨⟨_, ⟨hh0, hr1⟩, hvf1⟩, _⟩ := hp2.1
        obtain ⟨hkFits, hr2⟩ := hp2.2
        have hikFits : ValFitsW w (aEnc ℓ Pt) PtT ik0 := hvf1.1.2.2
        have hlen : (h0.2.1 t0).length ≤ uTbl + 1 := hh0.tbl_len t0
        have hconsFits : ValFitsW w (aEnc ℓ Pt) (.list (.prod PtT BV256))
            ((ik0, kNew) :: h0.2.1 t0) :=
          ⟨fits_mono
            ((Nat.succ_le_succ (hlen.trans (Nat.add_le_add_right huTbl 1))).trans
              (Nat.le_succ (q + 2)))
            hb.fitL1,
           fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hikFits, hkFits⟩
            · exact (hh0.fits.2.1 t0 hvf1.1.2.1).2 x hx'⟩
        refine ⟨?_, hr2.trans hr1⟩
        exact
          { fits := ⟨hh0.fits.1,
              ⟨fun e heFit => by
                change ValFitsW w (aEnc ℓ Pt) (.list (.prod PtT BV256))
                  (if e = t0 then (ik0, kNew) :: h0.2.1 t0 else h0.2.1 e)
                by_cases het : e = t0
                · simp only [het, ↓reduceIte]; exact hconsFits
                · simp only [het, ↓reduceIte]; exact hh0.fits.2.1 e heFit,
               hh0.fits.2.2⟩⟩
            cache_ok := hh0.cache_ok
            tbl_len := fun e => by
              change (if e = t0 then (ik0, kNew) :: h0.2.1 t0 else h0.2.1 e).length ≤ uTbl + 1 + 1
              by_cases het : e = t0
              · simp only [het, ↓reduceIte]; exact Nat.succ_le_succ hlen
              · simp only [het, ↓reduceIte]; exact (hh0.tbl_len e).trans (Nat.le_succ _)
            sess_len := hh0.sess_len
            book_ok := hh0.book_ok })
  · -- `some kFound`: `return (kFound, h0)`
    exact SubstSrcOK.ret_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))
      (isWireOnly_exprWk1 rfl) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨kFound, _ | ⟨⟨⟨h0, t0, ik0⟩, r1⟩, ρ⟩⟩
        exact ⟨hp2.1.2.1.1.mono (Nat.le_succ uTbl) le_rfl le_rfl, hp2.1.2.1.2⟩)

theorem isWireOnly_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      isWireOnly e = true → isWireOnly (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ | _, _, .bool _, _ => rfl
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .not a, h => isWireOnly_compilePureAuxExpr M a h
  | _, _, .pair a b, h | _, _, .and a b, h | _, _, .letE a b, h => by
      dsimp only [compilePureAuxExpr, isWireOnly] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      exact ⟨isWireOnly_compilePureAuxExpr M a h.1, isWireOnly_compilePureAuxExpr M b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h => by
      dsimp only [compilePureAuxExpr, isWireOnly] at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
      exact ⟨⟨isWireOnly_compilePureAuxExpr M a h.1.1,
        isWireOnly_compilePureAuxExpr M b h.1.2⟩,
        isWireOnly_compilePureAuxExpr M c h.2⟩
  | _, _, .nat _, h | _, _, .nil, h | _, _, .op _ _, h | _, _, .mulK _ _, h
  | _, _, .divK _ _, h | _, _, .modK _ _, h | _, _, .len _, h | _, _, .tconst _, h
  | _, _, .add _ _, h | _, _, .sub _ _, h | _, _, .lt _ _, h | _, _, .eqN _ _, h
  | _, _, .cons _ _, h | _, _, .take _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .tget _ _, h | _, _, .foldrB _ _ _ _, h | _, _, .tset _ _ _, h => nomatch h

omit [SampleableType Pt] in
theorem exprFitsW_compile_wire {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (he : isWireOnly e = true)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ :=
  exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (isWireOnly_compilePureAuxExpr M e he) ρ

theorem query_router_fsBnd
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv QPre QPost qB)
    (g : FSHdrTag) (u : ℕ)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃v⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) v →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ v)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (e : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      ((CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).dom g))
    {P : Env Δ → Prop} {Q : Env Δ → _ → Prop}
    (henv : ∀ ⦃v⦄ (x : Var _ v), isWireOnly (envMap x) = true)
    (heW : isWireOnly e = true)
    (hr : isWireOnly rExpr = true)
    (hPre : ∀ ρ, P ρ →
      QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
            (idOf := idOf) (lam := lam) qep' qR B0) e).eval (evalEnvMap envMap ρ))) ∧
      RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ →
      QPost g u
        (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
          ((compilePureAuxExpr
            (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
              (idOf := idOf) (lam := lam) qep' qR B0) e).eval (evalEnvMap envMap ρ)))
        (cast (congrArg Ty.denote (fsMultiCodEq ℓ Pt g)) y.1) →
      RInv (u + 1) y.2 → Q ρ y) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) qep' qR B0)
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ) envMap rExpr P (.query g e) Q (qB g) := by
  have heC := isWireOnly_compilePureAuxExpr
    (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) qep' qR B0) e heW
  exact SubstSrcOK.query_router_noOp hc g u (Γ := Γ) envMap rExpr e
    (fun _ x => noOpExpr_of_isWireOnly _ (henv x))
    (noOpExpr_of_isWireOnly _ heW)
    (noOpExpr_of_isWireOnly _ hr)
    (fun ρ _ =>
      ⟨fun _ x => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henv x) ρ,
       exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ heC (evalEnvMap envMap ρ),
       exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hr ρ⟩)
    hPre hPost

theorem noOpExpr_validGuessE_tL {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (Δ : ℕ) (tL : Option ℕ) (tE : Expr O Γ .nat) (ht : noOpExpr tE = true) :
    noOpExpr (validGuessE Δ (optNatLit tL) tE) = true := by
  cases tL <;> simp [validGuessE, healedByE, optNatLit, leN, Expr.v0, Expr.v1, noOpExpr, ht]

theorem exprFitsW_validGuessE_tL {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (SrcSigM ℓ Pt))} (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ht : isWireOnly tE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (validGuessE 3 (optNatLit tL) tE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have htFit := exprFitsW_compile_wire (w := w) M tE ht ρ
  have h3 : Fits w 3 := fits_mono (by omega) hb.fitL1
  cases htL : tL with
  | none => exact exprFitsW_validGuessE trivial htFit (fun _ h => nomatch h)
  | some x =>
    have hx6 := hb.fitTL x htL
    have hx : Fits w x := fits_mono (by omega) hx6
    have hx3 : Fits w (x + 3) := fits_mono (by omega) hx6
    exact exprFitsW_validGuessE hx htFit (fun y hy => by
      change some x = some y at hy; cases hy; exact ⟨h3, hx3⟩)

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_postLeakBucketE {qep' qR B0 : ℕ} (tL : Option ℕ)
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsGsRaw ℓ Pt))
    (hctx : isWireOnly ctxE = true) :
    have _ := (qep', qR)
    noOpExpr (postLeakBucketE tL ctxE) = true := by
  have hc := noOpExpr_of_isWireOnly ctxE hctx
  cases tL <;> simp [postLeakBucketE, cGsTL, ltOptE, optNatLit, Expr.v0, Expr.v1, noOpExpr, hc]

theorem exprFitsW_postLeakBucketE {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsGsRaw ℓ Pt))
    (hctx : isWireOnly ctxE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (postLeakBucketE tL ctxE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have htlWire : isWireOnly (cGsTL ctxE) = true := hctx
  have htlFit := exprFitsW_compile_wire (w := w) M (cGsTL ctxE) htlWire ρ
  refine ⟨htlFit, ?_⟩
  cases (compilePureAuxExpr M (cGsTL ctxE)).eval ρ with
  | none => exact trivial
  | some _ =>
    cases htL : tL with
    | none => exact exprFitsW_ltOptE trivial trivial
    | some x =>
      have hx : Fits w x := fits_mono (by omega) (hb.fitTL x htL)
      exact exprFitsW_ltOptE hx trivial

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_validGuessBucketParAuthE {qep' qR B0 : ℕ}
    (tL : Option ℕ) (par : Bool) {Γ : List (Ty (SrcSigM ℓ Pt))}
    (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat) (ht : noOpExpr tE = true) :
    have _ := (qep', qR)
    noOpExpr (validGuessBucketParAuthE 1 tL par tE) = true := by
  simp only [validGuessBucketParAuthE, noOpExpr, Bool.and_eq_true]
  refine ⟨noOpExpr_validGuessE_tL 3 tL tE ht, ?_⟩
  cases par <;> simp [senderOfE, noOpExpr, ht]

theorem exprFitsW_validGuessBucketParAuthE {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (par : Bool)
    {Γ : List (Ty (SrcSigM ℓ Pt))} (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ht : isWireOnly tE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (validGuessBucketParAuthE 1 tL par tE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have htFit := exprFitsW_compile_wire (w := w) M tE ht ρ
  refine ⟨exprFitsW_validGuessE_tL hb tE ht ρ, trivial, ?_⟩
  cases par <;> exact exprFitsW_senderOfE' hb.fit2 htFit

/-- Budget of `fsMultiBucketAuthStartRecvC (q + 1) 1 qep' gMain tL par` (and `vRecvStep1C`). -/
abbrev startRecvBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (q Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd) : ℕ :=
  qb.qPtEq + 5 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand) +
    5 * ((q + 1) * qb.qPtEq) + Bbv

/-- `SubstSrcOK` for `fsMultiBucketAuthStartRecvC (q + 1) 1 qep' gMain tL par`: steps
`MbHsInv q qep' used used used` → `MbHsInv q qep' (used + 1) (used + 1) used`, makes `0` router
queries (`y.2 = rExpr.eval ρ`), and certifies `rs.2.1 = 0 ∧ rs.2.2 = []` on `.inl rs` and
`sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1` on `.inr sIdx`. -/
theorem fsMultiBucketAuthStartRecvC_ok {n q qep' qR B0 sIdx used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true)
    (htW : isWireOnly tE = true) (hγW : isWireOnly γE = true)
    (hσW : isWireOnly σE = true) (htnW : isWireOnly tnE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv (w := w) q qep' used used used
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE).eval
          (evalEnvMap envMap ρ))) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let rsvOutOK : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) → Prop := fun rsv =>
      (∀ rs, rsv = .inl rs → rs.2.1 = 0 ∧ rs.2.2 = []) ∧
      (∀ sIdx', rsv = .inr sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P
      (fsMultiBucketAuthStartRecvC (q + 1) 1 qep' gMain tL par hE ctxE pE tE γE σE tnE)
      (fun ρ y =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) used y.1.2 ∧
        y.2 = rExpr.eval ρ ∧
        (∀ γ' σ' rsv, y.1.1 = some (some (γ', (σ', rsv))) → rsvOutOK rsv))
      (startRecvBudget q Bbv qb) := by
  intro M mapSamp qImpl rsvOutOK
  have _ := pE
  have hQep1 : Fits w (qep' + 1) := fits_mono (by omega) hb.fitQep
  have hTH : Fits w (healEpoch tL) := fits_mono (by omega) hb.fitTH
  let tupE := Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE tnE))))
  have htupW : isWireOnly tupE = true := by simp [tupE, isWireOnly, hhW, hctxW, htW, hγW, hσW, htnW]
  let tupTy : Ty (SrcSigM ℓ Pt) := .prod (FsHsRaw ℓ Pt) (.prod (FsGsRaw ℓ Pt) (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.base .t)))))
  let hsSrcTy : Ty (SrcSigM ℓ Pt) := FsHsRaw ℓ Pt
  let retTy0 : Ty (SrcSigM ℓ Pt) := .prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat))))) hsSrcTy
  have henv1 : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort (.prod IdKey IdKey) (tupTy :: Γ)) u),
      isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true := isWireOnly_liftEnvFst henv
  let Bbody := 5 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand) + 5 * ((q + 1) * qb.qPtEq) + Bbv
  dsimp only [fsMultiBucketAuthStartRecvC]
  refine sBind (M := M) (Bc := 0) (Bk := qb.qPtEq + max Bbody Bbody)
    (Qc := fun ρ (v : (mapTy M.fSort tupTy).denote × (routerStTy ℓ Pt).denote) =>
      MbHsInv (w := w) q qep' used used used v.1.1 ∧ v.2 = rExpr.eval ρ)
    (sRet (M := M) henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ))
      (fun ρ hp => ⟨hhInv ρ hp, rfl⟩)) ?_ (by dsimp only [startRecvBudget, Bbody]; omega)
  refine SubstSrcOK.caseOpt_src (M := M) (Γ := tupTy :: Γ) (Be := qb.qPtEq) (Bn := Bbody) (Bs := Bbody) henv1
    (P₀ := fun ρ₀ => MbHsInv (w := w) q qep' used used used (envHd ρ₀).1)
    (Qe₀ := fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
      ∀ ent sIdx', optEnt = some ent → ent.2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (Qe := fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
      ∀ ent sIdx', optEnt = some ent → ent.2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (on_mkFsBundle _ fun sampM queryM => by
      let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
      exact startRecv_honest_ok (Γ := tupTy :: Γ) qb (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd (.snd .v0)))))
        ((liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h)
          (fun ρ₀ hv hp ⟨p0, hv0, hveq⟩ => by rw [env_var0] at hv0; subst hv0 hveq; exact hp) le_rfl)
        (fsPureAux_of_noOps M₀ _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)) rfl)
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) (fun _ _ _ h => h) ?_ ?_
  · -- `honest = none`:
    refine sIte (M := M) (Bc := 0) (Bd := Bbody) henv1 rfl (fun _ _ _ => trivial) ?_ ?_ (Nat.max_eq_right (Nat.zero_le _)).le
    · refine sIte (M := M) (Bc := 0) (Bd := 0) henv1
        (by simp only [noOpExpr, Expr.v0, Bool.and_eq_true]; exact ⟨⟨⟨trivial, trivial⟩, noOpExpr_validGuessE_tL 3 tL (.fst (.snd (.snd .v0))) rfl⟩, ⟨trivial, trivial, trivial⟩⟩)
        (fun ρ1 _ _ => ⟨⟨⟨hQep1, trivial⟩, exprFitsW_validGuessE_tL hb (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1)⟩, ⟨trivial, ⟨trivial, hTH⟩⟩⟩)
        (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hp1.1.1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.1.1.2.2, fun _ _ _ h => nomatch h⟩)
        (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hp1.1.1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.1.1.2.2, fun _ _ _ h => nomatch h⟩) le_rfl
    · refine sIte (M := M) (Bc := Bbody) (Bd := 0) henv1
        (by simp only [noOpExpr, Expr.v0, Bool.and_eq_true]; exact ⟨⟨trivial, trivial⟩, noOpExpr_validGuessE_tL 3 tL (.fst (.snd (.snd .v0))) rfl⟩)
        (fun ρ1 _ _ => ⟨⟨hQep1, trivial⟩, exprFitsW_validGuessE_tL hb (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1)⟩)
        ?_ (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hp1.1.1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.1.1.2.2, fun _ _ _ h => nomatch h⟩)
        (Nat.max_eq_left (Nat.zero_le _)).le
      have ht0_le_of : ∀ (ρ1 : EnvOfHenv henv1),
          (compilePureAuxExpr M (Γ := tupTy :: Γ) (.and (.not (.lt (.nat (qep' + 1)) (.fst (.snd (.snd .v0)))))
            (validGuessE 3 (optNatLit tL) (.fst (.snd (.snd .v0)))))).eval (evalEnvMap (liftEnvFst envMap) ρ1) = true →
          (envHd ρ1).1.2.2.1 ≤ qep' + 1 := fun ρ1 hc => by
        rcases ρ1 with _ | ⟨⟨⟨_, _, t0, _⟩, _⟩, _⟩
        change (!decide (qep' + 1 < t0) && _) = true at hc
        rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact Nat.le_of_not_lt hc.1
      let P_vg : EnvOfHenv henv1 → Prop := fun ρ1 =>
        MbHsInv (w := w) q qep' used used used (envHd ρ1).1.1 ∧ (envHd ρ1).2 = rExpr.eval (envTl ρ1) ∧ (envHd ρ1).1.2.2.1 ≤ qep' + 1
      apply SubstSrcOK.of_pre_le P_vg (fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, hp1.1.1.1.2.2, ht0_le_of ρ1 hp1.2⟩) le_rfl
      refine sIte (M := M) (Bc := 0) (Bd := Bbody) henv1 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, hTH⟩⟩)
        (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hp1.1.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.2.1, fun _ _ _ h => nomatch h⟩)
        ?_ (Nat.max_eq_right (Nat.zero_le _)).le
      apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
      refine sIte (M := M) (Bc := 3 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand)) (Bd := Bbody) henv1
        (noOpExpr_postLeakBucketE (qep' := qep') (qR := qR) tL (.fst (.snd .v0)) rfl)
        (fun ρ1 _ _ => exprFitsW_postLeakBucketE hb (.fst (.snd .v0)) rfl (evalEnvMap _ ρ1)) ?_ ?_ (by dsimp only [Bbody]; omega)
      · -- `pl0 = true`: `return (some (some (kk.1, p.1, .inl rs)), h0)`
        let P₀_pl0 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupTy :: Γ)) → Prop := fun ρ₀ => MbHsInv (w := w) q qep' used used used (envHd ρ₀).1
        let Q₀_pl0 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupTy :: Γ)) → (mapTy (fSortCKA ℓ Pt) retTy0).denote → Prop :=
          fun _ out => MbHsInv (w := w) q qep' (used + 1) (used + 1) used out.2 ∧
            ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → rsvOutOK rsv
        refine SubstSrcOK.ret_src (M := M) (Γ := tupTy :: Γ) (t := retTy0) henv1 isWireOnly_wk_var0_snd
          (P₀ := P₀_pl0) (Q₀ := Q₀_pl0) ?_
          (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1)
          (fun ρ1 _ hp1 ⟨hh', hrsv⟩ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hh', hp1.1.2.1, hrsv⟩)
        refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
        let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
        let γE0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v0)))
        let σE0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v0))))
        let tnE0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v0))))
        let kkE := Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive (.pair γE0 tnE0)
        let prngE := Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngUp (.pair σE0 (.snd kkE))
        have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_pl0) hb.hw64 hPt qb γE0 tnE0
          (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_pl0) (Q := fun _ _ => True) M₀ γE0 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_pl0) (Q := fun _ _ => True) M₀ tnE0 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        have hpOp := prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_pl0) hb.hw64 qb σE0 (.snd kkE)
          (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_pl0) (Q := fun _ _ => True) M₀ σE0 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          ((liftReE_snd hkk).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        have hrsOp := fsInitRecvOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_pl0) hb.hw64 (.snd prngE)
          ((liftReE_snd hpOp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        have hh0 : SessOK w (aEnc ℓ Pt) Ans Wd P₀_pl0 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
            (fun _ hv => MbHsInv (w := w) q qep' (used + 1) (used + 1) used hv) 0 :=
          (liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h) (fun ρ₀ hv hp ⟨_, hv0, hveq⟩ => by rw [env_var0] at hv0; subst hv0 hveq; exact hp.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl) le_rfl
        exact (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hkk) (liftReE_pair (liftReE_fst hpOp) (liftReE_inl (b := .nat) hrsOp))))) hh0).conseq
          (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨⟨u1, ⟨u2, ⟨_, _, ⟨rs0, hrs0, hrsv⟩⟩, hu2⟩, hu1⟩, hh'⟩ => by
            refine ⟨hh', fun _ _ _ ho => ?_⟩; dsimp only at hu1; rw [hu1, hu2] at ho; cases ho; dsimp only at hrsv; rw [hrsv]
            exact ⟨(fun _ hrs => by cases hrs; exact hrs0), (fun _ h => nomatch h)⟩) (by omega)
      · -- `pl0 = false`: shared `lookupMultiBucketFC_ok` witness for both branches
        apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
        have hLookup : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupTy :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) P_vg
            (lookupMultiBucketFC (q + 1) (.fst .v0) (.fst (.snd (.snd .v0)))
              (.snd (.op (O := SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0)))))))))
            (fun ρ1 y => MbHsInv (w := w) q qep' (used + 1) used used y.1.2 ∧ y.2 = (.snd (.var .zero) : Expr _ _ _).eval ρ1)
            (max qb.qPtBase qb.qPtDh + ((q + 1) * qb.qPtEq + Bbv)) :=
          lookupMultiBucketFC_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (stage := stage) (la := la) (sIdx := sIdx)
            (qR := qR) (B0 := B0) (uTbl := used) (uSess := used) (uBk := used) (Bik := max qb.qPtBase qb.qPtDh) hb hused.le qb hBv henv1 isWireOnly_wk_var0_snd
            (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.op (O := SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
            rfl rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1)
            (fun sampM queryM => by
              let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
              let γE0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v0)))
              let tnE0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v0))))
              exact (liftReE_snd (ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) hb.hw64 hPt qb γE0 tnE0
                (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) M₀ γE0 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
                (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) M₀ tnE0 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)))).conseq
                (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        let khTy : Ty (SrcSigM ℓ Pt) := .prod (.base .k) hsSrcTy
        refine sIte (M := M) (Bc := Bbody) (Bd := Bbody) henv1
          (noOpExpr_validGuessBucketParAuthE (qep' := qep') (qR := qR) tL par (.fst (.snd (.snd .v0))) rfl)
          (fun ρ1 _ _ => exprFitsW_validGuessBucketParAuthE hb par (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1)) ?_ ?_ (Nat.max_self _).le
        · -- `validGuessBucketParAuthE = true`
          apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
          refine sBind (M := M) (Bk := 4 * max qb.qPtBase qb.qPtDh + (qb.qExtractPrf + qb.qRootExpand) + 4 * ((q + 1) * qb.qPtEq)) hLookup ?_ (by dsimp only [Bbody]; omega)
          let P₀_vg : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (khTy :: tupTy :: Γ)) → Prop :=
            fun ρ₀ => MbHsInv (w := w) q qep' (used + 1) used used (envHd ρ₀).2 ∧ (envHd (envTl ρ₀)).2.2.1 ≤ qep' + 1
          let Q₀_vg : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (khTy :: tupTy :: Γ)) → (mapTy (fSortCKA ℓ Pt) retTy0).denote → Prop :=
            fun _ out => MbHsInv (w := w) q qep' (used + 1) (used + 1) used out.2 ∧ ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → rsvOutOK rsv
          refine SubstSrcOK.ret_src (M := M) (Γ := khTy :: tupTy :: Γ) (t := retTy0)
            (isWireOnly_liftEnvFst henv1) isWireOnly_wk_var0_snd (P₀ := P₀_vg) (Q₀ := Q₀_vg) ?_
            (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩⟩; exact ⟨hp2.2.1, hp2.1.2.2⟩)
            (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.2.2.trans hp2.1.2.1, hrsv⟩)
          refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
          let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
          let γE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
          let σE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v1))))
          let tnE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
          let kkE1 := Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive (.pair γE1 tnE1)
          have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_vg) hb.hw64 hPt qb γE1 tnE1
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_vg) (Q := fun _ _ => True) M₀ γE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_vg) (Q := fun _ _ => True) M₀ tnE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          have hkk2 := (liftReE_snd hkk).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          have hσ' := liftReE_fst (prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_vg) hb.hw64 qb σE1 (.snd kkE1)
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_vg) (Q := fun _ _ => True) M₀ σE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)) hkk2)
          have hh1 : SessOK w (aEnc ℓ Pt) Ans Wd P₀_vg (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.var .zero)))
              (fun _ hv => MbHsInv (w := w) q qep' (used + 1) used used hv) 0 :=
            (liftReE_snd (liftReE_var P₀_vg .zero)).conseq (fun _ h => h) (fun ρ₀ _ hp ⟨_, hv0, hveq⟩ => by rw [env_var0] at hv0; subst hv0 hveq; exact hp.1) le_rfl
          have ht0 : SessOK w (aEnc ℓ Pt) Ans Wd P₀_vg (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.snd (.snd (.var (.succ .zero))))))
              (fun _ tv => tv ≤ qep' + 1) 0 :=
            (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var P₀_vg (.succ .zero))))).conseq (fun _ h => h)
              (fun ρ₀ _ hp ⟨_, ⟨_, ⟨_, hv1, h1⟩, h2⟩, h3⟩ => by rw [env_var1] at hv1; subst hv1 h1 h2 h3; exact hp.2) le_rfl
          have hReg := regSessMultiBucketE_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (gMain := false) (P := P₀_vg) hb qb
            (.snd .v0) (.fst (.snd (.snd .v1))) (.snd kkE1) hh1 ht0 hkk2
          exact (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hkk) (liftReE_pair hσ' (liftReE_inr (a := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (liftReE_fst hReg)))))) (liftReE_snd hReg)).conseq
            (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨⟨u1, ⟨u2, ⟨_, _, ⟨_, ⟨rp1, hrp1, hsEq⟩, hrsv⟩⟩, hu2⟩, hu1⟩, ⟨_, hrp2, ho2⟩⟩ => by
              refine ⟨ho2 ▸ hrp2.2, fun _ _ _ ho => ?_⟩; dsimp only at hu1; rw [hu1, hu2] at ho; cases ho; dsimp only at hrsv hsEq; rw [hrsv, hsEq]
              exact ⟨(fun _ h => nomatch h), (fun _ hs'' => by cases hs''; exact hrp1.1)⟩) (by omega)
        · -- `validGuessBucketParAuthE = false`
          apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
          refine sIte (M := M) (Bc := Bbody) (Bd := 0) henv1 rfl (fun _ _ _ => ⟨trivial, hTH⟩) ?_
            (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hp1.1.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.2.1, fun _ _ _ h => nomatch h⟩)
            (Nat.max_eq_left (Nat.zero_le _)).le
          apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
          refine sBind (M := M) (Bk := 2 * max qb.qPtBase qb.qPtDh + (qb.qExtractPrf + qb.qRootExpand)) hLookup ?_ (by dsimp only [Bbody]; omega)
          let P₀_th : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (khTy :: tupTy :: Γ)) → Prop := fun ρ₀ => MbHsInv (w := w) q qep' (used + 1) used used (envHd ρ₀).2
          let Q₀_th : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (khTy :: tupTy :: Γ)) → (mapTy (fSortCKA ℓ Pt) retTy0).denote → Prop :=
            fun _ out => MbHsInv (w := w) q qep' (used + 1) (used + 1) used out.2 ∧ ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → rsvOutOK rsv
          refine SubstSrcOK.ret_src (M := M) (Γ := khTy :: tupTy :: Γ) (t := retTy0)
            (isWireOnly_liftEnvFst henv1) isWireOnly_wk_var0_snd (P₀ := P₀_th) (Q₀ := Q₀_th) ?_
            (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hp2.2.1)
            (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.2.2.trans hp2.1.2.1, hrsv⟩)
          refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
          let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
          let γE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
          let σE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v1))))
          let tnE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
          let kkE1 := Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive (.pair γE1 tnE1)
          have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_th) hb.hw64 hPt qb γE1 tnE1
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_th) (Q := fun _ _ => True) M₀ γE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_th) (Q := fun _ _ => True) M₀ tnE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          have hσ' := liftReE_fst (prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_th) hb.hw64 qb σE1 (.snd kkE1)
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀_th) (Q := fun _ _ => True) M₀ σE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
            ((liftReE_snd hkk).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
          have hrsOp := fsInitRecvOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀_th) hb.hw64 (.fst .v0)
            (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (Γ := khTy :: tupTy :: Γ) (P := P₀_th) (Q := fun _ _ => True) M₀
              (.fst .v0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (khTy :: tupTy :: Γ) (.base .k)) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          have hh1 : SessOK w (aEnc ℓ Pt) Ans Wd P₀_th (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.var .zero)))
              (fun _ hv => MbHsInv (w := w) q qep' (used + 1) (used + 1) used hv) 0 :=
            (liftReE_snd (liftReE_var P₀_th .zero)).conseq (fun _ h => h) (fun ρ₀ _ hp ⟨_, hv0, hveq⟩ => by rw [env_var0] at hv0; subst hv0 hveq; exact hp.mono le_rfl (Nat.le_succ _) le_rfl) le_rfl
          exact (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hkk) (liftReE_pair hσ' (liftReE_inl (b := .nat) hrsOp))))) hh1).conseq
            (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨⟨u1, ⟨u2, ⟨_, _, ⟨rs0, hrs0, hrsv⟩⟩, hu2⟩, hu1⟩, hh'⟩ => by
              refine ⟨hh', fun _ _ _ ho => ?_⟩; dsimp only at hu1; rw [hu1, hu2] at ho; cases ho; dsimp only at hrsv; rw [hrsv]
              exact ⟨(fun _ hrs => by cases hrs; exact hrs0), (fun _ h => nomatch h)⟩) (by omega)
  · -- `honest = some (σc, kVal, optIdx)`:
    let entTy : Ty (SrcSigM ℓ Pt) := .prod (.base .sig) (.prod (.base .k) (.opt .nat))
    let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entTy :: tupTy :: Γ)) → Prop :=
      fun ρ₀ => MbHsInv (w := w) q qep' used used used (envHd (envTl ρ₀)).1 ∧
        ∀ sIdx', (envHd ρ₀).2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
    let Q₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entTy :: tupTy :: Γ)) → (mapTy (fSortCKA ℓ Pt) retTy0).denote → Prop :=
      fun _ out => MbHsInv (w := w) q qep' (used + 1) (used + 1) used out.2 ∧ ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → rsvOutOK rsv
    refine SubstSrcOK.of_pre_le _ (fun _ h => h) (show max qb.qPtBase qb.qPtDh ≤ Bbody by dsimp only [Bbody]; omega) ?_
    refine SubstSrcOK.ret_src (M := M) (Γ := entTy :: tupTy :: Γ) (t := retTy0)
      (isWireOnly_liftEnv1 henv1) (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) (P₀ := P₀) (Q₀ := Q₀) ?_
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩; exact ⟨hp2.1.2.1, fun sIdx' hs => hp2.2 ent sIdx' rfl hs⟩)
      (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.1.2.2, hrsv⟩)
    refine on_mkFsBundle (qep' := qep') (qR := qR) (Γ := entTy :: tupTy :: Γ) (P := P₀) _ fun sampM queryM => ?_
    let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    let γE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (entTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
    let tnE1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (entTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
    have hkk1 := liftReE_fst (ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀) hb.hw64 hPt qb γE1 tnE1
      (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀) (Q := fun _ _ => True) M₀ γE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀) (Q := fun _ _ => True) M₀ tnE1 trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    have hOptIdx : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.snd (.var .zero))))
        (fun _ oi => ∀ sIdx', oi = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 :=
      (liftReE_snd (liftReE_snd (liftReE_var P₀ .zero))).conseq (fun _ h => h)
        (fun ρ₀ _ hp ⟨_, ⟨_, hv0, h1⟩, h2⟩ sIdx' hs => by rw [env_var0] at hv0; subst hv0 h1 h2; exact hp.2 sIdx' hs) le_rfl
    have hRsv := liftReE_caseOpt hOptIdx (t := .sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)) .nat)
      (Qa := fun _ (sIdx' : ℕ) => sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) (Q := fun _ rsv => rsvOutOK rsv)
      (fun _ sIdx' _ h => h sIdx' rfl)
      ((liftReE_inl (b := .nat) (fsInitRecvOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (P := P₀) hb.hw64 (.fst (.snd .v0))
        (fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (Γ := entTy :: tupTy :: Γ) (P := P₀) (Q := fun _ _ => True) M₀
          (.fst (.snd .v0) : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (entTy :: tupTy :: Γ) (.base .k)) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)))).conseq
        (fun _ h => h.1) (fun _ _ _ ⟨_, hrs0, hrsv⟩ => by subst hrsv; exact ⟨fun _ hrs => by cases hrs; exact hrs0, fun _ h => nomatch h⟩) le_rfl)
      ((liftReE_inr (a := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (liftReE_var _ .zero)).conseq (fun _ h => h)
        (fun ρ' _ hp' ⟨_, hv0, hrsv⟩ => by rw [env_var0] at hv0; subst hv0 hrsv; exact ⟨(fun _ h => nomatch h), (fun _ hs'' => by cases hs''; exact hp'.2)⟩) le_rfl)
    have hh0 : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var (.succ .zero))))
        (fun _ hv => MbHsInv (w := w) q qep' (used + 1) (used + 1) used hv) 0 :=
      (liftReE_fst (liftReE_var P₀ (.succ .zero))).conseq (fun _ h => h)
        (fun ρ₀ _ hp ⟨_, hv1, hveq⟩ => by rw [env_var1] at hv1; subst hv1 hveq; exact hp.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl) le_rfl
    have hσc := fsPureAux_of_noOps (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (w := w) (P := P₀) (Q := fun _ _ => True) M₀
      (.fst .v0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (entTy :: tupTy :: Γ) (.base .sig)) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    exact (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair hkk1 (liftReE_pair hσc hRsv)))) hh0).conseq
      (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨⟨_, ⟨_, ⟨_, _, hrsv⟩, hu2⟩, hu1⟩, hh'⟩ => by refine ⟨hh', fun _ _ _ ho => ?_⟩; subst hu1 hu2; cases ho; exact hrsv) (by omega)

/-- `SubstSrcOK` for `vRecvStep1C (hooksFSMultiBucketAuthC ...)`: steps
`VpInv q qep' used used` → `VpInv q qep' (used + 1) used` and
`MbHsInv q qep' used used used` → `MbHsInv q qep' (used + 1) (used + 1) used` with `0` router
queries (`y.2 = rExpr.eval ρ`). -/
theorem vRecvStep1C_ok {n q qep' qR B0 sIdx used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (ctxE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsGsRaw ℓ Pt))
    (pE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsVpRaw ℓ Pt))
    (cE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true)
    (hpW : isWireOnly pE = true) (hsW : isWireOnly sE = true) (hcW : isWireOnly cE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv (w := w) q qep' used used used
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE).eval
          (evalEnvMap envMap ρ)))
    (hsInv : ∀ ρ, P ρ →
      VpInv q qep' used used
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) sE).eval
          (evalEnvMap envMap ρ))) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P
      (vRecvStep1C (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE cE)
      (fun ρ y =>
        MbHsInv (w := w) q qep' (used + 1) (used + 1) used y.1.2 ∧
        y.2 = rExpr.eval ρ ∧
        (∀ s1, y.1.1 = some (some s1) → VpInv q qep' (used + 1) used s1))
      (startRecvBudget q Bbv qb) := by
  intro M mapSamp qImpl
  have h1Fit : Fits w 1 := fits_mono (by omega) hb.fit2
  let tupE := Expr.pair hE (.pair ctxE (.pair pE (.pair sE cE)))
  have htupW : isWireOnly tupE = true := by simp [tupE, isWireOnly, hhW, hctxW, hpW, hsW, hcW]
  have hRet0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P
      (.ret tupE)
      (fun ρ v =>
        MbHsInv (w := w) q qep' used used used v.1.1 ∧
        VpInv q qep' used used v.1.2.2.2.1 ∧
        v.2 = rExpr.eval ρ) 0 :=
    SubstSrcOK.ret_noOp henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ))
      (fun ρ hp => ⟨hhInv ρ hp, hsInv ρ hp, rfl⟩)
  dsimp only [vRecvStep1C, hooksFSMultiBucketAuthC]
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine SubstSrcOK.bind _ hRet0 ?_
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.max_eq_left (Nat.zero_le _)).le
  refine SubstSrcOK.ite_noOp (Bc := startRecvBudget q Bbv qb) (Bd := 0)
    (isWireOnly_liftEnvFst henv) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨⟨h0, ctx0, p0, s0, c0⟩, r1⟩, ρ⟩
      have htcur : (s0 : (FsVpTy ℓ Pt).denote).2.2.2.2.2.2 ≤ used := hp1.2.2.1.1
      have hle : (s0 : (FsVpTy ℓ Pt).denote).2.2.2.2.2.2 + 1 ≤ q + 3 :=
        Nat.succ_le_succ (htcur.trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hused (Nat.le_add_right q 2))))
      refine ⟨trivial, ⟨trivial, h1Fit, ?_⟩⟩
      change Fits w ((s0 : (FsVpTy ℓ Pt).denote).2.2.2.2.2.2 + 1)
      exact fits_mono hle hb.fitL1)
    ?_
    (SubstSrcOK.ret_noOp (isWireOnly_liftEnvFst henv) rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨⟨⟨h0, ctx0, p0, s0, c0⟩, r1⟩, ρ⟩
        exact ⟨hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.2.2.2,
          fun s1 hs1 => by cases hs1; exact hp1.1.2.2.1.mono (Nat.le_succ _) le_rfl⟩))
  -- `match c0.1.2 with`:
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.max_eq_right (Nat.zero_le _)).le
  refine SubstSrcOK.caseOpt_noOp (Bn := 0) (Bs := startRecvBudget q Bbv qb)
    (isWireOnly_liftEnvFst henv) rfl
    (fun _ _ _ => trivial)
    (SubstSrcOK.ret_noOp (isWireOnly_liftEnvFst henv) rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨⟨⟨h0, ctx0, p0, s0, c0⟩, r1⟩, ρ⟩
        exact ⟨hp1.1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.1.2.2.2,
          fun _ h => nomatch h⟩))
    ?_
  -- `some Tn`:
  let tupStep1Ty : Ty (SrcSigM ℓ Pt) :=
    .prod (FsHsRaw ℓ Pt)
      (.prod (FsGsRaw ℓ Pt)
        (.prod .bool
          (.prod (FsVpRaw ℓ Pt)
            (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))))
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  refine SubstSrcOK.bind _
    (fsMultiBucketAuthStartRecvC_ok (Γ := .base .t :: tupStep1Ty :: Γ)
      (stage := stage) (la := la) (gMain := gMain)
      (par := par) (sIdx := sIdx) (qR := qR) (used := used) hb hused hPt qb hBv
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)) (isWireOnly_exprWk1 rfl)
      (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
      (.fst (.fst (.snd (.snd (.snd (.snd .v1))))))
      (vpΓ (.fst (.snd (.snd (.snd .v1)))))
      (vpRoot (.fst (.snd (.snd (.snd .v1)))))
      .v0
      rfl rfl rfl rfl rfl rfl
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨Tn, _ | ⟨⟨⟨h0, _⟩, r1⟩, ρ⟩⟩
        exact hp2.1.1.2.1))
    ?_
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) le_rfl
  refine SubstSrcOK.caseOpt_noOp (Bn := 0) (Bs := 0)
    (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))) rfl
    (fun _ _ _ => trivial)
    (SubstSrcOK.ret_noOp
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))) rfl rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨res, r3⟩, _ | ⟨Tn, _ | ⟨⟨_, r1⟩, ρ⟩⟩⟩
        exact ⟨hp3.1.2.1, hp3.1.2.2.1.trans hp3.1.1.1.1.2.2.2, fun _ h => nomatch h⟩))
    ?_
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) le_rfl
  refine SubstSrcOK.caseOpt_noOp (Bn := 0) (Bs := 0)
    (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))))
    rfl
    (fun _ _ _ => trivial)
    (SubstSrcOK.ret_noOp
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))))
      (isWireOnly_exprWk1 rfl) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ4 hp4 => by
        rcases ρ4 with _ | ⟨inner, _ | ⟨⟨res, r3⟩, _ | ⟨Tn, _ | ⟨⟨_, r1⟩, ρ⟩⟩⟩⟩
        exact ⟨hp4.1.1.2.1, hp4.1.1.2.2.1.trans hp4.1.1.1.1.1.2.2.2, fun _ h => nomatch h⟩))
    ?_
  exact SubstSrcOK.ret_noOp
    (isWireOnly_liftEnv1 (isWireOnly_liftEnv1
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)))))
    (isWireOnly_exprWk1 (isWireOnly_exprWk1 rfl)) rfl
    (fun _ _ _ =>
      ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, trivial⟩,
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
    (fun ρ5 hp5 => by
      rcases ρ5 with _ | ⟨⟨γ', σ', rsv⟩, _ | ⟨inner, _ | ⟨⟨⟨res, h1⟩, r3⟩,
        _ | ⟨Tn, _ | ⟨⟨⟨h0, ctx0, p0, s0, c0⟩, r1⟩, ρ⟩⟩⟩⟩⟩
      dsimp at hp5
      obtain ⟨⟨⟨⟨_, hh0, hs0, hr1⟩, hEqCond⟩, _⟩, hh1, hr3, hrsvOut⟩ := hp5.1.1
      have hresEq : res = some inner := hp5.1.2
      have hinnerEq : inner = some (γ', (σ', rsv)) := hp5.2
      have ht0Eq : c0.1.1 = s0.2.2.2.2.2.2 + 1 := of_decide_eq_true hEqCond
      have hrsvOK := hrsvOut γ' σ' rsv (hresEq.trans (congrArg some hinnerEq))
      refine ⟨hh1, hr3.trans hr1, fun s1 hs1 => ?_⟩
      have hs1Eq : s1 = ((s0.1, σ', s0.2.2.1,
          (fun x => if x = c0.1.1 then some rsv else s0.2.2.2.1 x),
          γ', s0.2.2.2.2.2.1, c0.1.1) : (FsVpTy ℓ Pt).denote) := by
        simp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.evalEnvMap_liftEnv1,
          M, fsBnd, vpMk, vpId, vpVS, vpVR, vpTcur, compilePureAuxExpr,
          ReductionDsl.MacroLift.mapVarAux, Expr.eval, Expr.v0, Expr.v2, Expr.v4,
          Env.get_cons_succ, Env.get_cons_zero] at hs1
        injection hs1 with hs1
        injection hs1 with hs1
        exact hs1.symm
      subst hs1Eq
      let s0v : (FsVpTy ℓ Pt).denote := s0
      change VpInv q qep' used used s0v at hs0
      obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := hs0
      let tcur0 : ℕ := s0v.2.2.2.2.2.2
      have ht0Nat : (c0.1.1 : ℕ) = tcur0 + 1 := ht0Eq
      have hv1Nat : tcur0 ≤ used := hv1
      let rsv' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ := rsv
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨ht0Nat.trans_le (Nat.succ_le_succ hv1Nat),
        fun ss hss => (hv2 ss hss).trans (Nat.le_succ _),
        hv3,
        fun e he => ?_,
        fun e sIdx' he => ?_,
        fun e rs0 he => ?_,
        ?_⟩
      · dsimp only at he ⊢
        have heNat : (c0.1.1 : ℕ) < e := he
        have hne : e ≠ c0.1.1 := Nat.ne_of_gt heNat
        simp only [hne, ↓reduceIte]
        exact hv4 e (Nat.lt_of_le_of_lt (Nat.le_add_right tcur0 1) (ht0Nat ▸ heNat))
      · dsimp only at he
        by_cases het : e = c0.1.1
        · subst het; simp only [↓reduceIte] at he; cases he; exact hrsvOK.2 sIdx' rfl
        · simp only [het, ↓reduceIte] at he; exact hv5 e sIdx' he
      · dsimp only at he
        by_cases het : e = c0.1.1
        · subst het; simp only [↓reduceIte] at he; cases he
          obtain ⟨hz1, hz2⟩ := hrsvOK.1 rs0 rfl
          rw [hz1, hz2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        · simp only [het, ↓reduceIte] at he; exact hv6 e rs0 he
      · show (List.map (fun (e : ℕ) =>
            match if e = (c0.1.1 : ℕ) then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0)
            (List.range ((c0.1.1 : ℕ) + 1))).sum ≤ used * maxForwardJumps
        rw [ht0Nat, List.range_succ, List.map_append, List.sum_append]
        have hlast : (List.map (fun (e : ℕ) =>
            match if e = tcur0 + 1 then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0) [tcur0 + 1]).sum = 0 := by
          simp only [List.map_cons, List.map_nil, ↓reduceIte, List.sum_cons, List.sum_nil,
            Nat.add_zero]
          rcases hr : rsv' with rs0 | sIdx'
          · dsimp only; rw [(hrsvOK.1 rs0 hr).2]; rfl
          · rfl
        have hprefix : List.map (fun (e : ℕ) =>
            match if e = tcur0 + 1 then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0)
            (List.range (tcur0 + 1)) =
          List.map (fun (e : ℕ) =>
            match s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0)
            (List.range (tcur0 + 1)) := by
          refine List.map_congr_left fun e he => ?_
          have hlt := List.mem_range.mp he
          have hne : e ≠ tcur0 + 1 := Nat.ne_of_lt hlt
          simp only [hne, ↓reduceIte]
          cases s0v.2.2.2.1 e with
          | none => rfl
          | some v => cases v <;> rfl
        rw [hlast, hprefix, Nat.add_zero]
        exact hv7)

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_mbHsGetBookAt {B0 : ℕ} {Γ : List (Ty (SrcSigM ℓ Pt))}
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hh : noOpExpr hE = true) (hs : noOpExpr sE = true) :
    noOpExpr (mbHsGetBookAt hE sE) = true := by
  simp [mbHsGetBookAt, mbHsBook, Expr.v0, noOpExpr, hh, hs]

theorem exprFitsW_mbHsGetBookAt {qep' qR B0 : ℕ}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hh : isWireOnly hE = true) (hs : isWireOnly sE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0)
        (mbHsGetBookAt hE sE)) ρ := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have hhF := exprFitsW_compile_wire (w := w) M hE hh ρ
  have hsF := exprFitsW_compile_wire (w := w) M sE hs ρ
  have h0F : Fits w 0 := Nat.two_pow_pos w
  refine ⟨⟨hhF, hsF⟩, ?_⟩
  cases (compilePureAuxExpr M (.tget (mbHsBook hE) sE)).eval ρ with
  | none => exact ⟨trivial, h0F, trivial⟩
  | some _ => exact trivial

theorem mbHsGetBookAt_eval_bounds {q qep' qR B0 uTbl uSess uBk : ℕ}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hh : MbHsInv (w := w) q qep' uTbl uSess uBk
      ((compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE).eval ρ)) :
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let bk := (compilePureAuxExpr M (mbHsGetBookAt hE sE)).eval ρ
    bk.2.1 ≤ uBk ∧ bk.2.2.length ≤ uBk ∧
      ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by
  intro M
  dsimp only [mbHsGetBookAt, mbHsBook, compilePureAuxExpr, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases hbk : ((compilePureAuxExpr M hE).eval ρ).2.2.2.1 ((compilePureAuxExpr M sE).eval ρ) with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
  | some bk => exact hh.book_ok _ bk hbk

/-- Reusable `SessOK` certificate for `matched := fsTransFindBucketE (q + 1) (mbHsGetBookAt hE sE).2.2 (hdrE, eE)`
on `mkFsBundle`, charging `uBk * (qb.qPtEq + 370000000)`. -/
theorem matchedBucket_ok {n q qep' qR B0 uTbl uSess uBk : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface (SrcSigM ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSigM ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {P : Env Δ → Prop}
    (hE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (sE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hdrE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (hhW : isWireOnly hE = true) (hsW : isWireOnly sE = true)
    (hhdrW : isWireOnly hdrE = true) (heW : isWireOnly eE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv (w := w) q qep' uTbl uSess uBk
        ((compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) hE).eval
          (evalEnvMap envMap ρ)))
    (heLen : ∀ ρ, P ρ →
      ((compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) eE).eval
        (evalEnvMap envMap ρ)).2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) :
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM)
          (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt hE sE))) (.pair hdrE eE))))
      (fun _ _ => True)
      (uBk * (qb.qPtEq + 370000000)) := by
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
  have htrs := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (qep' := qep') (qR := qR) (envMap := envMap) (P := P)
    (Q := fun (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
      l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    sampM queryM (.snd (.snd (mbHsGetBookAt hE sE)))
    (noOpExpr_mbHsGetBookAt hE sE (noOpExpr_of_isWireOnly _ hhW) (noOpExpr_of_isWireOnly _ hsW))
    (fun ρ _ _ => exprFitsW_mbHsGetBookAt hE sE hhW hsW (evalEnvMap envMap ρ))
    (fun ρ hp => by
      have hbnd := mbHsGetBookAt_eval_bounds (qep' := qep') (qR := qR) hE sE
        (evalEnvMap envMap ρ) (hhInv ρ hp)
      exact ⟨hbnd.2.1, hbnd.2.2⟩)
  have hhc := sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (qep' := qep') (qR := qR) (envMap := envMap) (P := P)
    (Q := fun (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
      hc.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20)
    sampM queryM (.pair hdrE eE)
    (by
      simp only [noOpExpr, Bool.and_eq_true]
      exact ⟨noOpExpr_of_isWireOnly _ hhdrW, noOpExpr_of_isWireOnly _ heW⟩)
    (fun ρ _ _ =>
      ⟨exprFitsW_compile_wire M hdrE hhdrW (evalEnvMap envMap ρ),
       exprFitsW_compile_wire M eE heW (evalEnvMap envMap ρ)⟩)
    (fun ρ hp => heLen ρ hp)
  exact fsTransFindBucketE_ok (uBk := uBk) hb qb _ _ htrs hhc

/-- Budget of `fsMultiBucketAuthFsRecvC (q + 1) B0 la 1` across both `.inl rs` (local `fsReceive`)
and `.inr sIdx'` (4 `matched` scans + `.cs` + `.dl`/`.ij` router queries). -/
abbrev fsRecvBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (n used : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  let bLocal := 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
    (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
    25001 * (2 * qb.qHmac1 + 20000) +
    qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000
  let bExt := 4 * (used * (qb.qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl)
  max bLocal bExt

omit [SampleableType Pt] in
theorem fsRecv_cs_some_post {q qep' qR B0 used : ℕ}
    {a b d : Ty (SrcSigM ℓ Pt)}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    [SampleableType Pt]
    (v0 : (mapTy (fSortCKA ℓ Pt) a).denote)
    (v1 : (mapTy (fSortCKA ℓ Pt) b).denote)
    (sIdx' : ℕ)
    (h0 : (FsHsTy ℓ Pt).denote)
    (d0 : (mapTy (fSortCKA ℓ Pt) d).denote)
    (ρ_rest : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hh0 : MbHsInv (w := w) q qep' (used + 1) (used + 1) used h0) :
    let hT : Ty (SrcSigM ℓ Pt) :=
      FsHsRaw ℓ Pt
    let eCs : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0)
        (a :: b :: .nat :: .prod hT d :: Γ) (.prod .bool hT) :=
      .pair (.bool true)
        (mbHsSetBookAt (.fst .v3) .v2
          (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v3) .v2))))
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let y1 := (compilePureAuxExpr M eCs).eval
      (.cons v0 (.cons v1 (.cons sIdx' (.cons (h0, d0) ρ_rest))))
    (∀ e ce sIdx, y1.2.1 e = some ce → ce.2.2.2 = some sIdx →
      sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
    (∀ e, (y1.2.2.1 e).length ≤ (used + 1) + 1) ∧
    (∀ e, (y1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
    (∀ s bk, y1.2.2.2.2.1 s = some bk →
      bk.2.1 ≤ used ∧ bk.2.2.length ≤ used ∧
      ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) := by
  intro hT eCs
  refine on_mkFsBundle_expr (qep' := qep') (qR := qR) (B0 := B0) eCs
    (fun ec =>
      let y1 := ec.eval
        (.cons v0 (.cons v1 (.cons sIdx' (.cons (h0, d0) ρ_rest))))
      (∀ e ce sIdx, y1.2.1 e = some ce → ce.2.2.2 = some sIdx →
        sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
      (∀ e, (y1.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ e, (y1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ s bk, y1.2.2.2.2.1 s = some bk →
        bk.2.1 ≤ used ∧ bk.2.2.length ≤ used ∧
        ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25))
    fun sampM queryM => ?_
  dsimp only [hT, eCs]
  simp only [mbHsSetBookAt, mbHsGetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl,
    mbHsBook, mbHsLfWin, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval,
    Expr.v0, Expr.v2, Expr.v3, env_cons_get_zero, env_cons_get_succ]
  refine ⟨hh0.cache_ok, hh0.tbl_len, hh0.sess_len, fun s bk hbk => ?_⟩
  by_cases hs : s = sIdx'
  · subst hs
    simp only [↓reduceIte, Option.some.injEq] at hbk
    subst hbk
    cases hbk0Eq : h0.2.2.2.1 s with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
    | some b0 => exact hh0.book_ok s b0 hbk0Eq
  · simp only [hs, ↓reduceIte] at hbk; exact hh0.book_ok s bk hbk

omit [SampleableType Pt] in
theorem fsRecv_lfWin_post {q qep' qR B0 used : ℕ}
    {a1 a2 a3 a4 : Ty (SrcSigM ℓ Pt)}
    {Γ : List (Ty (SrcSigM ℓ Pt))}
    [SampleableType Pt]
    (v1 : (mapTy (fSortCKA ℓ Pt) a1).denote)
    (v2 : (mapTy (fSortCKA ℓ Pt) a2).denote)
    (v3 : (mapTy (fSortCKA ℓ Pt) a3).denote)
    (ok0 : (mapTy (fSortCKA ℓ Pt) a4).denote)
    (h1 : (FsHsTy ℓ Pt).denote)
    (ρ_rest : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hh1 : MbHsInv (w := w) q qep' (used + 1) (used + 1) (used + 1) h1) :
    let hT : Ty (SrcSigM ℓ Pt) :=
      FsHsRaw ℓ Pt
    let outT : Ty (SrcSigM ℓ Pt) :=
      .opt (.opt (.prod (.sum (.base CryptoGames.CKA.CKASort.rs) .nat)
        (.prod .nat (.base CryptoGames.CKA.CKASort.msg))))
    let eLf : Expr (SrcOOM ℓ Pt C Dh encPt encT idOf lam B0)
        (a1 :: a2 :: a3 :: .prod a4 hT :: Γ) (.prod outT hT) :=
      .pair .none (mbHsSetLfWin (.snd .v3) (.bool true))
    let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0
    let y1 := (compilePureAuxExpr M eLf).eval
      (.cons v1 (.cons v2 (.cons v3 (.cons (ok0, h1) ρ_rest))))
    (∀ e ce sIdx, y1.2.1 e = some ce → ce.2.2.2 = some sIdx →
      sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
    (∀ e, (y1.2.2.1 e).length ≤ (used + 1) + 1) ∧
    (∀ e, (y1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
    (∀ s bk, y1.2.2.2.2.1 s = some bk →
      bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
      ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
    y1.1 = none := by
  intro hT outT eLf
  refine on_mkFsBundle_expr (qep' := qep') (qR := qR) (B0 := B0) eLf
    (fun ec =>
      let y1 := ec.eval
        (.cons v1 (.cons v2 (.cons v3 (.cons (ok0, h1) ρ_rest))))
      (∀ e ce sIdx, y1.2.1 e = some ce → ce.2.2.2 = some sIdx →
        sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
      (∀ e, (y1.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ e, (y1.2.2.2.1 e).length ≤ (used + 1) + 1) ∧
      (∀ s bk, y1.2.2.2.2.1 s = some bk →
        bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
        ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
      y1.1 = none)
    fun sampM queryM => ?_
  dsimp only [hT, outT, eLf]
  simp only [mbHsSetLfWin, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
    compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval, Expr.v3,
    env_cons_get_zero, env_cons_get_succ]
  exact ⟨hh1.cache_ok, hh1.tbl_len, hh1.sess_len, hh1.book_ok, trivial⟩

end MonadicCerts

section GenericCPA
variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι₁ : Type} {T₁ : OracleSpec ι₁}
  {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₁} {auxTy : Ty S₂}

theorem cGsSetStP_vp_mem {Vp Rest : Type} (s1 : (Vp × Vp) × Rest)
    {Q : Prop} [dec : Decidable Q] (st' vp : Vp)
    (hvp : vp = (if Q then (s1.1.1, st') else (st', s1.1.2)).1 ∨
      vp = (if Q then (s1.1.1, st') else (st', s1.1.2)).2) :
    (vp = s1.1.1 ∨ vp = s1.1.2) ∨ vp = st' := by
  by_cases hQ : Q <;> simp only [hQ, ↓reduceIte] at hvp <;> rcases hvp with rfl | rfl <;> simp

section Eval
variable (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

theorem eval_cpa_pair {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ Γ b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.pair e₁ e₂)).eval ρ = ((compilePureAuxExpr M e₁).eval ρ, (compilePureAuxExpr M e₂).eval ρ) := rfl
theorem eval_cpa_fst {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.fst e)).eval ρ = ((compilePureAuxExpr M e).eval ρ).1 := rfl
theorem eval_cpa_snd {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.snd e)).eval ρ = ((compilePureAuxExpr M e).eval ρ).2 := rfl
theorem eval_cpa_some {a : Ty S₁} (e : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.some e)).eval ρ = some ((compilePureAuxExpr M e).eval ρ) := rfl
theorem eval_cpa_none {a : Ty S₁} (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.none : Expr O₁ Γ (.opt a))).eval ρ = none := rfl
theorem eval_cpa_inl {a b : Ty S₁} (e : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.inl e : Expr O₁ Γ (.sum a b))).eval ρ = Sum.inl ((compilePureAuxExpr M e).eval ρ) := rfl
theorem eval_cpa_inr {a b : Ty S₁} (e : Expr O₁ Γ b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.inr e : Expr O₁ Γ (.sum a b))).eval ρ = Sum.inr ((compilePureAuxExpr M e).eval ρ) := rfl
theorem eval_cpa_unit (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.unit : Expr O₁ Γ .unit)).eval ρ = () := rfl
theorem eval_cpa_bool (b : Bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.bool b : Expr O₁ Γ .bool)).eval ρ = b := rfl
theorem eval_cpa_nat (n : ℕ) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.nat n : Expr O₁ Γ .nat)).eval ρ = n := rfl
theorem eval_cpa_lt (e₁ e₂ : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.lt e₁ e₂)).eval ρ = decide ((compilePureAuxExpr M e₁).eval ρ < (compilePureAuxExpr M e₂).eval ρ) := rfl
theorem eval_cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (t f : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.ite c t f)).eval ρ =
    if (compilePureAuxExpr M c).eval ρ then (compilePureAuxExpr M t).eval ρ else (compilePureAuxExpr M f).eval ρ := rfl
theorem eval_cpa_letE {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ (a :: Γ) b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.letE e₁ e₂)).eval ρ = (compilePureAuxExpr M e₂).eval (.cons ((compilePureAuxExpr M e₁).eval ρ) ρ) := rfl
theorem eval_cpa_and (e₁ e₂ : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.and e₁ e₂)).eval ρ = ((compilePureAuxExpr M e₁).eval ρ && (compilePureAuxExpr M e₂).eval ρ) := rfl
theorem eval_cpa_tget {a : Ty S₁} (t : Expr O₁ Γ (.tbl a)) (k : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.tget t k)).eval ρ = (compilePureAuxExpr M t).eval ρ ((compilePureAuxExpr M k).eval ρ) := rfl
theorem eval_cpa_tset {a : Ty S₁} (t : Expr O₁ Γ (.tbl a)) (k : Expr O₁ Γ .nat) (v : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.tset t k v)).eval ρ =
    fun i => if i = (compilePureAuxExpr M k).eval ρ then (compilePureAuxExpr M v).eval ρ else (compilePureAuxExpr M t).eval ρ i := rfl
theorem eval_cpa_pGet {t : Ty S₁} (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (pGet m p)).eval ρ =
    if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M m).eval ρ).2 else ((compilePureAuxExpr M m).eval ρ).1 := rfl
theorem eval_cpa_pSet {t : Ty S₁} (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (v : Expr O₁ Γ t) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (pSet m p v)).eval ρ =
    if (compilePureAuxExpr M p).eval ρ then (((compilePureAuxExpr M m).eval ρ).1, (compilePureAuxExpr M v).eval ρ)
    else ((compilePureAuxExpr M v).eval ρ, ((compilePureAuxExpr M m).eval ρ).2) := rfl
theorem eval_cpa_maxN (a b : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (maxN a b)).eval ρ = max ((compilePureAuxExpr M a).eval ρ) ((compilePureAuxExpr M b).eval ρ) :=
  eval_maxN (compilePureAuxExpr M a) (compilePureAuxExpr M b) ρ
theorem eval_cpa_maxAccGet (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (p : Expr O₁ Γ .bool) (ep : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (maxAccGet ma p ep)).eval ρ =
    (if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M ma).eval ρ).2 else ((compilePureAuxExpr M ma).eval ρ).1)
      ((compilePureAuxExpr M ep).eval ρ) := rfl
theorem cpa_maxAccSet (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (p : Expr O₁ Γ .bool) (ep val : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (maxAccSet ma p ep val) =
    maxAccSet (compilePureAuxExpr M ma) (compilePureAuxExpr M p) (compilePureAuxExpr M ep) (compilePureAuxExpr M val) := rfl

end Eval

theorem evalEnvMap_liftEnv1_eq {a : Ty S₂} {Γ Δ : List (Ty S₂)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₂ Δ u) (ρ : Env (a :: Δ)) :
    evalEnvMap (liftEnv1 σ) ρ = Env.cons (envHd ρ) (evalEnvMap σ (envTl ρ)) := by cases ρ; exact evalEnvMap_liftEnv1 σ _ _
theorem evalEnvMap_liftEnvFst_eq {a rStTy : Ty S₂} {Γ Δ : List (Ty S₂)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₂ Δ u) (ρ : Env (.prod a rStTy :: Δ)) :
    evalEnvMap (liftEnvFst σ) ρ = Env.cons (envHd ρ).1 (evalEnvMap σ (envTl ρ)) := by cases ρ; exact evalEnvMap_liftEnvFst σ _ _
theorem eval_var0_snd_eq {a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (.prod a b :: Δ)) :
    ((.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)).eval ρ = (envHd ρ).2 := by cases ρ; rfl
theorem eval_wk1_var0_snd_eq {c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (c :: .prod a b :: Δ)) :
    (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)).eval ρ = (envHd (envTl ρ)).2 := by cases ρ with | cons _ ρ1 => cases ρ1; rfl
theorem env_cons_eta {a : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: Δ)) : ρ = Env.cons (envHd ρ) (envTl ρ) := by cases ρ; rfl
theorem env_eta2 {a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: b :: Δ)) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl ρ))) := by cases ρ with | cons _ ρ1 => cases ρ1; rfl
theorem env_eta3 {a b c : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: b :: c :: Δ)) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) (envTl (envTl (envTl ρ))))) := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2; rfl
theorem eval_wk2_var0_snd_eq {d c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (d :: c :: .prod a b :: Δ)) :
    (exprWk1 (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b))).eval ρ = (envHd (envTl (envTl ρ))).2 := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2; rfl
theorem eval_wk3_var0_snd_eq {e d c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (e :: d :: c :: .prod a b :: Δ)) :
    (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)))).eval ρ = (envHd (envTl (envTl (envTl ρ)))).2 := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons _ ρ3 => cases ρ3; rfl

section Vars
variable (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

theorem eval_cpa_v0 {a : Ty S₁} (x : (mapTy M.fSort a).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v0 : Expr O₁ (a :: Γ) a)).eval (.cons x ρ) = x := rfl
theorem eval_cpa_v1 {a b : Ty S₁} (x : (mapTy M.fSort a).denote) (y : (mapTy M.fSort b).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v1 : Expr O₁ (a :: b :: Γ) b)).eval (.cons x (.cons y ρ)) = y := rfl
theorem eval_cpa_v2 {a b c : Ty S₁} (x : (mapTy M.fSort a).denote) (y : (mapTy M.fSort b).denote)
    (z : (mapTy M.fSort c).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v2 : Expr O₁ (a :: b :: c :: Γ) c)).eval (.cons x (.cons y (.cons z ρ))) = z := rfl
theorem eval_cpa_v3 {a b c d : Ty S₁} (x : (mapTy M.fSort a).denote) (y : (mapTy M.fSort b).denote)
    (z : (mapTy M.fSort c).denote) (u : (mapTy M.fSort d).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v3 : Expr O₁ (a :: b :: c :: d :: Γ) d)).eval (.cons x (.cons y (.cons z (.cons u ρ)))) = u := rfl
theorem eval_cpa_v4 {a b c d e : Ty S₁} (x : (mapTy M.fSort a).denote) (y : (mapTy M.fSort b).denote)
    (z : (mapTy M.fSort c).denote) (u : (mapTy M.fSort d).denote) (v : (mapTy M.fSort e).denote)
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v4 : Expr O₁ (a :: b :: c :: d :: e :: Γ) e)).eval (.cons x (.cons y (.cons z (.cons u (.cons v ρ))))) = v := rfl
theorem eval_cpa_v5 {a b c d e f : Ty S₁} (x0 : (mapTy M.fSort a).denote) (x1 : (mapTy M.fSort b).denote)
    (x2 : (mapTy M.fSort c).denote) (x3 : (mapTy M.fSort d).denote) (x4 : (mapTy M.fSort e).denote)
    (x5 : (mapTy M.fSort f).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v5 : Expr O₁ (a :: b :: c :: d :: e :: f :: Γ) f)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 ρ)))))) = x5 := rfl
theorem eval_cpa_v6 {a b c d e f g : Ty S₁} (x0 : (mapTy M.fSort a).denote) (x1 : (mapTy M.fSort b).denote)
    (x2 : (mapTy M.fSort c).denote) (x3 : (mapTy M.fSort d).denote) (x4 : (mapTy M.fSort e).denote)
    (x5 : (mapTy M.fSort f).denote) (x6 : (mapTy M.fSort g).denote) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v6 : Expr O₁ (a :: b :: c :: d :: e :: f :: g :: Γ) g)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 ρ))))))) = x6 := rfl
theorem eval_cpa_v7 {a b c d e f g h : Ty S₁} (x0 : (mapTy M.fSort a).denote) (x1 : (mapTy M.fSort b).denote)
    (x2 : (mapTy M.fSort c).denote) (x3 : (mapTy M.fSort d).denote) (x4 : (mapTy M.fSort e).denote)
    (x5 : (mapTy M.fSort f).denote) (x6 : (mapTy M.fSort g).denote) (x7 : (mapTy M.fSort h).denote)
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v7 : Expr O₁ (a :: b :: c :: d :: e :: f :: g :: h :: Γ) h)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 ρ)))))))) = x7 := rfl

end Vars

section Fits
variable {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

theorem fits_cpa_pair {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ Γ b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.pair e₁ e₂)) ρ ↔
    (exprFitsW w enc (compilePureAuxExpr M e₁) ρ ∧ exprFitsW w enc (compilePureAuxExpr M e₂) ρ) := Iff.rfl
theorem fits_cpa_and (e₁ e₂ : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.and e₁ e₂)) ρ ↔
    (exprFitsW w enc (compilePureAuxExpr M e₁) ρ ∧ exprFitsW w enc (compilePureAuxExpr M e₂) ρ) := Iff.rfl
theorem fits_cpa_fst {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.fst e)) ρ ↔ exprFitsW w enc (compilePureAuxExpr M e) ρ := Iff.rfl
theorem fits_cpa_snd {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.snd e)) ρ ↔ exprFitsW w enc (compilePureAuxExpr M e) ρ := Iff.rfl
theorem fits_cpa_some {a : Ty S₁} (e : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.some e)) ρ ↔ exprFitsW w enc (compilePureAuxExpr M e) ρ := Iff.rfl
theorem fits_cpa_inr {a b : Ty S₁} (e : Expr O₁ Γ b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.inr e : Expr O₁ Γ (.sum a b))) ρ ↔ exprFitsW w enc (compilePureAuxExpr M e) ρ := Iff.rfl
theorem fits_cpa_inl {a b : Ty S₁} (e : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.inl e : Expr O₁ Γ (.sum a b))) ρ ↔ exprFitsW w enc (compilePureAuxExpr M e) ρ := Iff.rfl
theorem fits_cpa_unit (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.unit : Expr O₁ Γ .unit)) ρ ↔ True := Iff.rfl
theorem fits_cpa_bool (b : Bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.bool b : Expr O₁ Γ .bool)) ρ ↔ True := Iff.rfl
theorem fits_cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (t f : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.ite c t f)) ρ ↔
    (exprFitsW w enc (compilePureAuxExpr M c) ρ ∧
     if (compilePureAuxExpr M c).eval ρ then exprFitsW w enc (compilePureAuxExpr M t) ρ else exprFitsW w enc (compilePureAuxExpr M f) ρ) := Iff.rfl
theorem fits_cpa_var {a : Ty S₁} (v : Var Γ a) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.var v)) ρ ↔ True := Iff.rfl
theorem fits_cpa_letE {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ (a :: Γ) b) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (.letE e₁ e₂)) ρ ↔
    (exprFitsW w enc (compilePureAuxExpr M e₁) ρ ∧ exprFitsW w enc (compilePureAuxExpr M e₂) (.cons ((compilePureAuxExpr M e₁).eval ρ) ρ)) := Iff.rfl
theorem fits_cpa_v2 {a b c : Ty S₁} (ρ : Env (mapCtx M.fSort auxTy (a :: b :: c :: Γ))) :
    exprFitsW w enc (compilePureAuxExpr M (.v2 : Expr O₁ (a :: b :: c :: Γ) c)) ρ ↔ True := Iff.rfl

end Fits
end GenericCPA

section GenericCGs
variable {S₂ : Sig} {O₂ : Ops S₂} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₂ : Iface S₂ T₁} {auxTy : Ty S₂}

section EvalCGs
variable {KC Γc CCoins T I KR RSt Ks SS RS Ms Es : Type}
  {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
  {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) T₁}
  (M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) S₂ O₁ O₂ I₁ I₂ auxTy)
  {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es))}
  {vpT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}

theorem eval_cpa_cGsMk (a1 : Expr O₁ Γ (.prod vpT vpT)) (a2 a3 : Expr O₁ Γ .bool) (a4 a5 : Expr O₁ Γ (.prod .nat .nat))
    (a6 : Expr O₁ Γ (.opt .nat)) (a7 : Expr O₁ Γ (.list (@CryptoGames.SM.Engine.cRecTy KC Γc CCoins T I KR RSt Ks SS RS Ms Es)))
    (a8 : Expr O₁ Γ (.list CryptoGames.SM.posTy)) (a9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (a10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (a11 : Expr O₁ Γ (.list .nat)) (a12 : Expr O₁ Γ (.list (.prod .bool .nat)))
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).eval ρ =
    ((compilePureAuxExpr M a1).eval ρ, (compilePureAuxExpr M a2).eval ρ, (compilePureAuxExpr M a3).eval ρ,
     (compilePureAuxExpr M a4).eval ρ, (compilePureAuxExpr M a5).eval ρ, (compilePureAuxExpr M a6).eval ρ,
     (compilePureAuxExpr M a7).eval ρ, (compilePureAuxExpr M a8).eval ρ, (compilePureAuxExpr M a9).eval ρ,
     (compilePureAuxExpr M a10).eval ρ, (compilePureAuxExpr M a11).eval ρ, (compilePureAuxExpr M a12).eval ρ) := rfl

theorem eval_cpa_cGsFields (sE : Expr O₁ Γ (CryptoGames.SM.Engine.cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    let sv := (compilePureAuxExpr M sE).eval ρ
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsSt sE)).eval ρ = sv.1 ∧
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsB sE)).eval ρ = sv.2.1 ∧
    (compilePureAuxExpr M (cGsWin sE)).eval ρ = sv.2.2.1 ∧
    (compilePureAuxExpr M (cGsEpoch sE)).eval ρ = sv.2.2.2.1 ∧
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsIdx sE)).eval ρ = sv.2.2.2.2.1 ∧
    (compilePureAuxExpr M (cGsTL sE)).eval ρ = sv.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (cGsTrans sE)).eval ρ = sv.2.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsChall sE)).eval ρ = sv.2.2.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsComp sE)).eval ρ = sv.2.2.2.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (cGsMaxAcc sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (cGsLeaks sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.2.1 ∧
    (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsCorrs sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eval_cpa_cGsSetStP (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (cGsSetStP s p st')).eval ρ =
    let sv := (compilePureAuxExpr M s).eval ρ
    (if (compilePureAuxExpr M p).eval ρ then (sv.1.1, (compilePureAuxExpr M st').eval ρ)
     else ((compilePureAuxExpr M st').eval ρ, sv.1.2), sv.2) := rfl

theorem eval_cpa_esMk {hsT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
    (g : Expr O₁ Γ (cGsTy vpT)) (h : Expr O₁ Γ hsT) (ab : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (esMk g h ab)).eval ρ =
    ((compilePureAuxExpr M g).eval ρ, (compilePureAuxExpr M h).eval ρ, (compilePureAuxExpr M ab).eval ρ) := rfl

theorem eval_cpa_esSetG {hsT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
    (es : Expr O₁ Γ (esTy vpT hsT)) (g : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (esSetG es g)).eval ρ =
    ((compilePureAuxExpr M g).eval ρ, ((compilePureAuxExpr M es).eval ρ).2.1, ((compilePureAuxExpr M es).eval ρ).2.2) := rfl

theorem eval_cpa_esSetH {hsT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
    (es : Expr O₁ Γ (esTy vpT hsT)) (h : Expr O₁ Γ hsT) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (esSetH es h)).eval ρ =
    (((compilePureAuxExpr M es).eval ρ).1, (compilePureAuxExpr M h).eval ρ, ((compilePureAuxExpr M es).eval ρ).2.2) := rfl

end EvalCGs

theorem fits_cpa_cGsMk {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    {KC Γc CCoins T I KR RSt Ks SS RS Ms Es : Type}
    {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
    {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) T₁}
    (M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) S₂ O₁ O₂ I₁ I₂ auxTy)
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es))}
    {vpT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
    (a1 : Expr O₁ Γ (.prod vpT vpT)) (a2 a3 : Expr O₁ Γ .bool) (a4 a5 : Expr O₁ Γ (.prod .nat .nat))
    (a6 : Expr O₁ Γ (.opt .nat)) (a7 : Expr O₁ Γ (.list (@CryptoGames.SM.Engine.cRecTy KC Γc CCoins T I KR RSt Ks SS RS Ms Es)))
    (a8 : Expr O₁ Γ (.list CryptoGames.SM.posTy)) (a9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (a10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (a11 : Expr O₁ Γ (.list .nat)) (a12 : Expr O₁ Γ (.list (.prod .bool .nat)))
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    exprFitsW w enc (compilePureAuxExpr M (CryptoGames.SM.Engine.cGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) ρ ↔
    (exprFitsW w enc (compilePureAuxExpr M a1) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a2) ρ ∧
     exprFitsW w enc (compilePureAuxExpr M a3) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a4) ρ ∧
     exprFitsW w enc (compilePureAuxExpr M a5) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a6) ρ ∧
     exprFitsW w enc (compilePureAuxExpr M a7) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a8) ρ ∧
     exprFitsW w enc (compilePureAuxExpr M a9) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a10) ρ ∧
     exprFitsW w enc (compilePureAuxExpr M a11) ρ ∧ exprFitsW w enc (compilePureAuxExpr M a12) ρ) := Iff.rfl

end GenericCGs

end Computational.Proofs.WordRAM.Session.RedFSAuthDlIjMonadicA
