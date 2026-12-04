/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, liftReC and callMacroAux appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import smPureAuxBundle appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8ChalAnsA_at and fig8CapNat appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8QC and fig8PrimCap appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import f8SessQueryCode_opCap appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit appears in exported theorems
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `smPureAuxBundle` query call-site certificates (`ChallSimQueryCerts`)

**Not trusted.** Non-`DF` mirror of `ChallSimDFQueryCerts` for `challSim` / `privRedB`
(`#40 SESS-FIG8-1`, `#41 SESS-FIG8-2`): for each `Fig8G` challenger tag `g ∈ {tr, ch, dl, ij, cr}`,
provides a call-site certificate in verbatim the `hcall` shape of `Fig8LiftReSOK.SrcOK.query_of_call`:

  `SessOK w enc A Wd (fun ρ => QPre (envHd ρ) ((envTl ρ).get (auxVar …)))
     (liftReC … (callMacroAux M.fSort auxT Γ (M.queryMacro g))) (fun ρ y => QPost …) Bq`

with `M = smPureAuxBundle ℓ Pt C Dh encPt encT lam`, generic in `Γ`.

* `queryCert_{tr,ch,dl,ij,cr}` (**layer 1**): generic in `A` and `Wd`, reusing
  `ChallSimDFQueryCerts.sessOK_callQueryVar` directly with explicit `hWq` and `hA` hypotheses.
* `f8TightChalWeight`, `f8ChalQC_tight_XQ_le`, `f8SessQueryCode_tight_weightBnd`: tight `XQ + 6`
  bounds across all 5 tags of `f8ChalQC_tight` (`68 * capTag g₀ + w + 6000` on `g₀ ≠ .cr` and
  `39000 * capTag .cr + w + 60000` on `.cr` at `w ≤ 192`).
* `queryCert_{tr,ch,dl,ij,cr}_tight_at` & `queryCert_{tr,ch,dl,ij,cr}_tight` (**layer 2**):
  closed instances at `sessDynKit hw64 hw192 RAMMacros.none hfin (fig8QC …)` weights and `aEnc`,
  with the single hypothesis `hAimp` (`A` refines
  `fig8ChalAnsA_at w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat` on the tag).
* `fig8ChalAnsA_sat`, `fig8ChalAnsA_ct_{tr,ch}`, `toVal_surj*`, `queryPost_src_{tr,ch,dl,ij}`
  (**layer 3 projections & source-level query posts**): admitted answers satisfy the uniform KIT
  shape `ofCapAndNat capK capNat` for `capK ≥ 2 ^ w` (`g ≠ .cr`) and lift back across `toVal`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp Env Iface IdKey SMTag Sig Ty atomicFig8Ops atomicSessionOps atomicSig
  fig8CtT fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy toVal)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat flatTimeConst prefixedFlatSer prefixedFlatSer_time_le
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (sessOK_callQueryVar toDenSM_surjective toVal_surjective)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr fig8CapNat fig8ChalAnsA_at
  fig8Cod_adm_ne_cr fig8CrRawT fig8CrRawT_adm)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8QC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (layConst65 layConst65_sLayPt_eq ndesTD65
  sLayPtC65)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (crPostExpr_cost_le
  flatTimeUpper layK_sLayPt_eq sLayPtK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35 f8SessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open SessionPrim (sessPrimSpec)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (smIface smSig)

/-! ## 1. Layer 1: per-tag certificates for `smPureAuxBundle`, generic in `A` and `Wd` -/

/-- Source signature of `smPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smSrcSig (ℓ : ℕ) (Pt : Type) : Sig :=
  smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source interface of `smPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smSrcIface (ℓ : ℕ) (Pt : Type) :=
  smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- The aux type `IdKey × IdKey` of `smPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smAuxT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod IdKey IdKey

section Layer1

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}

/-- `tr` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .tr`. -/
theorem queryCert_tr (Γ : List (Ty (smSrcSig ℓ Pt)))
    {QPre : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .tr)).denote → (smAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .tr)).denote → (smAuxT ℓ Pt).denote →
      (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smSrcIface ℓ Pt).cod .tr)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTag.tr)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTag.tr)) x y →
      ValFitsW w enc ((fig8SmIface ℓ Pt).cod .tr) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .tr) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .tr)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smAuxT ℓ Pt) Γ (I := fig8SmIface ℓ Pt) SMTag.tr
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `dl` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .dl`. -/
theorem queryCert_dl (Γ : List (Ty (smSrcSig ℓ Pt)))
    {QPre : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .dl)).denote → (smAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .dl)).denote → (smAuxT ℓ Pt).denote →
      (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smSrcIface ℓ Pt).cod .dl)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTag.dl)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTag.dl)) x y →
      ValFitsW w enc ((fig8SmIface ℓ Pt).cod .dl) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .dl) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .dl)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smAuxT ℓ Pt) Γ (I := fig8SmIface ℓ Pt) SMTag.dl
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `ij` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .ij`. -/
theorem queryCert_ij (Γ : List (Ty (smSrcSig ℓ Pt)))
    {QPre : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .ij)).denote → (smAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .ij)).denote → (smAuxT ℓ Pt).denote →
      (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smSrcIface ℓ Pt).cod .ij)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTag.ij)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTag.ij)) x y →
      ValFitsW w enc ((fig8SmIface ℓ Pt).cod .ij) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .ij) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .ij)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smAuxT ℓ Pt) Γ (I := fig8SmIface ℓ Pt) SMTag.ij
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `cr` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .cr`. -/
theorem queryCert_cr (Γ : List (Ty (smSrcSig ℓ Pt)))
    {QPre : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .cr)).denote → (smAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smSrcIface ℓ Pt).dom .cr)).denote → (smAuxT ℓ Pt).denote →
      (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smSrcIface ℓ Pt).cod .cr)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTag.cr)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTag.cr)) x y →
      ValFitsW w enc ((fig8SmIface ℓ Pt).cod .cr) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .cr) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .cr)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smAuxT ℓ Pt) Γ (I := fig8SmIface ℓ Pt) SMTag.cr
    (QPre := QPre) (QPost := QPost) hWq hA

end Layer1

/-! ## 2. Tight `XQ + 6` query-weight bounds for `f8ChalQC_tight` / `f8SessQueryCode_tight` -/

/-- Per-tag challenger weight for `f8ChalQC_tight35` (`68 * capTag g₀ + w + 6000` on
`.tr | .ch | .dl | .ij`, and `8700 * capTag .cr + w + 60000` on `.cr` at `w ≤ 192` via `bPost w = 35`). -/
@[expose] def f8TightChalWeight (w : ℕ) (capTag : SMTag → ℕ) : SMTag → ℕ
  | .cr => 8700 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

private theorem flatTimeConst_le_upper_local {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π
      simp only [flatTimeConst, flatTimeUpper]
      omega
  | .opt t, π => by
      have h1 := navCode_length_le π
      have h2 := flatTimeConst_le_upper_local t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper_local t (π ++ [false])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have h0 := navCode_length_le π
      have h1 := flatTimeConst_le_upper_local t (π ++ [true])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

private theorem f8ChalQC_tight_XQ_le_ne_cr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (capTag : SMTag → ℕ) (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (hC65 : sLayPtC65 ((fig8SmIface ℓ Pt).cod g₀) ≤ 2000)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hSer : (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
      48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000) :
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12 + 6 ≤
      97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ := by
  intro S0 hnt Lx
  have ha := fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne
  let L := sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt
  have hL65 : layConst65 L ≤ 2000 := by
    dsimp only [L]
    rw [layConst65_sLayPt_eq _ _ ha]
    exact hC65
  have hwgt : f8TightChalWeight w capTag g₀ = 68 * capTag g₀ + w + 6000 := by
    cases g₀ <;> first | rfl | exact absurd rfl hne
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD65 L w (capTag g₀) + 12 + 6 ≤ _
  dsimp only [S0, Lx, ndesTD65]
  rw [hwgt]
  omega

/-- Tight `XQ + 6` bound across all 5 tags of `f8ChalQC_tight35` (`97 * |encode q|` slope across all
tags; `.cr` uses `bPost w * ePost.cost = 35 * ePost.cost` in `OuterDFChalAt.f8ChalQC_at`, giving
`≤ 8700 * capTag .cr + w + 60000` at `w ≤ 192`). -/
theorem f8ChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTag → ℕ) (g₀ : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ := by
  let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have hSer : S0.time x ≤
      48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fig8SmChalPrefix g₀) ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀) x
    have hc : flatTimeConst ((fig8SmIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper_local ((fig8SmIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  cases g₀ with
  | tr =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .tr (by decide)
        (by simp only [sLayPtC65]; omega) x hSer
  | ch =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .ch (by decide)
        (by simp only [sLayPtC65]; omega) x hSer
  | dl =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .dl (by decide)
        (by simp only [sLayPtC65]; omega) x hSer
  | ij =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .ij (by decide)
        (by simp only [sLayPtC65]; omega) x hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by
        cases x <;> rfl
      have hK : sLayPtK (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) ≤ 3000 := by
        simp only [sLayPtK]
        omega
      let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .cr
      let Lcr := sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      have hlayK : layK Lcr ≤ 3000 := by
        dsimp only [Lcr]
        rw [layK_sLayPt_eq _ _ fig8CrRawT_adm]
        exact hK
      have hndes : ndesTD Lcr w Lx ≤ 3001 * Lx + 3001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK Lcr + 1) * (Lx + 1) ≤ 3001 * (Lx + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hb : bPost w = 35 := by unfold bPost; split_ifs; rfl
      have hcost := crPostExpr_cost_le (ℓ := ℓ) (Pt := Pt) (capTag .cr)
      have hpost : bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost ≤
          5600 * capTag .cr + 7000 := by
        rw [hb]
        have hm2 := Nat.mul_le_mul_left 35 hcost
        omega
      change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD Lcr w Lx + 12 +
        bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost + 6 + 6 ≤
        97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        (8700 * capTag .cr + w + 60000)
      dsimp only [Lx] at hndes ⊢
      omega

/-- Closed challenger `XQ + 6` bound for `f8SessQueryCode_opCap`. -/
theorem f8SessQueryCode_opCap_chal_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ)
    (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ :=
  f8ChalQC_tight_XQ_le hw0 hw192 capTag g₀ x

/-! ## 3. Layer 2: closed instance at `sessDynKit … (fig8QC …)` and `aEnc` -/

/-- Layer-2 query precondition: the wire query encoding has length `≤ Lq`. -/
@[expose, reducible] def f8TightQPre {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (Lq : ℕ) (g : SMTag) {α : Type}
    (x : ((fig8SmIface ℓ Pt).dom g).denote) (_a : α) : Prop :=
  (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g x) :
    (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ Lq

section Layer2

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)

/-- Challenger-tag query weight of `sessDynKit … (f8SessQueryCode_opCap …)` under `f8TightQPre`. -/
theorem tightW_q_chal_at (Mm : RAMMacros)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ)
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) {Lq : ℕ}
    (hx : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ Lq) :
    (sessDynKit hw64 hw192 Mm hfin
      (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat)).W.q (.inr (.inr g)) x ≤
      97 * Lq + f8TightChalWeight w capTag g := by
  have h := f8SessQueryCode_opCap_chal_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capNat := capNat) hw0 hw192 capOp capTag g x
  have h97 := Nat.mul_le_mul_left 97 hx
  calc _ = (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capOp capTag capNat).XQ (.inr (.inr g)) x + 6 := rfl
    _ ≤ _ := by omega

/-- Challenger-tag query weight of `sessDynKit hw64 hw192 RAMMacros.none hfin (fig8QC …)` under
`f8TightQPre`. -/
theorem tightW_q_chal {n q : ℕ}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) {Lq : ℕ}
    (hx : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ Lq) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W.q (.inr (.inr g)) x ≤
      97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) g :=
  tightW_q_chal_at hw64 hw192 hw0 RAMMacros.none hfin
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap ℓ) (fig8AnsCap ℓ q n)
    fig8CapNat g x hx

/-- `tr` closed call-site certificate (layer 2, at `fig8QC` and `RAMMacros.none`). -/
theorem queryCert_tr_tight {n q : ℕ}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (hAimp : ∀ x y, A (.inr (.inr SMTag.tr)) x y →
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat (.inr (.inr SMTag.tr)) x y)
    (Γ : List (Ty (smSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .tr) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        f8TightQPre Lq .tr (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .tr)))
      (fun ρ y => A (.inr (.inr SMTag.tr)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .tr) y)
      (97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) .tr) :=
  queryCert_tr Γ (QPre := f8TightQPre Lq .tr)
    (QPost := fun x _ y => A (.inr (.inr SMTag.tr)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .tr) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 hfin .tr x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `dl` closed call-site certificate (layer 2, at `fig8QC` and `RAMMacros.none`). -/
theorem queryCert_dl_tight {n q : ℕ}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (hAimp : ∀ x y, A (.inr (.inr SMTag.dl)) x y →
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat (.inr (.inr SMTag.dl)) x y)
    (Γ : List (Ty (smSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .dl) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        f8TightQPre Lq .dl (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .dl)))
      (fun ρ y => A (.inr (.inr SMTag.dl)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .dl) y)
      (97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) .dl) :=
  queryCert_dl Γ (QPre := f8TightQPre Lq .dl)
    (QPost := fun x _ y => A (.inr (.inr SMTag.dl)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .dl) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 hfin .dl x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `ij` closed call-site certificate (layer 2, at `fig8QC` and `RAMMacros.none`). -/
theorem queryCert_ij_tight {n q : ℕ}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (hAimp : ∀ x y, A (.inr (.inr SMTag.ij)) x y →
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat (.inr (.inr SMTag.ij)) x y)
    (Γ : List (Ty (smSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .ij) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        f8TightQPre Lq .ij (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .ij)))
      (fun ρ y => A (.inr (.inr SMTag.ij)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ij) y)
      (97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) .ij) :=
  queryCert_ij Γ (QPre := f8TightQPre Lq .ij)
    (QPost := fun x _ y => A (.inr (.inr SMTag.ij)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ij) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 hfin .ij x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `cr` closed call-site certificate (layer 2, at `fig8QC` and `RAMMacros.none`). -/
theorem queryCert_cr_tight {n q : ℕ}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (hAimp : ∀ x y, A (.inr (.inr SMTag.cr)) x y →
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat (.inr (.inr SMTag.cr)) x y)
    (Γ : List (Ty (smSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W
      (fun ρ : Env (mapTy (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smSrcIface ℓ Pt).dom .cr) ::
        mapCtx (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ) =>
        f8TightQPre Lq .cr (envHd ρ) ((envTl ρ).get
          (auxVar (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (smPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smAuxT ℓ Pt) Γ
          ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .cr)))
      (fun ρ y => A (.inr (.inr SMTag.cr)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .cr) y)
      (97 * Lq + f8TightChalWeight w (fig8AnsCap ℓ q n) .cr) :=
  queryCert_cr Γ (QPre := f8TightQPre Lq .cr)
    (QPost := fun x _ y => A (.inr (.inr SMTag.cr)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .cr) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 hfin .cr x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

end Layer2

/-! ## 4. Answer shapes from `fig8ChalAnsA_at` (projection lemmas) -/

section Proj

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

end Proj

/-! ## 5. Answer surjectivity and the source-level query post -/

section Surj

/-- **Answer surjectivity, any `g`** (unconditional; includes `.cr`). -/
theorem toVal_surj {ℓ : ℕ} {Pt : Type} (g : (smSrcIface ℓ Pt).Tag)
    (y : (mapTy (fSortSM ℓ Pt) ((smSrcIface ℓ Pt).cod g)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smSrcIface ℓ Pt).cod g) v := by
  obtain ⟨v, hv⟩ := toVal_surjective (fSortSM ℓ Pt) (toDenSM ℓ Pt) toDenSM_surjective
    ((smSrcIface ℓ Pt).cod g) y
  exact ⟨v, hv.symm⟩

/-- Answer surjectivity at `.tr`. -/
theorem toVal_surj_tr {ℓ : ℕ} {Pt : Type}
    (y : (mapTy (fSortSM ℓ Pt) ((smSrcIface ℓ Pt).cod .tr)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smSrcIface ℓ Pt).cod .tr) v :=
  toVal_surj .tr y

/-- Answer surjectivity at `.dl`. -/
theorem toVal_surj_dl {ℓ : ℕ} {Pt : Type}
    (y : (mapTy (fSortSM ℓ Pt) ((smSrcIface ℓ Pt).cod .dl)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smSrcIface ℓ Pt).cod .dl) v :=
  toVal_surj .dl y

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

end Surj

end Computational.Proofs.WordRAM.Session.ChallSimQueryCerts
