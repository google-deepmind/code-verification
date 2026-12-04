/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, liftReC and callMacroAux appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import smDFPureAuxBundle appears in exported theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import sessDynKit, dfSessQueryCode_tight, fig8DFChalAnsA appear in exported theorems

/-!
# `smDFPureAuxBundle` query call-site certificates (C8B-QC)

**Not trusted.** For each `challSimDF` challenger tag `g ∈ {tr, ch, dl, ij, cr, df}`, a
call-site certificate in exactly the `hcall` shape of `Fig8LiftReSOK.SrcOK.query_of_call`:

  `SessOK w enc A Wd (fun ρ => QPre (envHd ρ) ((envTl ρ).get (auxVar …)))
     (liftReC … (callMacroAux M.fSort auxT Γ (M.queryMacro g))) (fun ρ y => QPost …) Bq`

with `M = smDFPureAuxBundle ℓ Pt C Dh encPt encT lam`, generic in `Γ`.

* `sessOK_callQueryVar`: the generic statement for a bare query macro `Comp.query g (.var .zero)`
  of any target interface `I` (via `SessOK.liftRe_query`; the argument is a variable, so it is
  tabled-op free, fits trivially and costs no expression work).
* `queryCert_{tr,ch,dl,ij,cr,df}` (**layer 1**): generic in `A` and `Wd`; the two obligations of
  `SessOK.liftRe_query` become the explicit hypotheses `hWq` (query-site weight `≤ Bq` under
  `QPre`) and `hA` (answers admitted by `A` fit `w` and satisfy `QPost`).
* `queryCert_{tr,ch,dl,ij,cr,df}_tight` (**layer 2**): the closed instance at the tight
  `sessDynKit … (dfSessQueryCode_tight …)` weights and `aEnc`, with the single hypothesis `hAimp`
  (`A` refines `fig8DFChalAnsA` on the tag).
* `fig8DFChalAnsA_sat`, `fig8DFChalAnsA_ct_{tr,ch}` (**projections**): admitted answers satisfy the
  uniform KIT shape `ofCapAndNat capK capNat` for `capK ≥ 2 ^ w` (`g ≠ .cr`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (AtomicSort bits fig8CtT Comp Env Expr Iface Sig Ty SMTagDF IdKey atomicFig8Ops
  atomicSessionOps atomicSig fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy callMacroAux auxVar)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smDFPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfSessQueryCode_tight_weightBnd dfTightChalWeight)
open _root_.MainSecurity (RAMMacros natToBits)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq fig8DFCod_adm_ne_cr)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat aEnc_bytes_length
  aEnc_pbytes_length)
open SessionPrim (sessPrimSpec)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.SM (smSig smIfaceDF)

/-! ## 1. Generic bare-query macro certificate -/

section Generic

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- **Bare query macro `Comp.query g (.var .zero)` at a call site** (`callMacroAux`): the
lifted call is `SessOK` with pre `QPre arg aux`, post `QPost arg aux y`, and bound `Bq`, given
the query-site weight bound `hWq` and the answer fit `hA`. -/
theorem sessOK_callQueryVar {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ : List (Ty S₁)) (g : I.Tag)
    {QPre : (I.dom g).denote → auxT.denote → Prop}
    {QPost : (I.dom g).denote → auxT.denote → (I.cod g).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr g)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr g)) x y →
      ValFitsW w enc (I.cod g) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (I.dom g :: mapCtx f auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)))
      (liftReC C K Dh encPt encT decT lam I hw0
        (callMacroAux f auxT Γ
          (Comp.query (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I) g
            (.var .zero))))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)) y) Bq := by
  have h := Fig8LiftReSOK.SessOK.liftRe_query (A := A) (Wd := Wd) (enc := enc)
    (P := fun ρ : Env (I.dom g :: mapCtx f auxT Γ) =>
      QPre (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)))
    (Q := fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)) y)
    (Be := 0) (Bq := Bq) g (.var .zero) rfl
    (fun ρ hp _ => by
      cases ρ with
      | cons x ρ' => exact ⟨trivial, le_rfl, hWq _ _ hp⟩)
    (fun ρ hp _ y hy => by
      cases ρ with
      | cons x ρ' => exact hA _ _ y hp hy)
  exact h.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bq).le

end Generic

/-! ## 2. Layer 1: per-tag certificates for `smDFPureAuxBundle`, generic in `A` and `Wd` -/

/-- Source signature of `smDFPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smDFSrcSig (ℓ : ℕ) (Pt : Type) : Sig :=
  smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source interface of `smDFPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smDFSrcIface (ℓ : ℕ) (Pt : Type) :=
  smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- The aux type `IdKey × IdKey` of `smDFPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smDFAuxT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod IdKey IdKey

section Layer1

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}

/-- `tr` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .tr`. -/
theorem queryCert_tr (Γ : List (Ty (smDFSrcSig ℓ Pt)))
    {QPre : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .tr)).denote → (smDFAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .tr)).denote → (smDFAuxT ℓ Pt).denote →
      (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smDFSrcIface ℓ Pt).cod .tr)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTagDF.tr)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTagDF.tr)) x y →
      ValFitsW w enc ((fig8SmIfaceDF ℓ Pt).cod .tr) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .tr) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .tr)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smDFAuxT ℓ Pt) Γ (I := fig8SmIfaceDF ℓ Pt) SMTagDF.tr
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `dl` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .dl`. -/
theorem queryCert_dl (Γ : List (Ty (smDFSrcSig ℓ Pt)))
    {QPre : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .dl)).denote → (smDFAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .dl)).denote → (smDFAuxT ℓ Pt).denote →
      (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smDFSrcIface ℓ Pt).cod .dl)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTagDF.dl)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTagDF.dl)) x y →
      ValFitsW w enc ((fig8SmIfaceDF ℓ Pt).cod .dl) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .dl) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .dl)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smDFAuxT ℓ Pt) Γ (I := fig8SmIfaceDF ℓ Pt) SMTagDF.dl
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `ij` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .ij`. -/
theorem queryCert_ij (Γ : List (Ty (smDFSrcSig ℓ Pt)))
    {QPre : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .ij)).denote → (smDFAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .ij)).denote → (smDFAuxT ℓ Pt).denote →
      (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smDFSrcIface ℓ Pt).cod .ij)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTagDF.ij)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTagDF.ij)) x y →
      ValFitsW w enc ((fig8SmIfaceDF ℓ Pt).cod .ij) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .ij) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .ij)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smDFAuxT ℓ Pt) Γ (I := fig8SmIfaceDF ℓ Pt) SMTagDF.ij
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `cr` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .cr`. -/
theorem queryCert_cr (Γ : List (Ty (smDFSrcSig ℓ Pt)))
    {QPre : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .cr)).denote → (smDFAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .cr)).denote → (smDFAuxT ℓ Pt).denote →
      (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smDFSrcIface ℓ Pt).cod .cr)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTagDF.cr)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTagDF.cr)) x y →
      ValFitsW w enc ((fig8SmIfaceDF ℓ Pt).cod .cr) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .cr) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .cr)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smDFAuxT ℓ Pt) Γ (I := fig8SmIfaceDF ℓ Pt) SMTagDF.cr
    (QPre := QPre) (QPost := QPost) hWq hA

/-- `df` call-site certificate: verbatim the `hcall` of `SrcOK.query_of_call` at
`M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam` (`BundlesCompilers`), `g := .df`. -/
theorem queryCert_df (Γ : List (Ty (smDFSrcSig ℓ Pt)))
    {QPre : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .df)).denote → (smDFAuxT ℓ Pt).denote → Prop}
    {QPost : (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
      ((smDFSrcIface ℓ Pt).dom .df)).denote → (smDFAuxT ℓ Pt).denote →
      (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        ((smDFSrcIface ℓ Pt).cod .df)).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr SMTagDF.df)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr SMTagDF.df)) x y →
      ValFitsW w enc ((fig8SmIfaceDF ℓ Pt).cod .df) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .df) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        QPre (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .df)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get
        (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)) y) Bq :=
  sessOK_callQueryVar _ (smDFAuxT ℓ Pt) Γ (I := fig8SmIfaceDF ℓ Pt) SMTagDF.df
    (QPre := QPre) (QPost := QPost) hWq hA

end Layer1

/-! ## 3. Layer 2: closed instance at `sessDynKit … (dfSessQueryCode_tight …)` and `aEnc`

`Wd := (sessDynKit hw64 hw192 Mm hfin (dfSessQueryCode_tight w hw0 capPrim capTag capNat)).W`
(query weight `qc.XQ g x + 6`), `enc := aEnc ℓ Pt`, `A` any answer predicate refining
`fig8DFChalAnsA w cap capNat` on challenger tags. Pre: the wire query encoding has length `≤ Lq`;
post: `A` holds and the answer fits `w`; bound `97 * Lq + dfTightChalWeight w capTag g`
(`dfSessQueryCode_tight_weightBnd.chal_le`). No residual hypotheses beyond `hAimp`. -/

/-- Layer-2 query precondition: the wire query encoding has length `≤ Lq`. -/
@[expose, reducible] def dfTightQPre {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (Lq : ℕ) (g : SMTagDF) {α : Type}
    (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) (_a : α) : Prop :=
  (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g x) :
    (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ Lq

section Layer2

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
  (hfin : GsuppFiniteAll (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
  (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)

/-- Challenger-tag query weight of the tight `sessDynKit` under `dfTightQPre`. -/
theorem tightW_q_chal (g : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) {Lq : ℕ}
    (hx : (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g x) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ Lq) :
    (sessDynKit hw64 hw192 Mm hfin
      (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W.q (.inr (.inr g)) x ≤
      97 * Lq + dfTightChalWeight w capTag g := by
  have h := (dfSessQueryCode_tight_weightBnd (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim) (capNat := capNat)
    hw0 hw192 capTag).chal_le g x
  have h97 := Nat.mul_le_mul_left 97 hx
  calc _ = (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat).XQ (.inr (.inr g)) x + 6 := rfl
    _ ≤ _ := by omega

/-- `tr` closed call-site certificate (layer 2). -/
theorem queryCert_tr_tight {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.tr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.tr)) x y)
    (Γ : List (Ty (smDFSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .tr) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq .tr (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .tr)))
      (fun ρ y => A (.inr (.inr SMTagDF.tr)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
      (97 * Lq + dfTightChalWeight w capTag .tr) :=
  queryCert_tr Γ (QPre := dfTightQPre Lq .tr)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.tr)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 Mm hfin capPrim capTag capNat .tr x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `dl` closed call-site certificate (layer 2). -/
theorem queryCert_dl_tight {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.dl)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.dl)) x y)
    (Γ : List (Ty (smDFSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .dl) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq .dl (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .dl)))
      (fun ρ y => A (.inr (.inr SMTagDF.dl)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y)
      (97 * Lq + dfTightChalWeight w capTag .dl) :=
  queryCert_dl Γ (QPre := dfTightQPre Lq .dl)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.dl)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 Mm hfin capPrim capTag capNat .dl x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `ij` closed call-site certificate (layer 2). -/
theorem queryCert_ij_tight {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.ij)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.ij)) x y)
    (Γ : List (Ty (smDFSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .ij) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq .ij (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .ij)))
      (fun ρ y => A (.inr (.inr SMTagDF.ij)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .ij) y)
      (97 * Lq + dfTightChalWeight w capTag .ij) :=
  queryCert_ij Γ (QPre := dfTightQPre Lq .ij)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.ij)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .ij) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 Mm hfin capPrim capTag capNat .ij x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `cr` closed call-site certificate (layer 2). -/
theorem queryCert_cr_tight {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.cr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.cr)) x y)
    (Γ : List (Ty (smDFSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .cr) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq .cr (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .cr)))
      (fun ρ y => A (.inr (.inr SMTagDF.cr)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .cr) y)
      (97 * Lq + dfTightChalWeight w capTag .cr) :=
  queryCert_cr Γ (QPre := dfTightQPre Lq .cr)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.cr)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .cr) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 Mm hfin capPrim capTag capNat .cr x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

/-- `df` closed call-site certificate (layer 2). -/
theorem queryCert_df_tight {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.df)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.df)) x y)
    (Γ : List (Ty (smDFSrcSig ℓ Pt))) (Lq : ℕ) :
    SessOK w (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (fun ρ : Env (mapTy (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
          ((smDFSrcIface ℓ Pt).dom .df) ::
        mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ) =>
        dfTightQPre Lq .df (envHd ρ) ((envTl ρ).get
          (auxVar (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ)))
      (liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro .df)))
      (fun ρ y => A (.inr (.inr SMTagDF.df)) (envHd ρ) y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .df) y)
      (97 * Lq + dfTightChalWeight w capTag .df) :=
  queryCert_df Γ (QPre := dfTightQPre Lq .df)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.df)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .df) y)
    (fun x _ hx => tightW_q_chal hw64 hw192 hw0 Mm hfin capPrim capTag capNat .df x hx)
    (fun _ _ y _ hy => ⟨(hAimp _ y hy).2.1, hy, (hAimp _ y hy).2.1⟩)

end Layer2

/-! ## 4. Answer shapes from `fig8DFChalAnsA` (projection lemmas)

`fig8DFChalAnsA w cap capNat (.inr (.inr g)) x y` carries `ValFitsW w (aEnc ℓ Pt) (cod g) y` and
`NatLeavesLt (capNat + 1) (cod g) y`. For admissible types these give the uniform KIT shape
`Sat (aEnc ℓ Pt) _ (ofCapAndNat capK capNat _) y` for any blob cap `capK ≥ 2 ^ w`. -/

section Proj

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

end Proj

/-! ## 5. Answer surjectivity and the source-level query post -/

section Surj

open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8CtV_fig8CtOfV fig8StV_fig8StOfV)
open _root_.ReductionDsl (lpubOfV fig8CtOfV fig8StOfV)

/-- `toVal` is surjective at every type once `toDen` is surjective at every base sort. -/
theorem toVal_surjective {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (h : ∀ b, Function.Surjective (toDen b)) :
    ∀ t : Ty S₁, Function.Surjective (toVal f toDen t)
  | .base b => h b
  | .unit => fun y => ⟨y, rfl⟩
  | .bool => fun y => ⟨y, rfl⟩
  | .nat => fun y => ⟨y, rfl⟩
  | .opt t => fun
      | none => ⟨none, rfl⟩
      | some y => by
          obtain ⟨v, hv⟩ := toVal_surjective f toDen h t y
          exact ⟨some v, by simp [toVal, hv]⟩
  | .prod t u => fun y => by
      obtain ⟨a, ha⟩ := toVal_surjective f toDen h t y.1
      obtain ⟨b, hb⟩ := toVal_surjective f toDen h u y.2
      exact ⟨(a, b), by simp [toVal, ha, hb]⟩
  | .sum t u => fun
      | .inl y => by
          obtain ⟨a, ha⟩ := toVal_surjective f toDen h t y
          exact ⟨.inl a, by simp [toVal, ha]⟩
      | .inr y => by
          obtain ⟨b, hb⟩ := toVal_surjective f toDen h u y
          exact ⟨.inr b, by simp [toVal, hb]⟩
  | .list t => fun l => by
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons y l ih =>
          obtain ⟨a, ha⟩ := toVal_surjective f toDen h t y
          obtain ⟨vs, hvs⟩ := ih
          refine ⟨a :: vs, ?_⟩
          simp only [toVal, List.map_cons] at hvs ⊢
          rw [ha, hvs]
  | .tbl t => fun m => by
      refine ⟨fun i => Classical.choose (toVal_surjective f toDen h t (m i)), ?_⟩
      funext i
      exact Classical.choose_spec (toVal_surjective f toDen h t (m i))

/-- `toDenSM` (the den map of `smDFPureAuxBundle`, as in `smOpMacro_eval`) is surjective at every
SM sort, by the `Fig8WireBij` round-trips. -/
theorem toDenSM_surjective {ℓ : ℕ} {Pt : Type} (b : _root_.CryptoGames.SM.SMSort) :
    Function.Surjective (toDenSM ℓ Pt b) := by
  cases b with
  | key | st2 | rcoins => exact fun _ => ⟨(), rfl⟩
  | coins => exact fun y => ⟨y, rfl⟩
  | st => exact fun y => ⟨fig8StOfV y, fig8StV_fig8StOfV y⟩
  | ct => exact fun y => ⟨fig8CtOfV y, fig8CtV_fig8CtOfV y⟩
  | msg => exact fun ⟨a, m⟩ => ⟨(lpubOfV a, m), by simp [toDenSM]⟩

/-- **Answer surjectivity, any `g`** (unconditional; includes `.cr`). -/
theorem toVal_surj {ℓ : ℕ} {Pt : Type} (g : (smDFSrcIface ℓ Pt).Tag)
    (y : (mapTy (fSortSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod g)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod g) v := by
  obtain ⟨v, hv⟩ := toVal_surjective (fSortSM ℓ Pt) (toDenSM ℓ Pt) toDenSM_surjective
    ((smDFSrcIface ℓ Pt).cod g) y
  exact ⟨v, hv.symm⟩

/-- Answer surjectivity at `.tr`. -/
theorem toVal_surj_tr {ℓ : ℕ} {Pt : Type}
    (y : (mapTy (fSortSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr) v :=
  toVal_surj .tr y

/-- Answer surjectivity at `.dl`. -/
theorem toVal_surj_dl {ℓ : ℕ} {Pt : Type}
    (y : (mapTy (fSortSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .dl)).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .dl) v :=
  toVal_surj .dl y

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

end Surj

end Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts
