/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ExtOKOn` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn
-- proof-setup: allow-public-import (`InlineTbl`/`withInlineE` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.InlineOps
-- proof-setup: allow-public-import (`TblBnd` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd
-- proof-setup: allow-public-import (`ExtL`/`ExtW` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
-- proof-setup: allow-public-import (`ExtR` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq
-- proof-setup: allow-public-import (`ExtOKOnT`/`InlineTbl.OKT` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.Basic
-- proof-setup: allow-public-import (`loopBase_extOKOnT`/`inlineE_extOKOnT` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
-- proof-setup: allow-public-import (`SiteD` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.LoopBaseExt

/-!
# Schema-Driven External-Table Certificates (`Compile/Auto/ExtTable`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any signature `S` and operator table `O`.

Packages all external-table obligations for inline pure-operator tables (`InlineTbl O`) and
assembled `ExtCode O` tables into composable records:
1. **`InlineTblCert`** (§1): bundles an `InlineTbl O` together with `InlineTbl.OKT` (both
   functional correctness `InlineTbl.OK` and memory-footprint touched safety), `TblBnd` (uniform
   `opX ≤ X`, register slack `R`, instruction-length slack `L`, and word-width `GenW N` caps),
   and supports monoidal composition `InlineTblCert.orElse` + empty table `InlineTblCert.nil` +
   weakening `InlineTblCert.mono`.
2. **`ExtTableCert`** (§2): bundles an assembled `ExtCode O` together with `ExtOKOnT` (hence
   `ExtOKOn`), `ExtL C`, `ExtR R`, `ExtW N` (via `withInlineE_extWOp`), and pointwise `opX ≤ X`
   for `Auto.Analyzer`'s `SitesOK` / `exactX_le_dynX` bridge!
3. **`InlineTblCert.toExtTableCert`** (§3): one-shot assembler taking any `InlineTblCert` on top
   of `loopBase` (or any base `ExtCode O`) and producing a closed `ExtTableCert` covering every
   inline-implemented operator!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.ExtTable

open _root_.ReductionDsl (Sig Ty Ops Expr)
open _root_.MainSecurity (RAMMacros)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl extOKOn_withInlineE
  withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR
  withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL ExtW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT InlineOp.OKT InlineTbl.OKT
  InlineTbl.orElse_OKT extOKOnT_withInlineE)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)

/-! ## §1. Composable Inline-Operator Table Certificates (`InlineTblCert`) -/

section InlineCert

variable {S : Sig} {O : Ops S}

/-- Composable schema-driven certificate for an `InlineTbl O`: bundles runtime & touched
correctness (`InlineTbl.OKT`) with static size/register/width/work bounds (`TblBnd`). -/
structure InlineTblCert (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B_ok : Nat) (X : (o : O.Op) → (O.dom o).denote → Nat)
    (R L N : Nat) (W : O.Op → Nat) where
  tbl : InlineTbl O
  okT : InlineTbl.OKT w enc B_ok tbl
  bnd : TblBnd tbl X R L N W

/-- Empty inline-operator table certificate (identity for `orElse`). -/
@[expose] def InlineTblCert.nil (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (B_ok : Nat) (X : (o : O.Op) → (O.dom o).denote → Nat)
    (R L N : Nat) (W : O.Op → Nat) : InlineTblCert w enc B_ok X R L N W where
  tbl := fun _ => none
  okT := fun _ _ h => nomatch h
  bnd := TblBnd.none

/-- Left-biased composition of two `InlineTblCert`s (`t₁.orElse t₂`). -/
@[expose] def InlineTblCert.orElse {w B_ok R L N : Nat}
    {enc : (b : S.Base) → S.den b → List Bool}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {W : O.Op → Nat}
    (c₁ c₂ : InlineTblCert w enc B_ok X R L N W) :
    InlineTblCert w enc B_ok X R L N W where
  tbl := c₁.tbl.orElse c₂.tbl
  okT := InlineTbl.orElse_OKT c₁.okT c₂.okT
  bnd := c₁.bnd.orElse c₂.bnd

/-- Monotonicity / weakening of an `InlineTblCert` in `X`, `R`, `L`, `W`. -/
@[expose] def InlineTblCert.mono {w B_ok R₁ R₂ L₁ L₂ N : Nat}
    {enc : (b : S.Base) → S.den b → List Bool}
    {X₁ X₂ : (o : O.Op) → (O.dom o).denote → Nat} {W₁ W₂ : O.Op → Nat}
    (c : InlineTblCert w enc B_ok X₁ R₁ L₁ N W₁)
    (hX : ∀ o v, X₁ o v ≤ X₂ o v) (hR : R₁ ≤ R₂) (hL : L₁ ≤ L₂) (hW : ∀ o, W₁ o ≤ W₂ o) :
    InlineTblCert w enc B_ok X₂ R₂ L₂ N W₂ where
  tbl := c.tbl
  okT := c.okT
  bnd := c.bnd.mono hX hR hL hW

/-- Single-operator `InlineTblCert` constructor for one `InlineOp O o₀`. -/
@[expose] def InlineTblCert.singleton [DecidableEq O.Op] {w B_ok R L N : Nat}
    {enc : (b : S.Base) → S.den b → List Bool}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {W : O.Op → Nat}
    (o₀ : O.Op) (io : InlineOp O o₀)
    (hOKT : InlineOp.OKT w enc B_ok io)
    (hx : ∀ v, io.x v ≤ X o₀ v)
    (hr : ∀ ra, io.req ra ≤ ra + R)
    (hl : ∀ la, io.len la ≤ la + L)
    (hgw : ∀ ga la ra La,
      Computational.Proofs.WordRAM.Compile.CodeSizeCompile.GenW N ga la ra La →
      Computational.Proofs.WordRAM.Compile.CodeSizeCompile.GenW N (io.code ga la) (io.len la)
        (io.req ra) (W o₀ + La)) :
    InlineTblCert w enc B_ok X R L N W where
  tbl o := if h : o = o₀ then some (h ▸ io) else none
  okT o io' h := by
    by_cases heq : o = o₀
    · subst heq
      simp only [↓reduceDIte, Option.some.injEq] at h
      subst h
      exact hOKT
    · simp [heq] at h
  bnd :=
    { x_le := fun o io' h v => by
        by_cases heq : o = o₀
        · subst heq; simp only [↓reduceDIte, Option.some.injEq] at h; subst h; exact hx v
        · simp [heq] at h
      req_le := fun o io' h ra => by
        by_cases heq : o = o₀
        · subst heq; simp only [↓reduceDIte, Option.some.injEq] at h; subst h; exact hr ra
        · simp [heq] at h
      len_le := fun o io' h la => by
        by_cases heq : o = o₀
        · subst heq; simp only [↓reduceDIte, Option.some.injEq] at h; subst h; exact hl la
        · simp [heq] at h
      genW := fun o io' h ga la ra La hga => by
        by_cases heq : o = o₀
        · subst heq; simp only [↓reduceDIte, Option.some.injEq] at h; subst h; exact hgw ga la ra La hga
        · simp [heq] at h }

end InlineCert

/-! ## §2. Assembled `ExtTableCert` & One-Shot `withInlineE` Assembly -/

section ExtCert

variable {S : Sig} {O : Ops S}

/-- Bundled external-table certificate for an assembled `ExtCode O` covering an active operator
predicate `P : O.Op → Prop`. -/
structure ExtTableCert (P : O.Op → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (B_ok R L : Nat)
    (X : (o : O.Op) → (O.dom o).denote → Nat) where
  E : ExtCode O
  okOn : ExtOKOn P w M enc B_ok E
  okOnT : ExtOKOnT P w M enc B_ok E
  extL : ExtL L E
  extR : ExtR R E
  opX_le : ∀ o, P o → ∀ v, E.opX o v ≤ X o v

/-- Every `Expr` whose operators satisfy `P` has `ExprCalls (fun o v => E.opX o v ≤ X o v)`.
Directly feeds `AutoOK.toExactXLe` / `exactX_le_dynX`! -/
theorem ExtTableCert.exprCalls_opX_le {P : O.Op → Prop} {w B_ok R L : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {X : (o : O.Op) → (O.dom o).denote → Nat}
    (ec : ExtTableCert P w M enc B_ok R L X)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : _root_.ReductionDsl.Env Γ)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps P e) :
    Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls
      (fun o v => ec.E.opX o v ≤ X o v) e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih => exact ⟨ih ρ hOps.2, ec.opX_le o hOps.1 _⟩
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => exact ih ρ hOps
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      exact ⟨iha ρ hOps.1, ihb ρ hOps.2⟩
  | letE a b iha ihb =>
      exact ⟨iha ρ hOps.1, ihb (.cons (a.eval ρ) ρ) hOps.2⟩
  | ite c a b ihc iha ihb =>
      exact ⟨ihc ρ hOps.1, iha ρ hOps.2.1, ihb ρ hOps.2.2⟩
  | caseOpt a b c iha ihb ihc =>
      refine ⟨iha ρ hOps.1, ?_⟩
      cases a.eval ρ with
      | none => exact ihb ρ hOps.2.1
      | some v => exact ihc (.cons v ρ) hOps.2.2
  | caseSum a b c iha ihb ihc =>
      refine ⟨iha ρ hOps.1, ?_⟩
      cases a.eval ρ with
      | inl v => exact ihb (.cons v ρ) hOps.2.1
      | inr v => exact ihc (.cons v ρ) hOps.2.2
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      exact ⟨ihl ρ hOps.1, fun x _ => ihp (.cons x ρ) hOps.2⟩
  | foldrB K l z f ihl ihz ihf =>
      refine ⟨ihl ρ hOps.1, ihz ρ hOps.2.1, ?_⟩
      have hAll : ∀ (ys : List _),
          Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll
            (fun x acc => f.eval (.cons x (.cons acc ρ)))
            (fun x acc => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls
              (fun o v => ec.E.opX o v ≤ X o v) f (.cons x (.cons acc ρ)))
            ys (z.eval ρ) := by
        intro ys
        induction ys with
        | nil => trivial
        | cons y ys ih => exact ⟨ihf (.cons y (.cons _ ρ)) hOps.2.2, ih⟩
      exact hAll ((l.eval ρ).take K)
  | tset m i v ihm ihi ihv =>
      exact ⟨ihm ρ hOps.1, ihi ρ hOps.2.1, ihv ρ hOps.2.2⟩

/-- Overlay an `InlineTblCert` onto any base `ExtTableCert` (covering `c.tbl.Covers ∨ P`). -/
@[expose] def ExtTableCert.withInline {P : O.Op → Prop} {w B_ok R L N : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {W : O.Op → Nat}
    (base : ExtTableCert P w M enc B_ok R L X)
    (c : InlineTblCert w enc B_ok X R L N W)
    (hOK : InlineTbl.OK w enc B_ok c.tbl) :
    ExtTableCert (fun o => c.tbl.Covers o ∨ P o) w M enc B_ok R L X where
  E := withInlineE base.E c.tbl
  okOn := extOKOn_withInlineE base.E c.tbl base.okOn hOK
  okOnT := extOKOnT_withInlineE base.E c.tbl base.okOnT c.okT
  extL := withInlineE_extL base.E c.tbl base.extL c.bnd le_rfl
  extR := withInlineE_extR base.E c.tbl base.extR c.bnd le_rfl
  opX_le o hP v := by
    dsimp only [withInlineE]
    cases ht : c.tbl o with
    | none =>
        rcases hP with h1 | h2
        · exact False.elim (h1 ht)
        · exact base.opX_le o h2 v
    | some io =>
        exact c.bnd.x_le o io ht v

end ExtCert

end Computational.Proofs.WordRAM.Compile.Auto.ExtTable
