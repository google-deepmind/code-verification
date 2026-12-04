/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.IoWork  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Mathlib.Order.Lattice.Nat

/-!
# Shared Core `dynX`, `compUnInl`, `inlR`, `OpFreeExpr`, & `renameM` Transport (`AutoCompHaltedPrefixDynXCoreBase`)

Consolidates the generic dynamic site-work (`dynX`), `exprWork`, `wireEval`, `OpFreeExpr`,
`compUnInl`, `Comp.inlR`, and `Comp.renameM` transport lemmas shared across
`HaltedPrefixSOKD`, `HaltedPrefixDynXBounds`, `HaltedPrefixDynXKi`, `HaltedPrefixDynXLocalSmAux`,
and `HaltedPrefixReachSOKDBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML consumeFirstML findML foldML
  iterM liftRen mapML)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl TEmbed
  guardQ liftE qFree simulateQ_anyML simulateQ_consumeFirstML simulateQ_findML simulateQ_foldML
  simulateQ_iterM simulateQ_mapML)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl)

theorem foldrAll_true {α β : Type} (f : α → β → β) {P : α → β → Prop}
    (hP : ∀ x b, P x b) :
    ∀ (xs : List α) (z : β),
      foldrAll f P xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hP x _, foldrAll_true f hP xs z⟩

theorem exprCalls_true_all {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true_all a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true_all a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_true_all a ρ, exprCalls_true_all b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true_all a ρ, exprCalls_true_all b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_true_all c ρ, exprCalls_true_all a ρ, exprCalls_true_all b ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨exprCalls_true_all e ρ, by
        cases e.eval ρ with
        | none => exact exprCalls_true_all n ρ
        | some v => exact exprCalls_true_all s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨exprCalls_true_all e ρ, by
        cases e.eval ρ with
        | inl a => exact exprCalls_true_all l (.cons a ρ)
        | inr b => exact exprCalls_true_all r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_true_all l ρ, fun x _ => exprCalls_true_all q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_true_all l ρ, exprCalls_true_all z ρ,
        foldrAll_true _ (fun x acc => exprCalls_true_all f (.cons x (.cons acc ρ))) _ _⟩

theorem sitesOK_true_all {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ => trivial
  | _, _, .bind c k, ρ => ⟨sitesOK_true_all A c ρ, fun x _ => sitesOK_true_all A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => ⟨trivial, fun _ => sitesOK_true_all A c ρ, fun _ => sitesOK_true_all A d ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | none => exact sitesOK_true_all A n ρ
        | some v => exact sitesOK_true_all A s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | inl a => exact sitesOK_true_all A l (.cons a ρ)
        | inr b => exact sitesOK_true_all A r (.cons b ρ)⟩
  | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, _ => trivial
  | _, _, .iter _ _ body, ρ => ⟨trivial, fun _ _ a _ => sitesOK_true_all A body (.cons a ρ)⟩
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ =>
      ⟨trivial, fun x _ => sitesOK_true_all A p (.cons x ρ)⟩
  | _, _, .consumeFirstM _ _ p _, ρ =>
      ⟨trivial, fun x _ => ⟨sitesOK_true_all A p (.cons x ρ), trivial⟩⟩
  | _, _, .foldM _ _ _ f, ρ =>
      ⟨trivial, trivial, fun _ _ x _ acc _ => sitesOK_true_all A f (.cons x (.cons acc ρ))⟩

@[expose] def siteDInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (W : SiteD O₁ I) : SiteD (Ops.sum O₁ O₂) I where
  f o x := match o, x with | Sum.inl o₁, x => W.f o₁ x | Sum.inr _, _ => 0
  s := W.s
  q := W.q

theorem exprUnInl_eval' {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e)
      (ρ : Env Γ),
      (exprUnInl e h).eval ρ = e.eval ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op (Sum.inl o₁) a, h, ρ =>
      congrArg (O₁.eval o₁) (exprUnInl_eval' (t := O₁.dom o₁) a h.2 ρ)
  | _, _, .op (Sum.inr _) _, h, _ => nomatch h.1
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h ρ]
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h.1 ρ, exprUnInl_eval' b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h.1 ρ, exprUnInl_eval' b h.2]
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' c h.1 ρ, exprUnInl_eval' a h.2.1 ρ,
        exprUnInl_eval' b h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [exprUnInl_eval' n h.2.1 ρ, exprUnInl_eval' s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [exprUnInl_eval' l h.2.1, exprUnInl_eval' r h.2.2]
  | _, _, .findB _ l p, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact exprUnInl_eval' p h.2 (.cons x ρ)
  | _, _, .anyB _ l p, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact exprUnInl_eval' p h.2 (.cons x ρ)
  | _, _, .mapB _ l f, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact exprUnInl_eval' f h.2 (.cons x ρ)
  | _, _, .foldrB _ l z f, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ]
      congr 1; funext x acc; exact exprUnInl_eval' f h.2.2 (.cons x (.cons acc ρ))

theorem exprWork_exprUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (W : SiteD O₁ I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e)
      (ρ : Env Γ),
      exprWork W.f (exprUnInl e h) ρ = exprWork (siteDInl W).f e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op (Sum.inl o₁) a, h, ρ => by
      have h1 := exprWork_exprUnInl (t := O₁.dom o₁) W a h.2 ρ
      have h2 := exprUnInl_eval' (t := O₁.dom o₁) a h.2 ρ
      dsimp only [exprUnInl, exprWork, siteDInl, Ops.sum] at h1 h2 ⊢
      rw [h1, h2]
      rfl
  | _, _, .op (Sum.inr _) _, h, _ => nomatch h.1
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprWork_exprUnInl W a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W a h.1 ρ, exprWork_exprUnInl W b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W a h.1 ρ, exprUnInl_eval' a h.1 ρ,
        exprWork_exprUnInl W b h.2]
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W c h.1 ρ, exprWork_exprUnInl W a h.2.1 ρ,
        exprWork_exprUnInl W b h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' e h.1 ρ, exprWork_exprUnInl W e h.1 ρ]
      cases e.eval ρ <;> simp [exprWork_exprUnInl W n h.2.1 ρ, exprWork_exprUnInl W s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' e h.1 ρ, exprWork_exprUnInl W e h.1 ρ]
      cases e.eval ρ <;> simp [exprWork_exprUnInl W l h.2.1, exprWork_exprUnInl W r h.2.2]
  | _, _, .findB _ l p, h, ρ | _, _, .anyB _ l p, h, ρ | _, _, .mapB _ l p, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' l h.1 ρ, exprWork_exprUnInl W l h.1 ρ]
      congr 1
      unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
      congr 1; apply List.map_congr_left
      intro x _; exact exprWork_exprUnInl W p h.2 (.cons x ρ)
  | _, _, .foldrB _ l z g, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ,
        exprWork_exprUnInl W l h.1 ρ, exprWork_exprUnInl W z h.2.1 ρ]
      have hfold : ∀ (xs : List _) (z0 : _),
          Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            (fun x a => (exprUnInl g h.2.2).eval (.cons x (.cons a ρ)))
            (fun x a => exprWork W.f (exprUnInl g h.2.2) (.cons x (.cons a ρ))) xs z0 =
          Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            (fun x a => g.eval (.cons x (.cons a ρ)))
            (fun x a => exprWork (siteDInl W).f g (.cons x (.cons a ρ))) xs z0 := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro z0
            have hf_eq :
                xs.foldr (fun x' a => (exprUnInl g h.2.2).eval (.cons x' (.cons a ρ))) z0 =
                xs.foldr (fun x' a => g.eval (.cons x' (.cons a ρ))) z0 := by
              congr 1; funext x' a; exact exprUnInl_eval' g h.2.2 (.cons x' (.cons a ρ))
            dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX]
            rw [ih z0, hf_eq, exprWork_exprUnInl W g h.2.2]
      rw [hfold]

theorem wireEval_compUnInl' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp cm)
      (ρ : Env Γ),
      wireEval (compUnInl cm h) ρ = wireEval cm ρ
  | _, _, .ret e, h, ρ => by simp [compUnInl, wireEval, exprUnInl_eval' e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, wireEval, wireEval_compUnInl' c h.1 ρ]
      congr 1; funext x; exact wireEval_compUnInl' k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' b h.1 ρ]
      split <;> simp [wireEval_compUnInl' c h.2.1 ρ, wireEval_compUnInl' d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [wireEval_compUnInl' n h.2.1 ρ, wireEval_compUnInl' s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [wireEval_compUnInl' l h.2.1, wireEval_compUnInl' r h.2.2]
  | _, _, .sample _ e, h, ρ => by dsimp only [compUnInl, wireEval]; rw [exprUnInl_eval' e h ρ]
  | _, _, .query _ e, h, ρ => by dsimp only [compUnInl, wireEval]; rw [exprUnInl_eval' e h ρ]
  | _, _, .iter _ e body, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      congr 1; funext a; exact wireEval_compUnInl' body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact wireEval_compUnInl' p h.2 (.cons x ρ)
  | _, _, .anyM _ l p, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact wireEval_compUnInl' p h.2 (.cons x ρ)
  | _, _, .mapM _ l p, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact wireEval_compUnInl' p h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ]
      congr 1
      · funext x; exact wireEval_compUnInl' p h.2.1 (.cons x ρ)
      · funext x; exact exprUnInl_eval' mk h.2.2 (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ]
      congr 1; funext x acc; exact wireEval_compUnInl' f h.2.2 (.cons x (.cons acc ρ))

theorem dynX_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O₁ I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp cm)
      (ρ : Env Γ),
      dynX A W (compUnInl cm h) ρ = dynX A (siteDInl W) cm ρ
  | _, _, .ret e, h, ρ => exprWork_exprUnInl W e h ρ
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, dynX, dynX_compUnInl A W c h.1 ρ, wireEval_compUnInl' c h.1 ρ]
      congr 3; funext x; exact dynX_compUnInl A W k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W b h.1 ρ, exprUnInl_eval' b h.1 ρ,
        dynX_compUnInl A W c h.2.1 ρ, dynX_compUnInl A W d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [dynX_compUnInl A W n h.2.1 ρ, dynX_compUnInl A W s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [dynX_compUnInl A W l h.2.1, dynX_compUnInl A W r h.2.2]
  | _, _, .sample _ e, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h ρ, exprUnInl_eval' e h ρ, siteDInl]
  | _, _, .query _ e, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h ρ, exprUnInl_eval' e h ρ, siteDInl]
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_compUnInl' body h.2 (.cons a ρ)
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ, hb]
      congr 3; ext v; simp only [Set.mem_ofPred_eq, dynX_compUnInl A W body h.2]
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ | _, _, .mapM _ l p, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprUnInl_eval' l h.1 ρ]
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; exact dynX_compUnInl A W p h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprUnInl_eval' l h.1 ρ]
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; simp [dynX_compUnInl A W p h.2.1 (.cons x ρ), exprWork_exprUnInl W mk h.2.2]
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_compUnInl' f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprWork_exprUnInl W z h.2.1 ρ,
        exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ, hf]
      congr 3; ext v; simp only [Set.mem_ofPred_eq, dynX_compUnInl A W f h.2.2]

@[expose] def inlWireImpl {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) :
    QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpec (Iface.addRest I R)))
  | .inl u => (query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inl u) :
      OracleComp (unifSpec + wireSpec (Iface.addRest I R)) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => (query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inr ⟨.inl g, x⟩) :
      OracleComp (unifSpec + wireSpec (Iface.addRest I R)) (I.cod g).denote)

theorem simulateQ_inlWireImpl_wireCoins {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) :
    ∀ {α : Type} (p : ProbComp α),
      simulateQ (inlWireImpl I R) (simulateQ (wireCoins I) p) =
        simulateQ (wireCoins (Iface.addRest I R)) p := by
  intro α p
  rw [← QueryImpl.simulateQ_compose]
  congr 1

theorem wireEval_inlR {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      wireEval (Comp.inlR I R cm) ρ = simulateQ (inlWireImpl I R) (wireEval cm ρ)
  | _, _, .ret _, _ => by simp [Comp.inlR, wireEval]
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, wireEval, wireEval_inlR I R c ρ, simulateQ_bind]
      exact bind_congr fun x => wireEval_inlR I R k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [Comp.inlR, wireEval]
      split <;> simp [wireEval_inlR I R c ρ, wireEval_inlR I R d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [Comp.inlR, wireEval]
      cases e.eval ρ <;> simp [wireEval_inlR I R n ρ, wireEval_inlR I R s]
  | _, _, .caseSum e l r, ρ => by
      simp only [Comp.inlR, wireEval]
      cases e.eval ρ <;> simp [wireEval_inlR I R l, wireEval_inlR I R r]
  | _, _, .sample s e, ρ => by
      dsimp only [Comp.inlR, wireEval]
      exact (simulateQ_inlWireImpl_wireCoins I R _).symm
  | _, _, .query g e, ρ => by
      simp only [Comp.inlR, wireEval]
      change query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inr ⟨.inl g, e.eval ρ⟩) =
        simulateQ (inlWireImpl I R) (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩))
      exact (simulateQ_HasQuery_query (impl := inlWireImpl I R) (Sum.inr ⟨g, e.eval ρ⟩)).symm
  | _, _, .iter n e body, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_iterM]
      congr 1; funext a; exact wireEval_inlR I R body (.cons a ρ)
  | _, _, .findM K l p, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_findML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .anyM K l p, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_anyML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .mapM K l f, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_mapML]
      congr 1; funext x; exact wireEval_inlR I R f (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_consumeFirstML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .foldM K l z f, ρ => by
      dsimp only [Comp.inlR, wireEval]
      rw [simulateQ_foldML]
      congr 1; funext x acc; exact wireEval_inlR I R f (.cons x (.cons acc ρ))

theorem mem_gsupp_inl_bind_iff {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface S₀ T) (A₀ : AnsPred I₀) {α : Type} (u : unifSpec.Domain)
    (f : unifSpec.Range u → OracleComp (unifSpec + wireSpec I₀) α) (z : α) :
    z ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inl u) >>= f) ↔
      ∃ c, z ∈ gsupp I₀ A₀ (f c) := by
  constructor
  · intro hz
    obtain ⟨c, -, hz'⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hz
    exact ⟨c, hz'⟩
  · rintro ⟨c, hz⟩
    have hc : c ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inl u)) := by
      show some c ∈ support (simulateQ (ansGuard I₀ A₀)
        (query (spec := unifSpec + wireSpec I₀) (.inl u))).run
      rw [simulateQ_HasQuery_query]
      simp only [ansGuard, OptionT.run_lift, mem_support_bind_iff]
      exact ⟨c, mem_support_query _ _, by simp⟩
    exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A₀ hc hz

theorem mem_gsupp_inr_bind_iff {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface S₀ T) (A₀ : AnsPred I₀) {α : Type} (g : I₀.Tag) (x : (I₀.dom g).denote)
    (f : (I₀.cod g).denote → OracleComp (unifSpec + wireSpec I₀) α) (z : α) :
    z ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inr ⟨g, x⟩) >>= f) ↔
      ∃ y, A₀ g x y ∧ z ∈ gsupp I₀ A₀ (f y) := by
  classical
  constructor
  · intro hz
    obtain ⟨y, hy, hz'⟩ := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_bind hz
    exact ⟨y, Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A₀ g x hy, hz'⟩
  · rintro ⟨y, hA, hz⟩
    have hy : y ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inr ⟨g, x⟩)) := by
      show (some y : Option ((unifSpec + wireSpec I₀).Range (.inr ⟨g, x⟩))) ∈
        support (simulateQ (ansGuard I₀ A₀)
          (query (spec := unifSpec + wireSpec I₀) (.inr ⟨g, x⟩))).run
      rw [simulateQ_HasQuery_query]
      simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
        Option.elim_some, mem_support_bind_iff]
      refine ⟨y, mem_support_query _ _, ?_⟩
      rw [ite_eq_left hA]
      change (some y : Option ((unifSpec + wireSpec I₀).Range (.inr ⟨g, x⟩))) ∈
        support (pure (some y))
      rw [support_pure]
      rfl
    exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A₀ hy hz

theorem gsupp_simulateQ_inlWireImpl {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R)) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α),
      gsupp (Iface.addRest I R) A (simulateQ (inlWireImpl I R) oa) =
        gsupp I (fun g x y => A (.inl g) x y) oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      ext z
      simp [gsupp]
  | query_bind t mx ih =>
      ext z
      rw [simulateQ_query_bind]
      rcases t with u | ⟨g, x⟩
      · change z ∈ gsupp (Iface.addRest I R) A
            (query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inl u) >>=
              fun c => simulateQ (inlWireImpl I R) (mx c)) ↔
          z ∈ gsupp I (fun g x y => A (.inl g) x y)
            (query (spec := unifSpec + wireSpec I) (.inl u) >>= mx)
        rw [mem_gsupp_inl_bind_iff, mem_gsupp_inl_bind_iff]
        exact exists_congr fun c => by rw [ih c]
      · exact (mem_gsupp_inr_bind_iff (I₀ := Iface.addRest I R) A (.inl g) x
          (fun y => simulateQ (inlWireImpl I R) (mx y)) z).trans
          ((exists_congr fun y => and_congr_right fun _ => by rw [ih y]).trans
            (mem_gsupp_inr_bind_iff (I₀ := I) (fun g x y => A (.inl g) x y) g x mx z).symm)

theorem gsupp_inlR_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R))
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) :
    gsupp (Iface.addRest I R) A (wireEval (Comp.inlR I R cm) ρ) =
      gsupp I (fun g x y => A (.inl g) x y) (wireEval cm ρ) := by
  rw [wireEval_inlR, gsupp_simulateQ_inlWireImpl]

@[expose] def siteDInlR {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (W : SiteD O (Iface.addRest I R)) : SiteD O I where
  f := W.f
  s := W.s
  q g x := W.q (.inl g) x

theorem dynX_inlR {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R))
    (W : SiteD O (Iface.addRest I R)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      dynX A W (Comp.inlR I R cm) ρ =
        dynX (fun g x y => A (.inl g) x y) (siteDInlR I R W) cm ρ
  | _, _, .ret _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, dynX, dynX_inlR I R A W c ρ, gsupp_inlR_eq I R A c ρ]
      congr 3; funext x; exact dynX_inlR I R A W k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      dsimp only [Comp.inlR, dynX]
      rw [dynX_inlR I R A W c ρ, dynX_inlR I R A W d ρ]
      rfl
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [Comp.inlR, dynX]
      cases e.eval ρ <;> simp only [dynX_inlR I R A W n ρ, dynX_inlR I R A W s] <;> rfl
  | _, _, .caseSum e l r, ρ => by
      dsimp only [Comp.inlR, dynX]
      cases e.eval ρ <;> simp only [dynX_inlR I R A W l, dynX_inlR I R A W r] <;> rfl
  | _, _, .sample _ _, _ => rfl
  | _, _, .query _ _, _ => rfl
  | _, _, .iter n e body, ρ => by
      have hb : (fun a => wireEval (Comp.inlR I R body) (.cons a ρ)) =
          (fun a => simulateQ (inlWireImpl I R) (wireEval body (.cons a ρ))) :=
        funext fun a => wireEval_inlR I R body (.cons a ρ)
      dsimp only [Comp.inlR, dynX]
      rw [hb]
      change exprWork (siteDInlR I R W).f e ρ + _ = _
      congr 3; ext v
      simp only [Set.mem_ofPred_eq, ← simulateQ_iterM, gsupp_simulateQ_inlWireImpl,
        dynX_inlR I R A W body]
  | _, _, .findM _ l p, ρ | _, _, .anyM _ l p, ρ | _, _, .mapM _ l p, ρ => by
      dsimp only [Comp.inlR, dynX]
      change exprWork (siteDInlR I R W).f l ρ + _ = _
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; exact dynX_inlR I R A W p (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, ρ => by
      dsimp only [Comp.inlR, dynX]
      change exprWork (siteDInlR I R W).f l ρ + _ = _
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; rw [dynX_inlR I R A W p (.cons x ρ)]; rfl
  | _, _, .foldM _ l z f, ρ => by
      have hf : (fun x acc => wireEval (Comp.inlR I R f) (.cons x (.cons acc ρ))) =
          (fun x acc => simulateQ (inlWireImpl I R) (wireEval f (.cons x (.cons acc ρ)))) :=
        funext fun x => funext fun acc => wireEval_inlR I R f (.cons x (.cons acc ρ))
      dsimp only [Comp.inlR, dynX]
      rw [hf]
      change exprWork (siteDInlR I R W).f l ρ + exprWork (siteDInlR I R W).f z ρ + _ = _
      congr 3; ext v
      simp only [Set.mem_ofPred_eq, ← simulateQ_foldML, gsupp_simulateQ_inlWireImpl,
        dynX_inlR I R A W f]

/-! ### Unconditional `XI`, `XC`, `XR`, and `.roQuery` `XS₁` / `XS₂` bounds on `Rp` -/

/-- No `.op` calls in an expression (`exprWork f e ρ = 0` identically for every `f` and `ρ`). -/
@[expose] def OpFreeExpr {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      OpFreeExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      OpFreeExpr a && OpFreeExpr b
  | _, _, .ite c a b | _, _, .tset c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b =>
      OpFreeExpr c && OpFreeExpr a && OpFreeExpr b

theorem exprWork_eq_zero_of_opFree {S₀ : Sig} {O : Ops S₀}
    (f : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      OpFreeExpr e = true → exprWork f e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h => Bool.noConfusion h
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h | _, _, .not a, ρ, h
  | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h
  | _, _, .some a, ρ, h | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_eq_zero_of_opFree f a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .appendL _ a b, ρ, h | _, _, .tget a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp [exprWork, exprWork_eq_zero_of_opFree f a ρ ha, exprWork_eq_zero_of_opFree f b ρ hb]
  | _, _, .letE a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp [exprWork, exprWork_eq_zero_of_opFree f a ρ ha,
        exprWork_eq_zero_of_opFree f b (.cons (a.eval ρ) ρ) hb]
  | _, _, .ite c a b, ρ, h | _, _, .tset c a b, ρ, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      simp [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, exprWork_eq_zero_of_opFree f a ρ ha,
        exprWork_eq_zero_of_opFree f b ρ hb]
  | _, _, .caseOpt c a b, ρ, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, Nat.zero_add]
      cases c.eval ρ with
      | none => exact exprWork_eq_zero_of_opFree f a ρ ha
      | some v => exact exprWork_eq_zero_of_opFree f b (.cons v ρ) hb
  | _, _, .caseSum c a b, ρ, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, Nat.zero_add]
      cases c.eval ρ with
      | inl v => exact exprWork_eq_zero_of_opFree f a (.cons v ρ) ha
      | inr v => exact exprWork_eq_zero_of_opFree f b (.cons v ρ) hb
  | _, _, .findB K a b, ρ, h | _, _, .anyB K a b, ρ, h | _, _, .mapB K a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_opFree f a ρ ha, Nat.zero_add]
      unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
      have hmap : ∀ xs : List _,
          (xs.map (fun x => exprWork f b (.cons x ρ))).sum = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            simp [exprWork_eq_zero_of_opFree f b (.cons x ρ) hb, ih]
      exact hmap _
  | _, _, .foldrB K c a b, ρ, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, exprWork_eq_zero_of_opFree f a ρ ha,
        Nat.zero_add]
      have hfold : ∀ (xs : List _) (z0 : _),
          Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            (fun x acc => b.eval (.cons x (.cons acc ρ)))
            (fun x acc => exprWork f b (.cons x (.cons acc ρ))) xs z0 = 0 := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro z0
            dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX]
            rw [ih z0, exprWork_eq_zero_of_opFree f b _ hb]
      exact hfold _ _

theorem qFree_of_opFree {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (tbl : OpQTbl O T) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      OpFreeExpr e = true → qFree tbl e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => qFree_of_opFree tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact Bool.and_eq_true_iff.2 ⟨qFree_of_opFree tbl a ha, qFree_of_opFree tbl b hb⟩
  | _, _, .ite c a b, h | _, _, .tset c a b, h | _, _, .caseOpt c a b, h
  | _, _, .caseSum c a b, h | _, _, .foldrB _ c a b, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨qFree_of_opFree tbl c hc, qFree_of_opFree tbl a ha⟩,
          qFree_of_opFree tbl b hb⟩

theorem liftE_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have ho : (tbl o).isSome = false := by
        have h1 := (Bool.and_eq_true_iff.1 h).1
        cases ht : (tbl o).isSome <;> simp [ht] at h1 ⊢
      dsimp only [liftE]
      rw [dite_eq_right (by simp [ho])]
      dsimp only [guardQ]
      rw [ite_eq_left h]
  | _ =>
      dsimp only [liftE, guardQ]
      rw [ite_eq_left h]

theorem foldrX_congr_local {α β : Type} {f₁ f₂ : α → β → β} {g₁ g₂ : α → β → ℕ}
    (hf : ∀ x acc, f₁ x acc = f₂ x acc) (hg : ∀ x acc, g₁ x acc = g₂ x acc) :
    ∀ (xs : List α) (z : β),
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f₁ g₁ xs z =
        Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f₂ g₂ xs z
  | [], _ => rfl
  | x :: xs, z => by
      have hfoldr : xs.foldr f₁ z = xs.foldr f₂ z := by
        induction xs with
        | nil => rfl
        | cons y ys ih => simp only [List.foldr_cons, ih, hf]
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, hfoldr, hg,
        foldrX_congr_local hf hg xs z]

theorem exprWork_renameM {S₀ : Sig} {O : Ops S₀}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exprWork opX (Expr.renameM ξ e) ρ₂ = exprWork opX e ρ₁ := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | op o a ih =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval a hξ, ih hξ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, ih hξ]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, ih1 hξ, ih2 hξ]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, ih1 hξ, ih2 hξ, ih3 hξ]
  | letE e b ihe ihb =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ,
        ihb (_root_.ReductionDsl.get_liftRen hξ (e.eval ρ₁))]
  | caseOpt e n s ihe ihn ihs =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with
      | none => simp only [Option.elim, ihn hξ]
      | some v => simp only [Option.elim, ihs (_root_.ReductionDsl.get_liftRen hξ v)]
  | caseSum e l r ihe ihl ihr =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with
      | inl x => simp only [Sum.elim_inl, ihl (_root_.ReductionDsl.get_liftRen hξ x)]
      | inr y => simp only [Sum.elim_inr, ihr (_root_.ReductionDsl.get_liftRen hξ y)]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, ihl hξ]
      exact congrArg (exprWork opX l ρ₁ + ·)
        (congrArg (Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K (l.eval ρ₁))
          (funext fun x => ihp (_root_.ReductionDsl.get_liftRen hξ x)))
  | foldrB K l z f ihl ihz ihf =>
      intro ρ₁ ρ₂ hξ
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, ihl hξ,
        ihz hξ]
      congr 1
      exact foldrX_congr_local
        (fun x acc => Expr.renameM_eval f
          (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x))
        (fun x acc => ihf
          (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x)) _ _

theorem iterM_congr_loc {m : Type → Type} [Monad m] {α : Type}
    {f g : α → m α} (h : ∀ a, f a = g a) :
    ∀ (n : ℕ) (a : α), _root_.ReductionDsl.iterM f n a = _root_.ReductionDsl.iterM g n a
  | 0, _ => rfl
  | n + 1, a => by
      simp only [_root_.ReductionDsl.iterM, h a]
      exact bind_congr fun b => iterM_congr_loc h n b

theorem findML_congr_loc {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} (h : ∀ x, p x = q x) :
    ∀ xs : List α, _root_.ReductionDsl.findML p xs = _root_.ReductionDsl.findML q xs
  | [] => rfl
  | x :: xs => by simp only [_root_.ReductionDsl.findML, h x, findML_congr_loc h xs]

theorem anyML_congr_loc {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} (h : ∀ x, p x = q x) :
    ∀ xs : List α, _root_.ReductionDsl.anyML p xs = _root_.ReductionDsl.anyML q xs
  | [] => rfl
  | x :: xs => by simp only [_root_.ReductionDsl.anyML, h x, anyML_congr_loc h xs]

theorem mapML_congr_loc {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → m β} (h : ∀ x, f x = g x) :
    ∀ xs : List α, _root_.ReductionDsl.mapML f xs = _root_.ReductionDsl.mapML g xs
  | [] => rfl
  | x :: xs => by simp only [_root_.ReductionDsl.mapML, h x, mapML_congr_loc h xs]

theorem consumeFirstML_congr_loc {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} {mk₁ mk₂ : α → α}
    (hp : ∀ x, p x = q x) (hm : ∀ x, mk₁ x = mk₂ x) :
    ∀ xs : List α,
      _root_.ReductionDsl.consumeFirstML p mk₁ xs = _root_.ReductionDsl.consumeFirstML q mk₂ xs
  | [] => rfl
  | x :: xs => by
      simp only [_root_.ReductionDsl.consumeFirstML, hp x, hm x, consumeFirstML_congr_loc hp hm xs]

theorem foldML_congr_loc {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → β → m β} (h : ∀ x b, f x b = g x b) :
    ∀ (b : β) (xs : List α),
      _root_.ReductionDsl.foldML f b xs = _root_.ReductionDsl.foldML g b xs
  | _, [] => rfl
  | b, x :: xs => by
      simp only [_root_.ReductionDsl.foldML, h x b]
      exact bind_congr fun b' => foldML_congr_loc h b' xs

theorem wireEval_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      wireEval (Comp.renameM ξ c) ρ₂ = wireEval c ρ₁ := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, ihc hξ]
      exact bind_congr fun x => ihk (_root_.ReductionDsl.get_liftRen hξ x)
  | ite b c d ihc ihd =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ]
      split_ifs <;> [exact ihc hξ; exact ihd hξ]
  | caseOpt e n s ihn ihs =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | none => exact ihn hξ
      | some x => exact ihs (_root_.ReductionDsl.get_liftRen hξ x)
  | caseSum e l r ihl ihr =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | inl x => exact ihl (_root_.ReductionDsl.get_liftRen hξ x)
      | inr y => exact ihr (_root_.ReductionDsl.get_liftRen hξ y)
  | sample s e =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | query g e =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval]
      rw [Expr.renameM_eval e hξ]
  | iter n e body ihb =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      exact iterM_congr_loc (fun a => ihb (_root_.ReductionDsl.get_liftRen hξ a)) n (e.eval ρ₁)
  | findM K l p ihp =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
      exact findML_congr_loc (fun x => ihp (_root_.ReductionDsl.get_liftRen hξ x)) _
  | anyM K l p ihp =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
      exact anyML_congr_loc (fun x => ihp (_root_.ReductionDsl.get_liftRen hξ x)) _
  | mapM K l f ihf =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
      exact mapML_congr_loc (fun x => ihf (_root_.ReductionDsl.get_liftRen hξ x)) _
  | consumeFirstM K l p mk ihp =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
      exact consumeFirstML_congr_loc (fun x => ihp (_root_.ReductionDsl.get_liftRen hξ x))
        (fun x => Expr.renameM_eval mk (_root_.ReductionDsl.get_liftRen hξ x)) _
  | foldM K l z f ihf =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
      exact foldML_congr_loc
        (fun x acc => ihf (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x))
        _ _

theorem dynX_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      dynX A W (Comp.renameM ξ c) ρ₂ = dynX A W c ρ₁ := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e =>
      intro ρ₁ ρ₂ hξ
      exact exprWork_renameM W.f e hξ
  | bind c k ihc ihk =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, ihc hξ, wireEval_renameM c hξ]
      congr 1; congr 1
      ext v
      simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by
        rw [ihk (_root_.ReductionDsl.get_liftRen hξ x)]
  | ite b c d ihc ihd =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f b hξ, Expr.renameM_eval b hξ]
      split_ifs <;> [exact congrArg _ (ihc hξ); exact congrArg _ (ihd hξ)]
  | caseOpt e n s ihn ihs =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | none => simp only [Option.elim, ihn hξ]
      | some x => simp only [Option.elim, ihs (_root_.ReductionDsl.get_liftRen hξ x)]
  | caseSum e l r ihl ihr =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | inl x => simp only [Sum.elim_inl, ihl (_root_.ReductionDsl.get_liftRen hξ x)]
      | inr y => simp only [Sum.elim_inr, ihr (_root_.ReductionDsl.get_liftRen hξ y)]
  | sample s e =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
  | query g e =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
  | iter n e body ihb =>
      intro ρ₁ ρ₂ hξ
      have hiter : ∀ k,
          _root_.ReductionDsl.iterM
            (fun a => wireEval (Comp.renameM (_root_.ReductionDsl.liftRen ξ) body) (.cons a ρ₂))
            k ((Expr.renameM ξ e).eval ρ₂) =
          _root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ₁)) k (e.eval ρ₁) :=
        fun k => by
          rw [Expr.renameM_eval e hξ]
          exact iterM_congr_loc
            (fun a => wireEval_renameM body (_root_.ReductionDsl.get_liftRen hξ a)) k (e.eval ρ₁)
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, hiter]
      congr 1; congr 1; congr 1
      ext v
      exact exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun a => and_congr_right fun _ => by
          rw [ihb (_root_.ReductionDsl.get_liftRen hξ a)]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, Expr.renameM_eval l hξ]
      exact congrArg (exprWork W.f l ρ₁ + ·)
        (congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ₁))
          (funext fun x => ih (_root_.ReductionDsl.get_liftRen hξ x)))
  | consumeFirstM K l p mk ih =>
      intro ρ₁ ρ₂ hξ
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, Expr.renameM_eval l hξ]
      exact congrArg (exprWork W.f l ρ₁ + ·)
        (congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ₁))
          (funext fun x => by
            rw [ih (_root_.ReductionDsl.get_liftRen hξ x),
                exprWork_renameM W.f mk (_root_.ReductionDsl.get_liftRen hξ x)]))
  | foldM K l z f ihf =>
      intro ρ₁ ρ₂ hξ
      have hfold : ∀ k,
          _root_.ReductionDsl.foldML
            (fun x acc => wireEval
              (Comp.renameM (_root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen ξ)) f)
              (.cons x (.cons acc ρ₂)))
            (z.eval ρ₁) ((l.eval ρ₁).take k) =
          _root_.ReductionDsl.foldML
            (fun x acc => wireEval f (.cons x (.cons acc ρ₁)))
            (z.eval ρ₁) ((l.eval ρ₁).take k) :=
        fun k => foldML_congr_loc
          (fun x acc => wireEval_renameM f
            (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x))
          _ _
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, exprWork_renameM W.f z hξ,
        Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hfold]
      congr 1; congr 1; congr 1
      ext v
      exact exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ =>
          exists_congr fun acc => and_congr_right fun _ => by
            rw [ihf (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x)]

theorem wireEval_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (c.wk1 (a := a)) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c (fun _ _ => rfl)

theorem wireEval_wk2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.wk2 (a := a) (b := b)) (.cons x (.cons y ρ)) = wireEval c ρ :=
  wireEval_renameM c (fun _ _ => rfl)

theorem dynX_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    dynX A W (c.wk1 (a := a)) (.cons x ρ) = dynX A W c ρ :=
  dynX_renameM A W c (fun _ _ => rfl)

theorem dynX_wk2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I Γ t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    dynX A W (c.wk2 (a := a) (b := b)) (.cons x (.cons y ρ)) = dynX A W c ρ :=
  dynX_renameM A W c (fun _ _ => rfl)

theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {τ : Ty S₀}
    (x : τ.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {σ τ : Ty S₀}
    (x : σ.denote) (ρ : Env Γ) (v : Var Γ τ) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem castExpr_eq_self {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O Γ t) : castExpr h e = e := rfl

theorem qFree_castExpr {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    (tbl : OpQTbl O₀ T') {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e := by
  cases h; rfl

theorem qFree_renExpr {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) :
    qFree tbl (renExpr f e) = qFree tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, qFree, *]

theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

theorem foldr_set_len_aux {α : Type} (idx total : ℕ) (val : α) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2))
        (0, [])).2.length = xs.length
  | [] => rfl
  | _ :: xs => by simp only [List.foldr_cons, List.length_cons, foldr_set_len_aux idx total val xs]

theorem foldr_set_mem_aux {α : Type} (idx total : ℕ) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons, List.mem_cons] at h
      rcases h with h | h
      · by_cases hp : decide (idx + ((xs.foldr (fun x (acc : ℕ × List α) =>
            (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2))
            (0, [])).1 + 1) = total) = true
        · simp only [hp, ↓reduceIte] at h; exact Or.inl h
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; subst h; exact Or.inr List.mem_cons_self
      · rcases foldr_set_mem_aux idx total val xs h with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

theorem wireEval_wk1_cons {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval c.wk1 (.cons x ρ) = wireEval c ρ :=
  wireEval_wk1 c x ρ

theorem wireEval_liftRen_wk1_cons {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O₀ I₀ (a :: Γ) t) (x : a.denote) (z : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := b) v)))
      (.cons x (.cons z ρ)) =
    wireEval c (.cons x ρ) :=
  wireEval_renameM c (fun _ v => by cases v <;> rfl)

theorem mem_gsupp_of_comp_eq {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c₁ c₂ : Comp O₀ I₀ Γ t} (hc : c₁ = c₂) {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀ (wireEval c₁ ρ)) :
    y ∈ gsupp I₀ A₀ (wireEval c₂ ρ) := by
  subst hc; exact hy

theorem mem_gsupp_of_wireEval_eq {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {c₁ : Comp O₀ I₀ Γ₁ t} {c₂ : Comp O₀ I₀ Γ₂ t} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (h : wireEval c₁ ρ₁ = wireEval c₂ ρ₂) {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀ (wireEval c₁ ρ₁)) :
    y ∈ gsupp I₀ A₀ (wireEval c₂ ρ₂) := by
  rw [← h]; exact hy

theorem mem_gsupp_wk1 {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    {c : Comp O₀ I₀ Γ t} {x : a.denote} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀ (wireEval (Comp.wk1 (a := a) c) (.cons x ρ))) :
    y ∈ gsupp I₀ A₀ (wireEval c ρ) :=
  mem_gsupp_of_wireEval_eq (wireEval_wk1_cons c x ρ) hy

theorem mem_gsupp_ite_false {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c d : Comp O₀ I₀ Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀
      (wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (false : Ty.bool.denote) ρ))) :
    y ∈ gsupp I₀ A₀ (wireEval d ρ) := by
  have h0 : wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (false : Ty.bool.denote) ρ) =
      wireEval (Comp.wk1 (a := .bool) d) (.cons (false : Ty.bool.denote) ρ) := rfl
  exact mem_gsupp_of_wireEval_eq
    (h0.trans (wireEval_wk1_cons (a := .bool) d false ρ)) hy

theorem mem_gsupp_ite_true {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c d : Comp O₀ I₀ Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀
      (wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (true : Ty.bool.denote) ρ))) :
    y ∈ gsupp I₀ A₀ (wireEval c ρ) := by
  have h0 : wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (true : Ty.bool.denote) ρ) =
      wireEval (Comp.wk1 (a := .bool) c) (.cons (true : Ty.bool.denote) ρ) := rfl
  exact mem_gsupp_of_wireEval_eq
    (h0.trans (wireEval_wk1_cons (a := .bool) c true ρ)) hy

theorem mem_gsupp_caseOpt_none {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    {n : Comp O₀ I₀ Γ t} {s : Comp O₀ I₀ (a :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀
      (wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
        (.cons (none : (Ty.opt a).denote) ρ))) :
    y ∈ gsupp I₀ A₀ (wireEval n ρ) := by
  have h0 : wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (.cons (none : (Ty.opt a).denote) ρ) =
      wireEval (Comp.wk1 (a := .opt a) n) (.cons (none : (Ty.opt a).denote) ρ) := rfl
  exact mem_gsupp_of_wireEval_eq
    (h0.trans (wireEval_wk1_cons (a := .opt a) n none ρ)) hy

theorem mem_gsupp_caseOpt_some {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    {n : Comp O₀ I₀ Γ t} {s : Comp O₀ I₀ (a :: Γ) t}
    {x : a.denote} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I₀ A₀
      (wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
        (.cons (some x : (Ty.opt a).denote) ρ))) :
    y ∈ gsupp I₀ A₀ (wireEval s (.cons x ρ)) := by
  have h0 : wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (.cons (some x : (Ty.opt a).denote) ρ) =
      wireEval (s.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := .opt a) v)))
        (.cons x (.cons (some x : (Ty.opt a).denote) ρ)) := rfl
  exact mem_gsupp_of_wireEval_eq
    (h0.trans (wireEval_liftRen_wk1_cons (b := .opt a) s x (some x) ρ)) hy

theorem ite_inv {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

theorem caseOpt_inv {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
