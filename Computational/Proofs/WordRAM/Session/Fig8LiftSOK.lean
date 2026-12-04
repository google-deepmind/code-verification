/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported simulation theorems
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmRed appears in exported simulation theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import challenge answer predicates and query codes appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import sessDynKit and AnsPred helpers appear in exported theorems
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Compositional `SessOK` Lifting for Figure 8 Reductions (SC3)

**Not trusted.** Provides a unified 3-property semantic predicate (`SessOK`) over compiled
`reSampI (sessBaseIface …)` programs establishing simultaneously:
1. `compFitsW w (aEnc ℓ Pt) Ans cm ρ` (`fitsInit` / `fitsStep` / `fitsFin`),
2. guarded-support postconditions `∀ y ∈ gsupp J Ans (wireEval cm ρ), Q ρ y`
   (`reachInit` / `reachStep` and `Fig8RMatch` output invariants, with `ValFitsW` derived
   automatically via `compFitsW_val`), and
3. run-local dynamic work bounds `dynX Ans W cm ρ ≤ B` (`xInit` / `xStep` / `xFin`).

Includes:
* **§1 Context-renaming invariance** (`exprFitsW_renameM`, `compFitsW_renameM`, `wireEval_renameM`,
  `exprWork_renameM`, `dynX_renameM`).
* **§2 Monadic `SessOK` combinators** (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`, `sample`,
  `query`, `iter`, `findM`, `anyM`, `foldM`, `renameM`, `conseq`, `reSampC`, `dropSamplePtC`).
* **§3 Closed `dummyFig8SmRed` and `guardRed false` simulation certificates**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp CostedReduction GameCodec liftRen
  iterM findML anyML mapML consumeFirstML foldML atomicSig atomicSessionOps fig8SmIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW EnvFitsW opFitsK exprFitsW
  wireSpec wireCoins wireEval gsupp)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val iterM_succ_right
  foldML_append_single)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE inlOpsC inlOpsRed fig8ToSessOps
  withAtomicSmp withBaseSmp isSamplePt noSamp dropSamplePtC dropSamplePtSamp sessBaseIface
  liftSessBaseRed sessReSampFn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed)

namespace Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-! ## 1. Context-renaming invariance for `compFitsW`, `wireEval`, and `dynX` -/

section RenameInvariance

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Head element of a non-empty `Env (a :: Γ)` without GADT index generalization. -/
@[expose] def envHd {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → a.denote
  | .cons x _ => x

/-- Tail environment of `Env (a :: Γ)` without GADT index generalization. -/
@[expose] def envTl {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → Env Γ
  | .cons _ ρ => ρ

@[simp] theorem envHd_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envHd (.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envTl (.cons x ρ) = ρ := rfl

private theorem env_liftRen {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem exprFitsW_renameM (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ' ↔ exprFitsW w enc e ρ)
  | _, _, .var _, _, _, _, _, _ => Iff.rfl
  | _, _, .unit, _, _, _, _, _ => Iff.rfl
  | _, _, .bool _, _, _, _, _, _ => Iff.rfl
  | _, _, .nat _, _, _, _, _, _ => Iff.rfl
  | _, _, .none, _, _, _, _, _ => Iff.rfl
  | _, _, .nil, _, _, _, _, _ => Iff.rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ, Expr.renameM_eval b hξ,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .sub a b, _, ξ, ρ, ρ', hξ
  | _, _, .lt a b, _, ξ, ρ, ρ', hξ
  | _, _, .eqN a b, _, ξ, ρ, ρ', hξ
  | _, _, .and a b, _, ξ, ρ, ρ', hξ
  | _, _, .pair a b, _, ξ, ρ, ρ', hξ
  | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval b hξ,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .divK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .modK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .not a, _, ξ, ρ, ρ', hξ
  | _, _, .fst a, _, ξ, ρ, ρ', hξ
  | _, _, .snd a, _, ξ, ρ, ρ', hξ
  | _, _, .inl a, _, ξ, ρ, ρ', hξ
  | _, _, .inr a, _, ξ, ρ, ρ', hξ
  | _, _, .some a, _, ξ, ρ, ρ', hξ
  | _, _, .len a, _, ξ, ρ, ρ', hξ
  | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c hξ,
      exprFitsW_renameM w enc c ξ ρ ρ' hξ]
    cases c.eval ρ <;>
      simp [exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW,
      exprFitsW_renameM w enc c ξ ρ ρ' hξ,
      exprFitsW_renameM w enc a ξ ρ ρ' hξ,
      exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | none => simp [exprFitsW_renameM w enc n ξ ρ ρ' hξ]
    | some x => simp [exprFitsW_renameM w enc s (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | inl x => simp [exprFitsW_renameM w enc l (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (env_liftRen hξ x)]
    | inr y => simp [exprFitsW_renameM w enc r (liftRen ξ) (.cons y ρ) (.cons y ρ')
        (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ,
      exprFitsW_renameM w enc b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ')
        (env_liftRen hξ _)]
  | _, _, .findB K l p, _, ξ, ρ, ρ', hξ
  | _, _, .anyB K l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB K l p, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ,
      exprFitsW_renameM w enc l ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
      exprFitsW_renameM w enc p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldrB K l z f, _, ξ, ρ, ρ', hξ => by
    have hf : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
        (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
      funext fun y => funext fun acc =>
        Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
      exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun x => imp_congr_right fun _ =>
        exprFitsW_renameM w enc f (liftRen (liftRen ξ)) _ _
          (env_liftRen (env_liftRen hξ _) x)

theorem wireEval_renameM :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      wireEval (c.renameM ξ) ρ' = wireEval c ρ
  | _, _, .ret e, _, _, _, _, hξ => by
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .sample s e, _, _, _, _, hξ => by
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .query g e, _, _, _, _, hξ => by
    dsimp only [Comp.renameM, wireEval]
    rw [Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, wireEval, wireEval_renameM c ξ ρ ρ' hξ]
    exact bind_congr fun x => wireEval_renameM k (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ,
      wireEval_renameM c ξ ρ ρ' hξ, wireEval_renameM d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ with
    | none => exact wireEval_renameM n ξ ρ ρ' hξ
    | some x => exact wireEval_renameM s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ with
    | inl x => exact wireEval_renameM l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    | inr y => exact wireEval_renameM r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter n e body, _, ξ, ρ, ρ', hξ => by
    have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
        (fun a => wireEval body (.cons a ρ)) :=
      funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ, hb]
  | _, _, .findM K l p, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => wireEval p (.cons x ρ)) :=
      funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp]
  | _, _, .anyM K l p, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => wireEval p (.cons x ρ)) :=
      funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp]
  | _, _, .mapM K l f, _, ξ, ρ, ρ', hξ => by
    have hf : (fun x => wireEval (f.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => wireEval f (.cons x ρ)) :=
      funext fun x => wireEval_renameM f (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hf]
  | _, _, .consumeFirstM K l p mk, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => wireEval p (.cons x ρ)) :=
      funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    have hmk : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x ρ')) =
        (fun x => mk.eval (.cons x ρ)) :=
      funext fun x => Expr.renameM_eval mk (env_liftRen hξ x)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp, hmk]
  | _, _, .foldM K l z f, _, ξ, ρ, ρ', hξ => by
    have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
      funext fun x => funext fun acc =>
        wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) x)
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf]

theorem compFitsW_renameM (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ' ↔ compFitsW w enc A c ρ)
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprFitsW_renameM w enc e ξ ρ ρ' hξ
  | _, _, .sample s e, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
  | _, _, .query g e, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, wireEval_renameM c ξ ρ ρ' hξ,
      compFitsW_renameM w enc A c ξ ρ ρ' hξ]
    exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ =>
      compFitsW_renameM w enc A k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval b hξ,
      exprFitsW_renameM w enc b ξ ρ ρ' hξ]
    cases b.eval ρ <;>
      simp [compFitsW_renameM w enc A c ξ ρ ρ' hξ, compFitsW_renameM w enc A d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | none => simp [compFitsW_renameM w enc A n ξ ρ ρ' hξ]
    | some x => simp [compFitsW_renameM w enc A s (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | inl x => simp [compFitsW_renameM w enc A l (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (env_liftRen hξ x)]
    | inr y => simp [compFitsW_renameM w enc A r (liftRen ξ) (.cons y ρ) (.cons y ρ')
        (env_liftRen hξ y)]
  | _, _, .iter n e body, _, ξ, ρ, ρ', hξ => by
    have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
        (fun a => wireEval body (.cons a ρ)) :=
      funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, hb,
      exprFitsW_renameM w enc e ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ =>
      forall₂_congr fun a _ => and_congr_right fun _ =>
        compFitsW_renameM w enc A body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM K l p, _, ξ, ρ, ρ', hξ
  | _, _, .anyM K l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM K l p, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ,
      exprFitsW_renameM w enc l ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
      compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .consumeFirstM K l p mk, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ,
      exprFitsW_renameM w enc l ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
      and_congr
        (compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
        (exprFitsW_renameM w enc mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
  | _, _, .foldM K l z f, _, ξ, ρ, ρ', hξ => by
    have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
      funext fun x => funext fun acc =>
        wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) x)
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
      exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => and_congr_right fun _ =>
          compFitsW_renameM w enc A f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem exprWork_renameM (wf : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprWork wf (e.renameM ξ) ρ' = exprWork wf e ρ
  | _, _, .var _, _, _, _, _, _ => rfl
  | _, _, .unit, _, _, _, _, _ => rfl
  | _, _, .bool _, _, _, _, _, _ => rfl
  | _, _, .nat _, _, _, _, _, _ => rfl
  | _, _, .none, _, _, _, _, _ => rfl
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ
  | _, _, .sub a b, _, ξ, ρ, ρ', hξ
  | _, _, .lt a b, _, ξ, ρ, ρ', hξ
  | _, _, .eqN a b, _, ξ, ρ, ρ', hξ
  | _, _, .and a b, _, ξ, ρ, ρ', hξ
  | _, _, .pair a b, _, ξ, ρ, ρ', hξ
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ
  | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ
  | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork,
      exprWork_renameM wf a ξ ρ ρ' hξ, exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .divK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .modK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .not a, _, ξ, ρ, ρ', hξ
  | _, _, .fst a, _, ξ, ρ, ρ', hξ
  | _, _, .snd a, _, ξ, ρ, ρ', hξ
  | _, _, .inl a, _, ξ, ρ, ρ', hξ
  | _, _, .inr a, _, ξ, ρ, ρ', hξ
  | _, _, .some a, _, ξ, ρ, ρ', hξ
  | _, _, .len a, _, ξ, ρ, ρ', hξ
  | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork, exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork, Expr.renameM_eval a hξ,
      exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork,
      exprWork_renameM wf c ξ ρ ρ' hξ,
      exprWork_renameM wf a ξ ρ ρ' hξ,
      exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork,
      exprWork_renameM wf c ξ ρ ρ' hξ,
      exprWork_renameM wf a ξ ρ ρ' hξ,
      exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ,
      exprWork_renameM wf e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | none => simp [exprWork_renameM wf n ξ ρ ρ' hξ]
    | some x => simp [exprWork_renameM wf s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ,
      exprWork_renameM wf e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | inl x => simp [exprWork_renameM wf l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
    | inr y => simp [exprWork_renameM wf r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
    simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ,
      exprWork_renameM wf e ξ ρ ρ' hξ,
      exprWork_renameM wf b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ')
        (env_liftRen hξ _)]
  | _, _, .findB K l p, _, ξ, ρ, ρ', hξ
  | _, _, .anyB K l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB K l p, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => exprWork wf (p.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => exprWork wf p (.cons x ρ)) :=
      funext fun x => exprWork_renameM wf p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ,
      exprWork_renameM wf l ξ ρ ρ' hξ, hp]
  | _, _, .foldrB K l z f, _, ξ, ρ, ρ', hξ => by
    have hfEval : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
        (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
      funext fun y => funext fun acc =>
        Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
    have hfWork : (fun y acc => exprWork wf (f.renameM (liftRen (liftRen ξ)))
          (.cons y (.cons acc ρ'))) =
        (fun y acc => exprWork wf f (.cons y (.cons acc ρ))) :=
      funext fun y => funext fun acc =>
        exprWork_renameM wf f (liftRen (liftRen ξ)) (.cons y (.cons acc ρ)) (.cons y (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) y)
    simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
      exprWork_renameM wf l ξ ρ ρ' hξ, exprWork_renameM wf z ξ ρ ρ' hξ, hfEval, hfWork]

theorem dynX_renameM (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      dynX A W (c.renameM ξ) ρ' = dynX A W c ρ
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprWork_renameM W.f e ξ ρ ρ' hξ
  | _, _, .sample s e, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
  | _, _, .query g e, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
    have hk : (fun x => dynX A W (k.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => dynX A W k (.cons x ρ)) :=
      funext fun x => dynX_renameM A W k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Comp.renameM, dynX, wireEval_renameM c ξ ρ ρ' hξ,
      dynX_renameM A W c ξ ρ ρ' hξ, hk]
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, dynX, Expr.renameM_eval b hξ, exprWork_renameM W.f b ξ ρ ρ' hξ,
      dynX_renameM A W c ξ ρ ρ' hξ, dynX_renameM A W d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | none => simp [dynX_renameM A W n ξ ρ ρ' hξ]
    | some x => simp [dynX_renameM A W s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
    cases e.eval ρ with
    | inl x => simp [dynX_renameM A W l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
    | inr y => simp [dynX_renameM A W r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .iter n e body, _, ξ, ρ, ρ', hξ => by
    have hbW : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
        (fun a => wireEval body (.cons a ρ)) :=
      funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
    dsimp only [Comp.renameM, dynX]
    rw [exprWork_renameM W.f e ξ ρ ρ' hξ, Expr.renameM_eval e hξ]
    refine congrArg (exprWork W.f e ρ + ·) (congrArg (n * ·) (congrArg sSup (Set.ext fun v => ?_)))
    exact exists_congr fun _ => and_congr_right fun _ => by
      rw [hbW]
      exact exists_congr fun a => and_congr_right fun _ => by
        rw [dynX_renameM A W body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)]
  | _, _, .findM K l p, _, ξ, ρ, ρ', hξ
  | _, _, .anyM K l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM K l p, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => dynX A W (p.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => dynX A W p (.cons x ρ)) :=
      funext fun x => dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
    simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ, hp]
  | _, _, .consumeFirstM K l p mk, _, ξ, ρ, ρ', hξ => by
    have hp : (fun x => dynX A W (p.renameM (liftRen ξ)) (.cons x ρ') +
          exprWork W.f (mk.renameM (liftRen ξ)) (.cons x ρ')) =
        (fun x => dynX A W p (.cons x ρ) + exprWork W.f mk (.cons x ρ)) :=
      funext fun x => by
        rw [dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x),
          exprWork_renameM W.f mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
    simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ, hp]
  | _, _, .foldM K l z f, _, ξ, ρ, ρ', hξ => by
    have hfW : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ)))
          (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
      funext fun x => funext fun acc =>
        wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) x)
    dsimp only [Comp.renameM, dynX]
    rw [exprWork_renameM W.f l ξ ρ ρ' hξ, exprWork_renameM W.f z ξ ρ ρ' hξ,
      Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    refine congrArg (exprWork W.f l ρ + exprWork W.f z ρ + ·)
      (congrArg (K * ·) (congrArg sSup (Set.ext fun v => ?_)))
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun x =>
      and_congr_right fun _ => by
        rw [hfW]
        exact exists_congr fun acc => and_congr_right fun _ => by
          rw [dynX_renameM A W f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)]

end RenameInvariance

/-! ## 2. Unified `SessOK` predicate and monadic combinators -/

section SessOKCombinators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Unified 3-property contract on `Comp O I Γ t`:
`compFitsW`, guarded-support postcondition `Q` (with `ValFitsW` derived automatically from `fits`
via `compFitsW_val`), and `dynX ≤ B`. -/
structure SessOK (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O I Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop where
  fits : ∀ ρ, P ρ → EnvFitsW w enc ρ → compFitsW w enc A cm ρ
  post : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval cm ρ), Q ρ y
  dyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → dynX A W cm ρ ≤ B

theorem SessOK.valFitsW {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w enc ρ)
    {y : t.denote} (hy : y ∈ gsupp I A (wireEval cm ρ)) :
    ValFitsW w enc t y :=
  compFitsW_val w enc A cm ρ hρ (h.fits ρ hp hρ) y hy

theorem SessOK.conseq {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A W P cm Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOK w enc A W P' cm Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp) hρ
  post ρ hp hρ y hy := hQ ρ y hp (h.post ρ (hP ρ hp) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp) hρ).trans hB

theorem SessOK.ret {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork W.f e ρ ≤ B) :
    SessOK w enc A W P (.ret e) Q B where
  fits := hfits
  post ρ hp hρ y hy := by
    cases mem_gsupp_pure hy
    exact hq ρ hp hρ
  dyn := hdyn

theorem SessOK.bind {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b : Ty S}
    {P : Env Γ → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : SessOK w enc A W P c Qa Bc)
    (hk : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SessOK w enc A W P (.bind c k) Qb (Bc + Bk) where
  fits ρ hp hρ :=
    ⟨hc.fits ρ hp hρ, fun x hx =>
      let hvx := hc.valFitsW hp hρ hx
      let hqx := hc.post ρ hp hρ x hx
      ⟨hvx, hk.fits (.cons x ρ) ⟨hp, hqx⟩ ⟨hvx, hρ⟩⟩⟩
  post ρ hp hρ y hy := by
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact hk.post (.cons x ρ) ⟨hp, hc.post ρ hp hρ x hx⟩ ⟨hc.valFitsW hp hρ hx, hρ⟩ y hyk
  dyn ρ hp hρ :=
    SessLiftSOK.dynX_bind_le A W c k ρ (hc.dyn ρ hp hρ) fun x hx =>
      hk.dyn (.cons x ρ) ⟨hp, hc.post ρ hp hρ x hx⟩ ⟨hc.valFitsW hp hρ hx, hρ⟩

theorem SessOK.ite {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ Bb)
    (hc : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    SessOK w enc A W P (.ite b c d) Q (Bb + Bbody) where
  fits ρ hp hρ := by
    refine ⟨(hb ρ hp hρ).1, ?_⟩
    cases hx : b.eval ρ
    · exact hd.fits ρ ⟨hp, hx⟩ hρ
    · exact hc.fits ρ ⟨hp, hx⟩ hρ
  post ρ hp hρ y hy := by
    dsimp only [wireEval] at hy
    cases hx : b.eval ρ
    · rw [hx] at hy; exact hd.post ρ ⟨hp, hx⟩ hρ y hy
    · rw [hx] at hy; exact hc.post ρ ⟨hp, hx⟩ hρ y hy
  dyn ρ hp hρ :=
    SessLiftSOK.dynX_ite_le A W b c d ρ (hb ρ hp hρ).2
      (fun hx => hc.dyn ρ ⟨hp, hx⟩ hρ)
      (fun hx => hd.dyn ρ ⟨hp, hx⟩ hρ)

theorem SessOK.caseOpt {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a t : Ty S}
    {P : Env Γ → Prop} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : SessOK w enc A W (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A W P (.caseOpt e n s) Q (Be + Bbody) where
  fits ρ hp hρ := by
    obtain ⟨hef, _, hex⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    refine ⟨hef, ?_⟩
    cases hx : e.eval ρ with
    | none => exact hn.fits ρ ⟨hp, hx⟩ hρ
    | some x =>
      rw [hx] at hev
      exact hs.fits (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩
  post ρ hp hρ y hy := by
    obtain ⟨hef, _, hex⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    dsimp only [wireEval] at hy
    cases hx : e.eval ρ with
    | none => rw [hx] at hy; exact hn.post ρ ⟨hp, hx⟩ hρ y hy
    | some x =>
      rw [hx] at hy hev
      exact hs.post (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩ y hy
  dyn ρ hp hρ := by
    obtain ⟨hef, hew, hex⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    exact SessLiftSOK.dynX_caseOpt_le A W e n s ρ hew
      (fun hx => hn.dyn ρ ⟨hp, hx⟩ hρ)
      (fun x hx => by
        rw [hx] at hev
        exact hs.dyn (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩)

theorem SessOK.caseSum {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b t : Ty S}
    {P : Env Γ → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧
      (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A W P (.caseSum e l r) Q (Be + Bbody) where
  fits ρ hp hρ := by
    obtain ⟨hef, _, hel, her⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    refine ⟨hef, ?_⟩
    cases hx : e.eval ρ with
    | inl x =>
      rw [hx] at hev
      exact hl.fits (.cons x ρ) ⟨hp, hel x hx⟩ ⟨hev, hρ⟩
    | inr y =>
      rw [hx] at hev
      exact hr.fits (.cons y ρ) ⟨hp, her y hx⟩ ⟨hev, hρ⟩
  post ρ hp hρ z hz := by
    obtain ⟨hef, _, hel, her⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    dsimp only [wireEval] at hz
    cases hx : e.eval ρ with
    | inl x =>
      rw [hx] at hz hev
      exact hl.post (.cons x ρ) ⟨hp, hel x hx⟩ ⟨hev, hρ⟩ z hz
    | inr y =>
      rw [hx] at hz hev
      exact hr.post (.cons y ρ) ⟨hp, her y hx⟩ ⟨hev, hρ⟩ z hz
  dyn ρ hp hρ := by
    obtain ⟨hef, hew, hel, her⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    exact SessLiftSOK.dynX_caseSum_le A W e l r ρ hew
      (fun x hx => by
        rw [hx] at hev
        exact hl.dyn (.cons x ρ) ⟨hp, hel x hx⟩ ⟨hev, hρ⟩)
      (fun y hx => by
        rw [hx] at hev
        exact hr.dyn (.cons y ρ) ⟨hp, her y hx⟩ ⟨hev, hρ⟩)

theorem SessOK.sample {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)}
    {P : Env Γ → Prop} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {Q : Env Γ → (I.smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.s s (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support (I.smp.samp s (e.eval ρ)), ValFitsW w enc (I.smp.sTy s) y ∧ Q ρ y) :
    SessOK w enc A W P (.sample s e) Q (Be + Bs) where
  fits ρ hp hρ := ⟨(he ρ hp hρ).1, fun y hy => (hsmp ρ hp hρ y hy).1⟩
  post ρ hp hρ y hy := (hsmp ρ hp hρ y (gsupp_coins_subset A _ hy)).2
  dyn ρ hp hρ := by
    obtain ⟨_, hew, hsw⟩ := he ρ hp hρ
    dsimp only [dynX]
    exact Nat.add_le_add hew hsw

theorem SessOK.query {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)}
    {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.q g (e.eval ρ) ≤ Bq)
    (hans : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y, A g (e.eval ρ) y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    SessOK w enc A W P (.query g e) Q (Be + Bq) where
  fits ρ hp hρ := ⟨(he ρ hp hρ).1, fun y hy => (hans ρ hp hρ y hy).1⟩
  post ρ hp hρ y hy := (hans ρ hp hρ y (gsupp_query_inr_subset A g (e.eval ρ) hy)).2
  dyn ρ hp hρ := by
    obtain ⟨_, hew, hqw⟩ := he ρ hp hρ
    dsimp only [dynX]
    exact Nat.add_le_add hew hqw

private theorem sum_map_le_const {α : Type} (c : ℕ) :
    ∀ (xs : List α) (f : α → ℕ), (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le_const c xs f fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem SessOK.findM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a : Ty S}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    SessOK w enc A W P (.findM K l p)
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + M * Bp) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      hp.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
  post ρ hP hρ y hy x hx := by
    subst hx
    exact (hl ρ hP hρ).2.2.2 x (gsupp_findML_mem A _ _ _ hy)
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hlen, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX, loopX]
    refine Nat.add_le_add hlw ?_
    exact (sum_map_le_const Bp ((l.eval ρ).take K) _ fun x hx =>
      hp.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩).trans
      (Nat.mul_le_mul_right Bp hlen)

theorem SessOK.anyM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a : Ty S}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    SessOK w enc A W P (.anyM K l p) (fun _ _ => True) (Bl + M * Bp) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      hp.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
  post _ _ _ _ _ := trivial
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hlen, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX, loopX]
    refine Nat.add_le_add hlw ?_
    exact (sum_map_le_const Bp ((l.eval ρ).take K) _ fun x hx =>
      hp.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩).trans
      (Nat.mul_le_mul_right Bp hlen)

theorem SessOK.iter {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      Inv ρ 0 (e.eval ρ))
    (hb : ∀ j < n,
      SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SessOK w enc A W P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  have hinv : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ j ≤ n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        ValFitsW w enc t a ∧ Inv ρ j a := by
    intro ρ hP hρ j hj
    induction j with
    | zero =>
      intro a ha
      cases mem_gsupp_pure ha
      obtain ⟨hef, _, hi0⟩ := he ρ hP hρ
      exact ⟨exprFitsW_val w enc e ρ hρ hef, hi0⟩
    | succ j ih =>
      intro a ha
      rw [iterM_succ_right] at ha
      obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
      obtain ⟨hva0, hia0⟩ := ih (Nat.le_of_succ_le hj) a0 ha0
      have hbj := hb j (Nat.lt_of_succ_le hj)
      exact ⟨hbj.valFitsW (ρ := .cons a0 ρ) ⟨hP, hia0⟩ ⟨hva0, hρ⟩ ha1,
        hbj.post (.cons a0 ρ) ⟨hP, hia0⟩ ⟨hva0, hρ⟩ a ha1⟩
  refine
    { fits := fun ρ hP hρ =>
        ⟨hn, (he ρ hP hρ).1, fun j hj a ha =>
          let ⟨hva, hia⟩ := hinv ρ hP hρ j (Nat.le_of_lt hj) a ha
          ⟨hva, (hb j hj).fits (.cons a ρ) ⟨hP, hia⟩ ⟨hva, hρ⟩⟩⟩
      post := fun ρ hP hρ y hy => (hinv ρ hP hρ n le_rfl y hy).2
      dyn := fun ρ hP hρ => by
        dsimp only [dynX]
        refine Nat.add_le_add (he ρ hP hρ).2.1 (Nat.mul_le_mul_left n ?_)
        let S_vals := {v | ∃ k < n, ∃ a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
            v = dynX A W body (.cons a ρ)}
        by_cases hne : S_vals.Nonempty
        · refine csSup_le hne ?_
          rintro _ ⟨k, hk, a, ha, rfl⟩
          obtain ⟨hva, hia⟩ := hinv ρ hP hρ k (Nat.le_of_lt hk) a ha
          exact (hb k hk).dyn (.cons a ρ) ⟨hP, hia⟩ ⟨hva, hρ⟩
        · have hemp : S_vals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          change sSup S_vals ≤ Bb
          rw [hemp]
          simp }

theorem SessOK.foldM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a u : Ty S}
    {P : Env Γ → Prop} (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (f : Comp O I (a :: u :: Γ) u)
    (ElemOK : Env Γ → a.denote → Prop)
    (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hz : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc z ρ ∧ exprWork W.f z ρ ≤ Bz ∧
      Inv ρ 0 (z.eval ρ))
    (hf : ∀ j < K,
      SessOK w enc A W
        (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ'))) f
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A W P (.foldM K l z f)
      (fun ρ y => Inv ρ (min K (l.eval ρ).length) y) (Bl + Bz + K * Bf) := by
  have hinv : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ j ≤ min K (l.eval ρ).length,
        ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)),
          ValFitsW w enc u acc ∧ Inv ρ j acc := by
    intro ρ hP hρ j hj
    induction j with
    | zero =>
      intro acc hacc
      simp only [List.take_zero, foldML] at hacc
      cases mem_gsupp_pure hacc
      obtain ⟨hzf, _, hi0⟩ := hz ρ hP hρ
      exact ⟨exprFitsW_val w enc z ρ hρ hzf, hi0⟩
    | succ j ih =>
      intro acc hacc
      have hjLen : j < (l.eval ρ).length := Nat.lt_of_succ_le (hj.trans (Nat.min_le_right _ _))
      have hjK : j < K := Nat.lt_of_succ_le (hj.trans (Nat.min_le_left _ _))
      rw [List.take_succ_eq_append_getElem hjLen, foldML_append_single] at hacc
      obtain ⟨acc0, hacc0, hacc1⟩ := mem_gsupp_bind hacc
      obtain ⟨hvacc0, hiacc0⟩ := ih (Nat.le_of_succ_le hj) acc0 hacc0
      obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      let x := (l.eval ρ)[j]
      have hxMem : x ∈ (l.eval ρ).take K := by
        rw [List.mem_take_iff_getElem]
        exact ⟨j, Nat.lt_min.mpr ⟨hjK, hjLen⟩, rfl⟩
      have hvx : ValFitsW w enc a x := hlv.2 x (List.mem_of_mem_take hxMem)
      have hfj := hf j hjK
      exact ⟨hfj.valFitsW (ρ := .cons x (.cons acc0 ρ)) ⟨hP, hle x hxMem, hiacc0⟩
          ⟨hvx, hvacc0, hρ⟩ hacc1,
        hfj.post (.cons x (.cons acc0 ρ)) ⟨hP, hle x hxMem, hiacc0⟩ ⟨hvx, hvacc0, hρ⟩ acc hacc1⟩
  refine
    { fits := fun ρ hP hρ => by
        obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
        have hlv := exprFitsW_val w enc l ρ hρ hlf
        refine ⟨hK, hlf, (hz ρ hP hρ).1, fun j hjK x hx acc hacc => ?_⟩
        have hjLen : j < (l.eval ρ).length := by
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hx
          exact hlt
        have hxMem : x ∈ (l.eval ρ).take K := by
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
          rw [List.mem_take_iff_getElem]
          exact ⟨j, Nat.lt_min.mpr ⟨hjK, hlt⟩, rfl⟩
        obtain ⟨hvacc, hiacc⟩ := hinv ρ hP hρ j (Nat.le_min.mpr ⟨Nat.le_of_lt hjK,
          Nat.le_of_lt hjLen⟩) acc hacc
        exact ⟨hvacc, (hf j hjK).fits (.cons x (.cons acc ρ)) ⟨hP, hle x hxMem, hiacc⟩
          ⟨hlv.2 x (List.mem_of_mem_take hxMem), hvacc, hρ⟩⟩
      post := fun ρ hP hρ y hy => by
        dsimp only [wireEval] at hy
        have htake : (l.eval ρ).take (min K (l.eval ρ).length) = (l.eval ρ).take K := by
          rcases Nat.le_total K (l.eval ρ).length with hle | hge
          · rw [Nat.min_eq_left hle]
          · rw [Nat.min_eq_right hge, List.take_length, List.take_of_length_le hge]
        have := (hinv ρ hP hρ (min K (l.eval ρ).length) le_rfl y (htake.symm ▸ hy)).2
        exact this
      dyn := fun ρ hP hρ => by
        dsimp only [dynX]
        refine Nat.add_le_add (Nat.add_le_add (hl ρ hP hρ).2.1 (hz ρ hP hρ).2.1)
          (Nat.mul_le_mul_left K ?_)
        let S_vals := {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A
          (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
            ((l.eval ρ).take k)),
            v = dynX A W f (.cons x (.cons acc ρ))}
        by_cases hne : S_vals.Nonempty
        · refine csSup_le hne ?_
          rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
          obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
          have hlv := exprFitsW_val w enc l ρ hρ hlf
          by_cases hkLen : k ≤ (l.eval ρ).length
          · obtain ⟨hvacc, hiacc⟩ := hinv ρ hP hρ k (Nat.le_min.mpr ⟨Nat.le_of_lt hk, hkLen⟩)
              acc hacc
            exact (hf k hk).dyn (.cons x (.cons acc ρ)) ⟨hP, hle x hx, hiacc⟩
              ⟨hlv.2 x (List.mem_of_mem_take hx), hvacc, hρ⟩
          · have hge : (l.eval ρ).length ≤ k := by omega
            have htake : (l.eval ρ).take k = (l.eval ρ).take (l.eval ρ).length := by
              rw [List.take_of_length_le hge, List.take_length]
            rw [htake] at hacc
            obtain ⟨hvacc, hiacc⟩ := hinv ρ hP hρ (l.eval ρ).length
              (Nat.le_min.mpr ⟨Nat.le_of_lt (lt_of_le_of_lt hge hk), le_rfl⟩) acc hacc
            exact (hf (l.eval ρ).length (lt_of_le_of_lt hge hk)).dyn (.cons x (.cons acc ρ))
              ⟨hP, hle x hx, hiacc⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hvacc, hρ⟩
        · have hemp : S_vals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          change sSup S_vals ≤ Bf
          rw [hemp]
          simp }

theorem SessOK.renameM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A W P' (cm.renameM ξ) Q' B where
  fits ρ' hp' hρ' := by
    obtain ⟨ρ, hp, hρ, hξ, _⟩ := hpull ρ' hp' hρ'
    exact (compFitsW_renameM w enc A cm ξ ρ ρ' hξ).mpr (h.fits ρ hp hρ)
  post ρ' hp' hρ' y hy := by
    obtain ⟨ρ, hp, hρ, hξ, hQ⟩ := hpull ρ' hp' hρ'
    rw [wireEval_renameM cm ξ ρ ρ' hξ] at hy
    exact hQ y (h.post ρ hp hρ y hy)
  dyn ρ' hp' hρ' := by
    obtain ⟨ρ, hp, hρ, hξ, _⟩ := hpull ρ' hp' hρ'
    rw [dynX_renameM A W cm ξ ρ ρ' hξ]
    exact h.dyn ρ hp hρ

end SessOKCombinators

/-! ## 3. `inlOpsE` preservation and `liftReE` / `liftReC` combinators -/

section InlAndLiftRe

theorem exprFitsW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprFitsW w enc (inlOpsE (O₂ := O₂) e) ρ ↔ exprFitsW w enc e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Iff.rfl
  | _, _, .add a b, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval,
      exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .take a b, ρ | _, _, .tget a b, ρ => by
    simp only [inlOpsE, exprFitsW,
      exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .cons a b, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval,
      exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .appendL _ a b, ρ => by
    simp only [inlOpsE, exprFitsW,
      exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .mulK _ a, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval, exprFitsW_inlOpsE w enc a ρ]
  | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ | _, _, .fst a, ρ
  | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => by
    simp only [inlOpsE, exprFitsW, exprFitsW_inlOpsE w enc a ρ]
  | _, _, .op o a, ρ =>
    and_congr (exprFitsW_inlOpsE w enc a ρ) (by
      change ValFitsW w enc (O₁.cod o) (O₁.eval o ((inlOpsE (O₂ := O₂) a).eval ρ)) ∧
          Fits w (opFitsK * w * (O₁.ioW o ((inlOpsE (O₂ := O₂) a).eval ρ) + 1)) ↔
        ValFitsW w enc (O₁.cod o) (O₁.eval o (a.eval ρ)) ∧
          Fits w (opFitsK * w * (O₁.ioW o (a.eval ρ) + 1))
      rw [Fig8Compile.inlOpsE_eval a ρ])
  | _, _, .ite c a b, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval, exprFitsW_inlOpsE w enc c ρ]
    cases c.eval ρ <;> simp [exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .tset c a b, ρ => by
    simp only [inlOpsE, exprFitsW,
      exprFitsW_inlOpsE w enc c ρ, exprFitsW_inlOpsE w enc a ρ, exprFitsW_inlOpsE w enc b ρ]
  | _, _, .caseOpt e n s, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval, exprFitsW_inlOpsE w enc e ρ]
    cases e.eval ρ with
    | none => simp [exprFitsW_inlOpsE w enc n ρ]
    | some x => simp [exprFitsW_inlOpsE w enc s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval, exprFitsW_inlOpsE w enc e ρ]
    cases e.eval ρ with
    | inl x => simp [exprFitsW_inlOpsE w enc l (.cons x ρ)]
    | inr y => simp [exprFitsW_inlOpsE w enc r (.cons y ρ)]
  | _, _, .letE e b, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval,
      exprFitsW_inlOpsE w enc e ρ, exprFitsW_inlOpsE w enc b (.cons (e.eval ρ) ρ)]
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ => by
    simp only [inlOpsE, exprFitsW, Fig8Compile.inlOpsE_eval, exprFitsW_inlOpsE w enc l ρ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
      exprFitsW_inlOpsE w enc p (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => by
    have hf : (fun y acc => (inlOpsE (O₂ := O₂) f).eval (.cons y (.cons acc ρ))) =
        (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
      funext fun y => funext fun acc => Fig8Compile.inlOpsE_eval f (.cons y (.cons acc ρ))
    dsimp only [inlOpsE, exprFitsW]
    rw [Fig8Compile.inlOpsE_eval l ρ, Fig8Compile.inlOpsE_eval z ρ, hf,
      exprFitsW_inlOpsE w enc l ρ, exprFitsW_inlOpsE w enc z ρ]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => forall_congr' fun x => imp_congr_right fun _ =>
        exprFitsW_inlOpsE w enc f (.cons x (.cons _ ρ))

theorem exprWork_inlOpsE {S : Sig} {O₁ O₂ : Ops S}
    (wf : (o : (Ops.sum O₁ O₂).Op) → ((Ops.sum O₁ O₂).dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprWork wf (inlOpsE (O₂ := O₂) e) ρ = exprWork (fun o x => wf (.inl o) x) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => by
    simp only [inlOpsE, exprWork, exprWork_inlOpsE wf a ρ, exprWork_inlOpsE wf b ρ]
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => by
    simp only [inlOpsE, exprWork, exprWork_inlOpsE wf a ρ]
  | _, _, .op o a, ρ => by
    let wf₁ : (o' : O₁.Op) → (O₁.dom o').denote → ℕ := fun o' x => wf (.inl o') x
    change exprWork wf (inlOpsE (O₂ := O₂) a) ρ + wf₁ o ((inlOpsE (O₂ := O₂) a).eval ρ) =
      exprWork wf₁ a ρ + wf₁ o (a.eval ρ)
    rw [Fig8Compile.inlOpsE_eval a ρ, exprWork_inlOpsE wf a ρ]
  | _, _, .ite c a b, ρ => by
    simp only [inlOpsE, exprWork,
      exprWork_inlOpsE wf c ρ, exprWork_inlOpsE wf a ρ, exprWork_inlOpsE wf b ρ]
  | _, _, .tset c a b, ρ => by
    simp only [inlOpsE, exprWork,
      exprWork_inlOpsE wf c ρ, exprWork_inlOpsE wf a ρ, exprWork_inlOpsE wf b ρ]
  | _, _, .caseOpt e n s, ρ => by
    simp only [inlOpsE, exprWork, Fig8Compile.inlOpsE_eval, exprWork_inlOpsE wf e ρ]
    cases e.eval ρ with
    | none => simp [exprWork_inlOpsE wf n ρ]
    | some x => simp [exprWork_inlOpsE wf s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
    simp only [inlOpsE, exprWork, Fig8Compile.inlOpsE_eval, exprWork_inlOpsE wf e ρ]
    cases e.eval ρ with
    | inl x => simp [exprWork_inlOpsE wf l (.cons x ρ)]
    | inr y => simp [exprWork_inlOpsE wf r (.cons y ρ)]
  | _, _, .letE e b, ρ => by
    simp only [inlOpsE, exprWork, Fig8Compile.inlOpsE_eval,
      exprWork_inlOpsE wf e ρ, exprWork_inlOpsE wf b (.cons (e.eval ρ) ρ)]
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ => by
    have hp : (fun x => exprWork wf (inlOpsE (O₂ := O₂) p) (.cons x ρ)) =
        (fun x => exprWork (fun o x => wf (.inl o) x) p (.cons x ρ)) :=
      funext fun x => exprWork_inlOpsE wf p (.cons x ρ)
    simp only [inlOpsE, exprWork, Fig8Compile.inlOpsE_eval, exprWork_inlOpsE wf l ρ, hp]
  | _, _, .foldrB K l z f, ρ => by
    have hfW : (fun y acc => exprWork wf (inlOpsE (O₂ := O₂) f) (.cons y (.cons acc ρ))) =
        (fun y acc => exprWork (fun o x => wf (.inl o) x) f (.cons y (.cons acc ρ))) :=
      funext fun y => funext fun acc => exprWork_inlOpsE wf f (.cons y (.cons acc ρ))
    simp only [inlOpsE, exprWork, Fig8Compile.inlOpsE_eval,
      exprWork_inlOpsE wf l ρ, exprWork_inlOpsE wf z ρ, hfW]

end InlAndLiftRe

/-! ## 4. Closed `dummyFig8SmRed` and `guardRed false` simulation certificates -/

section DummyAndGuardFalse

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt}
  {encPt : Pt → CryptoVerification.E2E.Bytes}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {lam : Pt}

theorem dummyFig8SmRed_init_sessOK {ιW : Type} {W_sp : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W_sp)) (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)))
    (W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0))) :
    SessOK w (aEnc ℓ Pt) A W (fun _ => True)
      (reSampR
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W_sp C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT
            (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))))).init
      (fun _ _ => True) 0 :=
  SessOK.ret A W (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)

theorem dummyFig8SmRed_handle_sessOK {ιW : Type} {W_sp : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W_sp)) (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)))
    (W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0))) :
    SessOK w (aEnc ℓ Pt) A W (fun _ => True)
      (reSampR
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W_sp C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT
            (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))))).handle
      (fun _ y => y.1 = .inl none) 0 :=
  SessOK.ret A W (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem dummyFig8SmRed_finish_sessOK {ιW : Type} {W_sp : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W_sp)) (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)))
    (W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt W_sp C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0))) :
    SessOK w (aEnc ℓ Pt) A W (fun _ => True)
      (reSampR
        (sessReSampFn ℓ Pt W_sp C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W_sp C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT
            (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))))).finish
      (fun _ _ => True) 0 :=
  SessOK.ret A W (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)

end DummyAndGuardFalse

end Computational.Proofs.WordRAM.Session.Fig8LiftSOK
