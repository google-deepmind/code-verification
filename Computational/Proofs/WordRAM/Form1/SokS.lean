/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# `SitesOK` monotonicity and `exprWork` / `dynX` under variable renaming (`SokS`)

Untrusted, proof-side only. Provides `SitesOK.mono`, `exprWork_rename`, `dynX_rename`, and
`dynX_wk1` for transporting dynamic work bounds across `exprRename` / `compRename`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.SokS

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface Var pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (lift_get wireEval_rename)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX foldrX)
open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen exprRename compRename exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (wkRen1)

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Monotonicity of `SitesOK` in the site predicate. -/
theorem SitesOK.mono (A : AnsPred I)
    {R R' : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop}
    (hRR : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ → R' e ρ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → SitesOK A R' cm ρ
  | _, _, .ret e, ρ, h => hRR e ρ h
  | _, _, .bind _ _, ρ, h =>
    ⟨SitesOK.mono A hRR _ ρ h.1, fun x hx => SitesOK.mono A hRR _ (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b _ _, ρ, h =>
    ⟨hRR b ρ h.1, fun ht => SitesOK.mono A hRR _ ρ (h.2.1 ht),
      fun hf => SitesOK.mono A hRR _ ρ (h.2.2 hf)⟩
  | _, _, .caseOpt e n s, ρ, h => by
    refine ⟨hRR e ρ h.1, ?_⟩
    have h2 := h.2
    revert h2
    cases e.eval ρ with
    | none => exact SitesOK.mono A hRR n ρ
    | some v => exact SitesOK.mono A hRR s (.cons v ρ)
  | _, _, .caseSum e l r, ρ, h => by
    refine ⟨hRR e ρ h.1, ?_⟩
    have h2 := h.2
    revert h2
    cases e.eval ρ with
    | inl a => exact SitesOK.mono A hRR l (.cons a ρ)
    | inr b => exact SitesOK.mono A hRR r (.cons b ρ)
  | _, _, .sample _ e, ρ, h => hRR e ρ h
  | _, _, .query _ e, ρ, h => hRR e ρ h
  | _, _, .iter _ e body, ρ, h =>
    ⟨hRR e ρ h.1, fun k hk a ha => SitesOK.mono A hRR body (.cons a ρ) (h.2 k hk a ha)⟩
  | _, _, .findM _ l p, ρ, h =>
    ⟨hRR l ρ h.1, fun x hx => SitesOK.mono A hRR p (.cons x ρ) (h.2 x hx)⟩
  | _, _, .anyM _ l p, ρ, h =>
    ⟨hRR l ρ h.1, fun x hx => SitesOK.mono A hRR p (.cons x ρ) (h.2 x hx)⟩
  | _, _, .mapM _ l f, ρ, h =>
    ⟨hRR l ρ h.1, fun x hx => SitesOK.mono A hRR f (.cons x ρ) (h.2 x hx)⟩
  | _, _, .consumeFirstM _ l p mk, ρ, h =>
    ⟨hRR l ρ h.1, fun x hx => ⟨SitesOK.mono A hRR p (.cons x ρ) (h.2 x hx).1,
      hRR mk (.cons x ρ) (h.2 x hx).2⟩⟩
  | _, _, .foldM _ l z f, ρ, h =>
    ⟨hRR l ρ h.1, hRR z ρ h.2.1,
      fun k hk x hx acc ha => SitesOK.mono A hRR f (.cons x (.cons acc ρ)) (h.2.2 k hk x hx acc ha)⟩

private theorem foldrX_congr {α β : Type} {f₁ f₂ : α → β → β} {g₁ g₂ : α → β → Nat}
    (hf : ∀ x acc, f₁ x acc = f₂ x acc) (hg : ∀ x acc, g₁ x acc = g₂ x acc) :
    ∀ (xs : List α) (z : β), foldrX f₁ g₁ xs z = foldrX f₂ g₂ xs z
  | [], _ => rfl
  | x :: xs, z => by
    have hfold : List.foldr f₁ z xs = List.foldr f₂ z xs := by
      induction xs with
      | nil => rfl
      | cons y ys ih => simp only [List.foldr_cons, ih, hf]
    simp only [foldrX, hfold, hg, foldrX_congr hf hg xs z]

theorem exprWork_rename (f : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      exprWork f (exprRename ξ e) ρ' = exprWork f e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | op o a iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, iha ξ ρ ρ' hρ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | letE a b iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ,
      ihb (liftRen ξ) (.cons (a.eval ρ) ρ) (.cons (a.eval ρ) ρ') (lift_get ξ hρ _)]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | caseOpt e n s ihe ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [Option.elim, ihn ξ ρ ρ' hρ]
    | some x => simp only [Option.elim, ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  | caseSum e l r ihe ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprWork, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [Sum.elim, ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [Sum.elim, ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [exprRename, exprWork, loopX, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, hp]
  | foldrB K l z g ihl ihz ihg =>
    intro Δ ξ ρ ρ' hρ
    have hge := fun y acc => exprRename_eval g (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    have hg := fun y acc => ihg (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [exprRename, exprWork, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      exprRename_eval z ξ ρ ρ' hρ, foldrX_congr hge hg]

/-- `dynX` commutes with `compRename`. -/
theorem dynX_rename (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      dynX A W (compRename ξ c) ρ' = dynX A W c ρ := by
  induction c with
  | ret e => intro Δ ξ ρ ρ' hρ; simp only [compRename, dynX, exprWork_rename W.f e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    intro Δ ξ ρ ρ' hρ
    have hk := fun x => ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, dynX, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ, hk]
  | ite b c d ihc ihd =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, dynX, exprWork_rename W.f b ξ ρ ρ' hρ,
      exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, dynX, exprWork_rename W.f e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [Option.elim, ihn ξ ρ ρ' hρ]
    | some x => simp only [Option.elim, ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  | caseSum e l r ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, dynX, exprWork_rename W.f e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [Sum.elim, ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [Sum.elim, ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  | sample _ e =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, dynX, exprWork_rename W.f e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
  | query _ e =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, dynX]
    rw [exprWork_rename W.f e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    intro Δ ξ ρ ρ' hρ
    have hb := fun x => ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hw := fun x => wireEval_rename (I := I) body (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (lift_get ξ hρ x)
    simp only [compRename, dynX, exprWork_rename W.f e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ, hb, hw]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX,
      exprWork_rename W.f l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, hp]
  | consumeFirstM K l p mk ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hm := fun x => exprWork_rename W.f mk (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (lift_get ξ hρ x)
    simp only [compRename, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX,
      exprWork_rename W.f l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, hp, hm]
  | foldM K l z f ihf =>
    intro Δ ξ ρ ρ' hρ
    have hf := fun y acc => ihf (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    have hw := fun y acc => wireEval_rename (I := I) f (liftRen (liftRen ξ))
      (.cons y (.cons acc ρ)) (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [compRename, dynX, exprWork_rename W.f l ξ ρ ρ' hρ,
      exprWork_rename W.f z ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      exprRename_eval z ξ ρ ρ' hρ, hf, hw]

end Generic

theorem dynX_wk1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (W : SiteD pqAtomicOps I)
    {Γ : List (Ty pqAtomicSig)} {X Y t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (X :: Γ) t) (p : X.denote) (y : Y.denote) (ρ : Env Γ) :
    dynX A W (compRename wkRen1 c) (.cons p (.cons y ρ)) = dynX A W c (.cons p ρ) :=
  dynX_rename A W c wkRen1 (.cons p ρ) (.cons p (.cons y ρ)) (fun v => by cases v <;> rfl)

end Computational.Proofs.WordRAM.Form1.SokS
