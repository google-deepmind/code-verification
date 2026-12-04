/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.RunCalls

/-!
# Blob abstract interpretation (`BlobAI`), generic core

Untrusted. A leaf-block invariant for the reach guard of `CompXBExact.SitesOK`:

* `OpsBaseBoundedOn P O Wop`: operators in `P` map `BaseFits W` inputs to `BaseFits (max W Wop)`
  outputs (the `P`-restricted form of the trusted `OpsBaseBounded`).
* `Expr.baseFits_eval_on`, `Expr.calls_baseFits_on`: under `ExprOps P e` and `Env.BaseFits W ρ`
  (`Wop ≤ W`), the value and every operator argument of `e` are `BaseFits W`.
* `Comp.baseFits_gsupp`: the same for every value in the guarded wire support, given sampler and
  accepted-answer `BaseFits` bounds.
* `sitesOK_blobR`: hence `SitesOK A (BlobR P W) cm ρ`, the blob reach guard at every site.
* `sitesOK_and`, `sitesOK_mono`: combining reach guards (e.g. with a nat-width guard).
* `Ty.io_le_ioCapV`, `callFitsV_of_baseFits`: `BaseFits Wb` plus nat/list widths give
  `CallFitsV Wb Wn Wl`.

List lengths and `.nat` values are not constrained by `BaseFits`; they are the separate `NatsLe`
side of `CallFitsV`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.BlobAI

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface SigIoCapSound SampBaseBounded
  Ty.baseFits_mono Env.baseFits_get bits)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_iterM_fits gsupp_foldML_fits gsupp_findML_mem
  gsupp_mapML_mem gsupp_consumeFirstML_mem)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (CallFitsV capWV Ty.ioCapV)
open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (sum_map_le_length_mul)

variable {S : Sig} {O : Ops S}

/-! ## 1. Restricted operator closure -/

/-- Operators in `P` map `BaseFits W` arguments to `BaseFits (max W Wop)` results. -/
@[expose] def OpsBaseBoundedOn (P : O.Op → Prop) (Wop : ℕ) : Prop :=
  ∀ o, P o → ∀ x W, (O.dom o).BaseFits W x → (O.cod o).BaseFits (max W Wop) (O.eval o x)

theorem OpsBaseBoundedOn.mono {P P' : O.Op → Prop} {Wop Wop' : ℕ} (hP : ∀ o, P' o → P o)
    (hW : Wop ≤ Wop') (h : OpsBaseBoundedOn P Wop) : OpsBaseBoundedOn P' Wop' :=
  fun o ho x W hx => Ty.baseFits_mono (by omega) _ _ (h o (hP o ho) x W hx)

/-- The two (identical) operator-membership predicates agree. -/
theorem exprOps_of_cs {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps P e → ExprOps P e := by
  intro Γ t e
  induction e <;>
    simp_all only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps, ExprOps,
      and_self, implies_true]

/-- Cons-introduction for `Env.BaseFits` (the anonymous constructor needs a known env). -/
theorem bfc {W : ℕ} {Γ : List (Ty S)} {t : Ty S} {x : t.denote} {ρ : Env Γ}
    (hx : t.BaseFits W x) (hρ : Env.BaseFits W ρ) : Env.BaseFits W (Env.cons x ρ) := ⟨hx, hρ⟩

/-- A `foldr` whose step preserves `Pb` on `Pa` elements keeps `Pb`, and every step meets `Q`. -/
theorem foldrAll_of {α β : Type} (f : α → β → β) (Q : α → β → Prop) (Pa : α → Prop)
    (Pb : β → Prop) (hf : ∀ x b, Pa x → Pb b → Pb (f x b)) (hQ : ∀ x b, Pa x → Pb b → Q x b) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Pa x) → Pb z → foldrAll f Q xs z ∧ Pb (xs.foldr f z)
  | [], _, _, hz => ⟨trivial, hz⟩
  | x :: xs, z, hxs, hz => by
    obtain ⟨h1, h2⟩ := foldrAll_of f Q Pa Pb hf hQ xs z
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hz
    have hx : Pa x := hxs x (by simp)
    exact ⟨⟨hQ x _ hx h2, h1⟩, hf x _ hx h2⟩

/-! ## 2. Expressions -/

section Expr

variable {P : O.Op → Prop} {Wop W : ℕ}

theorem Expr.baseFits_eval_on (hO : OpsBaseBoundedOn P Wop) (hW : Wop ≤ W)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ExprOps P e → ∀ (ρ : Env Γ), Env.BaseFits W ρ → t.BaseFits W (e.eval ρ) := by
  have hmax : max W Wop = W := Nat.max_eq_left hW
  induction e with
  | var v => intro _ ρ hρ; exact Env.baseFits_get ρ v hρ
  | unit | bool | nat | add | sub | mulK | divK | modK | lt | eqN | not | and | none | len | anyB =>
    intros; trivial
  | ite c a b _ iha ihb =>
    intro he ρ hρ; simp only [Expr.eval]; split
    · exact iha he.2.1 ρ hρ
    · exact ihb he.2.2 ρ hρ
  | pair a b iha ihb => intro he ρ hρ; exact ⟨iha he.1 ρ hρ, ihb he.2 ρ hρ⟩
  | fst a iha => intro he ρ hρ; exact (iha he ρ hρ).1
  | snd a iha => intro he ρ hρ; exact (iha he ρ hρ).2
  | inl a iha => intro he ρ hρ; exact iha he ρ hρ
  | inr a iha => intro he ρ hρ; exact iha he ρ hρ
  | some a iha => intro he ρ hρ; exact iha he ρ hρ
  | caseOpt e n s ihe ihn ihs =>
    intro he ρ hρ; have hv := ihe he.1 ρ hρ; simp only [Expr.eval]; split
    · exact ihn he.2.1 ρ hρ
    · next x hx => rw [hx] at hv; exact ihs he.2.2 (.cons x ρ) ⟨hv, hρ⟩
  | caseSum e l r ihe ihl ihr =>
    intro he ρ hρ; have hv := ihe he.1 ρ hρ; simp only [Expr.eval]; split
    · next x hx => rw [hx] at hv; exact ihl he.2.1 (.cons x ρ) ⟨hv, hρ⟩
    · next x hx => rw [hx] at hv; exact ihr he.2.2 (.cons x ρ) ⟨hv, hρ⟩
  | letE e b ihe ihb =>
    intro he ρ hρ; exact ihb he.2 (.cons (e.eval ρ) ρ) ⟨ihe he.1 ρ hρ, hρ⟩
  | op o a iha =>
    intro he ρ hρ; have := hO o he.1 _ W (iha he.2 ρ hρ); rwa [hmax] at this
  | nil => intro _ _ _ x hx; simp [Expr.eval] at hx
  | cons x l ihx ihl =>
    intro he ρ hρ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ihx he.1 ρ hρ
    · exact ihl he.2 ρ hρ y hy
  | take n l _ ihl =>
    intro he ρ hρ y hy; exact ihl he.2 ρ hρ y (List.mem_of_mem_take hy)
  | appendL K a b iha ihb =>
    intro he ρ hρ y hy
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact iha he.1 ρ hρ y hy
    · exact ihb he.2 ρ hρ y hy
  | findB K l p ihl _ =>
    intro he ρ hρ; simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact ihl he.1 ρ hρ v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro he ρ hρ y hy; simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf he.2 (.cons x ρ) ⟨ihl he.1 ρ hρ x (List.mem_of_mem_take hx), hρ⟩
  | foldrB K l z f ihl ihz ihf =>
    intro he ρ hρ; simp only [Expr.eval]
    exact (foldrAll_of (fun x acc => f.eval (.cons x (.cons acc ρ))) (fun _ _ => True)
      (fun x => Ty.BaseFits W _ x) (fun b => Ty.BaseFits W _ b)
      (fun x b hx hb => ihf he.2.2 (.cons x (.cons b ρ)) ⟨hx, hb, hρ⟩) (fun _ _ _ _ => trivial)
      ((l.eval ρ).take K) (z.eval ρ) (fun x hx => ihl he.1 ρ hρ x (List.mem_of_mem_take hx))
      (ihz he.2.1 ρ hρ)).2
  | tconst a iha => intro he ρ hρ _; exact iha he ρ hρ
  | tget m i ihm _ => intro he ρ hρ; exact ihm he.1 ρ hρ _
  | tset m i a ihm _ iha =>
    intro he ρ hρ j; simp only [Expr.eval]; split
    · exact iha he.2.2 ρ hρ
    · exact ihm he.1 ρ hρ j

/-- Every operator met while evaluating `e` is in `P` (unconditional form). -/
theorem Expr.calls_of_ops {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ExprOps P e → ∀ (ρ : Env Γ), ExprCalls (fun o _ => P o) e ρ := by
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro he ρ; exact iha he ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro he ρ; exact ⟨iha he.1 ρ, ihb he.2 ρ⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro he ρ; exact ⟨ihc he.1 ρ, iha he.2.1 ρ, ihb he.2.2 ρ⟩
  | letE a b iha ihb =>
    intro he ρ; exact ⟨iha he.1 ρ, ihb he.2 _⟩
  | op o a iha =>
    intro he ρ; exact ⟨iha he.2 ρ, he.1⟩
  | caseOpt e n s ihe ihn ihs =>
    intro he ρ
    refine ⟨ihe he.1 ρ, ?_⟩
    cases e.eval ρ with
    | none => exact ihn he.2.1 ρ
    | some v => exact ihs he.2.2 (.cons v ρ)
  | caseSum e l r ihe ihl ihr =>
    intro he ρ
    refine ⟨ihe he.1 ρ, ?_⟩
    cases e.eval ρ with
    | inl a => exact ihl he.2.1 (.cons a ρ)
    | inr b => exact ihr he.2.2 (.cons b ρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro he ρ
    exact ⟨ihl he.1 ρ, fun x _ => ihq he.2 (.cons x ρ)⟩
  | foldrB K l z f ihl ihz ihf =>
    intro he ρ
    refine ⟨ihl he.1 ρ, ihz he.2.1 ρ, ?_⟩
    exact (foldrAll_of (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls (fun o _ => P o) f (.cons x (.cons acc ρ)))
      (fun _ => True) (fun _ => True)
      (fun _ _ _ _ => trivial)
      (fun x b _ _ => ihf he.2.2 (.cons x (.cons b ρ)))
      ((l.eval ρ).take K) (z.eval ρ) (fun _ _ => trivial) trivial).1

end Expr

/-! ## 3. Computations: guarded wire support and the blob reach guard -/

section Comp

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)

variable {P : O.Op → Prop} {Wop Wsamp W : ℕ}

/-- **Guarded-support blob bound.** Every value in the guarded support of `wireEval c ρ` is
`BaseFits W`, when operators of `c` are in `P`, `P`-operators and samplers grow leaves to at most
`W`, and every answer accepted by the guard is `BaseFits W`. -/
theorem Comp.baseFits_gsupp (hO : OpsBaseBoundedOn P Wop) (hS : SampBaseBounded I.smp Wsamp)
    (hWop : Wop ≤ W) (hWs : Wsamp ≤ W) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).BaseFits W y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompOps P c → ∀ (ρ : Env Γ), Env.BaseFits W ρ → ∀ y ∈ gsupp I A (wireEval c ρ),
      t.BaseFits W y := by
  have hev := @Expr.baseFits_eval_on S O P Wop W hO hWop
  have hmaxS : max W Wsamp = W := Nat.max_eq_left hWs
  induction c with
  | ret e =>
    intro hc ρ hρ y hy
    simp only [wireEval] at hy; cases mem_gsupp_pure hy
    exact hev e (exprOps_of_cs e hc) ρ hρ
  | bind c k ihc ihk =>
    intro hc ρ hρ y hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact ihk hc.2 _ (bfc (ihc hc.1 ρ hρ x hx) (hρ)) y hy
  | ite b c d ihc ihd =>
    intro hc ρ hρ y hy
    simp only [wireEval] at hy
    split at hy
    · exact ihc hc.2.1 ρ hρ y hy
    · exact ihd hc.2.2 ρ hρ y hy
  | caseOpt e n s ihn ihs =>
    intro hc ρ hρ y hy
    have he := hev e (exprOps_of_cs e hc.1) ρ hρ
    simp only [wireEval] at hy
    split at hy
    · exact ihn hc.2.1 ρ hρ y hy
    · next x hx => rw [hx] at he; exact ihs hc.2.2 _ (bfc (he) (hρ)) y hy
  | caseSum e l r ihl ihr =>
    intro hc ρ hρ y hy
    have he := hev e (exprOps_of_cs e hc.1) ρ hρ
    simp only [wireEval] at hy
    split at hy
    · next x hx => rw [hx] at he; exact ihl hc.2.1 _ (bfc (he) (hρ)) y hy
    · next x hx => rw [hx] at he; exact ihr hc.2.2 _ (bfc (he) (hρ)) y hy
  | sample s e =>
    intro hc ρ hρ y hy
    simp only [wireEval] at hy
    have := hS s _ W (hev e (exprOps_of_cs e hc) ρ hρ) y (gsupp_coins_subset A _ hy)
    rwa [hmaxS] at this
  | query g e =>
    intro _ ρ _ y hy
    simp only [wireEval] at hy
    exact hA g _ y (gsupp_query_inr_subset A g _ hy)
  | iter n e body ihb =>
    intro hc ρ hρ y hy
    simp only [wireEval] at hy
    exact gsupp_iterM_fits A (fun _ a => Ty.BaseFits W _ a) 0 (fun a => wireEval body (.cons a ρ))
      (fun _ a ha y hy => ihb hc.2 _ (bfc (ha) (hρ)) y hy) n 0 (e.eval ρ)
      (hev e (exprOps_of_cs e hc.1) ρ hρ) y hy
  | findM K l p _ =>
    intro hc ρ hρ y hy
    have hl := hev l (exprOps_of_cs l hc.1) ρ hρ
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact hl v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro hc ρ hρ y hy
    have hl := hev l (exprOps_of_cs l hc.1) ρ hρ
    simp only [wireEval] at hy
    obtain ⟨-, hm⟩ := gsupp_mapML_mem A _ _ y hy
    intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz
    exact ihf hc.2 _ (bfc (hl x (List.mem_of_mem_take hx)) (hρ)) z hz
  | consumeFirstM K l p mk _ =>
    intro hc ρ hρ y hy
    have hl := hev l (exprOps_of_cs l hc.1) ρ hρ
    simp only [wireEval] at hy
    obtain ⟨-, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    refine ⟨trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl _ (List.mem_of_mem_take hx)
    · exact hev mk (exprOps_of_cs mk hc.2.2) _ ⟨hl x (List.mem_of_mem_take hx), hρ⟩
  | foldM K l z f ihf =>
    intro hc ρ hρ y hy
    have hl := hev l (exprOps_of_cs l hc.1) ρ hρ
    simp only [wireEval] at hy
    exact gsupp_foldML_fits A (fun _ b => Ty.BaseFits W _ b) (fun x => Ty.BaseFits W _ x) 0
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun _ x b hx hb b' hb' => ihf hc.2.2 _ (bfc hx (bfc hb hρ)) b' hb') ((l.eval ρ).take K) 0 (z.eval ρ)
      (fun x hx => hl x (List.mem_of_mem_take hx)) (hev z (exprOps_of_cs z hc.2.1) ρ hρ) y hy

/-! ### Combining reach guards -/

theorem sitesOK_mono (A : AnsPred I)
    {R R' : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop}
    (h : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ → R' e ρ)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), SitesOK A R cm ρ → SitesOK A R' cm ρ := by
  induction cm with
  | ret e | sample _ e | query _ e => intro ρ hc; exact h e ρ hc
  | bind c k ihc ihk => intro ρ hc; exact ⟨ihc ρ hc.1, fun x hx => ihk _ (hc.2 x hx)⟩
  | ite b c d ihc ihd =>
    intro ρ hc; exact ⟨h b ρ hc.1, fun hb => ihc ρ (hc.2.1 hb), fun hb => ihd ρ (hc.2.2 hb)⟩
  | caseOpt e n s ihn ihs =>
    intro ρ hc
    refine ⟨h e ρ hc.1, ?_⟩
    have h2 := hc.2
    revert h2
    cases e.eval ρ with
    | none => exact ihn ρ
    | some v => exact ihs _
  | caseSum e l r ihl ihr =>
    intro ρ hc
    refine ⟨h e ρ hc.1, ?_⟩
    have h2 := hc.2
    revert h2
    cases e.eval ρ with
    | inl a => exact ihl _
    | inr b => exact ihr _
  | iter n e body ihb =>
    intro ρ hc; exact ⟨h e ρ hc.1, fun k hk a ha => ihb _ (hc.2 k hk a ha)⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ρ hc; exact ⟨h l ρ hc.1, fun x hx => ihp _ (hc.2 x hx)⟩
  | consumeFirstM K l p mk ihp =>
    intro ρ hc
    exact ⟨h l ρ hc.1, fun x hx => ⟨ihp _ (hc.2 x hx).1, h mk _ (hc.2 x hx).2⟩⟩
  | foldM K l z f ihf =>
    intro ρ hc
    exact ⟨h l ρ hc.1, h z ρ hc.2.1, fun k hk x hx acc ha => ihf _ (hc.2.2 k hk x hx acc ha)⟩

theorem sitesOK_and (A : AnsPred I)
    {R₁ R₂ : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), SitesOK A R₁ cm ρ → SitesOK A R₂ cm ρ →
      SitesOK A (fun e ρ => R₁ e ρ ∧ R₂ e ρ) cm ρ := by
  induction cm with
  | ret e | sample _ e | query _ e => intro ρ h₁ h₂; exact ⟨h₁, h₂⟩
  | bind c k ihc ihk =>
    intro ρ h₁ h₂; exact ⟨ihc ρ h₁.1 h₂.1, fun x hx => ihk _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | ite b c d ihc ihd =>
    intro ρ h₁ h₂
    exact ⟨⟨h₁.1, h₂.1⟩, fun hb => ihc ρ (h₁.2.1 hb) (h₂.2.1 hb),
      fun hb => ihd ρ (h₁.2.2 hb) (h₂.2.2 hb)⟩
  | caseOpt e n s ihn ihs =>
    intro ρ h₁ h₂
    refine ⟨⟨h₁.1, h₂.1⟩, ?_⟩
    have a₁ := h₁.2
    have a₂ := h₂.2
    revert a₁ a₂
    cases e.eval ρ with
    | none => exact ihn ρ
    | some v => exact ihs _
  | caseSum e l r ihl ihr =>
    intro ρ h₁ h₂
    refine ⟨⟨h₁.1, h₂.1⟩, ?_⟩
    have a₁ := h₁.2
    have a₂ := h₂.2
    revert a₁ a₂
    cases e.eval ρ with
    | inl a => exact ihl _
    | inr b => exact ihr _
  | iter n e body ihb =>
    intro ρ h₁ h₂
    exact ⟨⟨h₁.1, h₂.1⟩, fun k hk a ha => ihb _ (h₁.2 k hk a ha) (h₂.2 k hk a ha)⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ρ h₁ h₂; exact ⟨⟨h₁.1, h₂.1⟩, fun x hx => ihp _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | consumeFirstM K l p mk ihp =>
    intro ρ h₁ h₂
    exact ⟨⟨h₁.1, h₂.1⟩, fun x hx =>
      ⟨ihp _ (h₁.2 x hx).1 (h₂.2 x hx).1, (h₁.2 x hx).2, (h₂.2 x hx).2⟩⟩
  | foldM K l z f ihf =>
    intro ρ h₁ h₂
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩,
      fun k hk x hx acc ha => ihf _ (h₁.2.2 k hk x hx acc ha) (h₂.2.2 k hk x hx acc ha)⟩

/-- **Operator membership at every site.** If the operators of `cm` are in `P`, then at every
reachable site every operator met during evaluation is in `P` (no blob invariant needed). -/
theorem sitesOK_ops (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    CompOps P cm → ∀ (ρ : Env Γ), SitesOK A (fun e _ => ExprOps P e) cm ρ := by
  induction cm with
  | ret e | sample _ e | query _ e => intro hc ρ; exact exprOps_of_cs e hc
  | bind c k ihc ihk => intro hc ρ; exact ⟨ihc hc.1 ρ, fun x _ => ihk hc.2 _⟩
  | ite b c d ihc ihd =>
    intro hc ρ; exact ⟨exprOps_of_cs b hc.1, fun _ => ihc hc.2.1 ρ, fun _ => ihd hc.2.2 ρ⟩
  | caseOpt e n s ihn ihs =>
    intro hc ρ
    refine ⟨exprOps_of_cs e hc.1, ?_⟩
    cases e.eval ρ with
    | none => exact ihn hc.2.1 ρ
    | some v => exact ihs hc.2.2 _
  | caseSum e l r ihl ihr =>
    intro hc ρ
    refine ⟨exprOps_of_cs e hc.1, ?_⟩
    cases e.eval ρ with
    | inl a => exact ihl hc.2.1 _
    | inr b => exact ihr hc.2.2 _
  | iter n e body ihb =>
    intro hc ρ; exact ⟨exprOps_of_cs e hc.1, fun _ _ _ _ => ihb hc.2 _⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro hc ρ; exact ⟨exprOps_of_cs l hc.1, fun _ _ => ihp hc.2 _⟩
  | consumeFirstM K l p mk ihp =>
    intro hc ρ
    exact ⟨exprOps_of_cs l hc.1, fun _ _ => ⟨ihp hc.2.1 _, exprOps_of_cs mk hc.2.2⟩⟩
  | foldM K l z f ihf =>
    intro hc ρ
    exact ⟨exprOps_of_cs l hc.1, exprOps_of_cs z hc.2.1, fun _ _ _ _ _ _ => ihf hc.2.2 _⟩

/-- **G4's form:** `CompOps P cm` gives, at every site, `ExprCalls (fun o _ => P o)`. -/
theorem sitesOK_calls_of_compOps (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (hc : CompOps P cm) (ρ : Env Γ) :
    SitesOK A (fun e ρ => ExprCalls (fun o _ => P o) e ρ) cm ρ :=
  sitesOK_mono A (fun e ρ h => Expr.calls_of_ops e h ρ) cm ρ (sitesOK_ops A cm hc ρ)

end Comp

/-! ## 4. From leaf bounds to `CallFitsV` -/

section CallFits

/-- Nat leaves have at most `Wn` bits and lists at most `Wl` entries (blob leaves unconstrained). -/
@[expose] def Ty.NatsLe (Wn Wl : ℕ) : (t : Ty S) → t.denote → Prop
  | .base _, _ => True
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => bits n ≤ Wn
  | .opt _, none => True
  | .opt t, some a => Ty.NatsLe Wn Wl t a
  | .prod t u, x => Ty.NatsLe Wn Wl t x.1 ∧ Ty.NatsLe Wn Wl u x.2
  | .sum t _, .inl a => Ty.NatsLe Wn Wl t a
  | .sum _ u, .inr b => Ty.NatsLe Wn Wl u b
  | .list t, l => l.length ≤ Wl ∧ ∀ x ∈ l, Ty.NatsLe Wn Wl t x
  | .tbl _, _ => True

/-- Per-sort-width I/O cap soundness: `BaseFits Wb` plus `NatsLe Wn Wl` bound `Ty.io` by
`Ty.ioCapV Wb Wn Wl`. -/
theorem Ty.io_le_ioCapV (hS : SigIoCapSound S) {Wb Wn Wl : ℕ} :
    ∀ (t : Ty S) (v : t.denote), t.BaseFits Wb v → Ty.NatsLe Wn Wl t v →
      t.io v ≤ Ty.ioCapV Wb Wn Wl t
  | .base b, x, h, _ => hS b x Wb h
  | .unit, _, _, _ => le_rfl
  | .bool, _, _, _ => le_rfl
  | .nat, n, _, h => by
      have : bits n / 256 ≤ Wn / 256 := Nat.div_le_div_right h
      simp only [Ty.io, Ty.ioCapV]; omega
  | .opt _, none, _, _ => by simp only [Ty.io, Ty.ioCapV]; omega
  | .opt t, some a, h, hn => by
      have := Ty.io_le_ioCapV hS t a h hn
      simp only [Ty.io, Ty.ioCapV]; omega
  | .prod t u, x, h, hn => by
      have := Ty.io_le_ioCapV hS t x.1 h.1 hn.1
      have := Ty.io_le_ioCapV hS u x.2 h.2 hn.2
      simp only [Ty.io, Ty.ioCapV]; omega
  | .sum t u, .inl a, h, hn => by
      have := Ty.io_le_ioCapV hS t a h hn
      have := le_max_left (Ty.ioCapV Wb Wn Wl t) (Ty.ioCapV Wb Wn Wl u)
      simp only [Ty.io, Ty.ioCapV]; omega
  | .sum t u, .inr b, h, hn => by
      have := Ty.io_le_ioCapV hS u b h hn
      have := le_max_right (Ty.ioCapV Wb Wn Wl t) (Ty.ioCapV Wb Wn Wl u)
      simp only [Ty.io, Ty.ioCapV]; omega
  | .list t, l, h, hn => by
      have hs := sum_map_le_length_mul t.io (Ty.ioCapV Wb Wn Wl t) l
        (fun x hx => Ty.io_le_ioCapV hS t x (h x hx) (hn.2 x hx))
      have hl := Nat.mul_le_mul_right (Ty.ioCapV Wb Wn Wl t) hn.1
      simp only [Ty.io, Ty.ioCapV]; omega
  | .tbl _, _, _, _ => by simp only [Ty.io, Ty.ioCapV]; omega

/-- **`CallFitsV` from leaf bounds** on the argument and the result. -/
theorem callFitsV_of_baseFits (hS : SigIoCapSound S) {Wb Wn Wl : ℕ} (o : O.Op)
    (x : (O.dom o).denote) (h1 : (O.dom o).BaseFits Wb x) (h2 : (O.cod o).BaseFits Wb (O.eval o x))
    (h3 : Ty.NatsLe Wn Wl (O.dom o) x) (h4 : Ty.NatsLe Wn Wl (O.cod o) (O.eval o x)) :
    CallFitsV Wb Wn Wl o x := by
  have := Ty.io_le_ioCapV hS _ x h1 h3
  have := Ty.io_le_ioCapV hS _ _ h2 h4
  simp only [CallFitsV, Ops.ioW, capWV]; omega

end CallFits

end Computational.Proofs.WordRAM.Compile.BlobAI
