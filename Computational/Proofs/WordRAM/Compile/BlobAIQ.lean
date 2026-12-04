/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.BlobAI  -- proof-setup: allow-public-import

/-!
# Blob abstract interpretation with a per-call side condition (`BlobAIQ`)

Untrusted. The call-predicate form of `BlobAI`: an operator may need a side condition `Q o x` on
its argument (beyond `BaseFits`) to bound its output leaves, e.g. `pbVarint`, whose output length
is bounded by the bit length of its `.nat` argument. `Q` is supplied by a separate reach guard
(`SitesOK A (fun e ρ => ExprCalls Q e ρ)`, e.g. from a nat-width guard), not assumed.

* `OpsBaseBoundedQ Q Wop`: operator calls satisfying `Q` map `BaseFits W` arguments to
  `BaseFits (max W Wop)` results.
* `Expr.baseFits_eval_q`, `Expr.calls_baseFits_q`: under `ExprCalls Q e ρ` and `Env.BaseFits W ρ`.
* `gsupp_iterM_reach`, `gsupp_foldML_reach`: reachable-state invariants for loops whose step
  hypothesis is only available on reachable states (as `SitesOK` provides).
* `Comp.baseFits_gsupp_q`: guarded-support `BaseFits` under the `Q` reach guard.
* `sitesOK_blobQ`: `SitesOK A (fun e ρ => ExprCalls Q e ρ ∧ Env.BaseFits W ρ) cm ρ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.BlobAIQ

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface SampBaseBounded Ty.baseFits_mono
  Env.baseFits_get iterM foldML)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.BlobAI (bfc)

variable {S : Sig} {O : Ops S}

/-! ## 1. Call-predicate operator closure -/

/-- Operator calls satisfying `Q` grow leaves to at most `max W Wop`. -/
@[expose] def OpsBaseBoundedQ (Q : (o : O.Op) → (O.dom o).denote → Prop) (Wop : ℕ) : Prop :=
  ∀ o x W, Q o x → (O.dom o).BaseFits W x → (O.cod o).BaseFits (max W Wop) (O.eval o x)

/-- A `foldr` invariant with a per-step hypothesis, also transporting the per-step predicate. -/
theorem foldrAll_inv {α β : Type} (f : α → β → β) (Qc Rc : α → β → Prop) (Pa : α → Prop)
    (Pb : β → Prop) (hf : ∀ x b, Pa x → Pb b → Qc x b → Pb (f x b))
    (hR : ∀ x b, Pa x → Pb b → Qc x b → Rc x b) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Pa x) → Pb z → foldrAll f Qc xs z →
      foldrAll f Rc xs z ∧ Pb (xs.foldr f z)
  | [], _, _, hz, _ => ⟨trivial, hz⟩
  | x :: xs, z, hxs, hz, hc => by
    obtain ⟨h1, h2⟩ := foldrAll_inv f Qc Rc Pa Pb hf hR xs z
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hz hc.2
    have hx : Pa x := hxs x (by simp)
    exact ⟨⟨hR x _ hx h2 hc.1, h1⟩, hf x _ hx h2 hc.1⟩

/-! ## 2. Expressions -/

section Expr

variable {Q : (o : O.Op) → (O.dom o).denote → Prop} {Wop W : ℕ}

theorem Expr.baseFits_eval_q (hO : OpsBaseBoundedQ Q Wop) (hW : Wop ≤ W)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ (ρ : Env Γ), ExprCalls Q e ρ → Env.BaseFits W ρ → t.BaseFits W (e.eval ρ) := by
  have hmax : max W Wop = W := Nat.max_eq_left hW
  induction e with
  | var v => intro ρ _ hρ; exact Env.baseFits_get ρ v hρ
  | unit | bool | nat | add | sub | mulK | divK | modK | lt | eqN | not | and | none | len | anyB =>
    intros; trivial
  | ite c a b _ iha ihb =>
    intro ρ he hρ; simp only [Expr.eval]; split
    · exact iha ρ he.2.1 hρ
    · exact ihb ρ he.2.2 hρ
  | pair a b iha ihb => intro ρ he hρ; exact ⟨iha ρ he.1 hρ, ihb ρ he.2 hρ⟩
  | fst a iha => intro ρ he hρ; exact (iha ρ he hρ).1
  | snd a iha => intro ρ he hρ; exact (iha ρ he hρ).2
  | inl a iha => intro ρ he hρ; exact iha ρ he hρ
  | inr a iha => intro ρ he hρ; exact iha ρ he hρ
  | some a iha => intro ρ he hρ; exact iha ρ he hρ
  | caseOpt e n s ihe ihn ihs =>
    intro ρ he hρ; have hv := ihe ρ he.1 hρ; have h2 := he.2
    simp only [Expr.eval]; split
    · next hx => rw [hx] at h2; exact ihn ρ h2 hρ
    · next x hx => rw [hx] at hv h2; exact ihs (.cons x ρ) h2 (bfc hv hρ)
  | caseSum e l r ihe ihl ihr =>
    intro ρ he hρ; have hv := ihe ρ he.1 hρ; have h2 := he.2
    simp only [Expr.eval]; split
    · next x hx => rw [hx] at hv h2; exact ihl (.cons x ρ) h2 (bfc hv hρ)
    · next x hx => rw [hx] at hv h2; exact ihr (.cons x ρ) h2 (bfc hv hρ)
  | letE e b ihe ihb =>
    intro ρ he hρ; exact ihb (.cons (e.eval ρ) ρ) he.2 (bfc (ihe ρ he.1 hρ) hρ)
  | op o a iha =>
    intro ρ he hρ; have := hO o _ W he.2 (iha ρ he.1 hρ); rwa [hmax] at this
  | nil => intro _ _ _ x hx; simp [Expr.eval] at hx
  | cons x l ihx ihl =>
    intro ρ he hρ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ihx ρ he.1 hρ
    · exact ihl ρ he.2 hρ y hy
  | take n l _ ihl =>
    intro ρ he hρ y hy; exact ihl ρ he.2 hρ y (List.mem_of_mem_take hy)
  | appendL K a b iha ihb =>
    intro ρ he hρ y hy
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact iha ρ he.1 hρ y hy
    · exact ihb ρ he.2 hρ y hy
  | findB K l p ihl _ =>
    intro ρ he hρ; simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact ihl ρ he.1 hρ v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro ρ he hρ y hy; simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf (.cons x ρ) (he.2 x hx) (bfc (ihl ρ he.1 hρ x (List.mem_of_mem_take hx)) hρ)
  | foldrB K l z f ihl ihz ihf =>
    intro ρ he hρ; simp only [Expr.eval]
    exact (foldrAll_inv (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls Q f (.cons x (.cons acc ρ))) (fun _ _ => True)
      (fun x => Ty.BaseFits W _ x) (fun b => Ty.BaseFits W _ b)
      (fun x b hx hb hc => ihf (.cons x (.cons b ρ)) hc (bfc hx (bfc hb hρ)))
      (fun _ _ _ _ _ => trivial)
      ((l.eval ρ).take K) (z.eval ρ) (fun x hx => ihl ρ he.1 hρ x (List.mem_of_mem_take hx))
      (ihz ρ he.2.1 hρ) he.2.2).2
  | tconst a iha => intro ρ he hρ _; exact iha ρ he hρ
  | tget m i ihm _ => intro ρ he hρ; exact ihm ρ he.1 hρ _
  | tset m i a ihm _ iha =>
    intro ρ he hρ j; simp only [Expr.eval]; split
    · exact iha ρ he.2.2 hρ
    · exact ihm ρ he.1 hρ j

/-- Every operator argument met while evaluating `e` is `BaseFits W` (and satisfies `Q`). -/
theorem Expr.calls_baseFits_q (hO : OpsBaseBoundedQ Q Wop) (hW : Wop ≤ W)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ (ρ : Env Γ), ExprCalls Q e ρ → Env.BaseFits W ρ →
      ExprCalls (fun o x => Q o x ∧ (O.dom o).BaseFits W x) e ρ := by
  have hev := @Expr.baseFits_eval_q S O Q Wop W hO hW
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro ρ he hρ; exact iha ρ he hρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ he hρ; exact ⟨iha ρ he.1 hρ, ihb ρ he.2 hρ⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro ρ he hρ; exact ⟨ihc ρ he.1 hρ, iha ρ he.2.1 hρ, ihb ρ he.2.2 hρ⟩
  | letE a b iha ihb =>
    intro ρ he hρ; exact ⟨iha ρ he.1 hρ, ihb _ he.2 (bfc (hev a ρ he.1 hρ) hρ)⟩
  | op o a iha =>
    intro ρ he hρ; exact ⟨iha ρ he.1 hρ, he.2, hev a ρ he.1 hρ⟩
  | caseOpt e n s ihe ihn ihs =>
    intro ρ he hρ
    refine ⟨ihe ρ he.1 hρ, ?_⟩
    have hv := hev e ρ he.1 hρ
    have h2 := he.2
    revert hv h2
    cases e.eval ρ with
    | none => intro _ h2; exact ihn ρ h2 hρ
    | some v => intro hv h2; exact ihs (.cons v ρ) h2 (bfc hv hρ)
  | caseSum e l r ihe ihl ihr =>
    intro ρ he hρ
    refine ⟨ihe ρ he.1 hρ, ?_⟩
    have hv := hev e ρ he.1 hρ
    have h2 := he.2
    revert hv h2
    cases e.eval ρ with
    | inl a => intro hv h2; exact ihl (.cons a ρ) h2 (bfc hv hρ)
    | inr b => intro hv h2; exact ihr (.cons b ρ) h2 (bfc hv hρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro ρ he hρ
    exact ⟨ihl ρ he.1 hρ, fun x hx =>
      ihq (.cons x ρ) (he.2 x hx) (bfc (hev l ρ he.1 hρ x (List.mem_of_mem_take hx)) hρ)⟩
  | foldrB K l z f ihl ihz ihf =>
    intro ρ he hρ
    refine ⟨ihl ρ he.1 hρ, ihz ρ he.2.1 hρ, ?_⟩
    exact (foldrAll_inv (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls Q f (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls (fun o x => Q o x ∧ (O.dom o).BaseFits W x) f (.cons x (.cons acc ρ)))
      (fun x => Ty.BaseFits W _ x) (fun b => Ty.BaseFits W _ b)
      (fun x b hx hb hc => hev f (.cons x (.cons b ρ)) hc (bfc hx (bfc hb hρ)))
      (fun x b hx hb hc => ihf (.cons x (.cons b ρ)) hc (bfc hx (bfc hb hρ)))
      ((l.eval ρ).take K) (z.eval ρ) (fun x hx => hev l ρ he.1 hρ x (List.mem_of_mem_take hx))
      (hev z ρ he.2.1 hρ) he.2.2).1

end Expr

/-! ## 3. Reachable-state loop invariants -/

section Reach

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) {α β : Type}

theorem mem_gsupp_bind_of {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, by simpa using hy⟩

theorem mem_gsupp_pure_self (a : α) : a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

theorem gsupp_iterM_snoc (f : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (k : ℕ) (a : α) (y : α), y ∈ gsupp I A (iterM f (k + 1) a) →
      ∃ z ∈ gsupp I A (iterM f k a), y ∈ gsupp I A (f z)
  | 0, a, y, hy => by
    simp only [iterM] at hy
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
    cases mem_gsupp_pure hy
    exact ⟨a, by simpa [iterM] using mem_gsupp_pure_self A a, hz⟩
  | k + 1, a, y, hy => by
    simp only [iterM] at hy
    obtain ⟨z0, hz0, hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := gsupp_iterM_snoc f k z0 y (by simpa only [iterM] using hy)
    exact ⟨z, by simp only [iterM]; exact mem_gsupp_bind_of A hz0 hz, hy⟩

theorem gsupp_foldML_snoc (f : α → β → OracleComp (unifSpec + wireSpec I) β) (x : α) :
    ∀ (xs : List α) (b : β) (y : β), y ∈ gsupp I A (foldML f b (xs ++ [x])) →
      ∃ z ∈ gsupp I A (foldML f b xs), y ∈ gsupp I A (f x z)
  | [], b, y, hy => by
    simp only [List.nil_append, foldML] at hy
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
    cases mem_gsupp_pure hy
    exact ⟨b, by simpa [foldML] using mem_gsupp_pure_self A b, hz⟩
  | x' :: xs, b, y, hy => by
    simp only [List.cons_append, foldML] at hy
    obtain ⟨b', hb', hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := gsupp_foldML_snoc f x xs b' y hy
    exact ⟨z, by simp only [foldML]; exact mem_gsupp_bind_of A hb' hz, hy⟩

/-- Reachable-state invariant of `iterM`, with the step hypothesis only on reachable states. -/
theorem gsupp_iterM_reach (Pa : α → Prop) (f : α → OracleComp (unifSpec + wireSpec I) α)
    (n : ℕ) (a0 : α) (h0 : Pa a0)
    (hstep : ∀ k < n, ∀ a ∈ gsupp I A (iterM f k a0), Pa a → ∀ y ∈ gsupp I A (f a), Pa y) :
    ∀ k ≤ n, ∀ a ∈ gsupp I A (iterM f k a0), Pa a := by
  intro k
  induction k with
  | zero => intro _ a ha; simp only [iterM] at ha; cases mem_gsupp_pure ha; exact h0
  | succ k ih =>
    intro hk a ha
    obtain ⟨z, hz, ha⟩ := gsupp_iterM_snoc A f k a0 a ha
    exact hstep k (by omega) z hz (ih (by omega) z hz) a ha

/-- Reachable-state invariant of `foldML` over a `K`-prefix, with the step hypothesis only on
reachable accumulators (the shape of `SitesOK`'s `foldM` clause). -/
theorem gsupp_foldML_reach (Pb : β → Prop) (F : α → β → OracleComp (unifSpec + wireSpec I) β)
    (L : List α) (K : ℕ) (z : β) (h0 : Pb z)
    (hstep : ∀ k < K, ∀ x ∈ L.take K, ∀ acc ∈ gsupp I A (foldML F z (L.take k)), Pb acc →
      ∀ y ∈ gsupp I A (F x acc), Pb y) :
    ∀ j ≤ K, ∀ acc ∈ gsupp I A (foldML F z (L.take j)), Pb acc := by
  intro j
  induction j with
  | zero => intro _ a ha; simp only [List.take_zero, foldML] at ha; cases mem_gsupp_pure ha; exact h0
  | succ j ih =>
    intro hj a ha
    rw [List.take_add_one] at ha
    rcases hx : L[j]? with _ | x
    · rw [hx] at ha; simp only [Option.toList_none, List.append_nil] at ha
      exact ih (by omega) a ha
    · rw [hx] at ha; simp only [Option.toList_some] at ha
      obtain ⟨acc, hacc, ha⟩ := gsupp_foldML_snoc A F x (L.take j) z a ha
      have hxK : x ∈ L.take K := by
        rw [List.mem_iff_getElem?]
        exact ⟨j, by rw [List.getElem?_take]; simp [show j < K by omega, hx]⟩
      exact hstep j (by omega) x hxK acc hacc (ih (by omega) acc hacc) a ha

end Reach

/-! ## 4. Computations -/

section Comp

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}
variable {Q : (o : O.Op) → (O.dom o).denote → Prop} {Wop Wsamp W : ℕ}

/-- **Guarded-support blob bound under the `Q` reach guard.** -/
theorem Comp.baseFits_gsupp_q (hO : OpsBaseBoundedQ Q Wop) (hS : SampBaseBounded I.smp Wsamp)
    (hWop : Wop ≤ W) (hWs : Wsamp ≤ W) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).BaseFits W y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (ρ : Env Γ), SitesOK A (fun e ρ => ExprCalls Q e ρ) c ρ → Env.BaseFits W ρ →
      ∀ y ∈ gsupp I A (wireEval c ρ), t.BaseFits W y := by
  have hev := @Expr.baseFits_eval_q S O Q Wop W hO hWop
  have hmaxS : max W Wsamp = W := Nat.max_eq_left hWs
  induction c with
  | ret e =>
    intro ρ hc hρ y hy
    simp only [wireEval] at hy; cases mem_gsupp_pure hy
    exact hev e ρ hc hρ
  | bind c k ihc ihk =>
    intro ρ hc hρ y hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact ihk _ (hc.2 x hx) (bfc (ihc ρ hc.1 hρ x hx) hρ) y hy
  | ite b c d ihc ihd =>
    intro ρ hc hρ y hy
    simp only [wireEval] at hy
    split at hy
    · next h => exact ihc ρ (hc.2.1 h) hρ y hy
    · next h => exact ihd ρ (hc.2.2 (by simpa using h)) hρ y hy
  | caseOpt e n s ihn ihs =>
    intro ρ hc hρ y hy
    have he := hev e ρ hc.1 hρ
    have h2 := hc.2
    simp only [wireEval] at hy
    split at hy
    · next hx => rw [hx] at h2; exact ihn ρ h2 hρ y hy
    · next x hx => rw [hx] at he h2; exact ihs _ h2 (bfc he hρ) y hy
  | caseSum e l r ihl ihr =>
    intro ρ hc hρ y hy
    have he := hev e ρ hc.1 hρ
    have h2 := hc.2
    simp only [wireEval] at hy
    split at hy
    · next x hx => rw [hx] at he h2; exact ihl _ h2 (bfc he hρ) y hy
    · next x hx => rw [hx] at he h2; exact ihr _ h2 (bfc he hρ) y hy
  | sample s e =>
    intro ρ hc hρ y hy
    simp only [wireEval] at hy
    have := hS s _ W (hev e ρ hc hρ) y (gsupp_coins_subset A _ hy)
    rwa [hmaxS] at this
  | query g e =>
    intro ρ _ _ y hy
    simp only [wireEval] at hy
    exact hA g _ y (gsupp_query_inr_subset A g _ hy)
  | iter n e body ihb =>
    intro ρ hc hρ y hy
    simp only [wireEval] at hy
    exact gsupp_iterM_reach A (fun a => Ty.BaseFits W _ a) (fun a => wireEval body (.cons a ρ)) n
      (e.eval ρ) (hev e ρ hc.1 hρ)
      (fun k hk a ha hfa y hy => ihb _ (hc.2 k hk a ha) (bfc hfa hρ) y hy) n le_rfl y hy
  | findM K l p _ =>
    intro ρ hc hρ y hy
    have hl := hev l ρ hc.1 hρ
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact hl v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro ρ hc hρ y hy
    have hl := hev l ρ hc.1 hρ
    simp only [wireEval] at hy
    obtain ⟨-, hm⟩ := gsupp_mapML_mem A _ _ y hy
    intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz
    exact ihf _ (hc.2 x hx) (bfc (hl x (List.mem_of_mem_take hx)) hρ) z hz
  | consumeFirstM K l p mk _ =>
    intro ρ hc hρ y hy
    have hl := hev l ρ hc.1 hρ
    simp only [wireEval] at hy
    obtain ⟨-, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    refine ⟨trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl _ (List.mem_of_mem_take hx)
    · exact hev mk _ (hc.2 x hx).2 (bfc (hl x (List.mem_of_mem_take hx)) hρ)
  | foldM K l z f ihf =>
    intro ρ hc hρ y hy
    have hl := hev l ρ hc.1 hρ
    simp only [wireEval] at hy
    exact gsupp_foldML_reach A (fun b => Ty.BaseFits W _ b)
      (fun x acc => wireEval f (.cons x (.cons acc ρ))) (l.eval ρ) K (z.eval ρ) (hev z ρ hc.2.1 hρ)
      (fun k hk x hx acc hacc hb y hy =>
        ihf _ (hc.2.2 k hk x hx acc hacc) (bfc (hl x (List.mem_of_mem_take hx)) (bfc hb hρ)) y hy)
      K le_rfl y hy

/-- **The blob reach guard under `Q`**: every site's environment is `BaseFits W`. -/
theorem sitesOK_blobQ (hO : OpsBaseBoundedQ Q Wop) (hS : SampBaseBounded I.smp Wsamp)
    (hWop : Wop ≤ W) (hWs : Wsamp ≤ W) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).BaseFits W y)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), SitesOK A (fun e ρ => ExprCalls Q e ρ) cm ρ → Env.BaseFits W ρ →
      SitesOK A (fun e ρ => ExprCalls Q e ρ ∧ Env.BaseFits W ρ) cm ρ := by
  have hev := @Expr.baseFits_eval_q S O Q Wop W hO hWop
  have hgs := @Comp.baseFits_gsupp_q S O ι T I Q Wop Wsamp W hO hS hWop hWs A hA
  induction cm with
  | ret e | sample _ e | query _ e => intro ρ hc hρ; exact ⟨hc, hρ⟩
  | bind c k ihc ihk =>
    intro ρ hc hρ
    exact ⟨ihc ρ hc.1 hρ, fun x hx => ihk _ (hc.2 x hx) (bfc (hgs c ρ hc.1 hρ x hx) hρ)⟩
  | ite b c d ihc ihd =>
    intro ρ hc hρ
    exact ⟨⟨hc.1, hρ⟩, fun h => ihc ρ (hc.2.1 h) hρ, fun h => ihd ρ (hc.2.2 h) hρ⟩
  | caseOpt e n s ihn ihs =>
    intro ρ hc hρ
    refine ⟨⟨hc.1, hρ⟩, ?_⟩
    have hv := hev e ρ hc.1 hρ
    have h2 := hc.2
    revert hv h2
    cases e.eval ρ with
    | none => intro _ h2; exact ihn ρ h2 hρ
    | some v => intro hv h2; exact ihs _ h2 (bfc hv hρ)
  | caseSum e l r ihl ihr =>
    intro ρ hc hρ
    refine ⟨⟨hc.1, hρ⟩, ?_⟩
    have hv := hev e ρ hc.1 hρ
    have h2 := hc.2
    revert hv h2
    cases e.eval ρ with
    | inl a => intro hv h2; exact ihl _ h2 (bfc hv hρ)
    | inr b => intro hv h2; exact ihr _ h2 (bfc hv hρ)
  | iter n e body ihb =>
    intro ρ hc hρ
    refine ⟨⟨hc.1, hρ⟩, fun k hk a ha => ihb _ (hc.2 k hk a ha) (bfc ?_ hρ)⟩
    exact gsupp_iterM_reach A (fun a => Ty.BaseFits W _ a) (fun a => wireEval body (.cons a ρ)) n
      (e.eval ρ) (hev e ρ hc.1 hρ)
      (fun k hk a ha hfa y hy => hgs body _ (hc.2 k hk a ha) (bfc hfa hρ) y hy) k
      (Nat.le_of_lt hk) a ha
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ρ hc hρ
    have hl := hev l ρ hc.1 hρ
    exact ⟨⟨hc.1, hρ⟩, fun x hx => ihp _ (hc.2 x hx) (bfc (hl x (List.mem_of_mem_take hx)) hρ)⟩
  | consumeFirstM K l p mk ihp =>
    intro ρ hc hρ
    have hl := hev l ρ hc.1 hρ
    exact ⟨⟨hc.1, hρ⟩, fun x hx =>
      ⟨ihp _ (hc.2 x hx).1 (bfc (hl x (List.mem_of_mem_take hx)) hρ),
        (hc.2 x hx).2, bfc (hl x (List.mem_of_mem_take hx)) hρ⟩⟩
  | foldM K l z f ihf =>
    intro ρ hc hρ
    have hl := hev l ρ hc.1 hρ
    refine ⟨⟨hc.1, hρ⟩, ⟨hc.2.1, hρ⟩, fun k hk x hx acc hacc =>
      ihf _ (hc.2.2 k hk x hx acc hacc) (bfc (hl x (List.mem_of_mem_take hx)) (bfc ?_ hρ))⟩
    exact gsupp_foldML_reach A (fun b => Ty.BaseFits W _ b)
      (fun x acc => wireEval f (.cons x (.cons acc ρ))) (l.eval ρ) K (z.eval ρ) (hev z ρ hc.2.1 hρ)
      (fun k hk x hx acc hacc hb y hy =>
        hgs f _ (hc.2.2 k hk x hx acc hacc) (bfc (hl x (List.mem_of_mem_take hx)) (bfc hb hρ)) y hy)
      k (Nat.le_of_lt hk) acc hacc

end Comp

end Computational.Proofs.WordRAM.Compile.BlobAIQ
