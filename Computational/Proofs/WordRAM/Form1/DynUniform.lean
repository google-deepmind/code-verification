/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSites  -- proof-setup: allow-public-import

/-!
# Static site-sum bounds for `dynX` (`DynUniform`, Form-1 hio′ generic part)

Untrusted, proof-side only. Bounds the run-local site sum `dynX A W cm ρ` by a static site sum
`compSum w cm`, given per-site bounds along the guarded run:

* `loopX_le_mul`: bounds bounded-prefix loop work `loopX K xs f` by `K * c`.
* **`dynX_le_compSum`**: if at every guarded expression site `exprWork W.f e ρ ≤ w.e e`, and every
  guarded sampler / query weight is bounded by `w.s` / `w.q`, then
  `SitesOK A R cm ρ → dynX A W cm ρ ≤ compSum w cm`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.DynUniform

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exprOps_true)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_le_cost_of_calls)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX

theorem loopX_le_mul {α : Type} (K c : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum hf
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := by simp only [List.length_take]; omega
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ K * c := Nat.mul_le_mul_right c h3

/-- **Split bound.** Per-site run-local weights bounded (under the guard) by arbitrary *static* per-site
weights `w` give `dynX ≤ compSum w`. Taking `w = D·costSites + (explicit charges at big sites)` yields
the piecewise bound `dynX ≤ D·cost + Σ big-site charges` (via `compSum_add_le` / `compSum_smul`). -/
theorem dynX_le_compSum (A : AnsPred I) (W : SiteD O I) (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (he : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprWork W.f e ρ ≤ w.e e)
    (hs : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      W.s s (e.eval ρ) ≤ w.s s)
    (hq : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      W.q g (e.eval ρ) ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → dynX A W cm ρ ≤ compSum w cm := by
  intro Γ t cm
  induction cm with
  | ret e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    exact he e ρ hR
  | bind c k ihc ihk =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have h1 := ihc ρ hR.1
    have h2 : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
        compSum w k := by
      refine csSup_le' ?_
      rintro _ ⟨x, hxs, rfl⟩
      exact ihk _ (hR.2 x hxs)
    omega
  | ite b c d ihc ihd =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he b ρ hR.1
    split
    · next hbt => have := ihc ρ (hR.2.1 hbt); omega
    · next hbf => have := ihd ρ (hR.2.2 (by simpa using hbf)); omega
  | caseOpt e n s ihn ihs =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he e ρ hR.1
    obtain ⟨-, hR⟩ := hR
    revert hR
    cases e.eval ρ with
    | none => intro hR; have := ihn ρ hR; simp only [Option.elim]; omega
    | some v => intro hR; have := ihs (.cons v ρ) hR; simp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he e ρ hR.1
    obtain ⟨-, hR⟩ := hR
    revert hR
    cases e.eval ρ with
    | inl a => intro hR; have := ihl (.cons a ρ) hR; simp only [Sum.elim]; omega
    | inr b => intro hR; have := ihr (.cons b ρ) hR; simp only [Sum.elim]; omega
  | sample s e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    exact Nat.add_le_add (he e ρ hR) (hs s e ρ hR)
  | query g e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    exact Nat.add_le_add (he e ρ hR) (hq g e ρ hR)
  | iter n e body ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he e ρ hR.1
    have h2 : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
        (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = dynX A W body (.cons a ρ)} ≤ compSum w body := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, a, ha, rfl⟩
      exact ih _ (hR.2 k hk a ha)
    have h3 := Nat.mul_le_mul_left n h2
    omega
  | findM K l p ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he l ρ hR.1
    have h2 := loopX_le_mul K (compSum w p) (l.eval ρ) (fun x hxs => ih _ (hR.2 x hxs))
    omega
  | anyM K l p ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he l ρ hR.1
    have h2 := loopX_le_mul K (compSum w p) (l.eval ρ) (fun x hxs => ih _ (hR.2 x hxs))
    omega
  | mapM K l f ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he l ρ hR.1
    have h2 := loopX_le_mul K (compSum w f) (l.eval ρ) (fun x hxs => ih _ (hR.2 x hxs))
    omega
  | consumeFirstM K l p mk ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hb := he l ρ hR.1
    have h2 := loopX_le_mul K (compSum w p + w.e mk) (l.eval ρ)
      (fun x hxs => Nat.add_le_add (ih _ (hR.2 x hxs).1) (he mk _ (hR.2 x hxs).2))
    omega
  | foldM K l z f ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [dynX, compSum]
    have hl := he l ρ hR.1
    have hz := he z ρ hR.2.1
    have h2 : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A
        (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
          v = dynX A W f (.cons x (.cons acc ρ))} ≤ compSum w f := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, x, hxs, acc, ha, rfl⟩
      exact ih _ (hR.2.2 k hk x hxs acc ha)
    have h3 := Nat.mul_le_mul_left K h2
    omega

end Computational.Proofs.WordRAM.Form1.DynUniform
