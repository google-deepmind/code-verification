/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# Restricted answer monotonicity for `compQFit` (`AuthGdhCompQFitRestrict`)

Untrusted, proof-side only.

`compQFit A Q c ρ → compQFit A' Q c ρ` whenever `Q g x ∧ A' g x y → A g x y`: shrinking the
answer predicate is sound along computations whose `A`-guarded queries all satisfy `Q`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict

open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred ansGuard gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit GuardedQueriesWithin
  WireQueriesWithin wireEval_queriesWithin run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Restricted answer monotonicity of guarded support: along computations whose `A`-guarded
queries all satisfy `Q`, shrinking the answer predicate to `A'` (with `Q ∧ A' ⇒ A`) shrinks
`gsupp`. -/
theorem gsupp_subset_of_guardedQueriesWithin {A A' : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x y, Q g x → A' g x y → A g x y) {wt : I.Tag → Nat} :
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (rem : Nat),
      GuardedQueriesWithin I A Q wt rem oa → gsupp I A' oa ⊆ gsupp I A oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ b hb
    simpa [gsupp] using hb
  | query_bind t mx ih =>
    intro rem h b hb
    unfold GuardedQueriesWithin at h
    rcases t with u | ⟨g, x⟩
    · change some b ∈ support (simulateQ (ansGuard I A')
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run at hb
      change some b ∈ support (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run
      change WireQueriesWithin I Q wt (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run rem at h
      rw [run_simulateQ_ansGuard_inl] at hb h ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h
      rw [mem_support_bind_iff] at hb ⊢
      obtain ⟨v, hv, hbv⟩ := hb
      exact ⟨v, hv, ih v rem (h v) hbv⟩
    · change some b ∈ support (simulateQ (ansGuard I A')
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run at hb
      change some b ∈ support (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run
      change WireQueriesWithin I Q wt (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run rem at h
      rw [run_simulateQ_ansGuard_inr] at hb h ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h
      rw [mem_support_bind_iff] at hb ⊢
      obtain ⟨y, hy, hby⟩ := hb
      by_cases hA' : A' g x y
      · have hA : A g x y := hImp g x y h.2.1 hA'
        have hy' := h.2.2 y
        rw [ite_eq_left hA] at hy'
        rw [ite_eq_left hA'] at hby
        refine ⟨y, hy, ?_⟩
        rw [ite_eq_left hA]
        exact ih y (rem - wt g) hy' hby
      · rw [ite_eq_right hA'] at hby
        simp at hby

/-- **Restricted answer monotonicity for `compQFit`.** -/
theorem compQFit_restrict_ans {A A' : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x y, Q g x → A' g x y → A g x y) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A' Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_restrict_ans hImp c ρ h.1, fun x hx => compQFit_restrict_ans hImp k (.cons x ρ)
        (h.2 x (gsupp_subset_of_guardedQueriesWithin hImp (wt := fun _ => 0) _ _
          (wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) c ρ h.1) hx))⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_restrict_ans hImp c ρ h;
        exact compQFit_restrict_ans hImp d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hx : e.eval ρ <;> simp only [hx] at h ⊢
      · exact compQFit_restrict_ans hImp n ρ h
      · exact compQFit_restrict_ans hImp s _ h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hx : e.eval ρ <;> simp only [hx] at h ⊢
      · exact compQFit_restrict_ans hImp l _ h
      · exact compQFit_restrict_ans hImp r _ h
  | _, _, .iter n e body, ρ, h => fun j hj a ha => by
      have hcj : compQFit A Q (Comp.iter j e body) ρ := fun i hi a' ha' => h i (by omega) a' ha'
      have hg := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) (Comp.iter j e body) ρ hcj
      have hsub := gsupp_subset_of_guardedQueriesWithin hImp _ _ hg
      exact compQFit_restrict_ans hImp body (.cons a ρ) (h j hj a (hsub ha))
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_restrict_ans hImp p (.cons x ρ) (h x hx)
  | _, _, .foldM K l z f, ρ, h => fun j hj x hx acc hacc => by
      have hcj : compQFit A Q (Comp.foldM j l z f) ρ := fun i hi x' hx' acc' hacc' =>
        h i (by omega) x' hx' acc' hacc'
      have hg := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) (Comp.foldM j l z f) ρ hcj
      have hsub := gsupp_subset_of_guardedQueriesWithin hImp _ _ hg
      exact compQFit_restrict_ans hImp f (.cons x (.cons acc ρ)) (h j hj x hx acc (hsub hacc))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict
