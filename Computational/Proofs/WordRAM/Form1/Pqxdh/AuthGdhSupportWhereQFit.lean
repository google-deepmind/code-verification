/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.BlobAIQ

/-!
# Query-fit-guided `supportWhere ⊆ gsupp` (`AuthGdhSupportWhereQFit`)

Untrusted, proof-side only.

`supportWhere_subset_gsupp` (`PhaseOKGHalts`) needs `P ⇒ A'` on *every* query. Along a
computation whose `A`-guarded queries all satisfy `Q` (`GuardedQueriesWithin` / `compQFit`), it
suffices that `Q ∧ P ⇒ A'` and `A' ⇒ A`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit

open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred ansGuard gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit GuardedQueriesWithin
  WireQueriesWithin wireEval_queriesWithin run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **Query-fit-guided `supportWhere ⊆ gsupp`.** -/
theorem supportWhere_subset_gsupp_of_gqw {A A' : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPQ : ∀ g x y, Q g x → P ⟨g, x⟩ y → A' g x y) (hA : ∀ g x y, A' g x y → A g x y)
    {wt : I.Tag → Nat} :
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (rem : Nat),
      GuardedQueriesWithin I A Q wt rem oa → supportWhere P oa ⊆ gsupp I A' oa := by
  classical
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ y hy
    simp only [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_pure_self A' _
  | query_bind t mx ih =>
    intro rem h b hb
    unfold GuardedQueriesWithin at h
    rcases t with u | ⟨g, x⟩
    · change WireQueriesWithin I Q wt (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run rem at h
      rw [run_simulateQ_ansGuard_inl] at h
      simp only [WireQueriesWithin, construct_query_bind] at h
      change b ∈ ⋃ v, supportWhere P (mx v) at hb
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hb
      have hq : v ∈ gsupp I A' (query (spec := unifSpec + wireSpec I) (.inl u)) := by
        simp [gsupp, ansGuard, OptionT.run_lift]
      exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A' hq
        (ih v rem (h v) hv)
    · change WireQueriesWithin I Q wt (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run rem at h
      rw [run_simulateQ_ansGuard_inr] at h
      simp only [WireQueriesWithin, construct_query_bind] at h
      change b ∈ ⋃ (a : (wireSpec I).Range ⟨g, x⟩) (_ : P ⟨g, x⟩ a), supportWhere P (mx a) at hb
      obtain ⟨a, ha, hv⟩ := Set.mem_iUnion₂.mp hb
      have hA' : A' g x a := hPQ g x a h.2.1 ha
      have hy' := h.2.2 a
      rw [ite_eq_left (hA g x a hA')] at hy'
      exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A'
        (Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A' g x a hA')
        (ih a (rem - wt g) hy' hv)

/-- **`compQFit`-guided `supportWhere ⊆ gsupp`** on a `wireEval`. -/
theorem supportWhere_subset_gsupp_of_qfit {A A' : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPQ : ∀ g x y, Q g x → P ⟨g, x⟩ y → A' g x y) (hA : ∀ g x y, A' g x y → A g x y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (hc : compQFit A Q c ρ) :
    supportWhere P (wireEval c ρ) ⊆ gsupp I A' (wireEval c ρ) :=
  supportWhere_subset_gsupp_of_gqw hPQ hA (wt := fun _ => 0) _ _
    (wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) c ρ hc)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit
