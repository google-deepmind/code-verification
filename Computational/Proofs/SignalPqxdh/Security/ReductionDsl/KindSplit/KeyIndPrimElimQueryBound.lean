/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import

/-!
# Query Bounds Through Primitive Elimination (E8 lane A1)

`primElimL X P` answers primitive queries purely and forwards every other query unchanged. So a
predicate-targeted query bound for a predicate that never fires on primitive queries transfers
from `oa` to `simulateQ (primElimL X P) oa` (`isQueryBoundP_simulateQ_primElimL`).

This is how the hoisted (`…H`) reductions get their signature/DDH caps. Their refinement theorems
(`…H_elim`) only identify them with the unhoisted reductions after `simulateQ (primElimL X P)`, so
the caps hold modulo primitive elimination.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open SignalPqxdh (Primitives PrimQuery PrimBaseSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound

/-- A `p`-query bound transfers through `primElimL X P` when `p` never fires on primitive
queries. -/
theorem isQueryBoundP_simulateQ_primElimL {ι : Type} {X : OracleSpec.{0, 0} ι}
    (P : Primitives) {α : Type} (p : (ℕ ⊕ PrimQuery) ⊕ ι → Prop) [DecidablePred p]
    (hp : ∀ q : PrimQuery, ¬ p (.inl (.inr q))) (oa : OracleComp (PrimBaseSpec + X) α) (n : ℕ)
    (h : IsQueryBoundP oa p n) : IsQueryBoundP (simulateQ (primElimL X P) oa) p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with (k | q) | y
    · exact (isQueryBoundP_query_bind_iff (spec := PrimBaseSpec + X) p (.inl (.inl k))
        (fun u => simulateQ (primElimL X P) (mx u)) n).2 ⟨h.1, fun u => ih u _ (h.2 u)⟩
    · simp only [primElimL]
      have hu := h.2 (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim.primVal
        P q)
      rw [ite_eq_right_iff.2 (fun h => absurd h (hp q))] at hu
      exact ih _ n hu
    · exact (isQueryBoundP_query_bind_iff (spec := PrimBaseSpec + X) p (.inr y)
        (fun u => simulateQ (primElimL X P) (mx u)) n).2 ⟨h.1, fun u => ih u _ (h.2 u)⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
