/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Query bounds as counter bounds of a counting forwarder

Untrusted, proofs only. `countImpl p` forwards every query and increments a `ℕ` counter on
`p`-queries. `IsQueryBoundP Y p n` holds iff every reachable final counter of
`(simulateQ (countImpl p) Y).run s` is at most `s + n` (the `←` direction needs inhabited ranges).

This turns any stateful simulation equality whose challenger can be instantiated at `countImpl`
(e.g. `LiftCompile.liftCompileB_eval_eq_stateful`) into a query-bound transfer.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCountSim

open OracleComp OracleSpec

variable {ι : Type} {spec : OracleSpec ι}

/-- Forward every query; count the `p`-queries. -/
def countImpl (p : ι → Prop) [DecidablePred p] : QueryImpl spec (StateT ℕ (OracleComp spec)) :=
  fun t => fun s => (fun u => (u, if p t then s + 1 else s)) <$>
    (liftM (spec.query t) : OracleComp spec (spec t))

variable (p : ι → Prop) [DecidablePred p]

theorem run_simulateQ_countImpl_query_bind {α : Type} (t : ι) (k : spec t → OracleComp spec α)
    (s : ℕ) :
    (simulateQ (countImpl p) (liftM (spec.query t) >>= k)).run s =
      (liftM (spec.query t) : OracleComp spec (spec t)) >>= fun u =>
        (simulateQ (countImpl p) (k u)).run (if p t then s + 1 else s) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change ((fun u => (u, if p t then s + 1 else s)) <$>
    (liftM (spec.query t) : OracleComp spec (spec t))) >>= _ = _
  simp

/-- **`→`**: a query bound bounds every reachable counter. -/
theorem count_le_of_isQueryBoundP {α : Type} (Y : OracleComp spec α) {n : ℕ}
    (h : IsQueryBoundP Y p n) (s : ℕ) :
    ∀ z ∈ support ((simulateQ (countImpl p) Y).run s), z.2 ≤ s + n := by
  induction Y using OracleComp.inductionOn generalizing s n with
  | pure x => intro z hz; simp at hz; simp [hz]
  | query_bind t k ih =>
    intro z hz
    rw [run_simulateQ_countImpl_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, -, hu⟩ := hz
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨h0, hk⟩ := h
    have := ih u (hk u) _ z hu
    by_cases ht : p t
    · simp only [ht, ↓reduceIte] at this h0; simp at h0; omega
    · simp only [ht, ↓reduceIte] at this; omega

end Computational.Proofs.WordRAM.Form1.QueryCountSim
