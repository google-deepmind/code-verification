/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer

/-!
# Form-1 bridge: `MP.run` from bounds along simulated branches (SC1, G1)

Untrusted, proofs only. `MP.run W dW qW c X = simulateQ (MP.sim W) (capQ … ![qW, c] … X)`.
The compiler transfer only sees branches produced by the real answers, so this file removes the
cap along those branches:

* `cntSim ps sim`: `sim` with a counter of the `ps`-queries of the source spec;
  `SimBound X sim ps b`: along every `sim`-branch, `X` asks at most `b` `ps`-queries.
* `simulateQ_capQ_eq_of_simBound`: if every class stays within its cap along `sim`-branches,
  `simulateQ sim (capQ ps b d X) = simulateQ sim X`.
* `modelRun_eq_sim_of_simBound`, `modelRun_isQueryBoundP_of_sim`: hence a bound on
  `simulateQ (MP.sim W) X` is a bound on `MP.run W dW qW c X`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ModelRunSim

open OracleComp OracleSpec
open _root_.MainSecurity (capQ capImpl capDec)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelCls MPrimG)

section Generic

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- `sim`, counting the `ps`-queries of the source spec. -/
def cntSim (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) :
    QueryImpl spec (StateT ℕ (OracleComp spec')) :=
  QueryImpl.mk fun t => fun s => (fun u => (u, if ps t = true then s + 1 else s)) <$> sim t

theorem run_simulateQ_cntSim_query_bind (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec'))
    {α : Type} (t : ι) (k : spec t → OracleComp spec α) (s : ℕ) :
    (simulateQ (cntSim ps sim) (liftM (spec.query t) >>= k)).run s =
      sim t >>= fun u => (simulateQ (cntSim ps sim) (k u)).run
        (if ps t = true then s + 1 else s) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change ((fun u => (u, if ps t = true then s + 1 else s)) <$> sim t) >>= _ = _
  simp

/-- The counter is a pure shift of the run from `0`. -/
theorem run_simulateQ_cntSim_eq (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec'))
    {α : Type} (Y : OracleComp spec α) (s : ℕ) :
    (simulateQ (cntSim ps sim) Y).run s =
      (fun z => (z.1, z.2 + s)) <$> (simulateQ (cntSim ps sim) Y).run 0 := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, run_simulateQ_cntSim_query_bind, map_bind]
    refine bind_congr fun u => ?_
    rw [ih u, ih u (if ps t = true then 0 + 1 else 0), Functor.map_map]
    congr 1
    funext z
    split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- Per-class bound along `sim`-branches: `X` asks at most `b` `ps`-queries on every branch whose
answers are produced by `sim`. -/
@[expose] def SimBound {α : Type} (X : OracleComp spec α) (sim : QueryImpl spec (OracleComp spec'))
    (ps : ι → Bool) (b : ℕ) : Prop :=
  ∀ z ∈ support ((simulateQ (cntSim ps sim) X).run 0), z.2 ≤ b

/-- `SimBound` of a query-bind: head budget and continuation budgets. -/
theorem SimBound.query_bind {ps : ι → Bool} {sim : QueryImpl spec (OracleComp spec')}
    [∀ t, Nonempty (spec'.Range t)] {α : Type} {t : ι} {k : spec t → OracleComp spec α} {b : ℕ}
    (h : SimBound (liftM (spec.query t) >>= k) sim ps b) :
    (ps t = true → 0 < b) ∧
      ∀ u ∈ support (sim t), SimBound (k u) sim ps (if ps t = true then b - 1 else b) := by
  have hk : ∀ u ∈ support (sim t), ∀ z ∈ support ((simulateQ (cntSim ps sim) (k u)).run 0),
      z.2 + (if ps t = true then 0 + 1 else 0) ≤ b := by
    intro u hu z hz
    refine h (z.1, z.2 + (if ps t = true then 0 + 1 else 0)) ?_
    rw [run_simulateQ_cntSim_query_bind]
    simp only [support_bind, Set.mem_iUnion, exists_prop]
    refine ⟨u, hu, ?_⟩
    rw [run_simulateQ_cntSim_eq ps sim (k u) (if ps t = true then 0 + 1 else 0), support_map]
    exact ⟨z, hz, rfl⟩
  refine ⟨fun hp => ?_, fun u hu z hz => ?_⟩
  · obtain ⟨u, hu⟩ := support_nonempty (sim t)
    obtain ⟨z, hz⟩ := support_nonempty ((simulateQ (cntSim ps sim) (k u)).run 0)
    have := hk u hu z hz
    simp only [hp, ↓reduceIte] at this
    omega
  · have := hk u hu z hz
    split_ifs at this ⊢ <;> omega

/-- An all-branch bound is a bound along `sim`-branches. -/
theorem simBound_of_isQueryBoundP {ps : ι → Bool} (sim : QueryImpl spec (OracleComp spec'))
    {α : Type} {X : OracleComp spec α} {b : ℕ} (h : IsQueryBoundP X (fun i => ps i = true) b) :
    SimBound X sim ps b := by
  suffices H : ∀ s, ∀ z ∈ support ((simulateQ (cntSim ps sim) X).run s), z.2 ≤ s + b by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing b with
  | pure x => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    rw [isQueryBoundP_query_bind_iff] at h
    rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, -, hz⟩ := hz
    have := ih u (h.2 u) _ z hz
    by_cases hp : ps t = true
    · have hb : 0 < b := by
        rcases h.1 with h1 | h1
        · exact absurd hp h1
        · exact h1
      simp only [hp, ↓reduceIte] at this
      omega
    · simp only [hp, ↓reduceIte, Bool.false_eq_true] at this
      omega

/-- A bound on `mx >>= f` bounds every continuation `f u` with `u` in the support of `mx`. -/
theorem isQueryBoundP_of_bind_mem_support {p : ι → Prop} [DecidablePred p] {α β : Type}
    {mx : OracleComp spec α} {f : α → OracleComp spec β} {n : ℕ}
    (h : IsQueryBoundP (mx >>= f) p n) {u : α} (hu : u ∈ support mx) :
    IsQueryBoundP (f u) p n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure x => simp at hu; subst hu; simpa using h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hu
    obtain ⟨v, -, hv⟩ := hu
    exact (ih v (h.2 v) hv).mono (by split_ifs <;> omega)

/-- **Cap removal along `sim`-branches**: if every class stays within its cap along the
`sim`-branches of `X`, simulating the capped run equals simulating `X`. -/
theorem simulateQ_run'_capImpl_eq_of_simBound {k : ℕ} (ps : Fin k → ι → Bool)
    (d : (i : ι) → spec i) (sim : QueryImpl spec (OracleComp spec'))
    [∀ t, Nonempty (spec'.Range t)] {α : Type} (X : OracleComp spec α) (b : Fin k → ℕ)
    (h : ∀ j, SimBound X sim (ps j) (b j)) :
    simulateQ sim ((simulateQ (capImpl ps d) X).run' b) = simulateQ sim X := by
  induction X using OracleComp.inductionOn generalizing b with
  | pure a => simp
  | query_bind t mx ih =>
    have hh := fun j => (h j).query_bind
    have hnot : ¬ ∃ j, ps j t = true ∧ b j = 0 := by
      rintro ⟨j, hj, h0⟩
      have := (hh j).1 hj
      omega
    rw [StateT.run'_eq,
      Computational.Proofs.WordRAM.Form1.QueryCapTransfer.run_simulateQ_stateT_query_bind]
    change simulateQ sim (Prod.fst <$> ((if ∃ j, ps j t = true ∧ b j = 0 then pure (d t, b)
      else (fun u => (u, capDec ps t b)) <$> (liftM (spec.query t) : OracleComp spec (spec t)))
        >>= _)) = _
    simp only [hnot, ↓reduceIte]
    rw [bind_map_left, map_bind, simulateQ_bind, simulateQ_bind,
      simulateQ_spec_query]
    refine bind_congr_of_forall_mem_support _ fun u hu => ?_
    rw [← StateT.run'_eq]
    exact ih u (capDec ps t b) fun j => by simpa only [capDec] using (hh j).2 u hu

/-- `MainSecurity.capQ` form. -/
theorem simulateQ_capQ_eq_of_simBound {k : ℕ} (ps : Fin k → ι → Bool)
    (d : (i : ι) → spec i) (sim : QueryImpl spec (OracleComp spec'))
    [∀ t, Nonempty (spec'.Range t)] {α : Type} (X : OracleComp spec α) (b : Fin k → ℕ)
    (h : ∀ j, SimBound X sim (ps j) (b j)) :
    simulateQ sim (capQ ps b d X) = simulateQ sim X :=
  simulateQ_run'_capImpl_eq_of_simBound ps d sim X b h

theorem SimBound.mono {ps : ι → Bool} {sim : QueryImpl spec (OracleComp spec')} {α : Type}
    {X : OracleComp spec α} {b b' : ℕ} (h : SimBound X sim ps b) (hb : b ≤ b') :
    SimBound X sim ps b' :=
  fun z hz => (h z hz).trans hb

/-- Bound transfer through a bind whose continuations are pointwise no worse on the support. -/
theorem isQueryBoundP_bind_congr_of_imp {p : ι → Prop} [DecidablePred p] {α β : Type}
    {mx : OracleComp spec α} {f g : α → OracleComp spec β} {n : ℕ}
    (h : IsQueryBoundP (mx >>= f) p n)
    (hfg : ∀ u ∈ support mx, ∀ m, IsQueryBoundP (f u) p m → IsQueryBoundP (g u) p m) :
    IsQueryBoundP (mx >>= g) p n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure x => simpa using hfg x (by simp) n (by simpa using h)
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u => ih u (h.2 u) fun v hv => hfg v
      ((mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_query t u, hv⟩)⟩

end Generic

section Model

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
variable {ιW : Type}

/-- `W`-query predicate of `unifSpec + W`. -/
abbrev wQ (ιW : Type) : ℕ ⊕ ιW → Prop := fun i => (i matches .inr _) = true

omit [Inhabited Pt] in
/-- **Class 0 from the simulated run**: `MP.sim W` forwards `W` queries one-to-one, so a bound on
the `W` queries of `simulateQ (MP.sim W) X` is a class-0 bound along `MP.sim W`-branches. -/
theorem simBound_modelCls0_of_sim (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (MP.sim W) X) (wQ ιW) n) :
    SimBound X (MP.sim W) (modelCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s, ∀ z ∈ support ((simulateQ (cntSim (modelCls ℓ Pt ιW 0) (MP.sim W)) X).run s),
      z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure x => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    simp only [simulateQ_bind, simulateQ_spec_query] at h
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (MP.sim W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih u (by simpa using h'.2 u) s z (by simpa [modelCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [modelCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (MP.sim W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa using h'.1
      have := ih u (by simpa using h'.2 u) (s + 1) z (by simpa [modelCls] using hz)
      omega

end Model

end Computational.Proofs.WordRAM.Form1.ModelRunSim
