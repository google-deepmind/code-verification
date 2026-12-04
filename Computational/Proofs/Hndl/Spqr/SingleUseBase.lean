/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Spqr.Defs
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Reusable Game-Hopping, Eager-vs-Lazy Single-Use, and ML-KEM `δ`-Correctness Base

Provides protocol-agnostic probability/coupling lemmas and ML-KEM-768 `δ_mlkem`-correctness
bridges used across both the post-quantum broken-DH reduction and the classical DDH branch:

1. **Boolean-distance combinators:** three-hop triangle inequality (`boolDist_triangle_three`),
   multi-step hybrid telescoping (`boolDist_telescope`), conditioning on a bad event
   (`boolDist_bind_le_of_good`, `boolDist_bind_eq_of_bad_eq`).
2. **Stateful simulation coupling:** invariant-guarded relational simulation equivalence
   (`evalDistEq_simulateQ_run'_of_rel`, `evalDistEq_simulateQ_run'_of_map`) and single-use
   eager-vs-lazy sampling (`eager_eq_lazy_single_use`).
3. **ML-KEM-768 `δ_mlkem`-correctness:** links `mlkemEncaps` / `mlkemDecaps` directly to
   `LibsignalSpqrV1.MlKem.honestExchangeFails` and `MlKem.CorrectWith K δ_mlkem`, yielding
   `δ_mlkem`-correctness for `hybridCkaScheme` (single-epoch and `k`-epoch union bound).
4. **Hybrid CKA ping-pong & role-shape invariants** (`PingPongInv`, `RoleInv`), the
   degenerate `tStar = 0` zero-advantage lemma, and passive-lift equivalence.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Spqr.SingleUseBase

open OracleSpec OracleComp
open scoped ENNReal BigOperators
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun GameState dhScheme)
open CryptoGames.CKA.DDH (State)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support
  evalDistEq_uniformSample_prod)
open Computational.Proofs.Hndl.Spqr.Defs (HybridCoins HybridKey HybridMsg HybridState KemState
  MlKemCt MlKemDk MlKemPk MlKemRand MlKemSS MlKemSeed defaultMlKemCt defaultMlKemSS
  hybridCkaScheme mlkemDecaps mlkemEncaps mlkemEncapsTotal mlkemKeyGen)

/-! ## 1. Boolean-Distance Combinators & Bad-Event Conditioning -/

/-- Triangle inequality for `Measure.boolDist`. -/
theorem boolDist_triangle (μ ν ρ : Measure Bool) :
    μ.boolDist ρ ≤ μ.boolDist ν + ν.boolDist ρ :=
  ENNReal.absDiff_triangle (μ {true}) (ν {true}) (ρ {true})

/-- Three-hop triangle inequality for `Measure.boolDist`. -/
theorem boolDist_triangle_three (μ ν ξ ρ : Measure Bool) :
    μ.boolDist ρ ≤ μ.boolDist ν + ν.boolDist ξ + ξ.boolDist ρ := by
  calc μ.boolDist ρ
      ≤ μ.boolDist ξ + ξ.boolDist ρ := boolDist_triangle μ ξ ρ
    _ ≤ (μ.boolDist ν + ν.boolDist ξ) + ξ.boolDist ρ :=
        add_le_add (boolDist_triangle μ ν ξ) le_rfl

/-- Multi-step hybrid telescope on `Measure.boolDist`:
`d(H n, H 0) ≤ ∑ j < n, d(H (j + 1), H j)`. -/
theorem boolDist_telescope (H : ℕ → Measure Bool) (n : ℕ) :
    (H n).boolDist (H 0) ≤ ∑ j ∈ Finset.range n, (H (j + 1)).boolDist (H j) := by
  induction n with
  | zero =>
    simp [Measure.boolDist, ENNReal.absDiff_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (H (k + 1)).boolDist (H 0)
        ≤ (H (k + 1)).boolDist (H k) + (H k).boolDist (H 0) :=
          boolDist_triangle (H (k + 1)) (H k) (H 0)
      _ = (H k).boolDist (H 0) + (H (k + 1)).boolDist (H k) := add_comm _ _
      _ ≤ (∑ j ∈ Finset.range k, (H (j + 1)).boolDist (H j)) + (H (k + 1)).boolDist (H k) :=
          add_le_add ih le_rfl

/-- Helper: pointwise bound over `mx : ProbComp α` lifts to `𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true}`. -/
theorem evalDist_bind_true_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
  exact lintegral_mono h

/-- Helper: pointwise subadditivity over `mx : ProbComp α`. -/
theorem evalDist_bind_true_le_add {α : Type} (mx : ProbComp α) (f g h : α → ProbComp Bool)
    (hfg : ∀ a, 𝒟[f a] {true} ≤ 𝒟[g a] {true} + 𝒟[h a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} + 𝒟[mx >>= h] {true} := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    ← lintegral_add_right _ Measurable.of_discrete]
  exact lintegral_mono hfg

/-- If `f a` and `g a` have equal distributions whenever `bad a = false`, then
`boolDist (mx >>= f) (mx >>= g) ≤ Pr[bad <$> mx = true]`. -/
theorem boolDist_bind_le_of_good {α : Type} (mx : ProbComp α) (bad : α → Bool)
    (f g : α → ProbComp Bool)
    (hgood : ∀ a, bad a = false → 𝒟[f a] = 𝒟[g a]) :
    𝒟[mx >>= f].boolDist 𝒟[mx >>= g] ≤ 𝒟[bad <$> mx] {true} := by
  have hmap : 𝒟[bad <$> mx] {true} = 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap]
  have hone : ∀ (p q : α → ProbComp Bool),
      (∀ a, bad a = false → 𝒟[p a] = 𝒟[q a]) →
      𝒟[mx >>= p] {true} ≤ 𝒟[mx >>= q] {true} + 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    intro p q hpq
    refine evalDist_bind_true_le_add mx p q (fun a => pure (bad a)) fun a => ?_
    cases hb : bad a
    · simp [hpq a hb]
    · simp only [evalDist_pure, Measure.dirac_apply' _ (measurableSet_singleton true),
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      have hle : 𝒟[p a] {true} ≤ 1 := by simp
      exact hle.trans le_add_self
  exact ENNReal.absDiff_le_iff.mpr ⟨hone f g hgood, hone g f (fun a ha => (hgood a ha).symm)⟩

/-- If `f, g` agree on `bad = true`, `f', g'` agree on `bad = true`, and `(f, g)` matches
`(f', g')` on `bad = false`, then `boolDist (mx >>= f) (mx >>= g) = boolDist (mx >>= f') (mx >>= g')`. -/
theorem boolDist_bind_eq_of_bad_eq {α : Type} (mx : ProbComp α) (bad : α → Bool)
    (f g f' g' : α → ProbComp Bool)
    (hbad : ∀ a, bad a = true → 𝒟[f a] = 𝒟[g a] ∧ 𝒟[f' a] = 𝒟[g' a])
    (hgood : ∀ a, bad a = false → 𝒟[f a] = 𝒟[f' a] ∧ 𝒟[g a] = 𝒟[g' a]) :
    𝒟[mx >>= f].boolDist 𝒟[mx >>= g] = 𝒟[mx >>= f'].boolDist 𝒟[mx >>= g'] := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let S : Set α := {a | bad a = false}
  have split_eval : ∀ h : α → ProbComp Bool,
      𝒟[mx >>= h] {true} =
        (∫⁻ a in S, 𝒟[h a] {true} ∂𝒟[mx]) + (∫⁻ a in Sᶜ, 𝒟[h a] {true} ∂𝒟[mx]) := by
    intro h
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
    exact (MeasureTheory.lintegral_add_compl (fun a => 𝒟[h a] {true})
      (MeasurableSet.of_discrete (s := S))).symm
  have hfin : ∀ (h : α → ProbComp Bool) (T : Set α),
      (∫⁻ a in T, 𝒟[h a] {true} ∂𝒟[mx]) ≠ ⊤ := by
    intro h T
    have hle : ∫⁻ a in T, 𝒟[h a] {true} ∂𝒟[mx] ≤ ∫⁻ _a, (1 : ℝ≥0∞) ∂𝒟[mx] := by
      calc ∫⁻ a in T, 𝒟[h a] {true} ∂𝒟[mx]
          ≤ ∫⁻ a, 𝒟[h a] {true} ∂𝒟[mx] := MeasureTheory.setLIntegral_le_lintegral T _
        _ ≤ ∫⁻ _a, (1 : ℝ≥0∞) ∂𝒟[mx] := lintegral_mono fun a => by simp
    exact ne_top_of_le_ne_top (by simp) hle
  have hfg_compl :
      ∫⁻ a in Sᶜ, 𝒟[f a] {true} ∂𝒟[mx] = ∫⁻ a in Sᶜ, 𝒟[g a] {true} ∂𝒟[mx] := by
    refine MeasureTheory.setLIntegral_congr_fun MeasurableSet.of_discrete fun a ha => ?_
    have hbt : bad a = true := by
      cases hb : bad a
      · exact False.elim (ha hb)
      · rfl
    rw [(hbad a hbt).1]
  have hfg'_compl :
      ∫⁻ a in Sᶜ, 𝒟[f' a] {true} ∂𝒟[mx] = ∫⁻ a in Sᶜ, 𝒟[g' a] {true} ∂𝒟[mx] := by
    refine MeasureTheory.setLIntegral_congr_fun MeasurableSet.of_discrete fun a ha => ?_
    have hbt : bad a = true := by
      cases hb : bad a
      · exact False.elim (ha hb)
      · rfl
    rw [(hbad a hbt).2]
  have hff'_S :
      ∫⁻ a in S, 𝒟[f a] {true} ∂𝒟[mx] = ∫⁻ a in S, 𝒟[f' a] {true} ∂𝒟[mx] := by
    refine MeasureTheory.setLIntegral_congr_fun MeasurableSet.of_discrete fun a ha => ?_
    rw [(hgood a ha).1]
  have hgg'_S :
      ∫⁻ a in S, 𝒟[g a] {true} ∂𝒟[mx] = ∫⁻ a in S, 𝒟[g' a] {true} ∂𝒟[mx] := by
    refine MeasureTheory.setLIntegral_congr_fun MeasurableSet.of_discrete fun a ha => ?_
    rw [(hgood a ha).2]
  have htsub : ∀ x y c : ℝ≥0∞, c ≠ ⊤ → (x + c) - (y + c) = x - y := by
    intro x y c hc
    rw [tsub_add_eq_tsub_tsub_swap, ENNReal.add_sub_cancel_right hc]
  have habs : ∀ a b c : ℝ≥0∞, c ≠ ⊤ →
      ENNReal.absDiff (a + c) (b + c) = ENNReal.absDiff a b := by
    intro a b c hc
    unfold ENNReal.absDiff
    rw [htsub a b c hc, htsub b a c hc]
  unfold Measure.boolDist
  rw [split_eval f, split_eval g, split_eval f', split_eval g',
    hfg_compl, hfg'_compl,
    habs _ _ _ (hfin g Sᶜ), habs _ _ _ (hfin g' Sᶜ), hff'_S, hgg'_S]

/-! ## 2. Stateful Simulation Coupling & Single-Use Eager-vs-Lazy Sampling -/

private theorem stateT_run'_bind {S α β : Type} (x : StateT S ProbComp α)
    (f : α → StateT S ProbComp β) (s : S) :
    (x >>= f).run' s = (x.run s >>= fun z => (f z.1).run' z.2) := by
  change (Prod.fst <$> (x.run s >>= fun z => (f z.1).run z.2)) = _
  rw [map_bind]
  rfl

/-- Relational coupling for `simulateQ` over `StateT`: if `impl₁` and `impl₂` lift any
relation-preserving continuation pair across every query step, then running any `oa` from
`R`-related initial states produces identically distributed outputs (`=ᵈ`). -/
theorem evalDistEq_simulateQ_run'_of_rel
    {ι S₁ S₂ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT S₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT S₂ ProbComp))
    (R : S₁ → S₂ → Prop)
    (hstep : ∀ t s₁ s₂, R s₁ s₂ →
      ∀ (k₁ : spec.Range t → S₁ → ProbComp α) (k₂ : spec.Range t → S₂ → ProbComp α),
        (∀ a s₁' s₂', R s₁' s₂' → k₁ a s₁' =ᵈ k₂ a s₂') →
        ((impl₁ t).run s₁ >>= fun z => k₁ z.1 z.2) =ᵈ
          ((impl₂ t).run s₂ >>= fun z => k₂ z.1 z.2))
    (oa : OracleComp spec α) {s₁ : S₁} {s₂ : S₂} (hR : R s₁ s₂) :
    (simulateQ impl₁ oa).run' s₁ =ᵈ (simulateQ impl₂ oa).run' s₂ := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    rw [stateT_run'_bind, stateT_run'_bind]
    exact hstep t s₁ s₂ hR
      (fun a s₁' => (simulateQ impl₁ (k a)).run' s₁')
      (fun a s₂' => (simulateQ impl₂ (k a)).run' s₂')
      (fun a s₁' s₂' hR' => ih a hR')

/-- Special case of relational coupling when `impl₁` preserves an invariant `Inv` and maps
distributionally to `impl₂` along a state projection `φ : S₁ → S₂`. -/
theorem evalDistEq_simulateQ_run'_of_map
    {ι S₁ S₂ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT S₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT S₂ ProbComp))
    (Inv : S₁ → Prop) (φ : S₁ → S₂)
    (hinv : ∀ t s, Inv s → ∀ z ∈ support ((impl₁ t).run s), Inv z.2)
    (hmap : ∀ t s, Inv s →
      (fun z => (z.1, φ z.2)) <$> (impl₁ t).run s =ᵈ (impl₂ t).run (φ s))
    (oa : OracleComp spec α) {s : S₁} (hs : Inv s) :
    (simulateQ impl₁ oa).run' s =ᵈ (simulateQ impl₂ oa).run' (φ s) := by
  refine evalDistEq_simulateQ_run'_of_rel impl₁ impl₂ (fun s₁ s₂ => Inv s₁ ∧ φ s₁ = s₂)
    (fun t s₁ s₂ ⟨hI, hφ⟩ k₁ k₂ hk => ?_) oa ⟨hs, rfl⟩
  subst hφ
  have h1 : ((impl₁ t).run s₁ >>= fun z => k₁ z.1 z.2) =ᵈ
      ((impl₁ t).run s₁ >>= fun z => k₂ z.1 (φ z.2)) :=
    evalDistEq_bind_right_of_mem_support _ fun z hz => hk z.1 z.2 (φ z.2) ⟨hinv t s₁ hI z hz, rfl⟩
  have h2 : ((impl₁ t).run s₁ >>= fun z => k₂ z.1 (φ z.2)) =
      (((fun z => (z.1, φ z.2)) <$> (impl₁ t).run s₁) >>= fun z => k₂ z.1 z.2) := by
    simp [bind_map_left]
  exact h1.trans (h2 ▸ (hmap t s₁ hI).bind_left (fun z => k₂ z.1 z.2))

/-- **Single-use eager-vs-lazy sampling equivalence:** if a random value `r ← $ᵗ R` is consumed
at most once (transitioning `used` from `false` to `true`, after which `eagerImpl r` and `lazyImpl`
coincide and keep `used = true`), then pre-sampling `r` at the start of the game has the exact
same output distribution as sampling `r` lazily on the unique consuming step. -/
theorem eager_eq_lazy_single_use
    {ι S R α : Type} {spec : OracleSpec.{0, 0} ι} [SampleableType R]
    (lazyImpl : QueryImpl spec (StateT S ProbComp))
    (eagerImpl : R → QueryImpl spec (StateT S ProbComp))
    (used : S → Bool)
    (h_after : ∀ r t s, used s = true →
      (eagerImpl r t).run s = (lazyImpl t).run s ∧
      ∀ z ∈ support ((lazyImpl t).run s), used z.2 = true)
    (h_before : ∀ t s, used s = false →
      (∀ r, (eagerImpl r t).run s = (lazyImpl t).run s ∧
            ∀ z ∈ support ((lazyImpl t).run s), used z.2 = false) ∨
      ((do let r ← ($ᵗ R : ProbComp R); (eagerImpl r t).run s) =ᵈ (lazyImpl t).run s ∧
       ∀ r, ∀ z ∈ support ((eagerImpl r t).run s), used z.2 = true))
    (oa : OracleComp spec α) (s : S) (hs : used s = false) :
    (do let r ← ($ᵗ R : ProbComp R); (simulateQ (eagerImpl r) oa).run' s) =ᵈ
      (simulateQ lazyImpl oa).run' s := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have h_sim_after : ∀ (r : R) (ob : OracleComp spec α) (s' : S), used s' = true →
      (simulateQ (eagerImpl r) ob).run' s' = (simulateQ lazyImpl ob).run' s' := by
    intro r ob
    induction ob using OracleComp.inductionOn with
    | pure a => intro s' _; simp
    | query_bind t k ih =>
      intro s' hu
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      rw [stateT_run'_bind, stateT_run'_bind]
      have ha := h_after r t s' hu
      change ((eagerImpl r t).run s' >>= fun z => (simulateQ (eagerImpl r) (k z.1)).run' z.2) =
        ((lazyImpl t).run s' >>= fun z => (simulateQ lazyImpl (k z.1)).run' z.2)
      rw [ha.1]
      exact bind_congr_of_forall_mem_support _ fun z hz => ih z.1 z.2 (ha.2 z hz)
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure]
    change (do let _ ← ($ᵗ R : ProbComp R); pure a) =ᵈ pure a
    exact EvalDistEq.of_evalDist_eq
      (OracleComp.evalDist_bind_const ($ᵗ R : ProbComp R) (pure a))
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    have hrunL : ∀ r,
        ((do let u ← liftM (eagerImpl r t); simulateQ (eagerImpl r) (k u)).run' s) =
          ((eagerImpl r t).run s >>= fun z => (simulateQ (eagerImpl r) (k z.1)).run' z.2) :=
      fun r => stateT_run'_bind (eagerImpl r t) (fun u => simulateQ (eagerImpl r) (k u)) s
    have hrunR :
        ((do let u ← liftM (lazyImpl t); simulateQ lazyImpl (k u)).run' s) =
          ((lazyImpl t).run s >>= fun z => (simulateQ lazyImpl (k z.1)).run' z.2) :=
      stateT_run'_bind (lazyImpl t) (fun u => simulateQ lazyImpl (k u)) s
    simp only [hrunL, hrunR]
    rcases h_before t s hs with h_skip | h_use
    · have hrew :
          (do let r ← ($ᵗ R : ProbComp R)
              let z ← (eagerImpl r t).run s
              (simulateQ (eagerImpl r) (k z.1)).run' z.2) =
          (do let r ← ($ᵗ R : ProbComp R)
              let z ← (lazyImpl t).run s
              (simulateQ (eagerImpl r) (k z.1)).run' z.2) := by
        refine bind_congr fun r => ?_
        rw [(h_skip r).1]
      rw [hrew]
      refine (EvalDistEq.of_evalDist_eq
        (OracleComp.evalDist_bind_bind_swap ($ᵗ R : ProbComp R) ((lazyImpl t).run s) _)).trans ?_
      refine evalDistEq_bind_right_of_mem_support ((lazyImpl t).run s) fun z hz => ?_
      obtain ⟨r0, _⟩ : (support ($ᵗ R : ProbComp R)).Nonempty :=
        OracleComp.support_nonempty ($ᵗ R : ProbComp R)
      exact ih z.1 z.2 ((h_skip r0).2 z hz)
    · have hrew :
          (do let r ← ($ᵗ R : ProbComp R)
              let z ← (eagerImpl r t).run s
              (simulateQ (eagerImpl r) (k z.1)).run' z.2) =
          (do let r ← ($ᵗ R : ProbComp R)
              let z ← (eagerImpl r t).run s
              (simulateQ lazyImpl (k z.1)).run' z.2) := by
        refine bind_congr fun r => ?_
        refine bind_congr_of_forall_mem_support _ fun z hz => ?_
        exact h_sim_after r (k z.1) z.2 (h_use.2 r z hz)
      rw [hrew, ← bind_assoc]
      exact h_use.1.bind_left fun z => (simulateQ lazyImpl (k z.1)).run' z.2

/-! ## 3. ML-KEM-768 `δ_mlkem`-Correctness & Hybrid CKA `δ_mlkem`-Correctness -/

private theorem bytesToVector?_toList_eq {n : ℕ} (v : List.Vector (BitVec 8) n) :
    CryptoVerification.LibsignalSpqrV1.bytesToVector? n v.toList = some v := by
  unfold CryptoVerification.LibsignalSpqrV1.bytesToVector?
  have hlen : v.toList.length = n := v.2
  simp [hlen]

/-- When `K.honestExchangeFails seed m = false`, `mlkemEncaps` succeeds with `(ct, ss)` and
`mlkemDecaps` recovers the exact same shared secret `ss`. -/
theorem mlkem_ok_of_not_honestExchangeFails (K : MlKem) (seed : MlKemSeed) (m : MlKemRand)
    (h : K.honestExchangeFails seed m = false) :
    ∃ ct ss,
      mlkemEncaps K (mlkemKeyGen K seed).1 m = some (ct, ss) ∧
      mlkemDecaps K (mlkemKeyGen K seed).2 ct = ss := by
  unfold MlKem.honestExchangeFails at h
  have hgen : CryptoVerification.LibsignalSpqrV1.generate K seed.toList =
      .ok ({ ek := (K.fromSeed seed).2.1.toList,
             dk := (K.fromSeed seed).2.2.toList,
             hdr := (K.fromSeed seed).1.toList }, []) := by
    unfold CryptoVerification.LibsignalSpqrV1.generate
    have htake : seed.toList.take 64 = seed.toList := by simp
    have hdrop : seed.toList.drop 64 = [] := by simp
    simp [CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, htake, hdrop,
      bytesToVector?_toList_eq]
  rw [hgen] at h
  dsimp only at h
  unfold mlkemEncaps mlkemKeyGen mlkemDecaps
  dsimp only
  cases he1 : CryptoVerification.LibsignalSpqrV1.encaps1 K (K.fromSeed seed).1.toList m.toList with
  | error e => rw [he1] at h; simp at h
  | ok r1 =>
    rcases r1 with ⟨⟨ct1, es, ssB⟩, rem⟩
    rw [he1] at h
    dsimp only at h
    cases hvalid : CryptoVerification.LibsignalSpqrV1.ek_matches_header K
        (K.fromSeed seed).2.1.toList (K.fromSeed seed).1.toList with
    | false => rw [hvalid] at h; simp at h
    | true =>
      rw [hvalid] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases he2 : CryptoVerification.LibsignalSpqrV1.encaps2 K (K.fromSeed seed).2.1.toList es with
      | error e => rw [he2] at h; simp at h
      | ok ct2 =>
        rw [he2] at h
        dsimp only at h
        cases hdec : CryptoVerification.LibsignalSpqrV1.decaps K
            (K.fromSeed seed).2.2.toList ct1 ct2 with
        | error e => rw [hdec] at h; simp at h
        | ok ssA =>
          rw [hdec] at h
          have hssEq : ssA = ssB := by simpa using h
          unfold CryptoVerification.LibsignalSpqrV1.decaps at hdec
          unfold CryptoVerification.LibsignalSpqrV1.bytesToVector? at hdec
          simp only [CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE,
            CryptoVerification.LibsignalSpqrV1.CIPHERTEXT2_SIZE,
            CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE] at hdec
          by_cases hlen1 : ct1.length = 960
          · by_cases hlen2 : ct2.length = 128
            · have hlendk : (K.fromSeed seed).2.2.toList.length = 2400 := (K.fromSeed seed).2.2.2
              simp only [hlen1, hlen2, hlendk, ↓reduceDIte, Except.ok.injEq] at hdec
              have hssLen : ssB.length = 32 := by
                rw [← hssEq, ← hdec]; simp
              refine ⟨(⟨ct1, hlen1⟩, ⟨ct2, hlen2⟩), ⟨ssB, hssLen⟩, ?_, ?_⟩
              · simp [he2, hlen1, hlen2, hssLen]
              · apply List.Vector.eq
                change (K.decaps (K.fromSeed seed).2.2 ⟨ct1, hlen1⟩ ⟨ct2, hlen2⟩).toList = ssB
                have hdkEq : (⟨(K.fromSeed seed).2.2.toList, hlendk⟩ : MlKemDk) =
                    (K.fromSeed seed).2.2 := List.Vector.eq _ _ rfl
                rw [← hdkEq, hdec, hssEq]
            · simp [hlen1, hlen2] at hdec
          · simp [hlen1] at hdec

/-- If `mlkemEncaps` returns `none` on an honest keypair `(pk, dk) = mlkemKeyGen K seed`,
then `K.honestExchangeFails seed m = true`. -/
theorem mlkemEncaps_none_implies_honestExchangeFails (K : MlKem) (seed : MlKemSeed) (m : MlKemRand)
    (h : mlkemEncaps K (mlkemKeyGen K seed).1 m = none) :
    K.honestExchangeFails seed m = true := by
  cases hf : K.honestExchangeFails seed m with
  | true => rfl
  | false =>
    obtain ⟨ct, ss, henc, _⟩ := mlkem_ok_of_not_honestExchangeFails K seed m hf
    rw [h] at henc
    exact absurd henc (by simp)

/-- Under `MlKem.CorrectWith K δ_mlkem`, the encapsulation failure probability is at most
`δ_mlkem`. -/
theorem mlkemEncaps_none_prob_le_delta (K : MlKem) (δ_mlkem : ℝ≥0∞)
    (hCorr : K.CorrectWith δ_mlkem) :
    𝒟[do
        let seed ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let m ← ($ᵗ MlKemRand : ProbComp MlKemRand)
        pure (mlkemEncaps K (mlkemKeyGen K seed).1 m).isNone] {true} ≤ δ_mlkem := by
  refine le_trans ?_ hCorr
  refine evalDist_bind_true_mono _ _ _ fun seed => evalDist_bind_true_mono _ _ _ fun m => ?_
  cases he : mlkemEncaps K (mlkemKeyGen K seed).1 m with
  | some _ => simp
  | none =>
    have hf := mlkemEncaps_none_implies_honestExchangeFails K seed m he
    simp [hf]

/-- Helper splitting `$ᵗ (HybridCoins Sc)` into three independent uniform draws `(x, seed, m)`. -/
theorem evalDistEq_uniformSample_hybridCoins {Sc : Type} [SampleableType Sc] :
    ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) =ᵈ
      (do
        let x ← ($ᵗ Sc : ProbComp Sc)
        let seed ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let m ← ($ᵗ MlKemRand : ProbComp MlKemRand)
        pure (x, (seed, m))) := by
  refine (evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed × MlKemRand)).trans ?_
  refine EvalDistEq.bind_right _ fun x => ?_
  have h1 := (evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left
    (fun p => (pure (x, p) : ProbComp (HybridCoins Sc)))
  refine EvalDistEq.trans ?_ (by simpa only [bind_assoc, pure_bind] using h1)
  exact EvalDistEq.rfl

/-- Deterministic single-epoch correctness of `hybridCkaScheme`: whenever `D.Commutes` and
`K.honestExchangeFails seed₀ m₁ = false`, sender and receiver derive identical hybrid keys. -/
theorem hybridCka_epoch_agrees {Sc Pt CKey : Type} [Zero Pt]
    (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (x₀ x₁ : Sc) (seed₀ seed₁ : MlKemSeed) (m₁ : MlKemRand)
    (hok : K.honestExchangeFails seed₀ m₁ = false) :
    let cka := hybridCkaScheme D K kdf
    let sendOut := cka.send (cka.initA (x₀, seed₀)) (x₁, (seed₁, m₁))
    let recvOut := cka.receive (cka.initB (x₀, seed₀)) sendOut.2.1
    sendOut.2.2 = recvOut.2 := by
  obtain ⟨ct, ss, henc, hdec⟩ := mlkem_ok_of_not_honestExchangeFails K seed₀ m₁ hok
  simp only [hybridCkaScheme, dhScheme, mlkemEncapsTotal, henc, Option.getD_some, hdec, hD x₁ x₀]

/-- Probabilistic single-epoch `δ_mlkem`-correctness of `hybridCkaScheme`: over uniform
initialization key `(x₀, seed₀)` and uniform epoch coins `(x₁, (seed₁, m₁))`, sender and
receiver disagree with probability at most `δ_mlkem`. -/
theorem hybridCka_epoch_disagree_prob_le_delta {Sc Pt CKey : Type} [Zero Pt] [DecidableEq CKey]
    [SampleableType Sc] (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) :
    let cka := hybridCkaScheme D K kdf
    𝒟[do
        let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        let r ← ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
        let sendOut := cka.send (cka.initA k) r
        let recvOut := cka.receive (cka.initB k) sendOut.2.1
        pure (decide (sendOut.2.2 ≠ recvOut.2))] {true} ≤ δ_mlkem := by
  dsimp only
  have hsplit :
      (do
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let r ← ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
          let sendOut := (hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r
          let recvOut := (hybridCkaScheme D K kdf).receive ((hybridCkaScheme D K kdf).initB k)
            sendOut.2.1
          pure (decide (sendOut.2.2 ≠ recvOut.2))) =ᵈ
      (do
          let seed₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
          let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          let x₁ ← ($ᵗ Sc : ProbComp Sc)
          let seed₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
          let sendOut := (hybridCkaScheme D K kdf).send
            ((hybridCkaScheme D K kdf).initA (x₀, seed₀)) (x₁, (seed₁, m₁))
          let recvOut := (hybridCkaScheme D K kdf).receive
            ((hybridCkaScheme D K kdf).initB (x₀, seed₀)) sendOut.2.1
          pure (decide (sendOut.2.2 ≠ recvOut.2))) := by
    refine ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      (evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)).trans ?_
    refine (EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)).trans ?_
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)
  rw [hsplit.evalDist_eq]
  refine le_trans ?_ hCorr
  refine evalDist_bind_true_mono _ _ _ fun seed₀ => evalDist_bind_true_mono _ _ _ fun m₁ => ?_
  cases hf : K.honestExchangeFails seed₀ m₁ with
  | true =>
    simp only [evalDist_pure, Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    simp
  | false =>
    have hzero :
        (do
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          let x₁ ← ($ᵗ Sc : ProbComp Sc)
          let seed₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
          let sendOut := (hybridCkaScheme D K kdf).send
            ((hybridCkaScheme D K kdf).initA (x₀, seed₀)) (x₁, (seed₁, m₁))
          let recvOut := (hybridCkaScheme D K kdf).receive
            ((hybridCkaScheme D K kdf).initB (x₀, seed₀)) sendOut.2.1
          pure (decide (sendOut.2.2 ≠ recvOut.2))) =
        (do
          let _x₀ ← ($ᵗ Sc : ProbComp Sc)
          let _x₁ ← ($ᵗ Sc : ProbComp Sc)
          let _seed₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
          pure false) := by
      refine bind_congr fun x₀ => bind_congr fun x₁ => bind_congr fun seed₁ => ?_
      have heq := hybridCka_epoch_agrees D hD K kdf x₀ x₁ seed₀ seed₁ m₁ hf
      simp [heq]
    rw [hzero, OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const,
      OracleComp.evalDist_bind_const]

/-- Honest `k`-epoch alternating execution of `hybridCkaScheme`: returns `true` iff any of the `k`
epochs disagrees between sender and receiver. -/
@[expose] def hybridMultiEpochDisagrees {Sc Pt CKey : Type} [Zero Pt] [DecidableEq CKey]
    [SampleableType Sc] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) :
    ℕ → HybridState Sc Pt → HybridState Sc Pt → ProbComp Bool
  | 0, _, _ => pure false
  | k + 1, γS, γR => do
    let r ← ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let sendOut := (hybridCkaScheme D K kdf).send γS r
    let recvOut := (hybridCkaScheme D K kdf).receive γR sendOut.2.1
    let rest ← hybridMultiEpochDisagrees D K kdf k recvOut.1 sendOut.1
    pure (decide (sendOut.2.2 ≠ recvOut.2) || rest)

/-- Multi-epoch `k · δ_mlkem` correctness of `hybridCkaScheme`: over `k` honest alternating epochs
with uniform coins, the probability of any sender/receiver key disagreement is at most
`k * δ_mlkem`. -/
theorem hybridCka_multiEpoch_disagree_prob_le_mul_delta {Sc Pt CKey : Type} [Zero Pt]
    [DecidableEq CKey] [SampleableType Sc] (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (k : ℕ) :
    𝒟[do
        let initK ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        let cka := hybridCkaScheme D K kdf
        hybridMultiEpochDisagrees D K kdf k (cka.initA initK) (cka.initB initK)] {true} ≤
      (k : ℝ≥0∞) * δ_mlkem := by
  induction k with
  | zero =>
    simp [hybridMultiEpochDisagrees]
  | succ n ih =>
    have hstep :
        (do
            let initK ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
            let cka := hybridCkaScheme D K kdf
            hybridMultiEpochDisagrees D K kdf (n + 1) (cka.initA initK) (cka.initB initK)) =ᵈ
        (do
            let x₀ ← ($ᵗ Sc : ProbComp Sc)
            let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            let cka := hybridCkaScheme D K kdf
            let sendOut := cka.send (cka.initA (x₀, s₀)) (x₁, (s₁, m₁))
            let recvOut := cka.receive (cka.initB (x₀, s₀)) sendOut.2.1
            let rest ← hybridMultiEpochDisagrees D K kdf n
              (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))
            pure (decide (sendOut.2.2 ≠ recvOut.2) || rest)) := by
      refine ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).trans ?_
      simp only [bind_assoc, pure_bind, hybridMultiEpochDisagrees]
      refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
      refine ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).trans ?_
      simp only [bind_assoc, pure_bind]
      exact EvalDistEq.rfl
    rw [hstep.evalDist_eq]
    have hor : ∀ (a : Bool) (q : ProbComp Bool),
        𝒟[do let b ← q; pure (a || b)] {true} ≤ 𝒟[(pure a : ProbComp Bool)] {true} + 𝒟[q] {true} := by
      intro a q
      cases a
      · simp
      · simp only [Bool.true_or, OracleComp.evalDist_bind_const, evalDist_pure,
          Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
          Set.indicator_of_mem, Pi.one_apply]
        exact le_self_add
    have hconst :
        𝒟[do
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let cka := hybridCkaScheme D K kdf
            hybridMultiEpochDisagrees D K kdf n (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))] {true} =
        𝒟[do
            let _x₀ ← ($ᵗ Sc : ProbComp Sc)
            let _s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let _m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            let cka := hybridCkaScheme D K kdf
            hybridMultiEpochDisagrees D K kdf n (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))] {true} := by
      rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
      congr 1
      refine evalDist_bind_congr _ _ _ fun x₁ => evalDist_bind_congr _ _ _ fun s₁ => ?_
      exact (OracleComp.evalDist_bind_const ($ᵗ MlKemRand : ProbComp MlKemRand) _).symm
    have hbd :
        𝒟[do
            let x₀ ← ($ᵗ Sc : ProbComp Sc)
            let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            let cka := hybridCkaScheme D K kdf
            let sendOut := cka.send (cka.initA (x₀, s₀)) (x₁, (s₁, m₁))
            let recvOut := cka.receive (cka.initB (x₀, s₀)) sendOut.2.1
            let rest ← hybridMultiEpochDisagrees D K kdf n
              (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))
            pure (decide (sendOut.2.2 ≠ recvOut.2) || rest)] {true} ≤
        𝒟[do
            let x₀ ← ($ᵗ Sc : ProbComp Sc)
            let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            let cka := hybridCkaScheme D K kdf
            let sendOut := cka.send (cka.initA (x₀, s₀)) (x₁, (s₁, m₁))
            let recvOut := cka.receive (cka.initB (x₀, s₀)) sendOut.2.1
            pure (decide (sendOut.2.2 ≠ recvOut.2))] {true} +
        𝒟[do
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let cka := hybridCkaScheme D K kdf
            hybridMultiEpochDisagrees D K kdf n (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))] {true} := by
      rw [hconst]
      refine evalDist_bind_true_le_add _ _ _ _ fun x₀ =>
        evalDist_bind_true_le_add _ _ _ _ fun s₀ =>
        evalDist_bind_true_le_add _ _ _ _ fun x₁ =>
        evalDist_bind_true_le_add _ _ _ _ fun s₁ =>
        evalDist_bind_true_le_add _ _ _ _ fun m₁ => ?_
      exact hor _ _
    have hfirst_le :
        𝒟[do
            let x₀ ← ($ᵗ Sc : ProbComp Sc)
            let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            let cka := hybridCkaScheme D K kdf
            let sendOut := cka.send (cka.initA (x₀, s₀)) (x₁, (s₁, m₁))
            let recvOut := cka.receive (cka.initB (x₀, s₀)) sendOut.2.1
            pure (decide (sendOut.2.2 ≠ recvOut.2))] {true} ≤ δ_mlkem := by
      have hrew :
          (do
              let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
              let r ← ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
              let sendOut := (hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r
              let recvOut := (hybridCkaScheme D K kdf).receive
                ((hybridCkaScheme D K kdf).initB k) sendOut.2.1
              pure (decide (sendOut.2.2 ≠ recvOut.2))) =ᵈ
          (do
              let x₀ ← ($ᵗ Sc : ProbComp Sc)
              let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
              let x₁ ← ($ᵗ Sc : ProbComp Sc)
              let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
              let m₁ ← ($ᵗ MlKemRand : ProbComp MlKemRand)
              let cka := hybridCkaScheme D K kdf
              let sendOut := cka.send (cka.initA (x₀, s₀)) (x₁, (s₁, m₁))
              let recvOut := cka.receive (cka.initB (x₀, s₀)) sendOut.2.1
              pure (decide (sendOut.2.2 ≠ recvOut.2))) := by
        refine ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
        refine ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl
      rw [← hrew.evalDist_eq]
      exact hybridCka_epoch_disagree_prob_le_delta D hD K kdf δ_mlkem hCorr
    have htail_le :
        𝒟[do
            let x₁ ← ($ᵗ Sc : ProbComp Sc)
            let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let cka := hybridCkaScheme D K kdf
            hybridMultiEpochDisagrees D K kdf n (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))] {true} ≤
          (n : ℝ≥0∞) * δ_mlkem := by
      have hrew :
          (do
              let initK ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
              let cka := hybridCkaScheme D K kdf
              hybridMultiEpochDisagrees D K kdf n (cka.initA initK) (cka.initB initK)) =ᵈ
          (do
              let x₁ ← ($ᵗ Sc : ProbComp Sc)
              let s₁ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
              let cka := hybridCkaScheme D K kdf
              hybridMultiEpochDisagrees D K kdf n (cka.initA (x₁, s₁)) (cka.initB (x₁, s₁))) := by
        refine ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl
      rw [← hrew.evalDist_eq]
      exact ih
    calc _ ≤ δ_mlkem + (n : ℝ≥0∞) * δ_mlkem := hbd.trans (add_le_add hfirst_le htail_le)
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * δ_mlkem := by push_cast; ring

/-! ## 4. Ping-Pong Epoch & Role-Shape Invariants -/

/-- `P.sendsIn t = true ↔ P = Party.senderOf t`. -/
theorem party_sendsIn_iff_eq_senderOf (P : Party) (t : ℕ) :
    P.sendsIn t = true ↔ P = Party.senderOf t := by
  cases P <;> simp [Party.sendsIn, Party.senderOf]

/-- `P.other.sendsIn t = !(P.sendsIn t)`. -/
theorem party_other_sendsIn (P : Party) (t : ℕ) :
    P.other.sendsIn t = !(P.sendsIn t) := by
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := Nat.mod_two_eq_zero_or_one t
  cases P <;> rcases hmod with h | h <;> simp [Party.sendsIn, h]

/-- `P.sendsIn (t + 1) = !(P.sendsIn t)`. -/
theorem party_sendsIn_succ (P : Party) (t : ℕ) :
    P.sendsIn (t + 1) = !(P.sendsIn t) := by
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := Nat.mod_two_eq_zero_or_one t
  cases P <;> rcases hmod with h | h <;> simp [Party.sendsIn, Nat.add_mod, h]

/-- Ping-pong epoch invariant shared across all ACD19 CKA executions. -/
@[expose] def PingPongInv (epoch : Party → ℕ) : Prop :=
  epoch .A = epoch .B ∨
  (epoch .A = epoch .B + 1 ∧ epoch .A % 2 = 1) ∨
  (epoch .B = epoch .A + 1 ∧ epoch .B % 2 = 0)

theorem pingPongInv_init : PingPongInv (fun _ : Party => 0) :=
  Or.inl rfl

theorem pingPongInv_afterSend {epoch : Party → ℕ} (_h : PingPongInv epoch) {P : Party}
    (hcan : (epoch P == epoch P.other && P.sendsIn (epoch P + 1)) = true) :
    PingPongInv (Function.update epoch P (epoch P + 1)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hcan
  cases P
  · right; left
    simp only [Function.update_self, Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    simp only [Party.other_A, Party.sendsIn, beq_iff_eq] at hcan
    exact ⟨by omega, hcan.2⟩
  · right; right
    simp only [Function.update_self, Function.update_of_ne (by decide : Party.A ≠ Party.B)]
    simp only [Party.other_B, Party.sendsIn, beq_iff_eq] at hcan
    exact ⟨by omega, hcan.2⟩

theorem pingPongInv_afterReceive {epoch : Party → ℕ} (_h : PingPongInv epoch) {P : Party}
    (hcan : (epoch P.other == epoch P + 1) = true) :
    PingPongInv (Function.update epoch P (epoch P + 1)) := by
  simp only [beq_iff_eq] at hcan
  left
  cases P
  · simp only [Function.update_self, Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    simp only [Party.other_A] at hcan
    omega
  · simp only [Function.update_self, Function.update_of_ne (by decide : Party.A ≠ Party.B)]
    simp only [Party.other_B] at hcan
    omega

/-- In any ping-pong state, if `canReceive P`, then `P` was NOT sending in `epoch P + 1`
(i.e. `P` was waiting to receive its partner's epoch `epoch P + 1`). -/
theorem not_sendsIn_of_canReceive {epoch : Party → ℕ} (h : PingPongInv epoch) {P : Party}
    (hcan : (epoch P.other == epoch P + 1) = true) :
    P.sendsIn (epoch P + 1) = false := by
  simp only [beq_iff_eq] at hcan
  cases P
  · simp only [Party.other_A] at hcan
    rcases h with h1 | ⟨h2, _⟩ | ⟨h3, hpar⟩
    · omega
    · omega
    · simp only [Party.sendsIn, beq_eq_false_iff_ne]; omega
  · simp only [Party.other_B] at hcan
    rcases h with h1 | ⟨h2, hpar⟩ | ⟨h3, _⟩
    · omega
    · simp only [Party.sendsIn, beq_eq_false_iff_ne]; omega
    · omega

/-- Role-shape invariant for `HybridState`: a party scheduled to send next holds `(.pub _, .ek _)`;
a party waiting to receive next holds `(.exp _, .dk _)`. -/
@[expose] def RoleInv {Sc Pt : Type} (st : Party → HybridState Sc Pt) (epoch : Party → ℕ) : Prop :=
  ∀ P : Party,
    (P.sendsIn (epoch P + 1) = true → (∃ h, (st P).1 = .pub h) ∧ (∃ pk, (st P).2 = .ek pk)) ∧
    (P.sendsIn (epoch P + 1) = false → (∃ x, (st P).1 = .exp x) ∧ (∃ dk, (st P).2 = .dk dk))

theorem roleInv_init {Sc Pt CKey : Type} [Zero Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (k : HybridKey Sc) :
    RoleInv (fun P => match P with
      | .A => (hybridCkaScheme D K kdf).initA k
      | .B => (hybridCkaScheme D K kdf).initB k) (fun _ => 0) := by
  intro P
  cases P
  · constructor
    · intro _; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · intro h; simp [Party.sendsIn] at h
  · constructor
    · intro h; simp [Party.sendsIn] at h
    · intro _; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem roleInv_afterSend {Sc Pt CKey : Type} [Zero Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) {st : Party → HybridState Sc Pt} {epoch : Party → ℕ}
    (hR : RoleInv st epoch) {P : Party}
    (hcan : (epoch P == epoch P.other && P.sendsIn (epoch P + 1)) = true)
    (r : HybridCoins Sc) :
    let out := (hybridCkaScheme D K kdf).send (st P) r
    RoleInv (Function.update st P out.1) (Function.update epoch P (epoch P + 1)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hcan
  dsimp only
  intro Q
  by_cases hQP : Q = P
  · subst hQP
    have hnext : Q.sendsIn (epoch Q + 1 + 1) = false := by
      rw [party_sendsIn_succ, hcan.2]; rfl
    simp only [Function.update_self, hnext]
    constructor
    · intro h; exact absurd h (by decide)
    · intro _
      simp only [hybridCkaScheme, dhScheme]
      cases (st Q).1 <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · simp only [Function.update_of_ne hQP]
    exact hR Q

theorem roleInv_afterReceive {Sc Pt CKey : Type} [Zero Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) {st : Party → HybridState Sc Pt} {epoch : Party → ℕ}
    (hPP : PingPongInv epoch) (hR : RoleInv st epoch) {P : Party}
    (hcan : (epoch P.other == epoch P + 1) = true) (T : HybridMsg Pt) :
    let out := (hybridCkaScheme D K kdf).receive (st P) T
    RoleInv (Function.update st P out.1) (Function.update epoch P (epoch P + 1)) := by
  have hns := not_sendsIn_of_canReceive hPP hcan
  dsimp only
  intro Q
  by_cases hQP : Q = P
  · subst hQP
    have hnext : Q.sendsIn (epoch Q + 1 + 1) = true := by
      rw [party_sendsIn_succ, hns]; rfl
    simp only [Function.update_self, hnext]
    constructor
    · intro _
      simp only [hybridCkaScheme, dhScheme]
      cases (st Q).1 <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · intro h; exact absurd h (by decide)
  · simp only [Function.update_of_ne hQP]
    exact hR Q

/-! ## 5. Degenerate `tStar = 0` Zero-Advantage Lemmas & Passive Lift Equivalence -/

/-- Composition of two `simulateQ` passes along a query implementation into `OracleComp`. -/
theorem simulateQ_simulateQ {ι₀ ι₁ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    {spec₁ : OracleSpec.{0, 0} ι₁} {m : Type → Type} [Monad m] [LawfulMonad m]
    (outer : QueryImpl spec₁ m) (inner : QueryImpl spec₀ (OracleComp spec₁))
    {α : Type} (oa : OracleComp spec₀ α) :
    simulateQ outer (simulateQ inner oa) = simulateQ (fun q => simulateQ outer (inner q)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind]
    have hq : simulateQ outer (simulateQ inner (liftM (OracleSpec.query t))) =
        simulateQ (fun q => simulateQ outer (inner q)) (liftM (OracleSpec.query t)) := by
      simp [OracleSpec.query]
    rw [hq]
    exact bind_congr fun u => ih u

/-- Reusable helper: `simulateQ impl (query q) = impl q`. -/
theorem simulateQ_query_apply {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp [OracleSpec.query]

/-- Reusable helper: `liftTarget (ofLift unifSpec ProbComp)` commutes with any state map `φ`. -/
theorem liftTarget_ofLift_map {S₁ S₂ : Type} (φ : S₁ → S₂) (u : unifSpec.Domain) (s : S₁) :
    (fun z => (z.1, φ z.2)) <$>
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S₁ ProbComp) u).run s =ᵈ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S₂ ProbComp) u).run (φ s) := by
  change (fun z => (z.1, φ z.2)) <$>
      ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) =ᵈ
    ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, φ s))
  simp

/-- When `tStar = 0`, `chall-P` can never fire (since `epoch P + 1 ≠ 0`), so `revealDhAdvantage`
at `tStar = 0` is identically `0`. -/
theorem revealDhAdvantage_zero {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]
    [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (Δ : ℕ)
    (A : Computational.Proofs.Hndl.Spqr.Defs.RevealDhAdversary Sc Pt CKey) :
    Computational.Proofs.Hndl.Spqr.Defs.revealDhAdvantage D K kdf Δ 0 A = 0 := by
  rw [Computational.Proofs.Hndl.Spqr.Defs.revealDhAdvantage_eq_boolDist]
  have hbr :
      Computational.Proofs.Hndl.Spqr.Defs.revealDhBranch D K kdf Δ 0 true A =ᵈ
      Computational.Proofs.Hndl.Spqr.Defs.revealDhBranch D K kdf Δ 0 false A := by
    unfold Computational.Proofs.Hndl.Spqr.Defs.revealDhBranch
    refine EvalDistEq.bind_right _ fun k => ?_
    let φ : Computational.Proofs.Hndl.Spqr.Defs.RevealDhState Sc Pt →
        Computational.Proofs.Hndl.Spqr.Defs.RevealDhState Sc Pt :=
      fun s => { s with base := { s.base with b := false } }
    refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
      (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · exact liftTarget_ofLift_map φ u s
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl,
        CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcsEq : (φ s).base.canSend P = s.base.canSend P := rfl
      rw [hcsEq]
      cases hcs : s.base.canSend P
      · simp [φ]
      · simp [φ, GameState.afterSend]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get, pure_bind]
      simp [φ]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhChallImpl,
        StateT.run_bind, StateT.run_get, pure_bind, φ]
      have hne : (s.base.epoch P + 1 != 0) = true := by simp
      simp [hne]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcrEq : (φ s).base.canReceive P = s.base.canReceive P := rfl
      have hmEq : (φ s).base.lastMsg = s.base.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.base.canReceive P
      · simp [φ]
      · cases hm : s.base.lastMsg
        · simp [φ]
        · simp [φ, GameState.afterReceive]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hf : Δ ≤ s.base.epoch P <;> simp [hf, φ, GameState.allowCorr, GameState.finished]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhExposureImpl,
        StateT.run_bind, StateT.run_get, pure_bind, φ]
      simp
    · simp only [QueryImpl.add_apply_inr,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhProbeImpl,
        StateT.run_bind, StateT.run_get, pure_bind, φ]
      cases (s.base.st P).2 <;> simp [Computational.Proofs.Hndl.Spqr.Defs.isChallengeDkParty]
  rw [hbr.evalDist_eq, Measure.boolDist, ENNReal.absDiff_self]

/-- Standard `CKA.advantage` at `tStar = 0` is identically `0` for any `CKAScheme`. -/
theorem ckaAdvantage_zero {Key State Coins Msg CKey : Type}
    [SampleableType Key] [SampleableType Coins] [SampleableType CKey]
    (cka : CryptoGames.CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (A : CryptoGames.CKA.Adversary State Coins Msg CKey) :
    CryptoGames.CKA.advantage cka Δ 0 A = 0 := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  have hdist : CryptoGames.CKA.advantage cka Δ 0 A =
      𝒟[do let k ← ($ᵗ Key : ProbComp Key)
           let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
             (StateT (GameState State Msg) ProbComp) + CryptoGames.CKA.oracleImpl cka Δ 0
           (simulateQ impl A).run' (CryptoGames.CKA.initState cka k true)].boolDist
      𝒟[do let k ← ($ᵗ Key : ProbComp Key)
           let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
             (StateT (GameState State Msg) ProbComp) + CryptoGames.CKA.oracleImpl cka Δ 0
           (simulateQ impl A).run' (CryptoGames.CKA.initState cka k false)] := by
    rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
    unfold CryptoGames.CKA.advantage CryptoGames.CKA.game
    congr 2
    refine bind_congr fun b => ?_
    cases b <;> simp
  rw [hdist]
  have hbr :
      (do let k ← ($ᵗ Key : ProbComp Key)
          let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState State Msg) ProbComp) + CryptoGames.CKA.oracleImpl cka Δ 0
          (simulateQ impl A).run' (CryptoGames.CKA.initState cka k true)) =ᵈ
      (do let k ← ($ᵗ Key : ProbComp Key)
          let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState State Msg) ProbComp) + CryptoGames.CKA.oracleImpl cka Δ 0
          (simulateQ impl A).run' (CryptoGames.CKA.initState cka k false)) := by
    refine EvalDistEq.bind_right _ fun k => ?_
    let φ : GameState State Msg → GameState State Msg := fun s => { s with b := false }
    refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
      (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · exact liftTarget_ofLift_map φ u s
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcsEq : (φ s).canSend P = s.canSend P := rfl
      rw [hcsEq]
      cases hcs : s.canSend P
      · simp [φ]
      · simp [φ, GameState.afterSend]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      simp [φ]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl, StateT.run_bind, StateT.run_get,
        pure_bind, φ]
      have hne : (s.epoch P + 1 != 0) = true := by simp
      simp [hne]
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcrEq : (φ s).canReceive P = s.canReceive P := rfl
      have hmEq : (φ s).lastMsg = s.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.canReceive P
      · simp [φ]
      · cases hm : s.lastMsg
        · simp [φ]
        · simp [φ, GameState.afterReceive]
    · simp only [QueryImpl.add_apply_inr,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases hf : Δ ≤ s.epoch P <;> simp [hf, φ, GameState.allowCorr, GameState.finished]
  rw [hbr.evalDist_eq, Measure.boolDist, ENNReal.absDiff_self]

/-- Lifting a passive `CKA.Adversary` to `RevealDhAdversary` preserves the exact advantage. -/
theorem ckaAdvantage_eq_revealDhAdvantage_lift {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]
    [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (Δ tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) Δ tStar A =
      Computational.Proofs.Hndl.Spqr.Defs.revealDhAdvantage D K kdf Δ tStar
        (Computational.Proofs.Hndl.Spqr.Defs.liftToRevealDh A) := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  have hcka : CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) Δ tStar A =
      𝒟[do let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
           let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
             (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
             + CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) Δ tStar
           (simulateQ impl A).run'
             (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k true)].boolDist
      𝒟[do let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
           let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
             (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
             + CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) Δ tStar
           (simulateQ impl A).run'
             (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)] := by
    rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
    unfold CryptoGames.CKA.advantage CryptoGames.CKA.game
    congr 2
    refine bind_congr fun b => ?_
    cases b <;> simp
  rw [hcka, Computational.Proofs.Hndl.Spqr.Defs.revealDhAdvantage_eq_boolDist]
  have hbr : ∀ b : Bool,
      (do let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
            + CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) Δ tStar
          (simulateQ impl A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b)) =ᵈ
      Computational.Proofs.Hndl.Spqr.Defs.revealDhBranch D K kdf Δ tStar b
        (Computational.Proofs.Hndl.Spqr.Defs.liftToRevealDh A) := by
    intro b
    unfold Computational.Proofs.Hndl.Spqr.Defs.revealDhBranch
      Computational.Proofs.Hndl.Spqr.Defs.liftToRevealDh
    refine EvalDistEq.bind_right _ fun k => ?_
    dsimp only
    rw [simulateQ_simulateQ]
    refine (evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True)
      (fun s : Computational.Proofs.Hndl.Spqr.Defs.RevealDhState Sc Pt => s.base)
      (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A
      (s := { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }) trivial).symm
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · dsimp only
      rw [simulateQ_query_apply]
      exact liftTarget_ofLift_map
        (fun s : Computational.Proofs.Hndl.Spqr.Defs.RevealDhState Sc Pt => s.base) u s
    · dsimp only
      rw [simulateQ_query_apply]
      simp [Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl, CryptoGames.CKA.oracleImpl]
    · dsimp only
      rw [simulateQ_query_apply]
      simp [Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl, CryptoGames.CKA.oracleImpl]
    · dsimp only
      rw [simulateQ_query_apply]
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.revealDhChallImpl,
        CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hc : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind]
        cases s.base.b <;> simp [liftM, monadLift, MonadLift.monadLift]
    · dsimp only
      rw [simulateQ_query_apply]
      simp [Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl, CryptoGames.CKA.oracleImpl]
    · dsimp only
      rw [simulateQ_query_apply]
      simp [Computational.Proofs.Hndl.Spqr.Defs.revealDhOracleImpl,
        Computational.Proofs.Hndl.Spqr.Defs.liftCkaImpl, CryptoGames.CKA.oracleImpl]
  rw [(hbr true).evalDist_eq, (hbr false).evalDist_eq]

end Computational.Proofs.Hndl.Spqr.SingleUseBase
