/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.SessionMapsCaps  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: query caps of the Composition (and CLI) adversary maps

Untrusted, proofs only. Every Composition adversary map (`kindAdv`, `prefixStage1`,
`prefixStage2`, hence also the CLI `cliStage1/2` wrappers) is `MP.run W dW qW c X`, i.e.
`simulateQ (MP.sim W) (capQ (modelCls ℓ Pt ιW) ![qW, c] (modelDflt ℓ Pt W dW) X)`.

* `liftModelP`, `isQueryBoundP_modelSim`: `MP.sim W` transfers a bound on any source predicate `q`
  that covers the `W` queries selected by a target predicate `p` (false on coins) to the same bound
  on `p`; primitive queries become `ProbComp` lifts (coins only), coins and `W` queries are
  forwarded 1:1.
* `modelRun_isQueryBoundP_of'`: any finer bound `n` on the uncapped `X` (on a source predicate `q`
  covering the `p`-selected `W` queries) survives the cap and the simulation (`IsQueryBoundP.capQ`).
* `smQ`, `ModelEval2SMBound`, `prefixStage2_makesAtMostQueries_of`, `ModelEval2SMBoundOn`,
  `prefixMQ_of_simOn`: transfers a behavioural stage-2 bound (`qs k`) on the uncapped `R.eval2`
  (either universally or restricted to the uncapped stage-1 output support via
  `support_prefixStage1_subset`) to `SM.MakesAtMostQueries` on `prefixStage2`.
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs ModelRAMReds SessG capQ_eq kindAdv modelCls prefixStage1 prefixStage2 prefixWire)
open MainSecurity (BitCodec OracleRAMTransducer RAMTransducerMid TransducerWireSpec TwoStageRAMTransducer)
open SessionPrim (SessPrimQuery)

namespace Computational.Proofs.WordRAM.Form1.CompositionMapsCaps

open OracleComp OracleSpec
open SignalPqxdh (primSpec primImpl PrimQuery)

section Sim

variable {ℓ : ℕ} {Pt : Type} {ιW : Type}

variable (ℓ Pt) in
/-- Lift of a predicate on `unifSpec + W` queries to the Composition source spec
`unifSpec + (MPrimG ℓ Pt + W)`: true exactly on `W` queries `.inr (.inr t)` with `p (.inr t)`. -/
@[expose] def liftModelP (p : ℕ ⊕ ιW → Prop) :
    ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW) → Prop
  | .inr (.inr t) => p (.inr t)
  | _ => False

instance instDecidablePredLiftModelP (p : ℕ ⊕ ιW → Prop) [DecidablePred p] :
    DecidablePred (liftModelP ℓ Pt p) := fun i => by
  rcases i with _ | (_ | t) <;> simp only [liftModelP] <;> infer_instance

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]

omit [Inhabited Pt] in
/-- `MP.sim W` maps a bound on any source predicate `q` covering the `p`-selected `W` queries to
the same bound on `p`. -/
theorem isQueryBoundP_modelSim (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (Y : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α)
    {q : ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW) → Prop} [DecidablePred q] {n : ℕ}
    (h : IsQueryBoundP Y q n)
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u))
    (hq : ∀ t, p (.inr t) → q (.inr (.inr t))) :
    IsQueryBoundP (simulateQ (MP.sim W) Y) p n := by
  have hprim : ∀ (pq : PrimQuery ⊕ SessPrimQuery ℓ Pt) (m : ℕ),
      IsQueryBoundP (MP.sim W (.inr (.inl pq))) p m := by
    rintro (pq | pq) m
    · change IsQueryBoundP (liftM (primImpl MP.P pq) : OracleComp (unifSpec + W) _) _ m
      exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
        (fun t => ⟨False.elim, fun h' => hp t h'⟩) (isQueryBoundP_false _ m)
    · change IsQueryBoundP (liftM (MP.sp.impl pq) : OracleComp (unifSpec + W) _) _ m
      exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
        (fun t => ⟨False.elim, fun h' => hp t h'⟩) (isQueryBoundP_false _ m)
  have hcoin : ∀ u m, IsQueryBoundP (MP.sim W (.inl u)) p m := by
    intro u m
    change IsQueryBoundP (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _)
      _ m
    rw [show (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) =
        liftM ((unifSpec + W).query (.inl u)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hp u), fun _ => by simp⟩
  have hW : ∀ t m, (p (.inr t) → 0 < m) →
      IsQueryBoundP (MP.sim W (.inr (.inr t))) p m := by
    intro t m hm
    change IsQueryBoundP (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) _)
      _ m
    rw [show (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) _) =
        liftM ((unifSpec + W).query (.inr t)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => by simp⟩
    by_cases hpt : p (.inr t)
    · exact Or.inr (hm hpt)
    · exact Or.inl hpt
  refine IsQueryBoundP.simulateQ_of_step h ?_ ?_
  · rintro (u | (pq | t)) _
    · exact hcoin u 1
    · exact hprim pq 1
    · exact hW t 1 (fun _ => Nat.zero_lt_one)
  · rintro (u | (pq | t)) hqt
    · exact hcoin u 0
    · exact hprim pq 0
    · exact hW t 0 (fun h' => absurd (hq t h') hqt)

/-- **Transfer (general)**: a bound `n` on any source predicate `q` covering the `p`-selected `W`
queries of the uncapped `X` is a bound on the `p`-queries of `MP.run W dW qW c X`. -/
theorem modelRun_isQueryBoundP_of' (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (dW : (t : ιW) → W t) (qW c : ℕ) {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α)
    {q : ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW) → Prop} [DecidablePred q] {n : ℕ}
    (h : IsQueryBoundP X q n)
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u))
    (hq : ∀ t, p (.inr t) → q (.inr (.inr t))) :
    IsQueryBoundP (MP.run W dW qW c X) p n := by
  unfold CryptoVerification.E2E.RAM.ModelPrimArgs.run
  refine isQueryBoundP_modelSim MP W _ ?_ hp hq
  rw [capQ_eq]
  exact Computational.Proofs.WordRAM.Form1.QueryCapTransfer.IsQueryBoundP.capQ _ _ _ h

end Sim

section Adv

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- `SM` game-query predicate (as in `SM.MakesAtMostQueries`). -/
abbrev smQ (ℓ : ℕ) : ℕ ⊕ (SessG ℓ).Domain → Prop := fun x => (x matches .inr _) = true

/-- Behavioural `SM`-query bound on the uncapped stage-2 run of a two-stage transducer: at every
suspension `mid` and bit `flip`, `R.eval2` asks at most `q` `SM` (class-0, `modelCls … 0`) queries. Discharged from the
compiled DSL reduction, not from the caps. -/
@[expose] def ModelEval2SMBound (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (w qTot : ℕ) (R : TwoStageRAMTransducer) (q : ℕ) : Prop :=
  ∀ (mid : RAMTransducerMid (BhG S ℓ) Bool R.r) (flip : Bool),
    IsQueryBoundP (R.eval2 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) q

/-- Stage 2 asks at most `q` `SM` queries when the uncapped `R.eval2` does. -/
theorem prefixStage2_makesAtMostQueries_of (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (R : TwoStageRAMTransducer) (mid : RAMTransducerMid (BhG S ℓ) Bool R.r) (flip : Bool)
    {q : ℕ}
    (hR : IsQueryBoundP (R.eval2 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) q) :
    CryptoGames.SM.MakesAtMostQueries (prefixStage2 MP w qTot c R mid flip) q :=
  modelRun_isQueryBoundP_of' MP _ _ qTot c _ hR (by intro u h; simp at h)
    (fun t _ => by simp [modelCls])

/-- Simulation into any exact-attach monad only shrinks support (stateless form of
`support_simulateQ_run'_subset`). -/
theorem support_simulateQ_subset' {ι₁ : Type} {spec₁ : OracleSpec ι₁}
    {n : Type → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    (impl : QueryImpl spec₁ n) {α : Type} (oa : OracleComp spec₁ α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    intro x hx
    simp only [simulateQ_bind, simulateQ_spec_query, MonadAttach.support_bind, Set.mem_iUnion,
      exists_prop] at hx ⊢
    obtain ⟨u, -, hu⟩ := hx
    exact ⟨u, mem_support_query t u, ih u hu⟩

/-- The RAM stage-1 output support lies in the support of the uncapped `R.eval1`. -/
theorem support_prefixStage1_subset (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (R : TwoStageRAMTransducer) (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    support (stageOneAsProbComp (prefixStage1 MP w qTot c R B)) ⊆
      support (R.eval1 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B) () qTot) := by
  refine (support_simulateQ_subset' _ _).trans ?_
  unfold prefixStage1 CryptoVerification.E2E.RAM.ModelPrimArgs.run
  refine (support_simulateQ_subset' _ _).trans ?_
  exact support_simulateQ_run'_subset _ _ _

/-- **Support-restricted** stage-2 bound: `ModelEval2SMBound` only at suspensions reachable from
the uncapped stage-1 run of `R` against `B` (the form the DSL `concreteCompositionRedsAtomic_spec`
`.2.1` bound supports; `ModelEval2SMBound` itself quantifies over every `mid`, including
unreachable RAM snapshots on which `R.eval2` is unconstrained). -/
@[expose] def ModelEval2SMBoundOn (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (w qTot : ℕ) (R : TwoStageRAMTransducer)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) (q : ℕ) : Prop :=
  ∀ o ∈ support (R.eval1 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B) () qTot),
    ∀ flip : Bool,
      IsQueryBoundP (R.eval2 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) o.2 flip qTot)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) q

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem ModelEval2SMBound.toOn {w qTot : ℕ} {R : TwoStageRAMTransducer} {q : ℕ}
    (h : ModelEval2SMBound S ℓ Pt w qTot R q) (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ModelEval2SMBoundOn S ℓ Pt w qTot R B q :=
  fun o _ flip => h o.2 flip

/-- **`prefixMQ` from the support-restricted stage-2 bound** (exactly SC5's `ModelRAMLink.prefixMQ`
field). -/
theorem prefixMQ_of_simOn (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (R : ModelRAMReds)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) (qStart : ℕ) (qs : ℕ → ℕ)
    (hR : ∀ k < qStart, ModelEval2SMBoundOn S ℓ Pt w qTot (R.prefixRed k) B (qs k)) :
    ∀ k < qStart,
      ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B)),
      ∀ flip,
      CryptoGames.SM.MakesAtMostQueries (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip) (qs k) :=
  fun k hk o ho flip => prefixStage2_makesAtMostQueries_of MP w qTot c _ o.2 flip
    (hR k hk o (support_prefixStage1_subset MP w qTot c _ B ho) flip)

end Adv

end Computational.Proofs.WordRAM.Form1.CompositionMapsCaps

-- AUTO-BRIDGE BEGIN
namespace CryptoVerification.E2E.RAM
export Computational.Proofs.WordRAM.Form1.CompositionMapsCaps
  (liftModelP instDecidablePredLiftModelP isQueryBoundP_modelSim
   modelRun_isQueryBoundP_of' smQ
   ModelEval2SMBound prefixStage2_makesAtMostQueries_of
   support_simulateQ_subset' support_prefixStage1_subset ModelEval2SMBoundOn
   prefixMQ_of_simOn)
end CryptoVerification.E2E.RAM
-- AUTO-BRIDGE END
