/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Reductions from `GapDhWithSignRo` to standalone `GapDH`

**Checked by Lean.** Combines the HVZK signing simulation bound (`gapDhWithSignRo_le_sim`) with two
black-box `GapDH` reductions: `gapDhAdv1A` guesses the Edwards public-key sign bit uniformly in one
run (`GapDhWithSignRoBound1A`), and `gapDhAdv1B` checks its first candidate against `ddhOracle`
before a fallback second run to eliminate the factor-2 sign-bit loss (`GapDhWithSignRoBound1B`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.GapDhWithSignReduction

open MeasureTheory (Measure IsProbabilityMeasure lintegral_const_mul lintegral_mono)
open scoped ENNReal
open OracleComp OracleSpec
open scoped OracleSpec.PrimitiveQuery
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec primImpl PrimBaseSpec primBaseImpl isPrimQuery
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec
  GapDhAdv gapDhExp GapDH WellFormedPrimitivesδ
  sampleScalar32
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (clampedScalarZMod)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  sha512RoSpec Sha512RoComp sha512RoImpl
  xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl primBaseRoImpl
  XeddsaRomOracleSpec isRomPrimQuery isRomDdhChalQuery
  GapDhWithSignRoAdv GapDhWithSignRo
  XeddsaCurveWitness XeddsaCurveLaws
  xeddsaChalBudget xeddsaSimLoss
  GapDhWithSignRoBound1A GapDhWithSignRoBound1B
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim (
  xeddsaSimSign gapDhWithSignSimRun gapDhWithSignSimExpAt gapDhWithSignSimExp
  gapDhWithSignRo_le_sim
)

/-! ## Embedding simulated signing into `GapDhAdv` -/

def liftProbToGapDh {α : Type} (mx : ProbComp α) :
    OracleComp (PrimBaseSpec + gapDhOracleSpec) α :=
  simulateQ (fun k => liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl k)))) mx

private theorem simulateQ_liftProbToGapDh {α : Type} (P : Primitives)
    (ddhImpl : QueryImpl gapDhOracleSpec ProbComp) (mx : ProbComp α) :
    simulateQ (primBaseImpl P + ddhImpl) (liftProbToGapDh mx) = mx := by
  unfold liftProbToGapDh
  induction mx using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind k cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, QueryImpl.add_apply_inl, primBaseImpl, QueryImpl.ofLift_apply]
    exact congrArg _ (funext ih)

private theorem isQueryBoundP_liftProbToGapDh {α : Type} (mx : ProbComp α)
    (pred : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop) [DecidablePred pred]
    (h0 : ∀ k, ¬ pred (.inl (.inl k))) :
    (liftProbToGapDh mx).IsQueryBoundP pred 0 := by
  unfold liftProbToGapDh
  induction mx using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind k cont ih =>
    rw [simulateQ_bind]
    have hq : (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl k))) :
        OracleComp (PrimBaseSpec + gapDhOracleSpec) (Fin (k + 1))).IsQueryBoundP pred 0 := by
      rw [isQueryBoundP_query_iff]
      exact fun hp => absurd hp (h0 k)
    simpa only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      Nat.zero_add] using isQueryBoundP_bind hq (fun u _ => ih u)

def primStepInGapDh (P : Primitives) :
    QueryImpl primSpec
      (StateT sha512RoSpec.QueryCache (OracleComp (PrimBaseSpec + gapDhOracleSpec))) := fun
  | .sigSign sk m r => StateT.mk fun c =>
      liftProbToGapDh ((simulateQ sha512RoImpl (xeddsaSignRo P sk m r)).run c)
  | .sigVerify pk m sg => StateT.mk fun c =>
      liftProbToGapDh ((simulateQ sha512RoImpl (xeddsaVerifyRo P pk m sg)).run c)
  | pq => StateT.mk fun c =>
      (fun v => (v, c)) <$>
        (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inr pq))) :
          OracleComp (PrimBaseSpec + gapDhOracleSpec) (primSpec.Range pq))

private theorem simulateQ_primStepInGapDh_run (P : Primitives)
    (ddhImpl : QueryImpl gapDhOracleSpec ProbComp) (pq : PrimQuery) (c : sha512RoSpec.QueryCache) :
    simulateQ (primBaseImpl P + ddhImpl) ((primStepInGapDh P pq).run c) = (primRoImpl P pq).run c := by
  cases pq <;> first
    | exact simulateQ_liftProbToGapDh P ddhImpl _
    | simp [primStepInGapDh, primRoImpl, primRoStep, simulateQ_map, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, primBaseImpl, primImpl]

private theorem isQueryBoundP_primStepInGapDh (P : Primitives) (pq : PrimQuery) (c : sha512RoSpec.QueryCache)
    (pred : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop) [DecidablePred pred] {b : ℕ}
    (h0 : ∀ k, ¬ pred (.inl (.inl k))) (hp : pred (.inl (.inr pq)) → 0 < b) :
    ((primStepInGapDh P pq).run c).IsQueryBoundP pred b := by
  cases pq <;> first
    | exact (isQueryBoundP_liftProbToGapDh _ pred h0).mono (Nat.zero_le b)
    | (dsimp only [primStepInGapDh, StateT.run, StateT.mk]
       rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
       exact hp)

/-- `XeddsaRomOracleSpec` handler inside `GapDhAdv` simulating XEdDSA signing at candidate sign bit
`bSim` while forwarding DDH and non-XEdDSA primitive queries to the challenger. -/
def simStep (P : Primitives) (U : Bytes) (bSim : UInt8) :
    QueryImpl XeddsaRomOracleSpec
      (StateT sha512RoSpec.QueryCache (OracleComp (PrimBaseSpec + gapDhOracleSpec)))
  | .inl (.inl (.inl k)) => StateT.mk fun c =>
      (fun u => (u, c)) <$>
        (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl k))) :
          OracleComp (PrimBaseSpec + gapDhOracleSpec) (Fin (k + 1)))
  | .inl (.inl (.inr pq)) => primStepInGapDh P pq
  | .inl (.inr bs) => StateT.mk fun c =>
      liftProbToGapDh ((sha512RoImpl bs).run c)
  | .inr (.inl (.sign m)) => StateT.mk fun c =>
      liftProbToGapDh ((xeddsaSimSign P U bSim m).run c)
  | .inr (.inr dq) => StateT.mk fun c =>
      (fun b => (b, c)) <$>
        (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inr dq)) :
          OracleComp (PrimBaseSpec + gapDhOracleSpec) Bool)

private theorem simulateQ_simStep_run (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (U : Bytes) (bSim : UInt8)
    (q : XeddsaRomOracleSpec.Domain) (c : sha512RoSpec.QueryCache) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    let sigRo : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => xeddsaSimSign P U bSim m
    let ddhRo : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    simulateQ (primBaseImpl P + ddhImpl) ((simStep P U bSim q).run c) =
      ((primBaseRoImpl P + (sigRo + ddhRo)) q).run c := by
  dsimp only
  rcases q with (((k | pq) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
  · simp [simStep, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      primBaseImpl, primBaseRoImpl, QueryImpl.ofLift_apply, StateT.run_monadLift, map_eq_bind_pure_comp]
  · simp only [simStep, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, primBaseRoImpl]
    exact simulateQ_primStepInGapDh_run P _ pq c
  · simp [simStep, simulateQ_liftProbToGapDh, primBaseRoImpl]
  · simp [simStep, simulateQ_liftProbToGapDh]
  · simp [simStep, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query]

private theorem simulateQ_simStep_oa {α : Type} (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (U : Bytes) (bSim : UInt8)
    (oa : OracleComp XeddsaRomOracleSpec α) (c : sha512RoSpec.QueryCache) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    let sigRo : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => xeddsaSimSign P U bSim m
    let ddhRo : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    simulateQ (primBaseImpl P + ddhImpl) ((simulateQ (simStep P U bSim) oa).run c) =
      (simulateQ (primBaseRoImpl P + (sigRo + ddhRo)) oa).run c := by
  intro ddhImpl sigRo ddhRo
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, simulateQ_query_bind, StateT.run_bind]
    have hstep := simulateQ_simStep_run P isValidDhTriple U bSim q c
    change (simulateQ (primBaseImpl P + ddhImpl) ((simStep P U bSim q).run c) >>= _) = _
    rw [hstep]
    exact congrArg _ (funext fun p => ih p.1 p.2)

def simRunInGapDh (P : Primitives) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes) :
    OracleComp (PrimBaseSpec + gapDhOracleSpec) Bytes :=
  (simulateQ (simStep P U bSim) (A.run U V)).run' ∅

private theorem simulateQ_simRunInGapDh (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    simulateQ (primBaseImpl P + ddhImpl) (simRunInGapDh P A bSim U V) =
      gapDhWithSignSimRun P isValidDhTriple U V bSim A := by
  dsimp only
  unfold simRunInGapDh gapDhWithSignSimRun
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, simulateQ_simStep_oa]

private theorem isQueryBoundP_simRunInGapDh (P : Primitives) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes)
    {pIn : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred pIn]
    {pOut : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop} [DecidablePred pOut] {n : ℕ}
    (hA : (A.run U V).IsQueryBoundP pIn n)
    (h0 : ∀ k, ¬ pOut (.inl (.inl k)))
    (hp : ∀ pq, pOut (.inl (.inr pq)) → pIn (.inl (.inl (.inr pq))))
    (hd : ∀ dq, pOut (.inr dq) → pIn (.inr (.inr dq))) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP pOut n := by
  unfold simRunInGapDh
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine hA.simulateQ_run_StateT_of_step (fun q c => ?_) ∅
  rcases q with (((k | pq) | bs) | (⟨m⟩ | dq))
  · simp only [simStep, StateT.run, StateT.mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun h => absurd h (h0 k)
  · exact isQueryBoundP_primStepInGapDh P pq c pOut h0 fun h => by simp [hp pq h]
  · exact (isQueryBoundP_liftProbToGapDh _ pOut h0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_liftProbToGapDh _ pOut h0).mono (Nat.zero_le _)
  · simp only [simStep, StateT.run, StateT.mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun h => by simp [hd dq h]

private theorem isQueryBoundP_ddh_simRunInGapDh (P : Primitives)
    {A : GapDhWithSignRoAdv} (hA : A.Bounded) (bSim : UInt8) (U V : Bytes) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP (fun q => q.isRight = true) A.q_ddh :=
  isQueryBoundP_simRunInGapDh P A bSim U V (hA.1 U V) (by simp) (by simp) (by simp [isRomDdhChalQuery])

private theorem isQueryBoundP_prim_simRunInGapDh (P : Primitives)
    {A : GapDhWithSignRoAdv} (hA : A.Bounded) (bSim : UInt8) (U V : Bytes) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP (fun q => isPrimQuery q = true) A.q_prim :=
  isQueryBoundP_simRunInGapDh P A bSim U V (hA.2.2.1 U V) (by simp [isPrimQuery])
    (by simp [isRomPrimQuery]) (by simp [isPrimQuery])

private def gapDhExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (u v : Bytes) (B : GapDhAdv) : ProbComp Bool := do
  let U := P.x25519Base u
  let V := P.x25519Base v
  let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let Z ← simulateQ (primBaseImpl P + ddhImpl) (B.run U V)
  return (pow8 Z == pow8 (P.x25519 u V))

private theorem evalDist_bind_true_le_const_mul {α : Type}
    (mx : ProbComp α) (f g : α → ProbComp Bool) (c : ℝ≥0∞)
    (hfg : ∀ a, 𝒟[f a] {true} ≤ c * 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ c * 𝒟[mx >>= g] {true} := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace Bool := ⊤
  rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    ← lintegral_const_mul c Measurable.of_discrete]
  exact lintegral_mono hfg

/-! ## Single-run reduction (`GapDhWithSignRoBound1A`) -/

/-- Single-run `GapDH` adversary that samples a uniform sign-bit guess for `simRunInGapDh`. -/
def gapDhAdv1A (P : Primitives) (A : GapDhWithSignRoAdv) : GapDhAdv where
  run U V := do
    let coin ← liftProbToGapDh ($ᵗ Bool)
    simRunInGapDh P A (if coin then 1 else 0) U V
  q_ddh := A.q_ddh
  q_prim := A.q_prim

private theorem gapDhAdv1A_bounded (P : Primitives) {A : GapDhWithSignRoAdv} (hA : A.Bounded) :
    (gapDhAdv1A P A).Bounded :=
  ⟨fun U V => (isQueryBoundP_bind (isQueryBoundP_liftProbToGapDh ($ᵗ Bool) _ (by simp))
      (fun coin _ => isQueryBoundP_ddh_simRunInGapDh P hA (if coin then 1 else 0) U V)).mono
          (by simp [gapDhAdv1A]),
   fun U V => (isQueryBoundP_bind (isQueryBoundP_liftProbToGapDh ($ᵗ Bool) _ (by simp [isPrimQuery]))
      (fun coin _ => isQueryBoundP_prim_simRunInGapDh P hA (if coin then 1 else 0) U V)).mono
          (by simp [gapDhAdv1A])⟩

private theorem simExpAt_le_two_mul_gapDhExpAt_adv1A (P : Primitives) (C : XeddsaCurveWitness P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (u v : Bytes) (A : GapDhWithSignRoAdv) :
    𝒟[gapDhWithSignSimExpAt P isValidDhTriple pow8 u v (C.edSign (clampedScalarZMod u)) A] {true} ≤
      2 * 𝒟[gapDhExpAt P isValidDhTriple pow8 u v (gapDhAdv1A P A)] {true} := by
  let : MeasurableSpace Bool := ⊤
  let f : Bool → ProbComp Bool := fun coin =>
    gapDhWithSignSimExpAt P isValidDhTriple pow8 u v (if coin then 1 else 0) A
  have hadv : gapDhExpAt P isValidDhTriple pow8 u v (gapDhAdv1A P A) = (($ᵗ Bool) >>= f) := by
    unfold gapDhExpAt gapDhAdv1A f gapDhWithSignSimExpAt
    dsimp only
    rw [simulateQ_bind, simulateQ_liftProbToGapDh, bind_assoc]
    exact congrArg _ (funext fun _ => by rw [simulateQ_simRunInGapDh])
  rw [hadv, ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton,
    prEvent_bind_eq_sum_fintype ($ᵗ Bool) f (· = true), Fintype.sum_bool,
    SampleableType.prEvent_uniformSample_eq_singleton, SampleableType.prEvent_uniformSample_eq_singleton,
    Fintype.card_bool, Nat.cast_ofNat, mul_add, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
  rcases C.edSign_bool (clampedScalarZMod u) with h0 | h1
  · rw [h0]
    exact le_add_self
  · rw [h1]
    exact le_self_add

/-- Single-run `2×` reduction from `GapDhWithSignRo` to standalone `GapDH`. -/
theorem gapDhWithSignRoBound1A_holds : GapDhWithSignRoBound1A := by
  intro P hWF ⟨C⟩ A hA
  refine ⟨gapDhAdv1A P A, gapDhAdv1A_bounded P hA, le_rfl, le_rfl, ?_⟩
  let : MeasurableSpace Bool := ⊤
  have hsim := gapDhWithSignRo_le_sim P hWF C A hA
  have hdom := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one _ _)))
    (evalDist_bind_true_le_const_mul sampleScalar32 _ _ 2 fun u =>
      evalDist_bind_true_le_const_mul sampleScalar32 _ _ 2 fun v =>
        simExpAt_le_two_mul_gapDhExpAt_adv1A P C P.isValidDhTriple P.pow8 u v A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hdom
  change (𝒟[gapDhWithSignSimExp P C P.isValidDhTriple P.pow8 A] {true}).toReal ≤
    2 * GapDH P P.isValidDhTriple P.pow8 (gapDhAdv1A P A) at hdom
  linarith

/-! ## Two-run DDH-checked reduction (`GapDhWithSignRoBound1B`) -/

/-- Two-run `GapDH` adversary that tests the `bSim = 0` candidate against `ddhOracle` before falling
back to `bSim = 1`. -/
def gapDhAdv1B (P : Primitives) (A : GapDhWithSignRoAdv) : GapDhAdv where
  run U V := do
    let Z₀ ← simRunInGapDh P A 0 U V
    let ok : Bool ← liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inr (U, V, Z₀)))
    if ok then return Z₀ else simRunInGapDh P A 1 U V
  q_ddh := 2 * A.q_ddh + 1
  q_prim := 2 * A.q_prim

private theorem gapDhAdv1B_bounded (P : Primitives) {A : GapDhWithSignRoAdv} (hA : A.Bounded) :
    (gapDhAdv1B P A).Bounded := by
  have hgo (pred : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop) [DecidablePred pred]
      (n k : ℕ) (hsim : ∀ b U V, (simRunInGapDh P A b U V).IsQueryBoundP pred n)
      (hdq : ∀ dq, pred (.inr dq) → 0 < k) (U V : Bytes) :
      ((gapDhAdv1B P A).run U V).IsQueryBoundP pred (2 * n + k) :=
    (isQueryBoundP_bind (hsim 0 U V) fun Z₀ _ =>
      isQueryBoundP_bind ((isQueryBoundP_query_iff ..).2 (hdq (U, V, Z₀))) fun ok _ =>
        by cases ok <;> [exact hsim 1 U V; simp]).mono (by omega)
  exact ⟨hgo _ A.q_ddh 1 (fun b => isQueryBoundP_ddh_simRunInGapDh P hA b) (fun _ _ => Nat.zero_lt_one),
    hgo _ A.q_prim 0 (fun b => isQueryBoundP_prim_simRunInGapDh P hA b) (fun _ h => by simp [isPrimQuery] at h)⟩

private theorem simExpAt_le_gapDhExpAt_adv1B (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) (u v : Bytes) (A : GapDhWithSignRoAdv) :
    𝒟[gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A] {true} ≤
      𝒟[gapDhExpAt P P.isValidDhTriple P.pow8 u v (gapDhAdv1B P A)] {true} := by
  let : MeasurableSpace Bytes := ⊤
  let : MeasurableSpace Bool := ⊤
  set m₀ := gapDhWithSignSimRun P P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) 0 A
  set m₁ := gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v 1 A
  let k : Bytes → ProbComp Bool := fun Z₀ =>
    if P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v)) then pure true else m₁
  have hddh (Z : Bytes) : P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) Z =
      (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v))) := by
    cases h : P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) Z
    · exact (beq_eq_false_iff_ne.2 fun heq => Bool.false_ne_true (h ▸ (hWF.ddh_consistent u v Z).2 heq)).symm
    · exact (beq_iff_eq.2 ((hWF.ddh_consistent u v Z).1 h)).symm
  have hadv : gapDhExpAt P P.isValidDhTriple P.pow8 u v (gapDhAdv1B P A) = (m₀ >>= k) := by
    unfold gapDhExpAt gapDhAdv1B m₀ k m₁ gapDhWithSignSimExpAt
    dsimp only
    rw [simulateQ_bind, simulateQ_simRunInGapDh, bind_assoc]
    refine congrArg _ (funext fun Z₀ => ?_)
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, QueryImpl.add_apply_inr, pure_bind, hddh]
    cases hwin : (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;>
      simp [simulateQ_simRunInGapDh, simulateQ_pure, hwin]
  rw [hadv]
  rcases C.edSign_bool (clampedScalarZMod u) with h0 | h1
  · rw [h0]
    unfold gapDhWithSignSimExpAt
    exact evalDist_bind_apply_mono_of_discrete m₀ _ k MeasurableSet.of_discrete fun Z₀ => by
      dsimp only [k]; cases (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;> simp
  · rw [h1]
    have : IsProbabilityMeasure 𝒟[m₀] := ⟨evalDist_apply_univ_eq_one m₀⟩
    exact le_evalDist_bind_apply m₀ k Measurable.of_discrete MeasurableSet.of_discrete
      (Filter.Eventually.of_forall fun Z₀ => by
        dsimp only [k]; cases (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;> [exact le_rfl; simp])

/-- Two-run DDH-checked `1×` reduction from `GapDhWithSignRo` to standalone `GapDH`. -/
theorem gapDhWithSignRoBound1B_holds : GapDhWithSignRoBound1B := by
  intro P hWF ⟨C⟩ A hA
  refine ⟨gapDhAdv1B P A, gapDhAdv1B_bounded P hA, le_rfl, le_rfl, ?_⟩
  let : MeasurableSpace Bytes := ⊤
  let : MeasurableSpace Bool := ⊤
  have hsim := gapDhWithSignRo_le_sim P hWF C A hA
  have hdom := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one _ _))
    (evalDist_bind_apply_mono_of_discrete sampleScalar32 _ _ MeasurableSet.of_discrete fun u =>
      evalDist_bind_apply_mono_of_discrete sampleScalar32 _ _ MeasurableSet.of_discrete fun v =>
        simExpAt_le_gapDhExpAt_adv1B P hWF C u v A)
  change (𝒟[gapDhWithSignSimExp P C P.isValidDhTriple P.pow8 A] {true}).toReal ≤
    GapDH P P.isValidDhTriple P.pow8 (gapDhAdv1B P A) at hdom
  linarith

end Computational.Proofs.SignalPqxdh.XeddsaRom.GapDhWithSignReduction
