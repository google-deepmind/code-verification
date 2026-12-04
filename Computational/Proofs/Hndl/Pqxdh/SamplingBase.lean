/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.GameHop.Swap -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Fel
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.Monad.Bool
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Probability, Eager-vs-Lazy Table, Hybrid Telescope, and KEM Ciphertext-Collision Helpers

Provides reusable `ProbComp` and `ENNReal` lemmas for the standard-model HNDL PQXDH proof:
- `embedUnifTo`, `primChalQ`, `chalQ`: lift `ProbComp`, `PrimQuery`, and challenger queries into
  `PrimBaseSpec + C` with exact simulation and query-budget lemmas.
- `sampleFinVec`: i.i.d. finite-table sampling with coordinate marginals, pairwise independence,
  and single-coordinate splitting (`evalDist_sampleFinVec_split_at`).
- `slotComp_simulateQ`: lifts `GameHop.Swap.SlotM.SlotComp` across `simulateQ`, enabling exact
  eager-vs-lazy sampling equivalences.
- `boolBias_bind_uniformBool_eq_boolDist`, `boolBias_abort_or_le`, and
  `boolDist_uniformAvg_telescope`.
- `pr_sampleBytes32_eq_le`: exact `2^-256` hit bound for `sampleBytes32`.
- `ctCollAdv` and `pr_kemCt_coll_le`: universal 1-query `KemIndCcaAdv` (`q_dec = 0, q_prim = 1`)
  bounding honest ciphertext collisions under `KemIndCca` and `KemDeltaCorrect`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.SamplingBase

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mul_const wp_mono wp_mono_of_support
  prEvent_eq_wp_indicator)
open Computational.Proofs.GameHop.Advantage (boolBias_le_add_two_mul_boolDist
  evalDist_bool_true_eq_wp)
open Computational.Proofs.GameHop.Swap (SlotM)
open Computational.Proofs.GameHop.Swap.SlotM (SlotComp)
open SignalPqxdh (Bytes Primitives PrimBaseSpec PrimQuery primSpec primBaseImpl
  isPrimQuery word256ToBytes sampleBytes32 sampleScalar32 sampleCoins32 sampleRandom64
  sampleKemKeyGen KemDeltaCorrect kemHonestExchangeFails)
open Computational.Proofs.Hndl.Pqxdh.Defs (KemCcaQuery kemCcaSpec KemIndCcaAdv
  kemIndCcaExp KemIndCca)

/-! ## 1. Lifting `ProbComp` and `PrimQuery` into `PrimBaseSpec + C` -/

/-- Lifts any `ProbComp α` into `OracleComp (PrimBaseSpec + C) α` using only uniform queries. -/
@[expose] def embedUnifTo {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (mx : ProbComp α) :
    OracleComp (PrimBaseSpec + C) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (PrimBaseSpec + C) α)
    pure
    (fun n _ r => liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inl n))) >>= r)
    mx

private theorem embedUnifTo_pure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    embedUnifTo (C := C) (pure a) = pure a := rfl

private theorem embedUnifTo_query_bind {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (n : ℕ) (k : Fin (n + 1) → ProbComp α) :
    embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) n) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inl n))) >>= fun u =>
        embedUnifTo (C := C) (k u)) := rfl

/-- Issues a primitive query `q : PrimQuery` inside `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def primChalQ {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    OracleComp (PrimBaseSpec + C) (primSpec.Range q) :=
  liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inr q)))

/-- Issues a challenger query `q : ι` inside `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def chalQ {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    OracleComp (PrimBaseSpec + C) (C.Range q) :=
  liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inr q))

theorem simulateQ_embedUnifTo {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (cImpl : QueryImpl C ProbComp) (mx : ProbComp α) :
    simulateQ (primBaseImpl P + cImpl) (embedUnifTo (C := C) mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedUnifTo_pure]
  | query_bind n k ih =>
    rw [embedUnifTo_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    have hq : (primBaseImpl P + cImpl) (.inl (.inl n)) =
        (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := rfl
    rw [hq]
    exact bind_congr fun u => ih u

theorem simulateQ_embedUnifTo_stateT {ι : Type} {C : OracleSpec.{0, 0} ι} {σ α : Type}
    (P : Primitives) (cImpl : QueryImpl C (StateT σ ProbComp)) (mx : ProbComp α) (s : σ) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl)
      (embedUnifTo (C := C) mx)).run s = (mx >>= fun a => pure (a, s)) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedUnifTo_pure]
  | query_bind n k ih =>
    rw [embedUnifTo_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hq : (((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl) (.inl (.inl n))).run s =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s)) :=
      rfl
    rw [hq, bind_assoc, bind_assoc]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    exact ih u

theorem isQueryBoundP_embedUnifTo_right {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (mx : ProbComp α) :
    (embedUnifTo (C := C) mx).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedUnifTo_pure]
  | query_bind n k ih =>
    rw [embedUnifTo_query_bind, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

theorem isQueryBoundP_embedUnifTo_prim {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (mx : ProbComp α) :
    (embedUnifTo (C := C) mx).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedUnifTo_pure]
  | query_bind n k ih =>
    rw [embedUnifTo_query_bind, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isPrimQuery]), fun u => ?_⟩
    simp only [isPrimQuery, Bool.false_eq_true, ↓reduceIte]
    exact ih u

theorem isQueryBoundP_primChalQ_right {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    (primChalQ (C := C) q).IsQueryBoundP (fun x => x.isRight = true) 0 := by
  unfold primChalQ
  change OracleComp.IsQueryBoundP
    ((liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inr q))) :
      OracleComp (PrimBaseSpec + C) _) >>= pure) (fun x => x.isRight = true) 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp), fun _ => by simp⟩

theorem isQueryBoundP_primChalQ_prim {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    (primChalQ (C := C) q).IsQueryBoundP (fun x => isPrimQuery x = true) 1 := by
  unfold primChalQ
  change OracleComp.IsQueryBoundP
    ((liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inr q))) :
      OracleComp (PrimBaseSpec + C) _) >>= pure) (fun x => isPrimQuery x = true) 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => by simp⟩

theorem isQueryBoundP_chalQ_right {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    (chalQ (C := C) q).IsQueryBoundP (fun x => x.isRight = true) 1 := by
  unfold chalQ
  change OracleComp.IsQueryBoundP
    ((liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inr q)) :
      OracleComp (PrimBaseSpec + C) _) >>= pure) (fun x => x.isRight = true) 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => by simp⟩

theorem isQueryBoundP_chalQ_prim {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    (chalQ (C := C) q).IsQueryBoundP (fun x => isPrimQuery x = true) 0 := by
  unfold chalQ
  change OracleComp.IsQueryBoundP
    ((liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inr q)) :
      OracleComp (PrimBaseSpec + C) _) >>= pure) (fun x => isPrimQuery x = true) 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [isPrimQuery]), fun _ => by simp⟩

/-! ## 2. Basic `sampleBytes32` length and collision bounds -/

@[simp] theorem length_word256ToBytes (w : BitVec 256) :
    (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

theorem length_of_mem_support_sampleBytes32 {b : Bytes} (hb : b ∈ support sampleBytes32) :
    b.length = 32 := by
  unfold sampleBytes32 at hb
  obtain ⟨w, -, rfl⟩ := mem_support_map_peel word256ToBytes ($ᵗ BitVec 256) hb
  exact length_word256ToBytes w

theorem length_of_mem_support_sampleScalar32 {b : Bytes} (hb : b ∈ support sampleScalar32) :
    b.length = 32 :=
  length_of_mem_support_sampleBytes32 hb

theorem length_of_mem_support_sampleCoins32 {b : Bytes} (hb : b ∈ support sampleCoins32) :
    b.length = 32 :=
  length_of_mem_support_sampleBytes32 hb

theorem word256ToBytes_inj : Function.Injective word256ToBytes := by
  intro w₁ w₂ h
  apply BitVec.eq_of_toNat_eq
  have hbyte : ∀ k : Nat, k < 32 →
      (w₁.toNat >>> (8 * k)) % 256 = (w₂.toNat >>> (8 * k)) % 256 := by
    intro k hk
    have hget : (word256ToBytes w₁)[k]'(by simp [hk]) = (word256ToBytes w₂)[k]'(by simp [hk]) := by
      simp [h]
    simp only [word256ToBytes, List.getElem_ofFn] at hget
    have hval := congrArg UInt8.toNat hget
    simpa [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd] using hval
  have hbit : ∀ i : Nat, i < 256 → w₁.toNat.testBit i = w₂.toNat.testBit i := by
    intro i hi
    have hk : i / 8 < 32 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt i (by omega)
    have hbe := hbyte (i / 8) hk
    have heq : 8 * (i / 8) + i % 8 = i := by omega
    have h1 : ((w₁.toNat >>> (8 * (i / 8))) % 256).testBit (i % 8) = w₁.toNat.testBit i := by
      change ((w₁.toNat >>> (8 * (i / 8))) % 2 ^ 8).testBit (i % 8) = w₁.toNat.testBit i
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_shiftRight, heq]
    have h2 : ((w₂.toNat >>> (8 * (i / 8))) % 256).testBit (i % 8) = w₂.toNat.testBit i := by
      change ((w₂.toNat >>> (8 * (i / 8))) % 2 ^ 8).testBit (i % 8) = w₂.toNat.testBit i
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_shiftRight, heq]
    rw [← h1, ← h2, hbe]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · exact hbit i hi
  · have hlt1 : w₁.toNat < 2 ^ 256 := w₁.isLt
    have hlt2 : w₂.toNat < 2 ^ 256 := w₂.isLt
    have h1 : w₁.toNat < 2 ^ i := lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : w₂.toNat < 2 ^ i := lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem pr_sampleBytes32_eq_le (target : Bytes) :
    𝒟[do let b ← sampleBytes32; pure (b == target)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  unfold sampleBytes32
  rw [bind_map_left, evalDist_bool_true_eq_wp]
  simp only [wp_bind, wp_pure]
  have h1 : wp ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      (fun w => if (word256ToBytes w == target) = true then (1 : ℝ≥0∞) else 0) =
      Pr{let w ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[word256ToBytes w = target] := by
    rw [prEvent_eq_wp_indicator]
    congr 1; funext w; simp
  rw [h1]
  by_cases hex : ∃ w₀ : BitVec 256, word256ToBytes w₀ = target
  · obtain ⟨w₀, rfl⟩ := hex
    have hpred : (fun w : BitVec 256 => word256ToBytes w = word256ToBytes w₀) =
        (fun w : BitVec 256 => w = w₀) := by
      funext w; exact propext ⟨fun h => word256ToBytes_inj h, fun h => h ▸ rfl⟩
    rw [hpred, prEvent_eq_evalDist_of_discrete]
    have hset : {w : BitVec 256 | w = w₀} = {w₀} := by ext w; simp
    rw [hset]
    simp only [one_div]
    simp
    set_option exponentiation.threshold 512 in
    norm_num
  · push Not at hex
    have hzero : Pr{let w ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[word256ToBytes w = target] = 0 := by
      rw [prEvent_eq_wp_indicator]
      simp [hex]
    rw [hzero]
    exact bot_le

/-! ## 3. Boolean bias, distance, and abort inequalities in `ℝ≥0∞` -/

theorem evalDist_bind_true_eq_wp {α : Type} (mx : ProbComp α) (k : α → ProbComp Bool) :
    𝒟[mx >>= k] {true} = wp mx (fun a => 𝒟[k a] {true}) := by
  rw [evalDist_bool_true_eq_wp, wp_bind]
  simp_rw [← evalDist_bool_true_eq_wp]

theorem evalDist_pure_true_eq_ite (b : Bool) :
    𝒟[(pure b : ProbComp Bool)] {true} = if b then 1 else 0 := by
  cases b <;> simp

theorem boolBias_bind_uniformBool_eq_boolDist (real rand : ProbComp Bool) :
    𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then real else rand
        pure (b == z)].boolBias =
      𝒟[real].boolDist 𝒟[rand] :=
  evalDist_boolBias_bind_coin ($ᵗ Bool) real rand (by simp) (by simp)

theorem boolBias_bind_uniformBool_beq_eq_boolDist (real rand : ProbComp Bool) :
    𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then real else rand
        pure (z == b)].boolBias =
      𝒟[real].boolDist 𝒟[rand] := by
  have heq :
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then real else rand
        pure (z == b)) =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then real else rand
        pure (b == z)) := by
    refine bind_congr fun b => ?_
    cases b <;>
    · simp only [↓reduceIte, Bool.false_eq_true]
      refine bind_congr fun z => by cases z <;> rfl
  rw [heq]
  exact boolBias_bind_uniformBool_eq_boolDist real rand

/-- Adding a uniform-coin abort on `p2` shifts `boolBias` by at most `Pr[p2]` in `ℝ≥0∞`. -/
theorem boolBias_abort_or_le {α : Type} (mx : ProbComp α) (p1 p2 : α → Bool)
    (cont : α → ProbComp Bool) :
    𝒟[mx >>= fun a => if p1 a then $ᵗ Bool else cont a].boolBias ≤
      𝒟[mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a].boolBias +
        𝒟[mx >>= fun a => pure (p2 a)] {true} := by
  let E₁ : ProbComp Bool := mx >>= fun a => if p1 a then $ᵗ Bool else cont a
  let E₂ : ProbComp Bool := mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a
  let Ebad : ProbComp Bool := mx >>= fun a => pure (p2 a)
  have h1 : 𝒟[E₁] {true} ≤ 𝒟[E₂] {true} + (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} := by
    simp only [E₁, E₂, Ebad, evalDist_bind_true_eq_wp, ← wp_mul_const, ← wp_add]
    refine wp_mono mx fun a => ?_
    cases p1 a <;> cases p2 a
    · simp
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, evalDist_pure_true_eq_ite, mul_one]
      have hhalf : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
      rw [hhalf]
      exact (MeasureTheory.measure_le_one 𝒟[cont a] {true}).trans_eq (ENNReal.add_halves 1).symm
    · simp
    · simp
  have h2 : 𝒟[E₂] {true} ≤ 𝒟[E₁] {true} + (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} := by
    simp only [E₁, E₂, Ebad, evalDist_bind_true_eq_wp, ← wp_mul_const, ← wp_add]
    refine wp_mono mx fun a => ?_
    cases p1 a <;> cases p2 a <;> simp
  have hdist : 𝒟[E₁].boolDist 𝒟[E₂] ≤ (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} :=
    ENNReal.absDiff_le_iff.mpr ⟨h1, h2⟩
  have htri := boolBias_le_add_two_mul_boolDist 𝒟[E₁] 𝒟[E₂]
  have hmul : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true}) = 𝒟[Ebad] {true} := by
    rw [← mul_assoc]
    have h2h : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [h2h, one_mul]
  calc 𝒟[E₁].boolBias
      ≤ 𝒟[E₂].boolBias + 2 * 𝒟[E₁].boolDist 𝒟[E₂] := htri
    _ ≤ 𝒟[E₂].boolBias + 2 * ((1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true}) := by gcongr
    _ = 𝒟[E₂].boolBias + 𝒟[Ebad] {true} := by rw [hmul]

/-! ## 4. Uniform-index hybrid telescoping -/

/-- Uniformly samples an index in `Fin M` (assuming `NeZero M`). -/
@[expose] def sampleFin (M : ℕ) [NeZero M] : ProbComp (Fin M) :=
  $ᵗ Fin M

theorem evalDist_sampleFin_bind_true {M : ℕ} [NeZero M] (f : Fin M → ProbComp Bool) :
    𝒟[sampleFin M >>= f] {true} = (∑ k : Fin M, 𝒟[f k] {true}) / (M : ℝ≥0∞) := by
  unfold sampleFin
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.of_discrete) Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  have hpt : ∀ k : Fin M, 𝒟[($ᵗ Fin M : ProbComp (Fin M))] {k} = (M : ℝ≥0∞)⁻¹ := by
    intro k
    simp [Fintype.card_fin]
  simp_rw [hpt]
  rw [← Finset.sum_mul, div_eq_mul_inv]

private theorem sum_range_sub_telescope (f : ℕ → ℝ) (n : ℕ) :
    f 0 - f n = ∑ i ∈ Finset.range n, (f i - f (i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- Single-reduction uniform-index hybrid telescope:
if `H : ℕ → ProbComp Bool` has `M` steps and for every `k : Fin M`,
- `𝒟[H k.val].boolDist 𝒟[R_true k] ≤ δ`,
- `𝒟[R_false k] = 𝒟[H (k.val + 1)]`,
then averaging `R_true` and `R_false` over uniform `k : Fin M` bounds `𝒟[H 0].boolDist 𝒟[H M]`
by `M * (𝒟[avg_true].boolDist 𝒟[avg_false] + δ)`. -/
theorem boolDist_uniformAvg_telescope (M : ℕ) (H : ℕ → ProbComp Bool)
    (R_true R_false : Fin M → ProbComp Bool) (δ : ℝ≥0∞)
    (hTrue : ∀ k : Fin M, 𝒟[H k.val].boolDist 𝒟[R_true k] ≤ δ)
    (hFalse : ∀ k : Fin M, 𝒟[R_false k] = 𝒟[H (k.val + 1)]) :
    ∀ [NeZero M],
      𝒟[H 0].boolDist 𝒟[H M] ≤
        (M : ℝ≥0∞) *
          (𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] + δ) := by
  intro hNe
  have hMpos : 0 < M := NeZero.pos M
  have hMne0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMneTop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hfinRt : ∀ k, 𝒟[R_true k] {true} ≠ ⊤ := fun k => measure_ne_top _ _
  have hfinRf : ∀ k, 𝒟[R_false k] {true} ≠ ⊤ := fun k => measure_ne_top _ _
  by_cases hδTop : δ = ⊤
  · subst hδTop
    simp [hMne0]
  have h_real_step : ∀ k : Fin M,
      |(𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal| ≤ δ.toReal := by
    intro k
    have htr := ENNReal.toReal_mono hδTop (hTrue k)
    rwa [Measure.toReal_boolDist] at htr
  have h_tele :
      (𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal =
        ∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[H (k.val + 1)] {true}).toReal) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (𝒟[H i] {true}).toReal - (𝒟[H (i + 1)] {true}).toReal)]
    exact sum_range_sub_telescope (fun i => (𝒟[H i] {true}).toReal) M
  have h_avg_t : (𝒟[sampleFin M >>= R_true] {true}).toReal =
      (∑ k : Fin M, (𝒟[R_true k] {true}).toReal) / (M : ℝ) := by
    rw [evalDist_sampleFin_bind_true, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun k _ => hfinRt k)]
  have h_avg_f : (𝒟[sampleFin M >>= R_false] {true}).toReal =
      (∑ k : Fin M, (𝒟[H (k.val + 1)] {true}).toReal) / (M : ℝ) := by
    rw [evalDist_sampleFin_bind_true, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun k _ => hfinRf k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFalse k]
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hsplit :
      (𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal =
        (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)) +
        (M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal -
                   (𝒟[sampleFin M >>= R_false] {true}).toReal) := by
    rw [h_tele, h_avg_t, h_avg_f, ← sub_div, mul_div_cancel₀ _ (ne_of_gt hMreal),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have habs_le :
      |(𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal| ≤
        (M : ℝ) * (|(𝒟[sampleFin M >>= R_true] {true}).toReal -
                    (𝒟[sampleFin M >>= R_false] {true}).toReal| + δ.toReal) := by
    rw [hsplit]
    have hsum_abs :
        |∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)| ≤
          (M : ℝ) * δ.toReal := by
      calc |∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)|
          ≤ ∑ k : Fin M, |(𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin M, δ.toReal := Finset.sum_le_sum fun k _ => h_real_step k
        _ = (M : ℝ) * δ.toReal := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have htri := abs_add_le
      (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal))
      ((M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal -
                  (𝒟[sampleFin M >>= R_false] {true}).toReal))
    rw [abs_mul, abs_of_pos hMreal] at htri
    linarith
  have havg_neTop : 𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] ≠ ⊤ :=
    Measure.boolDist_ne_top _ _
  have hrhs_neTop :
      (M : ℝ≥0∞) * (𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] + δ) ≠ ⊤ :=
    ENNReal.mul_ne_top hMneTop (ENNReal.add_ne_top.mpr ⟨havg_neTop, hδTop⟩)
  rw [← ENNReal.toReal_le_toReal (Measure.boolDist_ne_top _ _) hrhs_neTop,
    Measure.toReal_boolDist, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add havg_neTop hδTop, Measure.toReal_boolDist]
  exact habs_le

/-! ## 5. Finite i.i.d. table sampling (`sampleFinVec`) -/

/-- Samples `n` i.i.d. values from `samp : ProbComp α` indexed by `Fin n`. -/
@[expose] def sampleFinVec {α : Type} : (n : ℕ) → ProbComp α → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, samp => do
    let x ← samp
    let f ← sampleFinVec n samp
    pure (@Fin.cons n (fun _ => α) x f)

theorem sampleFinVec_support {α : Type} {n : ℕ} {samp : ProbComp α} {P : α → Prop}
    (hP : ∀ x ∈ support samp, P x) :
    ∀ f ∈ support (sampleFinVec n samp), ∀ i : Fin n, P (f i) := by
  induction n with
  | zero =>
    intro f _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f hf i
    simp only [sampleFinVec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨x, hx, g, hg, rfl⟩
    refine Fin.cases ?_ ?_ i
    · simpa using hP x hx
    · intro j; simpa using ih g hg j

/-- Marginal distribution of coordinate `i : Fin n` of `sampleFinVec n samp` is `samp`. -/
theorem evalDist_sampleFinVec_eval {α : Type} {n : ℕ} (samp : ProbComp α) (i : Fin n) :
    ((fun f : Fin n → α => f i) <$> sampleFinVec n samp) =ᵈ samp := by
  let : MeasurableSpace α := ⊤
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [sampleFinVec, map_bind, map_pure, Fin.cons_zero]
      apply EvalDistEq.of_evalDist_eq
      have hconst : ∀ x : α,
          𝒟[sampleFinVec n samp >>= fun _ => (pure x : ProbComp α)] = 𝒟[pure x] :=
        fun x => OracleComp.evalDist_bind_const (sampleFinVec n samp) (pure x)
      calc 𝒟[samp >>= fun x => sampleFinVec n samp >>= fun _ => pure x]
          = 𝒟[samp >>= fun x => pure x] := evalDist_bind_congr samp _ _ hconst
        _ = 𝒟[samp] := by simp
    · intro j
      simp only [sampleFinVec, map_bind, map_pure, Fin.cons_succ]
      apply EvalDistEq.of_evalDist_eq
      rw [OracleComp.evalDist_bind_const samp (sampleFinVec n samp >>= fun f => pure (f j))]
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih j).evalDist_eq

/-- Joint marginal of two distinct coordinates `i < j` of `sampleFinVec n samp` is two
independent draws from `samp`. -/
theorem evalDist_sampleFinVec_pair {α : Type} {n : ℕ} (samp : ProbComp α)
    {i j : Fin n} (hij : i < j) :
    ((fun f : Fin n → α => (f i, f j)) <$> sampleFinVec n samp) =ᵈ
      (do let a ← samp; let b ← samp; pure (a, b)) := by
  let : MeasurableSpace (α × α) := ⊤
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ ?_ i
    · intro hj
      obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hj)
      subst hj'
      simp only [sampleFinVec, map_bind, map_pure, Fin.cons_zero, Fin.cons_succ]
      apply EvalDistEq.of_evalDist_eq
      refine evalDist_bind_congr samp _ _ fun a => ?_
      have hm := (evalDist_sampleFinVec_eval samp j').bind_left (fun b => pure (a, b))
      simpa only [bind_map_left, Function.comp_def] using hm.evalDist_eq
    · intro i' hj
      obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hj)
      subst hj'
      have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hj
      simp only [sampleFinVec, map_bind, map_pure, Fin.cons_succ]
      apply EvalDistEq.of_evalDist_eq
      rw [OracleComp.evalDist_bind_const samp]
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih hij').evalDist_eq

/-- Sampling `sampleFinVec n samp` is distributionally identical to sampling coordinate `i₀`
first via `samp`, sampling the whole table, and overwriting coordinate `i₀` with the drawn
value. -/
theorem evalDist_sampleFinVec_split_at {α : Type} {n : ℕ} (samp : ProbComp α) (i₀ : Fin n) :
    sampleFinVec n samp =ᵈ
      (do
        let x ← samp
        let f ← sampleFinVec n samp
        pure (Function.update f i₀ x)) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    let : MeasurableSpace (Fin (n + 1) → α) := ⊤
    let : MeasurableSpace (Fin n → α) := ⊤
    refine Fin.cases ?_ ?_ i₀
    · apply EvalDistEq.of_evalDist_eq
      simp only [sampleFinVec, bind_assoc, pure_bind]
      refine evalDist_bind_congr samp _ _ fun x => ?_
      have hupd : ∀ (x₁ : α) (f : Fin n → α),
          Function.update (@Fin.cons n (fun _ => α) x₁ f) (0 : Fin (n + 1)) x =
            @Fin.cons n (fun _ => α) x f := by
        intro x₁ f; funext k
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j; simp [Function.update, Fin.succ_ne_zero]
      simp_rw [hupd]
      rw [OracleComp.evalDist_bind_const samp]
    · intro j₀
      apply EvalDistEq.of_evalDist_eq
      simp only [sampleFinVec, bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_bind_swap samp samp]
      refine evalDist_bind_congr samp _ _ fun head => ?_
      have hih := (ih j₀).evalDist_eq
      have hleft :
          𝒟[sampleFinVec n samp >>= fun f => pure (@Fin.cons n (fun _ => α) head f)] =
          𝒟[(do let x ← samp; let f ← sampleFinVec n samp;
                pure (@Function.update (Fin n) (fun _ => α) _ f j₀ x)) >>=
            fun f => pure (@Fin.cons n (fun _ => α) head f)] := by
        rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, hih]
      rw [hleft]
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_congr samp _ _ fun x => ?_
      refine evalDist_bind_congr (sampleFinVec n samp) _ _ fun f => ?_
      congr 1; congr 1; funext k
      refine Fin.cases ?_ ?_ k
      · simp [Function.update, Ne.symm (Fin.succ_ne_zero j₀)]
      · intro j
        by_cases hjj : j = j₀
        · subst hjj; simp
        · simp [Function.update, hjj, Fin.succ_inj]

/-- Union bound over unordered pairs `i < j` in `Fin n` for a boolean predicate. -/
theorem pr_exists_pair_lt_fin_le {α : Type} {n : ℕ} (mx : ProbComp α)
    (P : Fin n → Fin n → α → Bool) (ε : ℝ≥0∞)
    (hPair : ∀ i j : Fin n, i < j →
      𝒟[mx >>= fun a => pure (P i j a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (decide (∃ i j : Fin n, i < j ∧ P i j a = true))] {true} ≤
      ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * ε := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hcard : S.card = n * (n - 1) / 2 := by
    have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n.choose 2 := by
      have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hp)]
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
          dsimp only at hp₁ hp₂ h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
          · exact absurd h2 (ne_of_gt hp₁)
          · subst h2; rfl
          · subst h2; exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
          · exact absurd h2 (ne_of_gt hp₁)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), by simp [hlt], rfl⟩
          · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.choose_two_right]
  have hpr : ∀ q : α → Prop, [DecidablePred q] →
      𝒟[mx >>= fun a => pure (decide (q a))] {true} = Pr{let a ← mx}[q a] := by
    intro q _
    rw [evalDist_bind_true_eq_wp, prEvent_eq_wp_indicator]
    congr 1; funext a; by_cases hq : q a <;> simp [hq]
  rw [hpr]
  have hEq : (fun a => ∃ i j : Fin n, i < j ∧ P i j a = true) =
      (fun a => ∃ p ∈ S, P p.1 p.2 a = true) := by
    funext a; apply propext
    constructor
    · rintro ⟨i, j, hij, hp⟩; exact ⟨(i, j), by simp [S, hij], hp⟩
    · rintro ⟨⟨i, j⟩, hmem, hp⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨i, j, hmem, hp⟩
  rw [hEq]
  refine (Computational.Proofs.GameHop.Fel.prEvent_exists_finset_le_sum mx S
    (fun a p => P p.1 p.2 a = true)).trans ?_
  calc ∑ p ∈ S, Pr{let a ← mx}[P p.1 p.2 a = true]
      ≤ ∑ _p ∈ S, ε := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 : Pr{let a ← mx}[P p.1 p.2 a = true] = 𝒟[mx >>= fun a => pure (P p.1 p.2 a)] {true} := by
          rw [evalDist_bind_true_eq_wp, prEvent_eq_wp_indicator]
          congr 1; funext a; cases P p.1 p.2 a <;> simp
        rw [h1]
        exact hPair p.1 p.2 hp
    _ = ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * ε := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Union bound over `Fin n` for a boolean predicate. -/
theorem pr_exists_fin_le {α : Type} {n : ℕ} (mx : ProbComp α)
    (P : Fin n → α → Bool) (ε : ℝ≥0∞)
    (hEach : ∀ i : Fin n, 𝒟[mx >>= fun a => pure (P i a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (decide (∃ i : Fin n, P i a = true))] {true} ≤
      (n : ℝ≥0∞) * ε := by
  have hpr : 𝒟[mx >>= fun a => pure (decide (∃ i : Fin n, P i a = true))] {true} =
      Pr{let a ← mx}[∃ i ∈ (Finset.univ : Finset (Fin n)), P i a = true] := by
    rw [evalDist_bind_true_eq_wp, prEvent_eq_wp_indicator]
    congr 1; funext a
    by_cases h : ∃ i : Fin n, P i a = true <;> simp [h]
  rw [hpr]
  refine (Computational.Proofs.GameHop.Fel.prEvent_exists_finset_le_sum mx Finset.univ
    (fun a i => P i a = true)).trans ?_
  calc ∑ i ∈ (Finset.univ : Finset (Fin n)), Pr{let a ← mx}[P i a = true]
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : Pr{let a ← mx}[P i a = true] = 𝒟[mx >>= fun a => pure (P i a)] {true} := by
          rw [evalDist_bind_true_eq_wp, prEvent_eq_wp_indicator]
          congr 1; funext a; cases P i a <;> simp
        rw [h1]
        exact hEach i
    _ = (n : ℝ≥0∞) * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## 6. Lifting `SlotM.SlotComp` across `simulateQ` -/

/-- If every single-step handler of `impl : QueryImpl spec (StateT σ (SlotM κ))` satisfies
`SlotComp samp`, then the full simulation `(simulateQ impl oa).run s` satisfies `SlotComp samp`. -/
theorem slotComp_simulateQ {ι : Type} {spec : OracleSpec.{0, 0} ι} {κ σ α : Type}
    (samp : ProbComp κ) (impl : QueryImpl spec (StateT σ (SlotM κ)))
    (hstep : ∀ t s, SlotComp samp ((impl t).run s))
    (oa : OracleComp spec α) (s : σ) :
    SlotComp samp ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simpa [simulateQ_pure, StateT.run_pure] using SlotComp.pure samp (a, s)
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    exact (hstep t s).bind fun z => ih z.1 z.2

/-- Eager-vs-lazy equivalence for a `StateT σ (SlotM κ)` simulation: pre-sampling `x ← samp`
into the slot equals starting with `none` and lazily filling on first `getSlot samp`. -/
theorem evalDist_slotComp_simulateQ_eager_eq_lazy {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α β : Type} [MeasurableSpace β]
    (samp : ProbComp κ) (impl : QueryImpl spec (StateT σ (SlotM κ)))
    (hstep : ∀ t s, SlotComp samp ((impl t).run s))
    (oa : OracleComp spec α) (s : σ) (g : α × σ → ProbComp β) :
    𝒟[samp >>= fun x => ((simulateQ impl oa).run s).run' (some x) >>= g] =
      𝒟[((simulateQ impl oa).run s).run' none >>= g] :=
  (slotComp_simulateQ samp impl hstep oa s).eager_eq_lazy_run' g

/-! ## 7. Universal 1-query `KemIndCca` reduction for honest ciphertext collisions -/

/-- Universal 1-query `KemIndCcaAdv` (`q_dec = 0`, `q_prim = 1`) bounding the probability that two
independent honest encapsulations under the same keypair produce the same ciphertext `ct₁ = ct₂`. -/
@[expose] def ctCollAdv : KemIndCcaAdv where
  run pk ctStar ssStar := do
    let coins₂ ← embedUnifTo (C := kemCcaSpec) sampleCoins32
    let res ← primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂)
    match res with
    | none => embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
    | some (ss₂, ct₂) =>
      if ct₂ == ctStar then
        pure (ss₂ == ssStar)
      else
        embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
  q_dec := 0
  q_prim := 1

theorem ctCollAdv_bounded : ctCollAdv.Bounded := by
  constructor
  · intro pk ct ss
    dsimp only [ctCollAdv]
    have h1 : ∀ coins₂,
        (do
          let res ← primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂)
          match res with
          | none => embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
          | some (ss₂, ct₂) =>
            if ct₂ == ct then pure (ss₂ == ss)
            else embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)).IsQueryBoundP
          (fun q => q.isRight = true) 0 := by
      intro coins₂
      refine (isQueryBoundP_bind (m := 0) (isQueryBoundP_primChalQ_right (.kemEncaps pk coins₂))
        fun res _ => ?_).mono (by omega)
      cases res with
      | none => exact isQueryBoundP_embedUnifTo_right ($ᵗ Bool)
      | some p =>
        dsimp only
        cases p.2 == ct
        · exact isQueryBoundP_embedUnifTo_right ($ᵗ Bool)
        · exact isQueryBoundP_pure _ _ _
    exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_embedUnifTo_right sampleCoins32)
      fun coins₂ _ => h1 coins₂).mono (by omega)
  · intro pk ct ss
    dsimp only [ctCollAdv]
    have h1 : ∀ coins₂,
        (do
          let res ← primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂)
          match res with
          | none => embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
          | some (ss₂, ct₂) =>
            if ct₂ == ct then pure (ss₂ == ss)
            else embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)).IsQueryBoundP
          (fun q => isPrimQuery q = true) 1 := by
      intro coins₂
      refine (isQueryBoundP_bind (m := 0) (isQueryBoundP_primChalQ_prim (.kemEncaps pk coins₂))
        fun res _ => ?_).mono (by omega)
      cases res with
      | none => exact isQueryBoundP_embedUnifTo_prim ($ᵗ Bool)
      | some p =>
        dsimp only
        cases p.2 == ct
        · exact isQueryBoundP_embedUnifTo_prim ($ᵗ Bool)
        · exact isQueryBoundP_pure _ _ _
    exact (isQueryBoundP_bind (m := 1) (isQueryBoundP_embedUnifTo_prim sampleCoins32)
      fun coins₂ _ => h1 coins₂).mono (by omega)

/-- Two independent honest KEM encapsulations under the same keypair produce identical ciphertexts
AND identical shared secrets with probability at most `KemIndCca P ctCollAdv + 1 / 2^256`
(with zero `δ` dependence: ciphertext collisions with mismatched shared secrets are accounted for
linearly per encapsulation slot via `KemDeltaCorrect`, rather than cubically per pair). -/
theorem pr_kemCt_goodColl_le (P : Primitives) :
    𝒟[do
        let (pk, _) ← sampleKemKeyGen P
        let r₁ ← sampleCoins32
        let r₂ ← sampleCoins32
        match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
        | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
        | _, _ => pure false] {true} ≤
      KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256 := by
  have hsim : ∀ (decImpl : QueryImpl kemCcaSpec ProbComp) (pk ctStar ssStar : Bytes),
      simulateQ (primBaseImpl P + decImpl) (ctCollAdv.run pk ctStar ssStar) =
      (do
        let coins₂ ← sampleCoins32
        match P.kemEncaps pk coins₂ with
        | none => $ᵗ Bool
        | some (ss₂, ct₂) =>
          if ct₂ == ctStar then pure (ss₂ == ssStar) else $ᵗ Bool) := by
    intro decImpl pk ctStar ssStar
    unfold ctCollAdv
    simp only [simulateQ_bind, simulateQ_embedUnifTo]
    refine bind_congr fun coins₂ => ?_
    have hq : simulateQ (primBaseImpl P + decImpl) (primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂)) =
        pure (P.kemEncaps pk coins₂) := by
      unfold primChalQ
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rfl
    rw [hq, pure_bind]
    cases P.kemEncaps pk coins₂ with
    | none => exact simulateQ_embedUnifTo P decImpl ($ᵗ Bool)
    | some p =>
      rcases p with ⟨ss₂, ct₂⟩
      dsimp only
      cases ct₂ == ctStar
      · exact simulateQ_embedUnifTo P decImpl ($ᵗ Bool)
      · simp
  let body (b : Bool) : ProbComp Bool := do
    let seed ← sampleRandom64
    let pk := (P.kemKeyGen seed).1
    let r₁ ← sampleCoins32
    let some (ss0, ct₁) := P.kemEncaps pk r₁ | $ᵗ Bool
    let ss1 ← sampleBytes32
    let ssStar := if b then ss0 else ss1
    let r₂ ← sampleCoins32
    match P.kemEncaps pk r₂ with
    | none => $ᵗ Bool
    | some (ss₂, ct₂) => if ct₂ == ct₁ then pure (ss₂ == ssStar) else $ᵗ Bool
  have hcca_eq : KemIndCca P ctCollAdv = 𝒟[body true].boolDist 𝒟[body false] := by
    unfold KemIndCca
    have hstep :
        𝒟[kemIndCcaExp P ctCollAdv] =
        𝒟[do
            let b ← ($ᵗ Bool : ProbComp Bool)
            let z ← if b then body true else body false
            pure (z == b)] := by
      unfold kemIndCcaExp
      refine evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b => ?_
      cases b <;> (
        simp only [↓reduceIte, Bool.false_eq_true]
        unfold body sampleKemKeyGen
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_congr sampleRandom64 _ _ fun seed => ?_
        refine evalDist_bind_congr sampleCoins32 _ _ fun r₁ => ?_
        cases hEnc : P.kemEncaps (P.kemKeyGen seed).1 r₁ with
        | none =>
          dsimp only
          exact (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq _).symm.evalDist_eq
        | some p =>
          rcases p with ⟨ss0, ct₁⟩
          dsimp only
          simp only [bind_assoc]
          refine evalDist_bind_congr sampleBytes32 _ _ fun ss1 => ?_
          rw [hsim]
          simp only [bind_assoc, ↓reduceIte, Bool.false_eq_true])
    rw [hstep]
    exact boolBias_bind_uniformBool_beq_eq_boolDist (body true) (body false)
  let sampleAll : ProbComp (Bytes × Bytes × Bytes) := do
    let seed ← sampleRandom64
    let r₁ ← sampleCoins32
    let r₂ ← sampleCoins32
    pure (seed, r₁, r₂)
  let goodCollPred (t : Bytes × Bytes × Bytes) : Bool :=
    let pk := (P.kemKeyGen t.1).1
    match P.kemEncaps pk t.2.1 with
    | none => false
    | some (ss₁, ct₁) =>
      match P.kemEncaps pk t.2.2 with
      | none => false
      | some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂
  have hcoll_comp :
      (do
        let (pk, _) ← sampleKemKeyGen P
        let r₁ ← sampleCoins32
        let r₂ ← sampleCoins32
        match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
        | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
        | _, _ => pure false) =
      (sampleAll >>= fun t => pure (goodCollPred t)) := by
    unfold sampleAll sampleKemKeyGen goodCollPred
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun seed => bind_congr fun r₁ => bind_congr fun r₂ => ?_
    cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;>
    · cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;> rfl
  refine le_trans (le_of_eq (congrArg (fun c : ProbComp Bool => 𝒟[c] {true}) hcoll_comp)) ?_
  rw [hcca_eq]
  let valTrue (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    let pk := (P.kemKeyGen t.1).1
    match P.kemEncaps pk t.2.1 with
    | none => 1 / 2
    | some (ss₁, ct₁) =>
      match P.kemEncaps pk t.2.2 with
      | none => 1 / 2
      | some (ss₂, ct₂) => if ct₂ == ct₁ then (if ss₂ == ss₁ then 1 else 0) else 1 / 2
  let valFalse (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    let pk := (P.kemKeyGen t.1).1
    match P.kemEncaps pk t.2.1 with
    | none => 1 / 2
    | some (_, ct₁) =>
      match P.kemEncaps pk t.2.2 with
      | none => 1 / 2
      | some (ss₂, ct₂) =>
        if ct₂ == ct₁ then 𝒟[do let ss1 ← sampleBytes32; pure (ss₂ == ss1)] {true} else 1 / 2
  have hbody_t : 𝒟[body true] {true} = wp sampleAll valTrue := by
    unfold body sampleAll valTrue
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure, ↓reduceIte]
    congr 1; funext seed; congr 1; funext r₁
    cases h1 : P.kemEncaps (P.kemKeyGen seed).1 r₁ with
    | none => simp
    | some p₁ =>
      rcases p₁ with ⟨ss₁, ct₁⟩
      rw [evalDist_bind_true_eq_wp, OracleComp.ProgramLogic.wp_const, evalDist_bind_true_eq_wp]
      congr 1; funext r₂
      cases h2 : P.kemEncaps (P.kemKeyGen seed).1 r₂ with
      | none => simp
      | some p₂ =>
        rcases p₂ with ⟨ss₂, ct₂⟩
        by_cases hct : ct₂ == ct₁
        · simp only [hct, ↓reduceIte]
          cases hss : (ss₂ == ss₁) <;> simp
        · simp [hct]
  have hbody_f : 𝒟[body false] {true} = wp sampleAll valFalse := by
    unfold body sampleAll valFalse
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext seed; congr 1; funext r₁
    cases h1 : P.kemEncaps (P.kemKeyGen seed).1 r₁ with
    | none => simp
    | some p₁ =>
      rcases p₁ with ⟨ss₁, ct₁⟩
      dsimp only
      have hswap := OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32
        (fun ss1 r₂ =>
          match P.kemEncaps (P.kemKeyGen seed).1 r₂ with
          | none => ($ᵗ Bool : ProbComp Bool)
          | some (ss₂, ct₂) => if ct₂ == ct₁ then pure (ss₂ == ss1) else $ᵗ Bool)
      have hswap_t := congrArg (fun μ => μ {true}) hswap
      rw [hswap_t, evalDist_bind_true_eq_wp]
      congr 1; funext r₂
      cases h2 : P.kemEncaps (P.kemKeyGen seed).1 r₂ with
      | none => simp
      | some p₂ =>
        rcases p₂ with ⟨ss₂, ct₂⟩
        by_cases hct : ct₂ == ct₁
        · simp only [hct, ↓reduceIte, evalDist_bind_true_eq_wp]
        · simp [hct]
  let goodCollInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    if goodCollPred t then 1 else 0
  have hcoll_wp : 𝒟[sampleAll >>= fun t => pure (goodCollPred t)] {true} =
      wp sampleAll goodCollInd := by
    rw [evalDist_bind_true_eq_wp]
    congr 1; funext t
    rw [evalDist_pure_true_eq_ite]
  have hpt : ∀ t, valFalse t + goodCollInd t ≤ valTrue t + 1 / (2 : ℝ≥0∞) ^ 256 := by
    intro ⟨seed, r₁, r₂⟩
    have haux : ∀ (o₁ o₂ : Option (Bytes × Bytes)),
        (match o₁ with
          | none => (1 / 2 : ℝ≥0∞)
          | some (_, ct₁) =>
            match o₂ with
            | none => 1 / 2
            | some (ss₂, ct₂) =>
              if ct₂ == ct₁ then 𝒟[do let ss1 ← sampleBytes32; pure (ss₂ == ss1)] {true} else 1 / 2) +
        (if (match o₁ with
            | none => false
            | some (ss₁, ct₁) =>
              match o₂ with
              | none => false
              | some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂) = true
         then 1 else 0) ≤
        (match o₁ with
          | none => (1 / 2 : ℝ≥0∞)
          | some (ss₁, ct₁) =>
            match o₂ with
            | none => 1 / 2
            | some (ss₂, ct₂) => if ct₂ == ct₁ then (if ss₂ == ss₁ then 1 else 0) else 1 / 2) +
        1 / (2 : ℝ≥0∞) ^ 256 := by
      intro o₁ o₂
      rcases o₁ with _ | ⟨ss₁, ct₁⟩
      · simp
      · rcases o₂ with _ | ⟨ss₂, ct₂⟩
        · simp
        · by_cases hct : ct₁ = ct₂
          · subst hct
            have hhit : 𝒟[do let ss1 ← sampleBytes32; pure (ss₂ == ss1)] {true} ≤
                1 / (2 : ℝ≥0∞) ^ 256 := by
              have hsymm :
                  (do let ss1 ← sampleBytes32; pure (ss₂ == ss1)) =
                  (do let ss1 ← sampleBytes32; pure (ss1 == ss₂)) :=
                bind_congr fun ss1 => by
                  by_cases h : ss₂ = ss1 <;> simp [h, eq_comm]
              rw [hsymm]
              exact pr_sampleBytes32_eq_le ss₂
            by_cases hss : ss₁ = ss₂
            · subst hss
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              rw [add_comm (1 : ℝ≥0∞)]
              gcongr
            · have h12 : (ss₁ == ss₂) = false := beq_false_of_ne hss
              have h21 : (ss₂ == ss₁) = false := beq_false_of_ne (Ne.symm hss)
              simp only [beq_self_eq_true, h12, h21, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, add_zero, zero_add]
              exact hhit
          · have h12 : (ct₁ == ct₂) = false := beq_false_of_ne hct
            have h21 : (ct₂ == ct₁) = false := beq_false_of_ne (Ne.symm hct)
            simp only [h12, h21, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact le_self_add
    exact haux (P.kemEncaps (P.kemKeyGen seed).1 r₁) (P.kemEncaps (P.kemKeyGen seed).1 r₂)
  have hm := wp_mono sampleAll hpt
  rw [wp_add, wp_add, OracleComp.ProgramLogic.wp_const, ← hbody_f, ← hbody_t] at hm
  have h_dist : 𝒟[body true] {true} ≤ 𝒟[body false] {true} + 𝒟[body true].boolDist 𝒟[body false] := by
    have h := ENNReal.absDiff_le_iff.mp (le_refl (𝒟[body true].boolDist 𝒟[body false]))
    exact h.1
  have h_final_add :
      𝒟[body false] {true} + wp sampleAll goodCollInd ≤
        𝒟[body false] {true} + (𝒟[body true].boolDist 𝒟[body false] + 1 / (2 : ℝ≥0∞) ^ 256) := by
    calc 𝒟[body false] {true} + wp sampleAll goodCollInd
        ≤ 𝒟[body true] {true} + 1 / (2 : ℝ≥0∞) ^ 256 := hm
      _ ≤ (𝒟[body false] {true} + 𝒟[body true].boolDist 𝒟[body false]) +
            1 / (2 : ℝ≥0∞) ^ 256 := by gcongr
      _ = 𝒟[body false] {true} +
            (𝒟[body true].boolDist 𝒟[body false] + 1 / (2 : ℝ≥0∞) ^ 256) := by ac_rfl
  rw [hcoll_wp]
  exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h_final_add

/-- Two independent honest KEM encapsulations under the same keypair collide with probability at
most `KemIndCca P ctCollAdv + 2 * δ + 1 / 2^256`. -/
theorem pr_kemCt_coll_le (P : Primitives) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) :
    𝒟[do
        let (pk, _) ← sampleKemKeyGen P
        let r₁ ← sampleCoins32
        let r₂ ← sampleCoins32
        match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
        | some (_, ct₁), some (_, ct₂) => pure (ct₁ == ct₂)
        | _, _ => pure false] {true} ≤
      KemIndCca P ctCollAdv + 2 * δ + 1 / (2 : ℝ≥0∞) ^ 256 := by
  let sampleAll : ProbComp (Bytes × Bytes × Bytes) := do
    let seed ← sampleRandom64
    let r₁ ← sampleCoins32
    let r₂ ← sampleCoins32
    pure (seed, r₁, r₂)
  let collInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    let pk := (P.kemKeyGen t.1).1
    if (match P.kemEncaps pk t.2.1, P.kemEncaps pk t.2.2 with
        | some (_, ct₁), some (_, ct₂) => ct₁ == ct₂
        | _, _ => false) then 1 else 0
  let goodCollInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    let pk := (P.kemKeyGen t.1).1
    if (match P.kemEncaps pk t.2.1, P.kemEncaps pk t.2.2 with
        | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂
        | _, _ => false) then 1 else 0
  let fail1 (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    if kemHonestExchangeFails P t.1 t.2.1 then 1 else 0
  let fail2 (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    if kemHonestExchangeFails P t.1 t.2.2 then 1 else 0
  have hcoll_wp :
      𝒟[do
          let (pk, _) ← sampleKemKeyGen P
          let r₁ ← sampleCoins32
          let r₂ ← sampleCoins32
          match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
          | some (_, ct₁), some (_, ct₂) => pure (ct₁ == ct₂)
          | _, _ => pure false] {true} = wp sampleAll collInd := by
    unfold sampleAll sampleKemKeyGen collInd
    simp only [bind_assoc, pure_bind, evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1; funext seed; congr 1; funext r₁; congr 1; funext r₂
    cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;>
    · cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;>
      · simp only [evalDist_pure_true_eq_ite]
  have hgood_wp :
      wp sampleAll goodCollInd =
      𝒟[do
          let (pk, _) ← sampleKemKeyGen P
          let r₁ ← sampleCoins32
          let r₂ ← sampleCoins32
          match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
          | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
          | _, _ => pure false] {true} := by
    unfold sampleAll sampleKemKeyGen goodCollInd
    simp only [bind_assoc, pure_bind, evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1; funext seed; congr 1; funext r₁; congr 1; funext r₂
    cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;>
    · cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;>
      · simp only [evalDist_pure_true_eq_ite]
  have hfail1_le : wp sampleAll fail1 ≤ δ := by
    refine le_trans ?_ hδ
    unfold sampleAll fail1
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    refine le_of_eq ?_
    congr 1; funext seed; congr 1; funext r₁
    have hconst : (wp sampleCoins32 fun _ =>
        if kemHonestExchangeFails P seed r₁ = true then (1 : ℝ≥0∞) else 0) =
        if kemHonestExchangeFails P seed r₁ = true then 1 else 0 := by simp
    rw [hconst, evalDist_pure_true_eq_ite]
  have hfail2_le : wp sampleAll fail2 ≤ δ := by
    refine le_trans ?_ hδ
    unfold sampleAll fail2
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    refine le_of_eq ?_
    congr 1; funext seed
    have h1 : wp sampleCoins32 (fun _ => wp sampleCoins32 fun x_1 =>
        if kemHonestExchangeFails P seed x_1 = true then (1 : ℝ≥0∞) else 0) =
        wp sampleCoins32 fun x_1 =>
        if kemHonestExchangeFails P seed x_1 = true then (1 : ℝ≥0∞) else 0 := by simp
    rw [h1]
    congr 1; funext r₂
    rw [evalDist_pure_true_eq_ite]
  have hpt : ∀ t, collInd t ≤ goodCollInd t + fail1 t + fail2 t := by
    intro ⟨seed, r₁, r₂⟩
    have haux : ∀ (o₁ o₂ : Option (Bytes × Bytes)),
        (if (match o₁, o₂ with
            | some (_, ct₁), some (_, ct₂) => ct₁ == ct₂
            | _, _ => false) = true then (1 : ℝ≥0∞) else 0) ≤
        (if (match o₁, o₂ with
            | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂
            | _, _ => false) = true then 1 else 0) +
        (if (match o₁ with
            | none => false
            | some (ss, ct) => decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss)) = true
         then 1 else 0) +
        (if (match o₂ with
            | none => false
            | some (ss, ct) => decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss)) = true
         then 1 else 0) := by
      intro o₁ o₂
      rcases o₁ with _ | ⟨ss₁, ct₁⟩
      · simp
      · rcases o₂ with _ | ⟨ss₂, ct₂⟩
        · simp
        · by_cases hct : ct₁ = ct₂
          · subst hct
            by_cases hss : ss₁ = ss₂
            · subst hss
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              exact le_add_of_le_left le_self_add
            · simp only [beq_self_eq_true, beq_false_of_ne hss, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, zero_add]
              by_cases hd1 : P.kemDecaps (P.kemKeyGen seed).2 ct₁ = some ss₁
              · have hd2 : P.kemDecaps (P.kemKeyGen seed).2 ct₁ ≠ some ss₂ := by
                  intro h; exact hss (Option.some.inj (hd1.symm.trans h))
                simp [hd2]
              · simp [hd1]
          · simp [beq_false_of_ne hct]
    exact haux (P.kemEncaps (P.kemKeyGen seed).1 r₁) (P.kemEncaps (P.kemKeyGen seed).1 r₂)
  refine le_trans (le_of_eq hcoll_wp) ?_
  calc wp sampleAll collInd
      ≤ wp sampleAll (fun t => goodCollInd t + fail1 t + fail2 t) := wp_mono sampleAll hpt
    _ = wp sampleAll goodCollInd + wp sampleAll fail1 + wp sampleAll fail2 := by
        rw [wp_add, wp_add]
    _ ≤ (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) + δ + δ := by
        refine add_le_add (add_le_add ?_ hfail1_le) hfail2_le
        exact (le_of_eq hgood_wp).trans (pr_kemCt_goodColl_le P)
    _ = KemIndCca P ctCollAdv + 2 * δ + 1 / (2 : ℝ≥0∞) ^ 256 := by ring

end Computational.Proofs.Hndl.Pqxdh.SamplingBase
