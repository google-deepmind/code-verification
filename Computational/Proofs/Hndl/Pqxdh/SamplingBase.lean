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

private theorem isQueryBoundP_single {ι : Type} {C : OracleSpec.{0, 0} ι}
    (q : (PrimBaseSpec + C).Domain) (P : (PrimBaseSpec + C).Domain → Prop) [DecidablePred P]
    {n : ℕ} (h : ¬ P q ∨ 0 < n) :
    (liftM (OracleSpec.query (spec := PrimBaseSpec + C) q) :
      OracleComp (PrimBaseSpec + C) _).IsQueryBoundP P n := by
  change OracleComp.IsQueryBoundP
    ((liftM (OracleSpec.query (spec := PrimBaseSpec + C) q) : OracleComp (PrimBaseSpec + C) _) >>= pure) P n
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨h, fun _ => by simp⟩

theorem isQueryBoundP_primChalQ_right {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    (primChalQ (C := C) q).IsQueryBoundP (fun x => x.isRight = true) 0 :=
  isQueryBoundP_single _ _ (Or.inl (by simp))

theorem isQueryBoundP_primChalQ_prim {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    (primChalQ (C := C) q).IsQueryBoundP (fun x => isPrimQuery x = true) 1 :=
  isQueryBoundP_single _ _ (Or.inr (by omega))

theorem isQueryBoundP_chalQ_right {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    (chalQ (C := C) q).IsQueryBoundP (fun x => x.isRight = true) 1 :=
  isQueryBoundP_single _ _ (Or.inr (by omega))

theorem isQueryBoundP_chalQ_prim {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    (chalQ (C := C) q).IsQueryBoundP (fun x => isPrimQuery x = true) 0 :=
  isQueryBoundP_single _ _ (Or.inl (by simp [isPrimQuery]))

/-! ## 2. Basic `sampleBytes32` length and collision bounds -/

@[simp] theorem length_word256ToBytes (w : BitVec 256) :
    (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

theorem length_of_mem_support_sampleBytes32 {b : Bytes} (hb : b ∈ support sampleBytes32) :
    b.length = 32 := by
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
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · have hget : (word256ToBytes w₁)[i / 8]'(by simp; omega) = (word256ToBytes w₂)[i / 8]'(by simp; omega) := by
      simp [h]
    simp only [word256ToBytes, List.getElem_ofFn] at hget
    have hbe : (w₁.toNat >>> (8 * (i / 8))) % 256 = (w₂.toNat >>> (8 * (i / 8))) % 256 := by
      simpa [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd] using congrArg UInt8.toNat hget
    have htb : ∀ n : ℕ, ((n >>> (8 * (i / 8))) % 256).testBit (i % 8) = n.testBit i := fun n => by
      change ((n >>> (8 * (i / 8))) % 2 ^ 8).testBit (i % 8) = n.testBit i
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by omega)), Bool.true_and,
        Nat.testBit_shiftRight, show 8 * (i / 8) + i % 8 = i by omega]
    rw [← htb w₁.toNat, ← htb w₂.toNat, hbe]
  · have hpow : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le w₁.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le w₂.isLt hpow)]

theorem pr_sampleBytes32_eq_le (target : Bytes) :
    𝒟[do let b ← sampleBytes32; pure (b == target)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  unfold sampleBytes32
  rw [bind_map_left, evalDist_bool_true_eq_wp]
  simp only [wp_bind, wp_pure]
  have h1 : wp ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      (fun w => if (word256ToBytes w == target) = true then (1 : ℝ≥0∞) else 0) =
      Pr{let w ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[word256ToBytes w = target] := by
    rw [prEvent_eq_wp_indicator]
    congr 1
    funext w
    simp
  rw [h1]
  by_cases hex : ∃ w₀ : BitVec 256, word256ToBytes w₀ = target
  · obtain ⟨w₀, rfl⟩ := hex
    have hpred : (fun w : BitVec 256 => word256ToBytes w = word256ToBytes w₀) = (· = w₀) :=
      funext fun w => propext ⟨fun h => word256ToBytes_inj h, (· ▸ rfl)⟩
    rw [hpred, prEvent_eq_evalDist_of_discrete, show {w : BitVec 256 | w = w₀} = {w₀} by ext; simp]
    simp only [one_div]; simp; set_option exponentiation.threshold 512 in norm_num
  · push Not at hex; rw [prEvent_eq_wp_indicator]; simp [hex]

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
  simpa only [Bool.beq_comm] using boolBias_bind_uniformBool_eq_boolDist real rand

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
    cases p1 a <;> cases p2 a <;> simp
    exact (MeasureTheory.measure_le_one 𝒟[cont a] {true}).trans_eq (by rw [← one_div, ENNReal.add_halves])
  have h2 : 𝒟[E₂] {true} ≤ 𝒟[E₁] {true} + (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} := by
    simp only [E₁, E₂, Ebad, evalDist_bind_true_eq_wp, ← wp_mul_const, ← wp_add]
    exact wp_mono mx fun a => by cases p1 a <;> cases p2 a <;> simp
  have hmul : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true}) = 𝒟[Ebad] {true} := by
    rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc 𝒟[E₁].boolBias
      ≤ 𝒟[E₂].boolBias + 2 * 𝒟[E₁].boolDist 𝒟[E₂] := boolBias_le_add_two_mul_boolDist 𝒟[E₁] 𝒟[E₂]
    _ ≤ 𝒟[E₂].boolBias + 2 * ((1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true}) := by
        gcongr
        exact ENNReal.absDiff_le_iff.mpr ⟨h1, h2⟩
    _ = 𝒟[E₂].boolBias + 𝒟[Ebad] {true} := by rw [hmul]

/-! ## 4. Uniform-index hybrid telescoping -/

/-- Uniformly samples an index in `Fin M` (assuming `NeZero M`). -/
@[expose] def sampleFin (M : ℕ) [NeZero M] : ProbComp (Fin M) :=
  $ᵗ Fin M

theorem evalDist_sampleFin_bind_true {M : ℕ} [NeZero M] (f : Fin M → ProbComp Bool) :
    𝒟[sampleFin M >>= f] {true} = (∑ k : Fin M, 𝒟[f k] {true}) / (M : ℝ≥0∞) := by
  unfold sampleFin
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  have hpt : ∀ k : Fin M, 𝒟[($ᵗ Fin M : ProbComp (Fin M))] {k} = (M : ℝ≥0∞)⁻¹ := fun _ => by
    simp [Fintype.card_fin]
  simp_rw [hpt]; rw [← Finset.sum_mul, div_eq_mul_inv]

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
  by_cases hδTop : δ = ⊤
  · subst hδTop
    simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h_real_step : ∀ k : Fin M,
      |(𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal| ≤ δ.toReal := fun k => by
    simpa [Measure.toReal_boolDist] using ENNReal.toReal_mono hδTop (hTrue k)
  have h_avg : ∀ R : Fin M → ProbComp Bool,
      (𝒟[sampleFin M >>= R] {true}).toReal = (∑ k : Fin M, (𝒟[R k] {true}).toReal) / (M : ℝ) :=
    fun R => by rw [evalDist_sampleFin_bind_true, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
  have hsplit : (𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal =
      (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)) +
      (M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal -
                 (𝒟[sampleFin M >>= R_false] {true}).toReal) := by
    rw [sum_range_sub_telescope (fun i => (𝒟[H i] {true}).toReal) M,
      ← Fin.sum_univ_eq_sum_range, h_avg R_true, h_avg R_false, ← sub_div,
      mul_div_cancel₀ _ (ne_of_gt hMreal), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hFalse k]; ring
  have hsum_abs : |∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)| ≤
      (M : ℝ) * δ.toReal :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ => h_real_step k).trans_eq (by simp)
  have htri := abs_add_le (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal))
    ((M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal - (𝒟[sampleFin M >>= R_false] {true}).toReal))
  rw [abs_mul, abs_of_pos hMreal] at htri
  have hrhs_neTop : (M : ℝ≥0∞) * (𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] + δ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
      (ENNReal.add_ne_top.mpr ⟨Measure.boolDist_ne_top _ _, hδTop⟩)
  rw [← ENNReal.toReal_le_toReal (Measure.boolDist_ne_top _ _) hrhs_neTop,
    Measure.toReal_boolDist, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add (Measure.boolDist_ne_top _ _) hδTop, Measure.toReal_boolDist, hsplit]
  linarith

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
    · intro j
      simpa using ih g hg j

/-- Marginal distribution of coordinate `i : Fin n` of `sampleFinVec n samp` is `samp`. -/
theorem evalDist_sampleFinVec_eval {α : Type} {n : ℕ} (samp : ProbComp α) (i : Fin n) :
    ((fun f : Fin n → α => f i) <$> sampleFinVec n samp) =ᵈ samp := by
  let : MeasurableSpace α := ⊤
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sampleFinVec, map_bind, map_pure, Fin.cons_zero]
      apply EvalDistEq.of_evalDist_eq
      rw [evalDist_bind_congr samp _ _ fun x => OracleComp.evalDist_bind_const (sampleFinVec n samp) (pure x)]
      simp
    · simp only [sampleFinVec, map_bind, map_pure, Fin.cons_succ]
      apply EvalDistEq.of_evalDist_eq
      rw [OracleComp.evalDist_bind_const samp]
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
    refine Fin.cases (fun hj => ?_) (fun i' hj => ?_) i
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hj)
      simp only [sampleFinVec, map_bind, map_pure, Fin.cons_zero, Fin.cons_succ]
      exact EvalDistEq.of_evalDist_eq <| evalDist_bind_congr samp _ _ fun a => by
        simpa only [bind_map_left, Function.comp_def] using
          ((evalDist_sampleFinVec_eval samp j').bind_left (fun b => pure (a, b))).evalDist_eq
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hj)
      simp only [sampleFinVec, map_bind, map_pure, Fin.cons_succ]
      apply EvalDistEq.of_evalDist_eq
      rw [OracleComp.evalDist_bind_const samp]
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih (Fin.succ_lt_succ_iff.mp hj)).evalDist_eq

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
    refine Fin.cases ?_ (fun j₀ => ?_) i₀
    · apply EvalDistEq.of_evalDist_eq
      simp only [sampleFinVec, bind_assoc, pure_bind]
      refine evalDist_bind_congr samp _ _ fun x => ?_
      have hupd : ∀ (x₁ : α) (f : Fin n → α),
          Function.update (@Fin.cons n (fun _ => α) x₁ f) (0 : Fin (n + 1)) x =
            @Fin.cons n (fun _ => α) x f := fun x₁ f =>
        funext fun k => Fin.cases (by simp) (fun j => by simp [Function.update, Fin.succ_ne_zero]) k
      simp_rw [hupd]; rw [OracleComp.evalDist_bind_const samp]
    · apply EvalDistEq.of_evalDist_eq
      simp only [sampleFinVec, bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_bind_swap samp samp]
      refine evalDist_bind_congr samp _ _ fun head => ?_
      have hleft :
          𝒟[sampleFinVec n samp >>= fun f => pure (@Fin.cons n (fun _ => α) head f)] =
          𝒟[(do let x ← samp; let f ← sampleFinVec n samp;
                pure (@Function.update (Fin n) (fun _ => α) _ f j₀ x)) >>=
            fun f => pure (@Fin.cons n (fun _ => α) head f)] := by
        rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, (ih j₀).evalDist_eq]
      rw [hleft]
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_congr samp _ _ fun x => evalDist_bind_congr (sampleFinVec n samp) _ _ fun f => ?_
      congr 2
      funext k
      refine Fin.cases (by simp [Function.update, Ne.symm (Fin.succ_ne_zero j₀)]) (fun j => ?_) k
      by_cases hjj : j = j₀ <;> simp [Function.update, hjj, Fin.succ_inj]

private theorem evalDist_pure_decide_eq_prEvent {α : Type} (mx : ProbComp α) (q : α → Prop)
    [DecidablePred q] :
    𝒟[mx >>= fun a => pure (decide (q a))] {true} = Pr{let a ← mx}[q a] := by
  rw [evalDist_bind_true_eq_wp, prEvent_eq_wp_indicator]
  congr 1
  funext a
  by_cases hq : q a <;> simp [hq]

/-- Union bound over unordered pairs `i < j` in `Fin n` for a boolean predicate. -/
theorem pr_exists_pair_lt_fin_le {α : Type} {n : ℕ} (mx : ProbComp α)
    (P : Fin n → Fin n → α → Bool) (ε : ℝ≥0∞)
    (hPair : ∀ i j : Fin n, i < j →
      𝒟[mx >>= fun a => pure (P i j a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (decide (∃ i j : Fin n, i < j ∧ P i j a = true))] {true} ≤
      ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * ε := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hcard : S.card = n * (n - 1) / 2 := by
    have hbij : S.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n)))
        (fun p hp => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                        simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hp)])
        (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have h2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl (ne_of_lt hp₁)
          · rfl
          · exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
          · exact absurd rfl (ne_of_lt hp₁))
        (fun s hs => by
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), by simp [S, hlt], rfl⟩
          · exact ⟨(b, a), by simp [S, hgt], Finset.pair_comm b a⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  rw [evalDist_pure_decide_eq_prEvent]
  have hEq : (fun a => ∃ i j : Fin n, i < j ∧ P i j a = true) = (fun a => ∃ p ∈ S, P p.1 p.2 a = true) :=
    funext fun a => propext ⟨fun ⟨i, j, hij, hp⟩ => ⟨(i, j), by simp [S, hij], hp⟩,
      fun ⟨⟨i, j⟩, hm, hp⟩ => ⟨i, j, (Finset.mem_filter.mp hm).2, hp⟩⟩
  rw [hEq]
  refine (Computational.Proofs.GameHop.Fel.prEvent_exists_finset_le_sum mx S
    (fun a p => P p.1 p.2 a = true)).trans <| (Finset.sum_le_sum fun p hp => ?_).trans_eq
    (by rw [Finset.sum_const, hcard, nsmul_eq_mul])
  rw [← evalDist_pure_decide_eq_prEvent]
  simpa using hPair p.1 p.2 (Finset.mem_filter.mp hp).2

/-- Union bound over `Fin n` for a boolean predicate. -/
theorem pr_exists_fin_le {α : Type} {n : ℕ} (mx : ProbComp α)
    (P : Fin n → α → Bool) (ε : ℝ≥0∞)
    (hEach : ∀ i : Fin n, 𝒟[mx >>= fun a => pure (P i a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (decide (∃ i : Fin n, P i a = true))] {true} ≤
      (n : ℝ≥0∞) * ε := by
  rw [evalDist_pure_decide_eq_prEvent]
  have hEq : (fun a => ∃ i : Fin n, P i a = true) = (fun a => ∃ i ∈ (Finset.univ : Finset (Fin n)), P i a = true) :=
    funext fun _ => propext (by simp)
  rw [hEq]
  refine (Computational.Proofs.GameHop.Fel.prEvent_exists_finset_le_sum mx Finset.univ
    (fun a i => P i a = true)).trans <| (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← evalDist_pure_decide_eq_prEvent]
  simpa using hEach i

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
  have hAux : ∀ (P : (PrimBaseSpec + kemCcaSpec).Domain → Prop) [DecidablePred P] (n : ℕ)
      (hU : ∀ {α : Type} (mx : ProbComp α), (embedUnifTo (C := kemCcaSpec) mx).IsQueryBoundP P 0)
      (hP : ∀ q, (primChalQ (C := kemCcaSpec) q).IsQueryBoundP P n) (pk ct ss : Bytes),
      (ctCollAdv.run pk ct ss).IsQueryBoundP P n := fun P _ n hU hP pk ct ss =>
    (isQueryBoundP_bind (m := n) (hU sampleCoins32) fun coins₂ _ =>
      (isQueryBoundP_bind (m := 0) (hP (.kemEncaps pk coins₂)) fun res _ => by
        cases res with
        | none => exact hU ($ᵗ Bool)
        | some p => dsimp only; cases p.2 == ct <;> [exact hU ($ᵗ Bool); exact isQueryBoundP_pure _ _ _]).mono
        (by omega)).mono (by omega)
  exact ⟨fun pk ct ss => hAux _ 0 isQueryBoundP_embedUnifTo_right isQueryBoundP_primChalQ_right pk ct ss,
    fun pk ct ss => hAux _ 1 isQueryBoundP_embedUnifTo_prim isQueryBoundP_primChalQ_prim pk ct ss⟩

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
      (do let coins₂ ← sampleCoins32
          match P.kemEncaps pk coins₂ with
          | none => $ᵗ Bool
          | some (ss₂, ct₂) => if ct₂ == ctStar then pure (ss₂ == ssStar) else $ᵗ Bool) := by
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
      dsimp only
      cases p.2 == ctStar <;> [exact simulateQ_embedUnifTo P decImpl ($ᵗ Bool); simp]
  let body (b : Bool) : ProbComp Bool := do
    let seed ← sampleRandom64; let pk := (P.kemKeyGen seed).1; let r₁ ← sampleCoins32
    let some (ss0, ct₁) := P.kemEncaps pk r₁ | $ᵗ Bool
    let ss1 ← sampleBytes32; let r₂ ← sampleCoins32
    match P.kemEncaps pk r₂ with
    | none => $ᵗ Bool
    | some (ss₂, ct₂) => if ct₂ == ct₁ then pure (ss₂ == if b then ss0 else ss1) else $ᵗ Bool
  have hcca_eq : KemIndCca P ctCollAdv = 𝒟[body true].boolDist 𝒟[body false] := by
    unfold KemIndCca
    rw [show 𝒟[kemIndCcaExp P ctCollAdv] =
        𝒟[do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let z ← if b then body true else body false
          pure (z == b)] by
      unfold kemIndCcaExp
      refine evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b => ?_
      cases b <;> (
        simp only [↓reduceIte, Bool.false_eq_true]; unfold body sampleKemKeyGen
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_congr sampleRandom64 _ _ fun seed =>
          evalDist_bind_congr sampleCoins32 _ _ fun r₁ => ?_
        cases P.kemEncaps (P.kemKeyGen seed).1 r₁ with
        | none => exact (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq _).symm.evalDist_eq
        | some p =>
          simp only [bind_assoc]; refine evalDist_bind_congr sampleBytes32 _ _ fun _ => ?_
          rw [hsim]; simp only [bind_assoc, ↓reduceIte, Bool.false_eq_true])]
    exact boolBias_bind_uniformBool_beq_eq_boolDist (body true) (body false)
  let sampleAll : ProbComp (Bytes × Bytes × Bytes) := do
    let seed ← sampleRandom64; let r₁ ← sampleCoins32; let r₂ ← sampleCoins32; pure (seed, r₁, r₂)
  let valTrue (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    match P.kemEncaps (P.kemKeyGen t.1).1 t.2.1, P.kemEncaps (P.kemKeyGen t.1).1 t.2.2 with
    | some (ss₁, ct₁), some (ss₂, ct₂) => if ct₂ == ct₁ then (if ss₂ == ss₁ then 1 else 0) else 1 / 2
    | _, _ => 1 / 2
  let valFalse (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    match P.kemEncaps (P.kemKeyGen t.1).1 t.2.1, P.kemEncaps (P.kemKeyGen t.1).1 t.2.2 with
    | some (_, ct₁), some (ss₂, ct₂) =>
      if ct₂ == ct₁ then 𝒟[do let ss1 ← sampleBytes32; pure (ss₂ == ss1)] {true} else 1 / 2
    | _, _ => 1 / 2
  let goodCollInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    match P.kemEncaps (P.kemKeyGen t.1).1 t.2.1, P.kemEncaps (P.kemKeyGen t.1).1 t.2.2 with
    | some (ss₁, ct₁), some (ss₂, ct₂) => if (ct₁ == ct₂ && ss₁ == ss₂) then 1 else 0
    | _, _ => 0
  have hbody_t : 𝒟[body true] {true} = wp sampleAll valTrue := by
    unfold body sampleAll valTrue
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure, ↓reduceIte]
    congr 1
    funext seed
    congr 1
    funext r₁
    cases h1 : P.kemEncaps (P.kemKeyGen seed).1 r₁ with
    | none => simp
    | some p₁ =>
      rw [evalDist_bind_true_eq_wp, OracleComp.ProgramLogic.wp_const, evalDist_bind_true_eq_wp]
      congr 1
      funext r₂
      cases P.kemEncaps (P.kemKeyGen seed).1 r₂ with
      | none => simp
      | some p₂ => by_cases hct : p₂.2 == p₁.2 <;> simp [hct, Pi.single_apply]
  have hbody_f : 𝒟[body false] {true} = wp sampleAll valFalse := by
    unfold body sampleAll valFalse
    simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext seed
    congr 1
    funext r₁
    cases h1 : P.kemEncaps (P.kemKeyGen seed).1 r₁ with
    | none => simp
    | some p₁ =>
      dsimp only
      rw [congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32 _),
        evalDist_bind_true_eq_wp]
      congr 1
      funext r₂
      cases P.kemEncaps (P.kemKeyGen seed).1 r₂ with
      | none => simp
      | some p₂ => by_cases hct : p₂.2 == p₁.2 <;> [simp only [hct, ↓reduceIte, evalDist_bind_true_eq_wp]; simp [hct]]
  have hm : 𝒟[body false] {true} + wp sampleAll goodCollInd ≤
      𝒟[body true] {true} + 1 / (2 : ℝ≥0∞) ^ 256 := by
    rw [hbody_f, hbody_t, ← wp_add, ← OracleComp.ProgramLogic.wp_const sampleAll (1 / (2 : ℝ≥0∞) ^ 256), ← wp_add]
    refine wp_mono sampleAll fun ⟨seed, r₁, r₂⟩ => ?_
    dsimp only [valFalse, goodCollInd, valTrue]
    rcases P.kemEncaps (P.kemKeyGen seed).1 r₁ with _ | ⟨ss₁, ct₁⟩ <;> [simp; skip]
    rcases P.kemEncaps (P.kemKeyGen seed).1 r₂ with _ | ⟨ss₂, ct₂⟩ <;> [simp; skip]
    by_cases hct : ct₁ = ct₂
    · subst hct
      have hhit : 𝒟[do let ss1 ← sampleBytes32; pure (ss₂ == ss1)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
        simpa only [Bool.beq_comm] using pr_sampleBytes32_eq_le ss₂
      by_cases hss : ss₁ = ss₂
      · subst hss
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [add_comm (1 : ℝ≥0∞)]
        gcongr
      · simp only [beq_self_eq_true, beq_false_of_ne hss, beq_false_of_ne (Ne.symm hss),
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]; exact hhit
    · simp only [beq_false_of_ne hct, beq_false_of_ne (Ne.symm hct), Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, add_zero]; exact le_self_add
  refine (le_of_eq (b := wp sampleAll goodCollInd) <| by
    unfold sampleAll sampleKemKeyGen goodCollInd
    simp only [bind_assoc, pure_bind, evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1
    funext seed
    congr 1
    funext r₁
    congr 1
    funext r₂
    cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;> cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;>
      simp [Pi.single_apply]).trans ?_
  rw [hcca_eq]
  refine (ENNReal.add_le_add_iff_left (measure_ne_top 𝒟[body false] {true})).mp ?_
  have hdist := (ENNReal.absDiff_le_iff.mp (le_refl (𝒟[body true].boolDist 𝒟[body false]))).1
  calc 𝒟[body false] {true} + wp sampleAll goodCollInd
      ≤ 𝒟[body true] {true} + 1 / (2 : ℝ≥0∞) ^ 256 := hm
    _ ≤ (𝒟[body false] {true} + 𝒟[body true].boolDist 𝒟[body false]) + 1 / (2 : ℝ≥0∞) ^ 256 := by gcongr
    _ = 𝒟[body false] {true} + (𝒟[body true].boolDist 𝒟[body false] + 1 / (2 : ℝ≥0∞) ^ 256) := by ac_rfl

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
    let seed ← sampleRandom64; let r₁ ← sampleCoins32; let r₂ ← sampleCoins32; pure (seed, r₁, r₂)
  let collInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    match P.kemEncaps (P.kemKeyGen t.1).1 t.2.1, P.kemEncaps (P.kemKeyGen t.1).1 t.2.2 with
    | some (_, ct₁), some (_, ct₂) => if ct₁ == ct₂ then 1 else 0 | _, _ => 0
  let goodCollInd (t : Bytes × Bytes × Bytes) : ℝ≥0∞ :=
    match P.kemEncaps (P.kemKeyGen t.1).1 t.2.1, P.kemEncaps (P.kemKeyGen t.1).1 t.2.2 with
    | some (ss₁, ct₁), some (ss₂, ct₂) => if ct₁ == ct₂ && ss₁ == ss₂ then 1 else 0 | _, _ => 0
  let fail1 (t : Bytes × Bytes × Bytes) : ℝ≥0∞ := if kemHonestExchangeFails P t.1 t.2.1 then 1 else 0
  let fail2 (t : Bytes × Bytes × Bytes) : ℝ≥0∞ := if kemHonestExchangeFails P t.1 t.2.2 then 1 else 0
  have hgood_le : wp sampleAll goodCollInd ≤ KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256 :=
    le_trans (le_of_eq <| by
      unfold sampleAll sampleKemKeyGen goodCollInd
      simp only [bind_assoc, pure_bind, evalDist_bind_true_eq_wp, wp_bind, wp_pure]
      congr 1
      funext seed
      congr 1
      funext r₁
      congr 1
      funext r₂
      cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;> cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;>
        simp [Pi.single_apply]) (pr_kemCt_goodColl_le P)
  have hfail1_le : wp sampleAll fail1 ≤ δ := le_trans (le_of_eq <| by
    unfold sampleAll fail1; simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1
    funext seed
    congr 1
    funext r₁
    rw [show (wp sampleCoins32 fun _ => if kemHonestExchangeFails P seed r₁ = true then (1 : ℝ≥0∞) else 0) =
      if kemHonestExchangeFails P seed r₁ = true then 1 else 0 by simp, evalDist_pure_true_eq_ite]) hδ
  have hfail2_le : wp sampleAll fail2 ≤ δ := le_trans (le_of_eq <| by
    unfold sampleAll fail2; simp only [evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1
    funext seed
    rw [show (wp sampleCoins32 fun _ => wp sampleCoins32 fun x =>
        if kemHonestExchangeFails P seed x = true then (1 : ℝ≥0∞) else 0) =
      wp sampleCoins32 fun x => if kemHonestExchangeFails P seed x = true then 1 else 0 by simp]
    congr 1; funext r₂; rw [evalDist_pure_true_eq_ite]) hδ
  refine (le_of_eq (b := wp sampleAll collInd) <| by
    unfold sampleAll sampleKemKeyGen collInd
    simp only [bind_assoc, pure_bind, evalDist_bind_true_eq_wp, wp_bind, wp_pure]
    congr 1
    funext seed
    congr 1
    funext r₁
    congr 1
    funext r₂
    cases P.kemEncaps (P.kemKeyGen seed).1 r₁ <;> cases P.kemEncaps (P.kemKeyGen seed).1 r₂ <;>
      simp [Pi.single_apply]).trans ?_
  calc wp sampleAll collInd
      ≤ wp sampleAll (fun t => goodCollInd t + fail1 t + fail2 t) := wp_mono sampleAll fun ⟨seed, r₁, r₂⟩ => by
        dsimp only [collInd, goodCollInd, fail1, fail2, kemHonestExchangeFails]
        have haux : ∀ (o₁ o₂ : Option (Bytes × Bytes)),
            (match o₁, o₂ with | some (_, ct₁), some (_, ct₂) => if ct₁ == ct₂ then (1 : ℝ≥0∞) else 0 | _, _ => 0) ≤
            (match o₁, o₂ with
               | some (ss₁, ct₁), some (ss₂, ct₂) => if ct₁ == ct₂ && ss₁ == ss₂ then (1 : ℝ≥0∞) else 0 | _, _ => 0) +
            (if (match o₁ with | none => false
                               | some (ss, ct) =>
                                 decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss)) =
                                   true then (1 : ℝ≥0∞) else 0) +
            (if (match o₂ with | none => false
                               | some (ss, ct) =>
                                 decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss)) =
                                   true then (1 : ℝ≥0∞) else 0) := by
          intro o₁ o₂
          rcases o₁ with _ | ⟨ss₁, ct₁⟩; · simp
          rcases o₂ with _ | ⟨ss₂, ct₂⟩; · simp
          by_cases hct : ct₁ = ct₂
          · subst hct
            by_cases hss : ss₁ = ss₂
            · subst hss
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              exact le_add_of_le_left le_self_add
            · simp only [beq_self_eq_true, beq_false_of_ne hss, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, zero_add]
              by_cases hd1 : P.kemDecaps (P.kemKeyGen seed).2 ct₁ = some ss₁
              · have hd2 : P.kemDecaps (P.kemKeyGen seed).2 ct₁ ≠ some ss₂ :=
                  fun h => hss (Option.some.inj (hd1.symm.trans h))
                simp [hd2]
              · simp [hd1]
          · simp [beq_false_of_ne hct]
        exact haux (P.kemEncaps (P.kemKeyGen seed).1 r₁) (P.kemEncaps (P.kemKeyGen seed).1 r₂)
    _ = wp sampleAll goodCollInd + wp sampleAll fail1 + wp sampleAll fail2 := by rw [wp_add, wp_add]
    _ ≤ (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) + δ + δ :=
        add_le_add (add_le_add hgood_le hfail1_le) hfail2_le
    _ = KemIndCca P ctCollAdv + 2 * δ + 1 / (2 : ℝ≥0∞) ^ 256 := by ring

end Computational.Proofs.Hndl.Pqxdh.SamplingBase
