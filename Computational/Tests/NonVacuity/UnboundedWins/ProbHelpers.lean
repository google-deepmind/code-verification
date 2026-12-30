/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.KemCorrect
public import VCVio.CryptoFoundations.SecExp.Measure
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3F

/-!
# Shared Probability, Simulation, and Unbounded KEM-Inversion Helpers

**Checked by Lean.** Shared helper lemmas used across the unbounded-adversary non-vacuity attacks
in `Computational/Tests/NonVacuity/UnboundedWins/`:
- Support-wise `evalDist` bounds, hidden-bit `boolBias` / `boolDist` arithmetic, and `simulateQ`
  stepping lemmas for 1-layer `StateT` handlers.
- Pointwise optimal KEM secret-key inversion (`bestKemSk`): given any `P : SignalPqxdh.Primitives`
  with `KemDeltaCorrect P δ`, choosing a key-generation seed preimage of `pk` minimizing
  encapsulation-decapsulation failure probability guarantees failure probability at most `δ` over
  uniform `(seed, r)`, without requiring perfect KEM correctness or public-key injectivity.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers

open scoped ENNReal BigOperators
open OracleComp OracleSpec MeasureTheory SignalPqxdh

/-! ## Support and `evalDist` helpers -/

/-- A uniform bound on the mass a continuation puts on `b`, over the support of the first
computation, bounds the mass of the bind. -/
theorem evalDist_bind_le_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (b : Bool) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, 𝒟[f a] {b} ≤ ε) :
    𝒟[mx >>= f] {b} ≤ ε := by
  have hp : ∀ (oa : ProbComp Bool), 𝒟[oa] {b} = Pr{let y ← oa}[y = b] := by
    intro oa
    simp only [prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton]
  rw [hp]
  exact prEvent_bind_le_of_forall_le_of_support mx f (· = b) fun a ha => (hp (f a)) ▸ h a ha

/-- Pointwise dominance of continuations over the support of `mx` implies dominance of the binds. -/
theorem evalDist_bind_le_bind_of_support {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (b : Bool) (h : ∀ a ∈ support mx, 𝒟[f a] {b} ≤ 𝒟[g a] {b}) :
    𝒟[mx >>= f] {b} ≤ 𝒟[mx >>= g] {b} :=
  Computational.Proofs.GameHop.Advantage.evalDist_bind_mono_prob_of_support mx f g
    (MeasurableSet.singleton b) h

/-- Pointwise dominance between `b₁`-mass of `f` and `b₂`-mass of `g` over the support of `mx`. -/
theorem evalDist_bind_le_bind_of_support₂ {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (b₁ b₂ : Bool) (h : ∀ a ∈ support mx, 𝒟[f a] {b₁} ≤ 𝒟[g a] {b₂}) :
    𝒟[mx >>= f] {b₁} ≤ 𝒟[mx >>= g] {b₂} := by
  by_cases hbb : b₁ = b₂
  · subst hbb; exact evalDist_bind_le_bind_of_support mx f g b₁ h
  · have hflip : ∀ (oa : ProbComp Bool), 𝒟[oa >>= fun z => pure (!z)] {b₂} = 𝒟[oa] {b₁} := by
      intro oa
      rw [show (oa >>= fun z => pure (!z)) = (!·) <$> oa by simp [bind_pure_comp],
        evalDist_map_of_discrete,
        Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b₂)]
      congr 1; ext z; cases z <;> cases b₁ <;> cases b₂ <;> simp_all
    rw [← hflip (mx >>= f), bind_assoc]
    refine evalDist_bind_le_bind_of_support mx (fun a => f a >>= fun z => pure (!z)) g b₂ ?_
    intro a ha
    rw [hflip (f a)]
    exact h a ha

/-- A Boolean computation whose support is `{a}` has the distribution of `pure a`. -/
theorem evalDist_eq_pure_of_support (oa : ProbComp Bool) (a : Bool)
    (h : ∀ z ∈ support oa, z = a) : 𝒟[oa] = 𝒟[(pure a : ProbComp Bool)] := by
  rw [← bind_pure oa, OracleComp.evalDist_bind_congr_of_support oa pure (fun _ => pure a)]
  · exact OracleComp.evalDist_bind_const oa (pure a)
  · intro z hz; rw [h z hz]

/-- Comparing a fixed bit with a uniform bit gives a uniform bit. -/
theorem evalDist_uniformBool_beq (b : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun z => pure (b == z)] = 𝒟[($ᵗ Bool : ProbComp Bool)] := by
  cases b
  · simpa using ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))
  · simp

/-- `𝒟[oa] {true} + 𝒟[oa] {false} = 1` for every `oa : ProbComp Bool`. -/
theorem evalDist_true_add_false (oa : ProbComp Bool) :
    𝒟[oa] {true} + 𝒟[oa] {false} = 1 := by
  have huniv : ({true} ∪ {false} : Set Bool) = Set.univ := by
    ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  rw [← MeasureTheory.measure_union hdisj (MeasurableSet.singleton false), huniv,
    MeasureTheory.measure_univ]

/-- If `real` outputs `false` with probability at most `ε₁` and `rand` outputs `true` with
probability at most `ε₂`, then `1 - (ε₁ + ε₂) ≤ 𝒟[real].boolDist 𝒟[rand]`. -/
theorem one_sub_le_boolDist_of_wrong (real rand : ProbComp Bool) {ε₁ ε₂ : ℝ≥0∞}
    (hReal : 𝒟[real] {false} ≤ ε₁) (hRand : 𝒟[rand] {true} ≤ ε₂) :
    1 - (ε₁ + ε₂) ≤ 𝒟[real].boolDist 𝒟[rand] := by
  have hsum : 𝒟[real] {true} + 𝒟[real] {false} = 1 := evalDist_true_add_false real
  have h1 : 1 - ε₁ ≤ 𝒟[real] {true} := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = 𝒟[real] {true} + 𝒟[real] {false} := hsum.symm
      _ ≤ 𝒟[real] {true} + ε₁ := add_le_add le_rfl hReal
  unfold Measure.boolDist ENNReal.absDiff
  calc 1 - (ε₁ + ε₂) = (1 - ε₁) - ε₂ := tsub_add_eq_tsub_tsub 1 ε₁ ε₂
    _ ≤ 𝒟[real] {true} - 𝒟[rand] {true} := tsub_le_tsub h1 hRand
    _ ≤ (𝒟[real] {true} - 𝒟[rand] {true}) + (𝒟[rand] {true} - 𝒟[real] {true}) := le_self_add

/-- Special case of `one_sub_le_boolDist_of_wrong` when the real branch never outputs `false`. -/
theorem one_sub_le_boolDist (real rand : ProbComp Bool) {ε : ℝ≥0∞}
    (hReal : 𝒟[real] {false} ≤ 0) (hRand : 𝒟[rand] {true} ≤ ε) :
    1 - ε ≤ 𝒟[real].boolDist 𝒟[rand] := by
  simpa using one_sub_le_boolDist_of_wrong real rand hReal hRand

/-- Lower-bounds `boolBias` directly from the probability of outputting `false`:
`1 - 2 * 𝒟[E] {false} ≤ 𝒟[E].boolBias`. -/
theorem one_sub_two_mul_le_boolBias (E : ProbComp Bool) {ε : ℝ≥0∞}
    (hFalse : 𝒟[E] {false} ≤ ε) :
    1 - 2 * ε ≤ 𝒟[E].boolBias := by
  have hsum : 𝒟[E] {true} + 𝒟[E] {false} = 1 := evalDist_true_add_false E
  have h1 : 1 - ε ≤ 𝒟[E] {true} := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = 𝒟[E] {true} + 𝒟[E] {false} := hsum.symm
      _ ≤ 𝒟[E] {true} + ε := add_le_add le_rfl hFalse
  unfold Measure.boolBias ENNReal.absDiff
  calc 1 - 2 * ε = 1 - (ε + ε) := by rw [two_mul]
    _ = (1 - ε) - ε := tsub_add_eq_tsub_tsub 1 ε ε
    _ ≤ 𝒟[E] {true} - 𝒟[E] {false} := tsub_le_tsub h1 hFalse
    _ ≤ (𝒟[E] {true} - 𝒟[E] {false}) + (𝒟[E] {false} - 𝒟[E] {true}) := le_self_add

/-- Transports a lower bound on `boolBias` across a `boolDist` bound. -/
theorem one_sub_le_boolBias_of_boolDist_le (E₁ E₂ : ProbComp Bool) {ε δ : ℝ≥0∞}
    (hBias : 1 - ε ≤ 𝒟[E₁].boolBias) (hDist : 𝒟[E₁].boolDist 𝒟[E₂] ≤ δ) :
    1 - (ε + 2 * δ) ≤ 𝒟[E₂].boolBias := by
  have htri : 𝒟[E₁].boolBias ≤ 𝒟[E₂].boolBias + 2 * 𝒟[E₁].boolDist 𝒟[E₂] :=
    Computational.Proofs.GameHop.Advantage.boolBias_le_add_two_mul_boolDist 𝒟[E₁] 𝒟[E₂]
  have h1 : 1 - ε ≤ 𝒟[E₂].boolBias + 2 * δ :=
    hBias.trans (htri.trans (add_le_add le_rfl (by gcongr)))
  calc 1 - (ε + 2 * δ) = (1 - ε) - 2 * δ := tsub_add_eq_tsub_tsub 1 ε (2 * δ)
    _ ≤ 𝒟[E₂].boolBias := tsub_le_iff_right.mpr h1

/-- A fresh uniform `DRKey` equals a fixed key with probability at most `2^-256`. -/
theorem evalDist_sampleDRKey96_beq_le (dk : DRKey) :
    𝒟[sampleDRKey96 >>= fun r => pure (r == dk)] {true} ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold sampleDRKey96
  simp only [bind_assoc, pure_bind]
  refine le_trans ?_ (SignalPqxdh.Security.AuthSubHops1to3.evalDist_sampleBytes32_beq_le dk.rootKey)
  refine evalDist_bind_le_bind_of_support _ _ _ _ fun rk _ => ?_
  by_cases hrk : dk.rootKey = rk
  · rw [hrk, beq_self_eq_true]; simp
  · have h0 : ∀ ck pk : Bytes,
        ({ rootKey := rk, chainKey := ck, pqrKey := pk } == dk) = false := by
      intro ck pk
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; exact hrk (by rw [← h])
    have hz : (dk.rootKey == rk) = false := by simpa using hrk
    simp only [hz, h0, bind_pure_comp]; simp

/-- Union bound over a Boolean disjunction of two predicates on the same `ProbComp`. -/
theorem evalDist_or_le {α : Type} (mx : ProbComp α) (p q : α → Bool) :
    𝒟[mx >>= fun a => pure (p a || q a)] {true} ≤
      𝒟[mx >>= fun a => pure (p a)] {true} + 𝒟[mx >>= fun a => pure (q a)] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hp : ∀ (f : α → Bool),
      𝒟[mx >>= fun a => pure (f a)] {true} = 𝒟[mx] {a : α | f a = true} := by
    intro f
    rw [show (mx >>= fun a => pure (f a)) = f <$> mx by simp [bind_pure_comp],
      evalDist_map_of_discrete,
      Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
    rfl
  rw [hp, hp, hp]
  have hsub : {a : α | (p a || q a) = true} ⊆ {a : α | p a = true} ∪ {a : α | q a = true} := by
    intro a ha
    exact (Bool.or_eq_true (p a) (q a)).mp ha
  exact (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)

/-- Simulating a game-oracle query in `unifSpec + QSpec` followed by a continuation runs the
oracle implementation on the current state, then simulates the continuation on the new state. -/
theorem simulateQ_run_query_inr {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {St α : Type}
    (impl : QueryImpl QSpec (StateT St ProbComp)) (gq : ι)
    (oa : (unifSpec + QSpec).Range (Sum.inr gq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= oa)).run st =
    ((impl gq).run st >>= fun y =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
        (oa y.1)).run y.2) := by
  simp [simulateQ_bind, StateT.run_bind]

/-- Simulating a uniform sampling computation lifted into `unifSpec + QSpec` runs `mx` directly
without changing the oracle state. -/
theorem simulateQ_run_liftUnif {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {St α β : Type}
    (impl : QueryImpl QSpec (StateT St ProbComp)) (mx : ProbComp α)
    (oa : α → OracleComp (unifSpec + QSpec) β) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (liftM mx >>= oa)).run st =
    (mx >>= fun a =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
        (oa a)).run st) := by
  simp [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, StateT.run_monadLift]

/-- A uniform sampling computation lifted into `unifSpec + QSpec` makes zero queries satisfying
any predicate that rejects `.inl` queries. -/
theorem isQueryBoundP_liftUnif_zero {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {α : Type}
    (P_q : (unifSpec + QSpec).Domain → Prop) [DecidablePred P_q]
    (hP : ∀ n, ¬ P_q (.inl n)) (mx : ProbComp α) :
    OracleComp.IsQueryBoundP (liftM mx : OracleComp (unifSpec + QSpec) α) P_q 0 := by
  change IsQueryBoundP (liftComp mx (unifSpec + QSpec)) P_q 0
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t c ih =>
    simp only [liftComp_bind, liftComp_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query]
    change IsQueryBoundP (liftM ((unifSpec + QSpec).query (.inl t)) >>=
      fun u => liftComp (c u) (unifSpec + QSpec)) P_q 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hP t), fun u => by simpa [hP t] using ih u⟩

/-- Binding a lifted uniform sampling computation in `unifSpec + QSpec` adds zero queries to any
predicate that rejects `.inl` queries. -/
theorem isQueryBoundP_bind_liftUnif {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {α β : Type}
    {P_q : (unifSpec + QSpec).Domain → Prop} [DecidablePred P_q]
    (mx : ProbComp α) (k : α → OracleComp (unifSpec + QSpec) β) {n : ℕ}
    (hP : ∀ x, ¬ P_q (.inl x))
    (hk : ∀ a, OracleComp.IsQueryBoundP (k a) P_q n) :
    OracleComp.IsQueryBoundP (liftM mx >>= k) P_q n := by
  simpa using isQueryBoundP_bind (isQueryBoundP_liftUnif_zero P_q hP mx) (fun a _ => hk a)

/-- Support of a probabilistic computation lifted into `StateT St ProbComp`. -/
theorem mem_support_liftRun {St α : Type} (oa : ProbComp α) (st : St) (z : α × St)
    (hz : z ∈ support ((MonadLift.monadLift oa : StateT St ProbComp α).run st)) :
    z.1 ∈ support oa ∧ z.2 = st := by
  have hrun : (MonadLift.monadLift oa : StateT St ProbComp α).run st =
      oa >>= fun a => pure (a, st) := rfl
  rw [hrun] at hz
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨ha, rfl⟩

/-- `word256ToBytes w` always has length 32. -/
theorem length_word256ToBytes (w : BitVec 256) : (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

/-- Every output in the support of `sampleBytes32` has length 32. -/
theorem mem_support_sampleBytes32_length {bs : Bytes} (h : bs ∈ support sampleBytes32) :
    bs.length = 32 := by
  unfold sampleBytes32 at h
  simp only [support_map, Set.mem_image] at h
  obtain ⟨w, _, rfl⟩ := h
  exact length_word256ToBytes w

/-- Every output in the support of `sampleScalar32` has length 32. -/
theorem mem_support_sampleScalar32_length {bs : Bytes} (h : bs ∈ support sampleScalar32) :
    bs.length = 32 :=
  mem_support_sampleBytes32_length h

/-- Every output in the support of `sampleCoins32` has length 32. -/
theorem mem_support_sampleCoins32_length {bs : Bytes} (h : bs ∈ support sampleCoins32) :
    bs.length = 32 :=
  mem_support_sampleBytes32_length h

/-! ## Pointwise optimal KEM secret-key inversion (`bestKemSk`) -/

/-- Pair of 256-bit words representing a 64-byte `sampleRandom64` seed. -/
def seedBytesOfWords (w : BitVec 256 × BitVec 256) : Bytes :=
  word256ToBytes w.1 ++ word256ToBytes w.2

/-- Failure indicator for decapsulating `P.kemEncaps pk r` with candidate secret key `sk`. -/
@[expose] def kemSkFailsOn (P : Primitives) (pk sk r : Bytes) : Bool :=
  match P.kemEncaps pk r with
  | none => false
  | some (ss, ct) => decide (P.kemDecaps sk ct ≠ some ss)

/-- Number of 256-bit encapsulation coins `r` on which secret key `sk` fails to decapsulate
`P.kemEncaps pk (word256ToBytes r)`. -/
noncomputable def kemFailCount (P : Primitives) (pk sk : Bytes) : ℕ :=
  (Finset.univ.filter (fun r : BitVec 256 => kemSkFailsOn P pk sk (word256ToBytes r) = true)).card

/-- Predicate asserting that some 64-byte key-generation seed produces public key `pk` and a
secret key with decapsulation failure count `n`. -/
def kemSkAchieves (P : Primitives) (pk : Bytes) (n : ℕ) : Prop :=
  ∃ w : BitVec 256 × BitVec 256,
    (P.kemKeyGen (seedBytesOfWords w)).1 = pk ∧
    kemFailCount P pk (P.kemKeyGen (seedBytesOfWords w)).2 = n

/-- Optimal unbounded KEM secret key for public key `pk`: among all 64-byte key-generation seeds
whose public key equals `pk`, picks one whose paired secret key minimizes the decapsulation
failure count over uniform 32-byte encapsulation coins. -/
noncomputable def bestKemSk (P : Primitives) (pk : Bytes) : Bytes :=
  letI := Classical.propDecidable
  if h : ∃ n, kemSkAchieves P pk n then
    (P.kemKeyGen (seedBytesOfWords (Classical.choose (Nat.find_spec h)))).2
  else
    []

/-- For every 64-byte keygen seed `w`, `bestKemSk P pk` has failure count at most that of the
seed's own secret key `sk`. -/
theorem kemFailCount_bestKemSk_le (P : Primitives) (w : BitVec 256 × BitVec 256) :
    kemFailCount P (P.kemKeyGen (seedBytesOfWords w)).1
        (bestKemSk P (P.kemKeyGen (seedBytesOfWords w)).1) ≤
      kemFailCount P (P.kemKeyGen (seedBytesOfWords w)).1
        (P.kemKeyGen (seedBytesOfWords w)).2 := by
  classical
  set pk := (P.kemKeyGen (seedBytesOfWords w)).1
  have hw : kemSkAchieves P pk (kemFailCount P pk (P.kemKeyGen (seedBytesOfWords w)).2) :=
    ⟨w, rfl, rfl⟩
  have hex : ∃ n, kemSkAchieves P pk n := ⟨_, hw⟩
  have hdef : bestKemSk P pk =
      (P.kemKeyGen (seedBytesOfWords (Classical.choose (Nat.find_spec hex)))).2 := by
    unfold bestKemSk
    exact dite_eq_left hex
  rw [hdef, (Classical.choose_spec (Nat.find_spec hex)).2]
  exact Nat.find_min' hex hw

/-- Converting a `Finset.card` comparison on `BitVec 256` into an `evalDist` inequality on
`sampleCoins32`. -/
theorem evalDist_sampleCoins32_le_of_card_le (p q : Bytes → Bool)
    (hcard : (Finset.univ.filter (fun r : BitVec 256 => p (word256ToBytes r) = true)).card ≤
      (Finset.univ.filter (fun r : BitVec 256 => q (word256ToBytes r) = true)).card) :
    𝒟[sampleCoins32 >>= fun r => pure (p r)] {true} ≤
      𝒟[sampleCoins32 >>= fun r => pure (q r)] {true} := by
  have heq : ∀ f : Bytes → Bool,
      𝒟[sampleCoins32 >>= fun r => pure (f r)] {true} =
        ((Finset.univ.filter (fun r : BitVec 256 => f (word256ToBytes r) = true)).card : ℝ≥0∞) /
          (Fintype.card (BitVec 256) : ℝ≥0∞) := by
    intro f
    let g : BitVec 256 → Bool := fun r => f (word256ToBytes r)
    have hcomp : (sampleCoins32 >>= fun r => pure (f r)) =
        g <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
      simp [sampleCoins32, sampleBytes32, g, map_eq_bind_pure_comp, bind_assoc]
    rw [hcomp, evalDist_map _ (measurable_of_countable g),
      Measure.map_apply (measurable_of_countable g) (MeasurableSet.singleton true),
      show g ⁻¹' {true} = {r : BitVec 256 | g r = true} from rfl,
      ← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample]
  rw [heq p, heq q]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _

/-- Pointwise optimal KEM inversion under `KemDeltaCorrect`: for any `P` with
`KemDeltaCorrect P δ`, decapsulating with `bestKemSk P pk` (computed from `pk` alone!) fails
with probability at most `δ` over uniform `(seed, r)`. -/
theorem evalDist_bestKemSk_fails_le_delta (P : Primitives) (δ : ℝ≥0∞)
    (hKem : KemDeltaCorrect P δ) :
    𝒟[do
        let seed ← sampleRandom64
        let r ← sampleCoins32
        pure (kemSkFailsOn P (P.kemKeyGen seed).1 (bestKemSk P (P.kemKeyGen seed).1) r)] {true} ≤
      δ := by
  refine le_trans ?_ hKem
  have hrand : sampleRandom64 =
      (fun w : BitVec 256 × BitVec 256 => seedBytesOfWords w) <$>
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w1 =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w2 => pure (w1, w2)) := by
    simp [sampleRandom64, sampleBytes32, seedBytesOfWords, map_eq_bind_pure_comp, bind_assoc]
  rw [hrand, bind_map_left, bind_map_left]
  refine evalDist_bind_le_bind_of_support _ _ _ _ fun w _ => ?_
  refine evalDist_sampleCoins32_le_of_card_le
    (fun r => kemSkFailsOn P (P.kemKeyGen (seedBytesOfWords w)).1
      (bestKemSk P (P.kemKeyGen (seedBytesOfWords w)).1) r)
    (fun r => kemHonestExchangeFails P (seedBytesOfWords w) r) ?_
  have hle := kemFailCount_bestKemSk_le P w
  unfold kemFailCount at hle
  refine le_trans hle (Finset.card_le_card fun r hr => ?_)
  rw [Finset.mem_filter] at hr ⊢
  refine ⟨hr.1, ?_⟩
  unfold kemSkFailsOn at hr
  unfold kemHonestExchangeFails
  cases henc : P.kemEncaps (P.kemKeyGen (seedBytesOfWords w)).1 (word256ToBytes r) with
  | none => simp [henc] at hr
  | some p => simpa [henc] using hr.2

end CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers
