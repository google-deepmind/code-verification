/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacA
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacB
import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.ReductionDsl.StepSim
import VCVio.EvalDist.Monad.Basic

/-!
# Semantic Query Bounds and Clamped `PrfHmac` Advantage Wiring for `prfHmacM5_1KeyKindProg`

Proves:
- `prfHmacM5_1KeyKindDslAdv_bounded`: `(prfHmacM5_1KeyKindDslAdv S b A).Bounded`
  (`q_prf = S.N_recv_tot + 1`, `q_prim = primQueryBudget S b`).
- Zero-`prfHmacSpec`-query theorems for unclamped indices `≥ b.q_total` across all three arms
  (Branch A, SendTag, Branch B).
- `prfHmacM5_1KeyKindDslAdv_prfHmac_scale_toReal` / `prfHmacM5_1KeyKindDslAdv_prfHmac_scale`:
  exact clamping ratio identity `(M / (2 * S.N_sess_tot)) * PrfHmac(clamped) = PrfHmac(unclamped)`
  when `0 < M = intArmMA S b + intArmMS S b + intArmMB S b`.
- `prfHmacM5_1KeyKindDslAdv_prfHmac_le`: unconditional
  `PrfHmac P (prfHmacReductionAuthM5 S b A) ≤ PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)`.
- `prfHmacM5_1KeyKindDslAdv_prfHmac_eq_of_le`: exact equality when `S.N_sess_tot ≤ b.q_total`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Primitives Bytes AuthQuery AuthAdversary BoundedAdv
  PrfHmac PrfHmacAdv PrfHmacQuery PrimBaseSpec prfHmacSpec authSpec sampleBytes32
  isPrimQuery isGameQuery isAuthSendQuery isAuthRecvQuery
  AeadMuIntQuery isMuEncQuery isMuForgeQuery aeadMacInput PrfHmac_ne_top)
open _root_.SignalPqxdh.Security (PrfHmacSimSpec primQueryBudget AeadMuIntSimSpec MuBounded
  PrfHmacMuState prfHmacUnif prfHmacPrimQ prfHmacEvalQ prfHmacMuKey prfHmacTagQ
  prfHmacMuStep prfHmacFinish prfAfterRun prfHmacOfMuRunAt prfHmacOfMuRunAt_eq
  prfMuRun prfMuRun_pure prfMuRun_query_inl prfMuRun_query_inr
  prf_lookup_mem prfFullImpl prfEvalImpl prfHmacExp_eq evalDist_bind_eq_of_evalDist_eq
  unifMu runWithMuStep embedPrim embedUnif primBounded_embedUnif
  isQueryBoundP_embedPrim_isPrimQuery simulateQ_embedPrim_run simulateQ_embedUnif etmBody)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5MuAState AuthM5MonBState AuthM5PrfBState
  runWithChalStepM5 runWithChalStepM5_pure runWithChalStepM5_query_bind_inl
  runWithChalStepM5_query_bind_inr
  evalDist_bool_coin_eq_abs_sub evalDist_sampleIndexRange_bind_true
  isQueryBoundP_embedPrim_right isQueryBoundP_bind_le
  stepAuthM5MuAPrim aeadMuIntReductionAuthM5_A aeadMuIntReductionAuthM5_A_bounded
  muBounded_stepAuthM5MuAPrim isQueryBoundP_prfAfterRun_prf isQueryBoundP_prfAfterRun_prim
  finishSendTagChal prfHmacSendTagStep prfHmacSendTagArm
  isQueryBoundP_prfHmacSendTagArm_right isQueryBoundP_prfHmacSendTagArm_prim
  evalMkBirthTagChal evalAuthM5PrfBRecvSchedulePrim prfHmacBStep prfHmacBArm
  isQueryBoundP_prfHmacBArm_right isQueryBoundP_prfHmacBArm_prim
  prfHmacReductionAuthM5)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  intArmMA intArmMS intArmMB prfHmacM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSim (
  prfHmacM5ClampedRun prfHmacM5_1KeyKindDslAdv prfHmacM5_1KeyKindProg_eval_eq)

/-! ## Section 1: Semantic Query Boundedness for `prfHmacM5_1KeyKindDslAdv` -/

private theorem isQueryBoundP_bind_zero {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {p : spec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {f : α → OracleComp spec β}
    (h1 : IsQueryBoundP oa p 0)
    (h2 : ∀ x ∈ support oa, IsQueryBoundP (f x) p 0) :
    IsQueryBoundP (oa >>= f) p 0 :=
  (isQueryBoundP_bind h1 h2).mono (Nat.zero_add 0).le

private theorem isQueryBoundP_prfHmacUnif_prim0 {α : Type} (mx : ProbComp α) :
    IsQueryBoundP (prfHmacUnif mx) (fun q => isPrimQuery q = true) 0 :=
  isQueryBoundP_embedPrim_isPrimQuery _ 0 (primBounded_embedUnif mx 0)

/-- Semantic `.Bounded` compliance for `prfHmacM5_1KeyKindDslAdv S b A`. -/
theorem prfHmacM5_1KeyKindDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfHmacM5_1KeyKindDslAdv S b A).Bounded := by
  have hB := aeadMuIntReductionAuthM5_A_bounded S b A
  have hQ : (aeadMuIntReductionAuthM5_A S b A).q_enc + (aeadMuIntReductionAuthM5_A S b A).q_dec =
      S.N_sess_tot := rfl
  constructor
  · change IsQueryBoundP ((prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ())
      (fun q => q.isRight = true) (S.N_recv_tot + 1)
    rw [prfHmacM5_1KeyKindProg_eval_eq]
    unfold prfHmacM5ClampedRun
    dsimp only
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right (embedUnif _))
      (fun idx => ?_) (by omega)
    split_ifs with h1 h2
    · have hIdxLt : idx < S.N_sess_tot := lt_of_lt_of_le h1 (Nat.min_le_right _ _)
      exact isQueryBoundP_prfAfterRun_prf idx _ hB (by rw [hQ]; exact hIdxLt)
    · exact (isQueryBoundP_prfHmacSendTagArm_right S (idx - intArmMA S b) A.1).mono (by omega)
    · exact (isQueryBoundP_prfHmacBArm_right S b (idx - intArmMA S b - intArmMS S b) A).mono (by omega)
  · change IsQueryBoundP ((prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ())
      (fun q => isPrimQuery q = true) (primQueryBudget S b)
    rw [prfHmacM5_1KeyKindProg_eval_eq]
    unfold prfHmacM5ClampedRun
    dsimp only
    refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim0 _)
      (fun idx => ?_) (by omega)
    split_ifs with h1 h2
    · have hP := isQueryBoundP_prfAfterRun_prim idx (aeadMuIntReductionAuthM5_A S b A) hB
      have hPrimLe : (aeadMuIntReductionAuthM5_A S b A).q_prim +
          (aeadMuIntReductionAuthM5_A S b A).q_enc + (aeadMuIntReductionAuthM5_A S b A).q_dec ≤
          primQueryBudget S b := by
        change b.q_total * (S.N_dh * 26 + 18) + S.N_send_tot + S.N_recv_tot ≤ primQueryBudget S b
        unfold primQueryBudget
        have h1' : S.N_dh * 26 + 18 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by omega
        have h2' : S.N_send_tot + S.N_recv_tot ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by
          change S.N_sess_tot ≤ _; omega
        have h3' : b.q_total * (S.N_dh * 26 + 18) ≤
            b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := Nat.mul_le_mul_left _ h1'
        calc b.q_total * (S.N_dh * 26 + 18) + S.N_send_tot + S.N_recv_tot
            = b.q_total * (S.N_dh * 26 + 18) + (S.N_send_tot + S.N_recv_tot) := by omega
          _ ≤ b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) +
              16 * (5 * S.N_dh + S.N_sess_tot + 12) := Nat.add_le_add h3' h2'
          _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ring
      exact hP.mono hPrimLe
    · exact isQueryBoundP_prfHmacSendTagArm_prim S b (idx - intArmMA S b) A
    · exact isQueryBoundP_prfHmacBArm_prim S b (idx - intArmMA S b - intArmMS S b) A

/-! ## Section 2: Zero-`prfHmacSpec`-Query Invariance Under `prfFullImpl` -/

private theorem simulateQ_prfFullImpl_eq_of_right_zero {α : Type}
    (P : Primitives) (b₁ b₂ : Bool) (k : Bytes)
    (oa : OracleComp PrfHmacSimSpec α)
    (h0 : IsQueryBoundP oa (fun q => q.isRight = true) 0)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P b₁ k) oa).run c =
      (simulateQ (prfFullImpl P b₂ k) oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases q with pq | hq
    · have hk : ∀ u, IsQueryBoundP (cont u) (fun q => q.isRight = true) 0 := by
        intro u
        have h := h0.2 u
        simpa using h
      simp only [simulateQ_query_bind, StateT.run_bind]
      have hQ : (liftM (prfFullImpl P b₁ k (OracleSpec.query (Sum.inl pq)).input) :
          StateT (List (Bytes × Bytes)) ProbComp _).run c =
        (liftM (prfFullImpl P b₂ k (OracleSpec.query (Sum.inl pq)).input) :
          StateT (List (Bytes × Bytes)) ProbComp _).run c := rfl
      rw [hQ]
      refine bind_congr fun p => ih p.1 (hk p.1) p.2
    · rcases h0.1 with hF | hPos
      · exact absurd rfl hF
      · exact absurd hPos (Nat.lt_irrefl 0)

private theorem prfFull_exp_eq_of_right_zero (P : Primitives)
    (oa : OracleComp PrfHmacSimSpec Bool)
    (h0 : IsQueryBoundP oa (fun q => q.isRight = true) 0) :
    (sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) oa).run [] >>= fun z => pure z.1) =
      (sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) oa).run [] >>= fun z => pure z.1) := by
  refine bind_congr fun k => ?_
  rw [simulateQ_prfFullImpl_eq_of_right_zero P true false k oa h0 []]

private theorem prfHmac_eq_zero_of_right_zero (P : Primitives) (adv : PrfHmacAdv)
    (h0 : IsQueryBoundP adv.run (fun q => q.isRight = true) 0) :
    PrfHmac P adv = 0 := by
  have hReal : (PrfHmac P adv).toReal = 0 := by
    let f (bit : Bool) : ProbComp Bool :=
      sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P bit k) adv.run).run [] >>= fun z => pure z.1
    have hDist :
        𝒟[do let bit ← $ᵗ Bool; let k ← sampleBytes32
             let (b', _) ← (simulateQ (prfFullImpl P bit k) adv.run).run []
             return (b' == bit)] =
        𝒟[do let bit ← $ᵗ Bool; let b' ← f bit; return (b' == bit)] := by
      refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
      simp only [f, bind_assoc, pure_bind]
    unfold PrfHmac
    rw [prfHmacExp_eq, hDist, evalDist_bool_coin_eq_abs_sub f]
    have hEq : f true = f false := prfFull_exp_eq_of_right_zero P adv.run h0
    rw [hEq, sub_self, abs_zero]
  exact (ENNReal.toReal_eq_zero_iff (PrfHmac P adv)).mp hReal |>.resolve_right (PrfHmac_ne_top P adv)

/-! ## Section 3: Unclamped Slots (`≥ b.q_total`) Make Zero `prfHmacSpec` Queries -/

private theorem isQueryBoundP_right_of_muBounded {α : Type}
    {oa : OracleComp AeadMuIntSimSpec α} {E D Q : ℕ}
    (h : MuBounded oa E D Q) :
    IsQueryBoundP oa (fun q => q.isRight = true) (E + D) := by
  refine _root_.Computational.Proofs.ReductionDsl.StepSim.isQueryBoundP_or_add ?_ h.1 h.2.1
  intro q hq
  rcases q with pq | mq
  · cases hq
  · cases mq with
    | encOnce _ _ _ => exact Or.inl trivial
    | tryForge _ _ _ => exact Or.inr trivial

private theorem isQueryBoundP_runWithMuStep_right {S : Setup} {α : Type}
    (mx : OracleComp (unifSpec + authSpec S) α) (N : ℕ)
    (hN : IsQueryBoundP mx (fun q => isGameQuery q = true) N)
    (muSt : AuthM5MuAState S) :
    IsQueryBoundP (runWithMuStep (stepAuthM5MuAPrim S) mx muSt)
      (fun q => q.isRight = true) N := by
  induction mx using OracleComp.inductionOn generalizing N muSt with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hN
    rcases q with uq | gq
    · have hF : isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      have hk : ∀ u, IsQueryBoundP (k u) (fun q => isGameQuery q = true) N := by
        intro u; simpa [hF] using hN.2 u
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (Sum.inl (Sum.inl uq))) >>=
          fun u => runWithMuStep (stepAuthM5MuAPrim S) (k u) muSt)
        (fun q => q.isRight = true) N
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp), fun u => ?_⟩
      simpa using ih u N (hk u) muSt
    · have hT : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < N := hN.1.resolve_left (by simp [hT])
      have hk : ∀ resp, IsQueryBoundP (k resp) (fun q => isGameQuery q = true) (N - 1) := by
        intro resp; simpa [hT] using hN.2 resp
      change IsQueryBoundP
        (stepAuthM5MuAPrim S gq muSt >>= fun p =>
          runWithMuStep (stepAuthM5MuAPrim S) (k p.1) p.2)
        (fun q => q.isRight = true) N
      have hStep1 : IsQueryBoundP (stepAuthM5MuAPrim S gq muSt) (fun q => q.isRight = true) 1 := by
        have hM := isQueryBoundP_right_of_muBounded (muBounded_stepAuthM5MuAPrim S gq muSt)
        refine hM.mono ?_
        cases gq <;> simp [isAuthSendQuery, isAuthRecvQuery]
      exact (isQueryBoundP_bind hStep1 (fun p _ => ih p.1 (N - 1) (hk p.1) p.2)).mono (by omega)

private theorem isQueryBoundP_aeadMuA_right (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    IsQueryBoundP (aeadMuIntReductionAuthM5_A S b A).run (fun q => q.isRight = true) b.q_total := by
  unfold aeadMuIntReductionAuthM5_A
  dsimp only
  have hUnif0 : IsQueryBoundP (unifMu ($ᵗ Bool)) (fun q => q.isRight = true) 0 := by
    change IsQueryBoundP (_root_.SignalPqxdh.Security.embedPrimMu (embedUnif ($ᵗ Bool))) _ 0
    exact isQueryBoundP_embedPrim_right (embedUnif ($ᵗ Bool))
  refine isQueryBoundP_bind_le b.q_total hUnif0 (fun secb => ?_) (by omega)
  exact isQueryBoundP_bind_le 0 (isQueryBoundP_runWithMuStep_right A.1.run b.q_total A.2.2.2.2.2.1
      (AuthM5MuAState.empty S secb)) (fun _ => isQueryBoundP_pure _ () 0) (by omega)

private theorem isQueryBoundP_prfHmacFinish_right_zero (j : ℕ)
    (pending : List (ℕ × Bytes × Bytes)) (pts : List (ℕ × Bytes))
    (hLt : ∀ e ∈ pts, e.1 < j) :
    IsQueryBoundP (prfHmacFinish j pending pts) (fun q => q.isRight = true) 0 := by
  induction pts with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons p pts ih =>
    rcases p with ⟨r, x⟩
    simp only [prfHmacFinish]
    have hr : r < j := hLt (r, x) List.mem_cons_self
    have hTag0 : IsQueryBoundP (prfHmacTagQ j r x) (fun q => q.isRight = true) 0 := by
      unfold prfHmacTagQ
      simp only [hr, ↓reduceIte]
      exact isQueryBoundP_embedPrim_right _
    exact isQueryBoundP_bind_zero hTag0 fun _ _ =>
      isQueryBoundP_bind_zero (ih (fun e he => hLt e (List.mem_cons_of_mem _ he)))
        fun _ _ => isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_prfMuRun_finish_right_zero {α : Type}
    (j : ℕ) (mx : OracleComp AeadMuIntSimSpec α) (N : ℕ)
    (hN : IsQueryBoundP mx (fun q => q.isRight = true) N)
    (st : PrfHmacMuState)
    (hLen : st.keys.length + N ≤ j)
    (hKeys : ∀ e ∈ st.keys, e.2.1 < st.keys.length)
    (hPend : ∀ e ∈ st.pending, e.1 < st.keys.length) :
    IsQueryBoundP
      (prfMuRun j mx st >>= fun (_, st') =>
        prfHmacFinish j st'.pending (st'.pending.map (fun e => (e.1, e.2.1))).dedup >>= fun hit =>
          pure (st'.bad || hit))
      (fun q => q.isRight = true) 0 := by
  induction mx using OracleComp.inductionOn generalizing N st with
  | pure a =>
    simp only [prfMuRun_pure, pure_bind]
    have hPtsLt : ∀ e ∈ (st.pending.map (fun e => (e.1, e.2.1))).dedup, e.1 < j := by
      intro e he
      have hMem : e ∈ st.pending.map (fun e => (e.1, e.2.1)) := List.mem_dedup.mp he
      rcases List.mem_map.mp hMem with ⟨x, hx, rfl⟩
      exact lt_of_lt_of_le (hPend x hx) (by omega)
    exact (isQueryBoundP_bind (isQueryBoundP_prfHmacFinish_right_zero j st.pending _ hPtsLt)
      (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hN
    rcases q with pq | mq
    · have hk : ∀ u, IsQueryBoundP (k u) (fun q => q.isRight = true) N := by
        intro u; simpa using hN.2 u
      rw [prfMuRun_query_inl, bind_assoc]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp), fun u => ?_⟩
      simpa using ih u N (hk u) st hLen hKeys hPend
    · have hPos : 0 < N := hN.1.resolve_left (by simp)
      have hk : ∀ resp, IsQueryBoundP (k resp) (fun q => q.isRight = true) (N - 1) := by
        intro resp; simpa using hN.2 resp
      rw [prfMuRun_query_inr, bind_assoc]
      have hKeyProps : ∀ (i : ℕ),
          IsQueryBoundP (prfHmacMuKey i st) (fun q => q.isRight = true) 0 ∧
          ∀ p ∈ support (prfHmacMuKey i st),
            p.1.1 < p.2.keys.length ∧
            p.2.keys.length ≤ st.keys.length + 1 ∧
            (∀ e ∈ p.2.keys, e.2.1 < p.2.keys.length) ∧
            (∀ e ∈ p.2.pending, e.1 < p.2.keys.length) := by
        intro i
        unfold prfHmacMuKey
        cases hL : st.keys.lookup i with
        | some e =>
          refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
          rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
          exact ⟨hKeys (i, e) (prf_lookup_mem _ _ _ hL), Nat.le_succ _, hKeys, hPend⟩
        | none =>
          refine ⟨(isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
            (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega), fun p hp => ?_⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨mk, _, rfl⟩
          refine ⟨by simp, by simp, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · simp
            · simp only [List.length_cons]; exact Nat.lt_succ_of_lt (hKeys e he')
          · intro e he
            simp only [List.length_cons]; exact Nat.lt_succ_of_lt (hPend e he)
      have hStep0 : IsQueryBoundP (prfHmacMuStep j mq st) (fun q => q.isRight = true) 0 ∧
          ∀ p ∈ support (prfHmacMuStep j mq st),
            p.2.keys.length + (N - 1) ≤ j ∧
            (∀ e ∈ p.2.keys, e.2.1 < p.2.keys.length) ∧
            (∀ e ∈ p.2.pending, e.1 < p.2.keys.length) := by
        cases mq with
        | encOnce i ad pt =>
          unfold prfHmacMuStep
          dsimp only
          cases st.chal.lookup i with
          | some _ =>
            refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
            exact ⟨by dsimp only; omega, hKeys, hPend⟩
          | none =>
            obtain ⟨hK0, hKSup⟩ := hKeyProps i
            constructor
            · refine isQueryBoundP_bind_zero hK0 fun p hp => ?_
              obtain ⟨hrLt, hLen1, _, _⟩ := hKSup p hp
              refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun ct _ => ?_
              have hrJ : p.1.1 < j := by omega
              have hrLe : p.1.1 ≤ j := Nat.le_of_lt hrJ
              simp only [hrLe, ↓reduceIte]
              have hTag0 : IsQueryBoundP (prfHmacTagQ j p.1.1 (aeadMacInput ad (etmBody ct)))
                  (fun q => q.isRight = true) 0 := by
                unfold prfHmacTagQ; simp only [hrJ, ↓reduceIte]
                exact isQueryBoundP_embedPrim_right _
              exact isQueryBoundP_bind_zero hTag0 fun _ _ => isQueryBoundP_pure _ _ 0
            · intro p hp
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨kp, hkp, ct, _, hp⟩
              obtain ⟨hrLt, hLen1, hK1, hP1⟩ := hKSup kp hkp
              have hrLe : kp.1.1 ≤ j := by omega
              simp only [hrLe, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
              rcases hp with ⟨_, _, rfl⟩
              refine ⟨by dsimp only; omega, hK1, fun e he => hP1 e (List.mem_of_mem_filter he)⟩
        | tryForge i ad ct =>
          unfold prfHmacMuStep
          dsimp only
          split_ifs with hEq
          · refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
            exact ⟨by dsimp only; omega, hKeys, hPend⟩
          · obtain ⟨hK0, hKSup⟩ := hKeyProps i
            constructor
            · refine isQueryBoundP_bind_zero hK0 fun p hp => ?_
              obtain ⟨hrLt, hLen1, _, _⟩ := hKSup p hp
              have hrLe : p.1.1 ≤ j := by omega
              simp only [hrLe, ↓reduceIte]
              split_ifs
              · exact isQueryBoundP_pure _ _ 0
              · exact isQueryBoundP_pure _ _ 0
            · intro p hp
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨kp, hkp, hp⟩
              obtain ⟨hrLt, hLen1, hK1, hP1⟩ := hKSup kp hkp
              have hrLe : kp.1.1 ≤ j := by omega
              simp only [hrLe, ↓reduceIte] at hp
              split_ifs at hp
              · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
                refine ⟨by dsimp only; omega, hK1, fun e he => ?_⟩
                rcases List.mem_cons.mp he with rfl | he'
                · exact hrLt
                · exact hP1 e he'
              · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
                exact ⟨by dsimp only; omega, hK1, hP1⟩
      exact isQueryBoundP_bind_zero hStep0.1 fun p hp => by
        obtain ⟨hL', hK', hP'⟩ := hStep0.2 p hp
        exact ih p.1 (N - 1) (hk p.1) p.2 hL' hK' hP'

/-- Branch A makes zero `prfHmacSpec` queries at every unclamped index `r ≥ b.q_total`. -/
theorem isQueryBoundP_prfAfterRun_muA_right_zero (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (r : ℕ) (hr : b.q_total ≤ r) :
    IsQueryBoundP (prfAfterRun r (aeadMuIntReductionAuthM5_A S b A))
      (fun q => q.isRight = true) 0 := by
  unfold prfAfterRun
  rw [prfHmacOfMuRunAt_eq]
  exact isQueryBoundP_prfMuRun_finish_right_zero r (aeadMuIntReductionAuthM5_A S b A).run b.q_total
    (isQueryBoundP_aeadMuA_right S b A) {} (by simpa using hr) (fun _ h => by cases h)
    (fun _ h => by cases h)

private theorem isQueryBoundP_finishSendTagChal_right_zero {S : Setup} (sIdx : ℕ)
    (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Send S) (bSt : AuthM5MonBState S)
    (hLt : bSt.sendCount < sIdx) :
    IsQueryBoundP (finishSendTagChal sIdx p bSt) (fun q => q.isRight = true) 0 ∧
    ∀ r ∈ support (finishSendTagChal sIdx p bSt), r.2.sendCount = bSt.sendCount + 1 := by
  unfold finishSendTagChal
  dsimp only
  have hCk0 : IsQueryBoundP
      (if p.isIdealSend = true then do
          let ms ← prfHmacUnif _root_.SignalPqxdh.sampleBytes32
          let cn ← prfHmacUnif _root_.SignalPqxdh.sampleBytes32
          pure (ms, cn)
        else do
          let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0)
          let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0)
          pure (ms, cn))
      (fun q => q.isRight = true) 0 := by
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
          isQueryBoundP_pure _ _ 0
    · simp only [↓reduceIte]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
          isQueryBoundP_pure _ _ 0
  constructor
  · refine isQueryBoundP_bind_zero hCk0 fun ckP _ => ?_
    refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun sp? _ => ?_
    cases sp? with
    | none => exact isQueryBoundP_pure _ _ 0
    | some sp =>
      rcases sp with ⟨_, _, _⟩
      dsimp only
      cases p.isIdealSend with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
          isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
            isQueryBoundP_pure _ _ 0
      | true =>
        simp only [↓reduceIte, hLt]
        refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ => ?_
        refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ => ?_
        exact isQueryBoundP_bind_zero
          (isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
            fun _ _ => isQueryBoundP_pure _ _ 0)
          fun _ _ => isQueryBoundP_pure _ _ 0
  · intro r hr
    simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨⟨_, _⟩, _, sp?, _, hr⟩
    cases sp? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    | some sp =>
      rcases sp with ⟨_, _, _⟩
      dsimp only at hr
      cases hId : p.isIdealSend with
      | true =>
        simp only [hId, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, _, _, rfl⟩; rfl
      | false =>
        simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩; rfl

private theorem isQueryBoundP_runSendTag_right_zero {S : Setup} {α : Type}
    (sIdx : ℕ) (mx : OracleComp (unifSpec + authSpec S) α) (N : ℕ)
    (hN : IsQueryBoundP mx (fun q => isGameQuery q = true) N)
    (bSt : AuthM5MonBState S) (hCnt : bSt.sendCount + N ≤ sIdx) :
    IsQueryBoundP (runWithChalStepM5 (prfHmacSendTagStep S sIdx) mx bSt)
      (fun q => q.isRight = true) 0 := by
  induction mx using OracleComp.inductionOn generalizing N bSt with
  | pure a => rw [runWithChalStepM5_pure]; exact isQueryBoundP_pure _ _ 0
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hN
    rcases q with uq | gq
    · have hF : isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      have hk : ∀ u, IsQueryBoundP (k u) (fun q => isGameQuery q = true) N := by
        intro u; simpa [hF] using hN.2 u
      rw [runWithChalStepM5_query_bind_inl]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
        fun u _ => ih u N (hk u) bSt hCnt
    · have hT : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < N := hN.1.resolve_left (by simp [hT])
      have hk : ∀ resp, IsQueryBoundP (k resp) (fun q => isGameQuery q = true) (N - 1) := by
        intro resp; simpa [hT] using hN.2 resp
      rw [runWithChalStepM5_query_bind_inr]
      have hStep : IsQueryBoundP (prfHmacSendTagStep S sIdx gq bSt) (fun q => q.isRight = true) 0 ∧
          ∀ p ∈ support (prfHmacSendTagStep S sIdx gq bSt), p.2.sendCount + (N - 1) ≤ sIdx := by
        cases gq with
        | sendOPK u i bu m0 m1 =>
          unfold prfHmacSendTagStep; dsimp only
          split_ifs
          · refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; dsimp only; omega
          · constructor
            · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
              cases p? with
              | none => exact isQueryBoundP_pure _ _ 0
              | some p => exact (isQueryBoundP_finishSendTagChal_right_zero sIdx p bSt (by omega)).1
            · intro r hr
              simp only [mem_support_bind_iff] at hr
              rcases hr with ⟨p?, _, hr⟩
              cases p? with
              | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; dsimp only; omega
              | some p =>
                have hEq := (isQueryBoundP_finishSendTagChal_right_zero sIdx p bSt (by omega)).2 r hr
                omega
        | sendNoOPK u i bu m0 m1 =>
          unfold prfHmacSendTagStep; dsimp only
          split_ifs
          · refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; dsimp only; omega
          · constructor
            · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
              cases p? with
              | none => exact isQueryBoundP_pure _ _ 0
              | some p => exact (isQueryBoundP_finishSendTagChal_right_zero sIdx p bSt (by omega)).1
            · intro r hr
              simp only [mem_support_bind_iff] at hr
              rcases hr with ⟨p?, _, hr⟩
              cases p? with
              | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; dsimp only; omega
              | some p =>
                have hEq := (isQueryBoundP_finishSendTagChal_right_zero sIdx p bSt (by omega)).2 r hr
                omega
        | recvOPK k' j o msg =>
          unfold prfHmacSendTagStep; dsimp only
          constructor
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
            cases p? with
            | none => exact isQueryBoundP_pure _ _ 0
            | some p =>
              exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
                isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
                  isQueryBoundP_pure _ _ 0
          · intro r hr
            simp only [mem_support_bind_iff] at hr
            rcases hr with ⟨p?, _, hr⟩
            cases p? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; dsimp only; omega
            | some p =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨_, _, _, _, rfl⟩; dsimp only; omega
        | recvNoOPK k' j l msg =>
          unfold prfHmacSendTagStep; dsimp only
          constructor
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
            cases p? with
            | none => exact isQueryBoundP_pure _ _ 0
            | some p =>
              exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
                isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
                  isQueryBoundP_pure _ _ 0
          · intro r hr
            simp only [mem_support_bind_iff] at hr
            rcases hr with ⟨p?, _, hr⟩
            cases p? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; dsimp only; omega
            | some p =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨_, _, _, _, rfl⟩; dsimp only; omega
        | roRootQuery rk dh =>
          unfold prfHmacSendTagStep; dsimp only
          refine ⟨isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
              isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; dsimp only; omega
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | revealDhSecrets | registerKey _ =>
          unfold prfHmacSendTagStep; dsimp only
          refine ⟨isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
              isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; dsimp only; omega
      exact isQueryBoundP_bind_zero hStep.1 fun p hp => ih p.1 (N - 1) (hk p.1) p.2 (hStep.2 p hp)

/-- SendTag arm makes zero `prfHmacSpec` queries at every unclamped index `sIdx ≥ b.q_total`. -/
theorem isQueryBoundP_prfHmacSendTagArm_right_zero (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (sIdx : ℕ) (hs : b.q_total ≤ sIdx) :
    IsQueryBoundP (prfHmacSendTagArm S sIdx A.1) (fun q => q.isRight = true) 0 := by
  unfold prfHmacSendTagArm
  refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun secb _ => ?_
  exact isQueryBoundP_bind_zero (isQueryBoundP_runSendTag_right_zero sIdx A.1.run b.q_total A.2.2.2.2.2.1
      (AuthM5MonBState.empty S secb) (by simp [AuthM5MonBState.empty, hs]))
    fun _ _ => isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_evalMkBirthTagChal_right_zero {S : Setup} (j_mk : ℕ)
    (born : List (_root_.Proofs.SignalPqxdh.Security.MkKey S))
    (mkKey : _root_.Proofs.SignalPqxdh.Security.MkKey S) (ad ct : Bytes)
    (hLt : born.length < j_mk) :
    IsQueryBoundP (evalMkBirthTagChal j_mk born none mkKey ad ct) (fun q => q.isRight = true) 0 ∧
    ∀ r ∈ support (evalMkBirthTagChal j_mk born none mkKey ad ct),
      r.1.length ≤ born.length + 1 ∧ r.2.1 = none := by
  unfold evalMkBirthTagChal
  have hNe : (born.length == j_mk) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
  have hNone : ((none : Option (_root_.Proofs.SignalPqxdh.Security.MkKey S)) == some mkKey) = false := rfl
  cases hC : born.contains mkKey with
  | true =>
    simp only [↓reduceIte, hNone, Bool.false_eq_true]
    refine ⟨isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨Nat.le_succ _, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hNe]
    refine ⟨isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨by simp, rfl⟩

private theorem isQueryBoundP_evalPrfBRecvSched_right_zero {S : Setup} (j_mk : ℕ)
    (bSt : AuthM5PrfBState S) (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Recv S)
    (hLt : bSt.bornMkKeys.length < j_mk) (hTk : bSt.targetMkKey? = none) :
    IsQueryBoundP (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p) (fun q => q.isRight = true) 0 ∧
    ∀ r ∈ support (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p),
      r.2.2.1.length ≤ bSt.bornMkKeys.length + 1 ∧ r.2.2.2.1 = none := by
  unfold evalAuthM5PrfBRecvSchedulePrim
  dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph with
    | true =>
      simp only [↓reduceIte]
      constructor
      · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun sp? _ => ?_
        cases sp? with
        | none => exact isQueryBoundP_pure _ _ 0
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ 0
      · intro r hr
        simp only [mem_support_bind_iff] at hr
        rcases hr with ⟨sp?, _, hr⟩
        cases sp? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, hTk⟩
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only at hr
          split_ifs at hr <;> (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, hTk⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ => ?_
        refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun sp? _ => ?_
        cases sp? with
        | none => exact isQueryBoundP_pure _ _ 0
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only; rw [hTk]
          exact isQueryBoundP_bind_zero (isQueryBoundP_evalMkBirthTagChal_right_zero j_mk _ _ _ _ hLt).1
            fun _ _ => isQueryBoundP_pure _ _ 0
      · intro r hr
        simp only [mem_support_bind_iff] at hr
        rcases hr with ⟨_, _, sp?, _, hr⟩
        cases sp? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, hTk⟩
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only at hr; rw [hTk] at hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨rT, hrT, rfl⟩
          exact (isQueryBoundP_evalMkBirthTagChal_right_zero j_mk _ _ _ _ hLt).2 rT hrT
  | none =>
    dsimp only
    constructor
    · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ => ?_
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ => ?_
      cases p.isUncorruptedHonestSender with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
          isQueryBoundP_pure _ _ 0
      | true =>
        simp only [↓reduceIte]
        split_ifs
        · exact isQueryBoundP_pure _ _ 0
        · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun sp? _ => ?_
          cases sp? with
          | none => exact isQueryBoundP_pure _ _ 0
          | some sp =>
            rcases sp with ⟨_, _⟩; dsimp only; rw [hTk]
            exact isQueryBoundP_bind_zero (isQueryBoundP_evalMkBirthTagChal_right_zero j_mk _ _ _ _ hLt).1
              fun _ _ => isQueryBoundP_pure _ _ 0
    · intro r hr
      simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨_, _, _, _, hr⟩
      cases hU : p.isUncorruptedHonestSender with
      | false =>
        simp only [hU, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk⟩
      | true =>
        simp only [hU, ↓reduceIte] at hr
        split_ifs at hr
        · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, hTk⟩
        · simp only [mem_support_bind_iff] at hr
          rcases hr with ⟨sp?, _, hr⟩
          cases sp? with
          | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, hTk⟩
          | some sp =>
            rcases sp with ⟨_, _⟩; dsimp only at hr; rw [hTk] at hr
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨rT, hrT, rfl⟩
            exact (isQueryBoundP_evalMkBirthTagChal_right_zero j_mk _ _ _ _ hLt).2 rT hrT

private theorem isQueryBoundP_runPrfB_right_zero {S : Setup} {α : Type}
    (j_mk : ℕ) (mx : OracleComp (unifSpec + authSpec S) α) (N : ℕ)
    (hN : IsQueryBoundP mx (fun q => isGameQuery q = true) N)
    (bSt : AuthM5PrfBState S)
    (hLen : bSt.bornMkKeys.length + N ≤ j_mk) (hTk : bSt.targetMkKey? = none) :
    IsQueryBoundP (runWithChalStepM5 (prfHmacBStep S j_mk) mx bSt)
      (fun q => q.isRight = true) 0 := by
  induction mx using OracleComp.inductionOn generalizing N bSt with
  | pure a => rw [runWithChalStepM5_pure]; exact isQueryBoundP_pure _ _ 0
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hN
    rcases q with uq | gq
    · have hF : isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      have hk : ∀ u, IsQueryBoundP (k u) (fun q => isGameQuery q = true) N := by
        intro u; simpa [hF] using hN.2 u
      rw [runWithChalStepM5_query_bind_inl]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
        fun u _ => ih u N (hk u) bSt hLen hTk
    · have hT : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < N := hN.1.resolve_left (by simp [hT])
      have hk : ∀ resp, IsQueryBoundP (k resp) (fun q => isGameQuery q = true) (N - 1) := by
        intro resp; simpa [hT] using hN.2 resp
      rw [runWithChalStepM5_query_bind_inr]
      have hStep : IsQueryBoundP (prfHmacBStep S j_mk gq bSt) (fun q => q.isRight = true) 0 ∧
          ∀ p ∈ support (prfHmacBStep S j_mk gq bSt),
            p.2.bornMkKeys.length + (N - 1) ≤ j_mk ∧ p.2.targetMkKey? = none := by
        cases gq with
        | sendOPK u i bu m0 m1 =>
          unfold prfHmacBStep; dsimp only
          split_ifs
          · refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨by dsimp only; omega, hTk⟩
          · constructor
            · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
              cases p? with
              | none => exact isQueryBoundP_pure _ _ 0
              | some p =>
                exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
                  fun _ _ => isQueryBoundP_pure _ _ 0
            · intro r hr
              simp only [mem_support_bind_iff] at hr
              rcases hr with ⟨p?, _, hr⟩
              cases p? with
              | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨by dsimp only; omega, hTk⟩
              | some p =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, rfl⟩; exact ⟨by dsimp only; omega, hTk⟩
        | sendNoOPK u i bu m0 m1 =>
          unfold prfHmacBStep; dsimp only
          split_ifs
          · refine ⟨isQueryBoundP_pure _ _ 0, fun p hp => ?_⟩
            rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨by dsimp only; omega, hTk⟩
          · constructor
            · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
              cases p? with
              | none => exact isQueryBoundP_pure _ _ 0
              | some p =>
                exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
                  fun _ _ => isQueryBoundP_pure _ _ 0
            · intro r hr
              simp only [mem_support_bind_iff] at hr
              rcases hr with ⟨p?, _, hr⟩
              cases p? with
              | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨by dsimp only; omega, hTk⟩
              | some p =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, rfl⟩; exact ⟨by dsimp only; omega, hTk⟩
        | recvOPK k' j o msg =>
          unfold prfHmacBStep; dsimp only
          constructor
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
            cases p? with
            | none => exact isQueryBoundP_pure _ _ 0
            | some p =>
              exact isQueryBoundP_bind_zero
                (isQueryBoundP_evalPrfBRecvSched_right_zero j_mk bSt p (by omega) hTk).1
                fun _ _ => isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
                  fun _ _ => isQueryBoundP_pure _ _ 0
          · intro r hr
            simp only [mem_support_bind_iff] at hr
            rcases hr with ⟨p?, _, hr⟩
            cases p? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨by dsimp only; omega, hTk⟩
            | some p =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨⟨rk, dec?, born', tk', forged'⟩, hrS, _, _, rfl⟩
              obtain ⟨hB', hTk'⟩ := (isQueryBoundP_evalPrfBRecvSched_right_zero j_mk bSt p (by omega) hTk).2 _ hrS
              dsimp only at hB' hTk' ⊢
              exact ⟨by omega, hTk'⟩
        | recvNoOPK k' j l msg =>
          unfold prfHmacBStep; dsimp only
          constructor
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
            cases p? with
            | none => exact isQueryBoundP_pure _ _ 0
            | some p =>
              exact isQueryBoundP_bind_zero
                (isQueryBoundP_evalPrfBRecvSched_right_zero j_mk bSt p (by omega) hTk).1
                fun _ _ => isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
                  fun _ _ => isQueryBoundP_pure _ _ 0
          · intro r hr
            simp only [mem_support_bind_iff] at hr
            rcases hr with ⟨p?, _, hr⟩
            cases p? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨by dsimp only; omega, hTk⟩
            | some p =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨⟨rk, dec?, born', tk', forged'⟩, hrS, _, _, rfl⟩
              obtain ⟨hB', hTk'⟩ := (isQueryBoundP_evalPrfBRecvSched_right_zero j_mk bSt p (by omega) hTk).2 _ hrS
              dsimp only at hB' hTk' ⊢
              exact ⟨by omega, hTk'⟩
        | roRootQuery rk dh =>
          unfold prfHmacBStep; dsimp only
          refine ⟨isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
              isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; exact ⟨by dsimp only; omega, hTk⟩
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | revealDhSecrets | registerKey _ =>
          unfold prfHmacBStep; dsimp only
          refine ⟨isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun _ _ =>
              isQueryBoundP_pure _ _ 0, fun r hr => ?_⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; exact ⟨by dsimp only; omega, hTk⟩
      exact isQueryBoundP_bind_zero hStep.1 fun p hp =>
        ih p.1 (N - 1) (hk p.1) p.2 (hStep.2 p hp).1 (hStep.2 p hp).2

/-- Branch B makes zero `prfHmacSpec` queries at every unclamped index `j_mk ≥ b.q_total`. -/
theorem isQueryBoundP_prfHmacBArm_right_zero (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (j_mk : ℕ) (hj : b.q_total ≤ j_mk) :
    IsQueryBoundP (prfHmacBArm S j_mk A.1) (fun q => q.isRight = true) 0 := by
  unfold prfHmacBArm
  refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun secb _ => ?_
  exact isQueryBoundP_bind_zero (isQueryBoundP_runPrfB_right_zero j_mk A.1.run b.q_total A.2.2.2.2.2.1
      (AuthM5PrfBState.empty S secb) (by simp [AuthM5PrfBState.empty, hj]) rfl)
    fun _ _ => isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_runPrfB_right_zero_of_recv_zero {S : Setup} {α : Type}
    (hRecv0 : S.N_recv_tot = 0) (j_mk : ℕ)
    (mx : OracleComp (unifSpec + authSpec S) α) (bSt : AuthM5PrfBState S) :
    IsQueryBoundP (runWithChalStepM5 (prfHmacBStep S j_mk) mx bSt)
      (fun q => q.isRight = true) 0 := by
  induction mx using OracleComp.inductionOn generalizing bSt with
  | pure a => rw [runWithChalStepM5_pure]; exact isQueryBoundP_pure _ _ 0
  | query_bind q k ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl]
      exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun u _ => ih u bSt
    · rw [runWithChalStepM5_query_bind_inr]
      have hStep0 : IsQueryBoundP (prfHmacBStep S j_mk gq bSt) (fun q => q.isRight = true) 0 := by
        cases gq with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          unfold prfHmacBStep; dsimp only
          split_ifs
          · exact isQueryBoundP_pure _ _ 0
          · refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun p? _ => ?_
            cases p? with
            | none => exact isQueryBoundP_pure _ _ 0
            | some _ =>
              exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
                fun _ _ => isQueryBoundP_pure _ _ 0
        | recvOPK k' j o _ =>
          exfalso
          have hPos : 0 < S.N_id * S.N_recv * S.N_opk :=
            Nat.mul_pos (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) k'.isLt)
              (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))
              (Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt)
          have hTot : S.N_recv_tot = S.N_id * S.N_recv * S.N_opk + S.N_id * S.N_recv * S.N_no_opk := rfl
          omega
        | recvNoOPK k' j l _ =>
          exfalso
          have hPos : 0 < S.N_id * S.N_recv * S.N_no_opk :=
            Nat.mul_pos (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) k'.isLt)
              (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))
              (Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt)
          have hTot : S.N_recv_tot = S.N_id * S.N_recv * S.N_opk + S.N_id * S.N_recv * S.N_no_opk := rfl
          omega
        | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
        | roQuery _ | revealDhSecrets | registerKey _ =>
          unfold prfHmacBStep; dsimp only
          exact isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _)
            fun _ _ => isQueryBoundP_pure _ _ 0
      exact isQueryBoundP_bind_zero hStep0 fun p _ => ih p.1 p.2

private theorem isQueryBoundP_prfHmacBArm_right_zero_of_recv_zero (S : Setup)
    (hRecv0 : S.N_recv_tot = 0) (j_mk : ℕ) (A : AuthAdversary S) :
    IsQueryBoundP (prfHmacBArm S j_mk A) (fun q => q.isRight = true) 0 := by
  unfold prfHmacBArm
  refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun secb _ => ?_
  exact isQueryBoundP_bind_zero
    (isQueryBoundP_runPrfB_right_zero_of_recv_zero hRecv0 j_mk A.run (AuthM5PrfBState.empty S secb))
    fun _ _ => isQueryBoundP_pure _ _ 0

/-! ## Section 4: Clamped vs Unclamped `PrfHmac` Advantage Identity and Inequality -/

private theorem sim_prfFull_unif_run (P : Primitives) (bit : Bool) (k : Bytes) {α : Type}
    (mx : ProbComp α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacUnif mx)).run c =
      (fun a => (a, c)) <$> mx := by
  unfold prfHmacUnif prfFullImpl
  rw [simulateQ_embedPrim_run, simulateQ_embedUnif]

private theorem prfHmac_toReal_eq_abs_sub_index (P : Primitives) (N : ℕ)
    (arm : ℕ → OracleComp PrfHmacSimSpec Bool) (q_prf q_prim : ℕ) :
    (PrfHmac P { run := prfHmacUnif (sampleIndexRange N) >>= arm, q_prf := q_prf, q_prim := q_prim }).toReal =
      |(𝒟[sampleIndexRange N >>= fun idx =>
            sampleBytes32 >>= fun k =>
              (simulateQ (prfFullImpl P true k) (arm idx)).run [] >>= fun z => pure z.1] {true}).toReal -
       (𝒟[sampleIndexRange N >>= fun idx =>
            sampleBytes32 >>= fun k =>
              (simulateQ (prfFullImpl P false k) (arm idx)).run [] >>= fun z => pure z.1] {true}).toReal| := by
  let fBranch (bit : Bool) : ProbComp Bool :=
    sampleIndexRange N >>= fun idx =>
      sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P bit k) (arm idx)).run [] >>= fun z => pure z.1
  unfold PrfHmac
  rw [prfHmacExp_eq]
  have hDist :
      𝒟[do let bit ← $ᵗ Bool; let k ← sampleBytes32
           let (b', _) ← (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange N) >>= arm)).run []
           return (b' == bit)] =
      𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)] := by
    refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
    have hBranch :
        𝒟[sampleBytes32 >>= fun k =>
            (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange N) >>= arm)).run [] >>= fun z =>
              pure z.1] =
        𝒟[fBranch bit] := by
      have hSwap :
          (sampleBytes32 >>= fun k =>
            (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange N) >>= arm)).run [] >>= fun z =>
              pure z.1) =
          (sampleBytes32 >>= fun k =>
            sampleIndexRange N >>= fun idx =>
              (simulateQ (prfFullImpl P bit k) (arm idx)).run [] >>= fun z => pure z.1) := by
        refine bind_congr fun k => ?_
        rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif_run, bind_map_left, bind_assoc]
      rw [hSwap, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange N)]
    have hL :
        𝒟[sampleBytes32 >>= fun k =>
            (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange N) >>= arm)).run [] >>= fun z =>
              pure (z.1 == bit)] =
        𝒟[(sampleBytes32 >>= fun k =>
            (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange N) >>= arm)).run [] >>= fun z =>
              pure z.1) >>= fun b' => pure (b' == bit)] := by
      simp only [bind_assoc, pure_bind]
    rw [hL, evalDist_bind_eq_of_evalDist_eq hBranch]
  rw [hDist, evalDist_bool_coin_eq_abs_sub fBranch]

private theorem sum_range_truncate {m N : ℕ} (hLe : m ≤ N) (f : ℕ → ℝ)
    (hZero : ∀ i, m ≤ i → i < N → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range m, f i := by
  have hSplit : N = m + (N - m) := (Nat.add_sub_of_le hLe).symm
  rw [hSplit, Finset.sum_range_add]
  have hTail : ∑ x ∈ Finset.range (N - m), f (m + x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxLt := Finset.mem_range.mp hx
    exact hZero (m + x) (Nat.le_add_right m x) (by omega)
  rw [hTail, add_zero]

private theorem sum_range_split3 (a b c : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (a + b + c), f i =
      ∑ i ∈ Finset.range a, f i +
      ∑ i ∈ Finset.range b, f (a + i) +
      ∑ i ∈ Finset.range c, f (a + b + i) := by
  rw [Finset.sum_range_add, Finset.sum_range_add]

/-- Exact `.toReal` clamping-ratio identity when `0 < intArmMA S b + intArmMS S b + intArmMB S b`. -/
theorem prfHmacM5_1KeyKindDslAdv_prfHmac_scale_toReal (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b)
    (hPos : 0 < intArmMA S b + intArmMS S b + intArmMB S b) :
    (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal =
      (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ) / (2 * (S.N_sess_tot : ℝ))) *
        (PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)).toReal := by
  set mA := intArmMA S b
  set mS := intArmMS S b
  set mB := intArmMB S b
  set M := mA + mS + mB
  have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
  have hmALe : mA ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hmSLe : mS ≤ S.N_send_tot := Nat.min_le_right _ _
  have hmBLe : mB ≤ S.N_recv_tot := Nat.min_le_right _ _
  have h2Pos : 0 < 2 * S.N_sess_tot := by omega
  have hMRPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hPos
  have h2RPos : (0 : ℝ) < 2 * (S.N_sess_tot : ℝ) := by
    have : (0 : ℝ) < ((2 * S.N_sess_tot : ℕ) : ℝ) := by exact_mod_cast h2Pos
    simpa [Nat.cast_mul] using this
  let armFull (idx : ℕ) : OracleComp PrfHmacSimSpec Bool :=
    if idx < S.N_sess_tot then prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
    else if idx < S.N_sess_tot + S.N_send_tot then prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
    else if idx < 2 * S.N_sess_tot then prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
    else pure false
  let armClamp (idx : ℕ) : OracleComp PrfHmacSimSpec Bool :=
    if idx < mA then prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
    else if idx < mA + mS then prfHmacSendTagArm S (idx - mA) A.1
    else prfHmacBArm S (idx - mA - mS) A.1
  have hFullEq :
      (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal =
        |∑ idx ∈ Finset.range (2 * S.N_sess_tot),
          ((𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) (armFull idx)).run [] >>= fun z => pure z.1] {true}).toReal -
           (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) (armFull idx)).run [] >>= fun z => pure z.1] {true}).toReal)| /
        (2 * (S.N_sess_tot : ℝ)) := by
    have h1 := prfHmac_toReal_eq_abs_sub_index P (2 * S.N_sess_tot) armFull (S.N_recv_tot + 1) (primQueryBudget S b)
    change (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal = _ at h1
    rw [h1, evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos,
      evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      show ((2 * S.N_sess_tot : ℕ) : ℝ) = 2 * (S.N_sess_tot : ℝ) by push_cast; ring,
      abs_of_pos h2RPos]
  have hClampEq :
      (PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)).toReal =
        |∑ idx ∈ Finset.range M,
          ((𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) (armClamp idx)).run [] >>= fun z => pure z.1] {true}).toReal -
           (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) (armClamp idx)).run [] >>= fun z => pure z.1] {true}).toReal)| /
        (M : ℝ) := by
    have hAdvEq : prfHmacM5_1KeyKindDslAdv S b A =
        { run := prfHmacUnif (sampleIndexRange M) >>= armClamp,
          q_prf := S.N_recv_tot + 1, q_prim := primQueryBudget S b } := by
      unfold prfHmacM5_1KeyKindDslAdv
      congr 1
      exact prfHmacM5_1KeyKindProg_eval_eq S b A
    rw [hAdvEq, prfHmac_toReal_eq_abs_sub_index P M armClamp,
      evalDist_sampleIndexRange_bind_true M hPos, evalDist_sampleIndexRange_bind_true M hPos,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hMRPos]
  let diffOf (oa : OracleComp PrfHmacSimSpec Bool) : ℝ :=
    (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) oa).run [] >>= fun z => pure z.1] {true}).toReal -
    (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) oa).run [] >>= fun z => pure z.1] {true}).toReal
  let diffA (r : ℕ) : ℝ := diffOf (prfAfterRun r (aeadMuIntReductionAuthM5_A S b A))
  let diffS (sIdx : ℕ) : ℝ := diffOf (prfHmacSendTagArm S sIdx A.1)
  let diffB (j_mk : ℕ) : ℝ := diffOf (prfHmacBArm S j_mk A.1)
  have hSumFull :
      ∑ idx ∈ Finset.range (2 * S.N_sess_tot),
        ((𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) (armFull idx)).run [] >>= fun z => pure z.1] {true}).toReal -
         (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) (armFull idx)).run [] >>= fun z => pure z.1] {true}).toReal) =
      (∑ r ∈ Finset.range S.N_sess_tot, diffA r) +
      (∑ sIdx ∈ Finset.range S.N_send_tot, diffS sIdx) +
      (∑ j_mk ∈ Finset.range S.N_recv_tot, diffB j_mk) := by
    have hTwo : 2 * S.N_sess_tot = S.N_sess_tot + S.N_send_tot + S.N_recv_tot := by omega
    rw [hTwo, sum_range_split3]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hLt : r < S.N_sess_tot := Finset.mem_range.mp hr
        simp only [armFull, hLt, ↓reduceIte]; rfl
      · refine Finset.sum_congr rfl fun sIdx hs => ?_
        have hLt : sIdx < S.N_send_tot := Finset.mem_range.mp hs
        have h1 : ¬ (S.N_sess_tot + sIdx < S.N_sess_tot) := by omega
        have h2 : S.N_sess_tot + sIdx < S.N_sess_tot + S.N_send_tot := by omega
        have hSub : S.N_sess_tot + sIdx - S.N_sess_tot = sIdx := by omega
        simp only [armFull, h1, h2, hSub, ↓reduceIte]; rfl
    · refine Finset.sum_congr rfl fun j_mk hj => ?_
      have hLt : j_mk < S.N_recv_tot := Finset.mem_range.mp hj
      have h1 : ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot) := by omega
      have h2 : ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot + S.N_send_tot) := by omega
      have h3 : S.N_sess_tot + S.N_send_tot + j_mk < 2 * S.N_sess_tot := by omega
      have hSub : S.N_sess_tot + S.N_send_tot + j_mk - S.N_sess_tot - S.N_send_tot = j_mk := by omega
      simp only [armFull, h1, h2, h3, hSub, ↓reduceIte]; rfl
  have hSumClamp :
      ∑ idx ∈ Finset.range M,
        ((𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P true k) (armClamp idx)).run [] >>= fun z => pure z.1] {true}).toReal -
         (𝒟[sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P false k) (armClamp idx)).run [] >>= fun z => pure z.1] {true}).toReal) =
      (∑ r ∈ Finset.range mA, diffA r) +
      (∑ sIdx ∈ Finset.range mS, diffS sIdx) +
      (∑ j_mk ∈ Finset.range mB, diffB j_mk) := by
    rw [show M = mA + mS + mB from rfl, sum_range_split3]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hLt : r < mA := Finset.mem_range.mp hr
        simp only [armClamp, hLt, ↓reduceIte]; rfl
      · refine Finset.sum_congr rfl fun sIdx hs => ?_
        have hLt : sIdx < mS := Finset.mem_range.mp hs
        have h1 : ¬ (mA + sIdx < mA) := by omega
        have h2 : mA + sIdx < mA + mS := by omega
        have hSub : mA + sIdx - mA = sIdx := by omega
        simp only [armClamp, h1, h2, hSub, ↓reduceIte]; rfl
    · refine Finset.sum_congr rfl fun j_mk hj => ?_
      have h1 : ¬ (mA + mS + j_mk < mA) := by omega
      have h2 : ¬ (mA + mS + j_mk < mA + mS) := by omega
      have hSub : mA + mS + j_mk - mA - mS = j_mk := by omega
      simp only [armClamp, h1, h2, hSub, ↓reduceIte]; rfl
  have hTruncA : ∑ r ∈ Finset.range S.N_sess_tot, diffA r = ∑ r ∈ Finset.range mA, diffA r := by
    refine sum_range_truncate hmALe diffA fun r hrGe hrLt => ?_
    have hGeQ : b.q_total ≤ r := by
      have : min b.q_total S.N_sess_tot ≤ r := hrGe
      omega
    have hEq := prfFull_exp_eq_of_right_zero P _ (isQueryBoundP_prfAfterRun_muA_right_zero S b A r hGeQ)
    change (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P true k) (prfAfterRun r (aeadMuIntReductionAuthM5_A S b A))).run [] >>= fun z => pure z.1] {true}).toReal -
      (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P false k) (prfAfterRun r (aeadMuIntReductionAuthM5_A S b A))).run [] >>= fun z => pure z.1] {true}).toReal = 0
    rw [hEq, sub_self]
  have hTruncS : ∑ sIdx ∈ Finset.range S.N_send_tot, diffS sIdx = ∑ sIdx ∈ Finset.range mS, diffS sIdx := by
    refine sum_range_truncate hmSLe diffS fun sIdx hsGe hsLt => ?_
    have hGeQ : b.q_total ≤ sIdx := by
      have : min b.q_total S.N_send_tot ≤ sIdx := hsGe
      omega
    have hEq := prfFull_exp_eq_of_right_zero P _ (isQueryBoundP_prfHmacSendTagArm_right_zero S b A sIdx hGeQ)
    change (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P true k) (prfHmacSendTagArm S sIdx A.1)).run [] >>= fun z => pure z.1] {true}).toReal -
      (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P false k) (prfHmacSendTagArm S sIdx A.1)).run [] >>= fun z => pure z.1] {true}).toReal = 0
    rw [hEq, sub_self]
  have hTruncB : ∑ j_mk ∈ Finset.range S.N_recv_tot, diffB j_mk = ∑ j_mk ∈ Finset.range mB, diffB j_mk := by
    refine sum_range_truncate hmBLe diffB fun j_mk hjGe hjLt => ?_
    have hGeQ : b.q_total ≤ j_mk := by
      have : min b.q_total S.N_recv_tot ≤ j_mk := hjGe
      omega
    have hEq := prfFull_exp_eq_of_right_zero P _ (isQueryBoundP_prfHmacBArm_right_zero S b A j_mk hGeQ)
    change (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P true k) (prfHmacBArm S j_mk A.1)).run [] >>= fun z => pure z.1] {true}).toReal -
      (𝒟[sampleBytes32 >>= fun k =>
        (simulateQ (prfFullImpl P false k) (prfHmacBArm S j_mk A.1)).run [] >>= fun z => pure z.1] {true}).toReal = 0
    rw [hEq, sub_self]
  rw [hFullEq, hClampEq, hSumFull, hSumClamp, hTruncA, hTruncS, hTruncB]
  have hMNe : (M : ℝ) ≠ 0 := ne_of_gt hMRPos
  field_simp [hMNe]

/-- Exact `ℝ≥0∞` clamping-ratio identity when `0 < intArmMA S b + intArmMS S b + intArmMB S b`. -/
theorem prfHmacM5_1KeyKindDslAdv_prfHmac_scale (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b)
    (hPos : 0 < intArmMA S b + intArmMS S b + intArmMB S b) :
    PrfHmac P (prfHmacReductionAuthM5 S b A) =
      (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ≥0∞) / (2 * (S.N_sess_tot : ℝ≥0∞))) *
        PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A) := by
  have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
  have hmALe : intArmMA S b ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hmSLe : intArmMS S b ≤ S.N_send_tot := Nat.min_le_right _ _
  have hmBLe : intArmMB S b ≤ S.N_recv_tot := Nat.min_le_right _ _
  have h2Pos : 0 < 2 * S.N_sess_tot := by omega
  have hDenNe0 : (2 * (S.N_sess_tot : ℝ≥0∞)) ≠ 0 := by
    have : ((2 * S.N_sess_tot : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h2Pos)
    simpa [Nat.cast_mul] using this
  have hDenNeTop : (2 * (S.N_sess_tot : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
  have hRatioNeTop :
      (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ≥0∞) / (2 * (S.N_sess_tot : ℝ≥0∞))) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hDenNe0
  have hRhsNeTop :
      (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ≥0∞) / (2 * (S.N_sess_tot : ℝ≥0∞))) *
        PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A) ≠ ⊤ :=
    ENNReal.mul_ne_top hRatioNeTop (PrfHmac_ne_top P _)
  rw [← ENNReal.toReal_eq_toReal_iff' (PrfHmac_ne_top P _) hRhsNeTop,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  exact prfHmacM5_1KeyKindDslAdv_prfHmac_scale_toReal S b P A hPos

/-- Unconditional advantage upper bound: the unclamped 3-arm `prfHmacReductionAuthM5` advantage is
    bounded above by the clamped kind-split `prfHmacM5_1KeyKindDslAdv` advantage. -/
theorem prfHmacM5_1KeyKindDslAdv_prfHmac_le (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b) :
    PrfHmac P (prfHmacReductionAuthM5 S b A) ≤
      PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A) := by
  by_cases hPos : 0 < intArmMA S b + intArmMS S b + intArmMB S b
  · rw [← ENNReal.toReal_le_toReal (PrfHmac_ne_top P _) (PrfHmac_ne_top P _),
      prfHmacM5_1KeyKindDslAdv_prfHmac_scale_toReal S b P A hPos]
    have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
    have hmALe : intArmMA S b ≤ S.N_sess_tot := Nat.min_le_right _ _
    have hmSLe : intArmMS S b ≤ S.N_send_tot := Nat.min_le_right _ _
    have hmBLe : intArmMB S b ≤ S.N_recv_tot := Nat.min_le_right _ _
    have hMLe : intArmMA S b + intArmMS S b + intArmMB S b ≤ 2 * S.N_sess_tot := by omega
    have h2RPos : (0 : ℝ) < 2 * (S.N_sess_tot : ℝ) := by
      have h2Pos : 0 < 2 * S.N_sess_tot := by omega
      have : (0 : ℝ) < ((2 * S.N_sess_tot : ℕ) : ℝ) := by exact_mod_cast h2Pos
      simpa [Nat.cast_mul] using this
    have hRatioLe :
        (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ) / (2 * (S.N_sess_tot : ℝ))) ≤ 1 := by
      rw [div_le_one h2RPos]
      have : ((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ) ≤ ((2 * S.N_sess_tot : ℕ) : ℝ) := by
        exact_mod_cast hMLe
      simpa [Nat.cast_mul] using this
    calc (((intArmMA S b + intArmMS S b + intArmMB S b : ℕ) : ℝ) / (2 * (S.N_sess_tot : ℝ))) *
          (PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)).toReal
        ≤ 1 * (PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)).toReal :=
          mul_le_mul_of_nonneg_right hRatioLe ENNReal.toReal_nonneg
      _ = (PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A)).toReal := one_mul _
  · have hMZero : intArmMA S b + intArmMS S b + intArmMB S b = 0 := by omega
    have hFull0 : IsQueryBoundP (prfHmacReductionAuthM5 S b A).run (fun q => q.isRight = true) 0 := by
      unfold prfHmacReductionAuthM5; dsimp only
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun idx _ => ?_
      have hCases : b.q_total = 0 ∨ S.N_sess_tot = 0 := by
        have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
        have : min b.q_total S.N_sess_tot = 0 := by
          change intArmMA S b = 0; omega
        omega
      rcases hCases with hQ0 | hS0
      · split_ifs
        · exact isQueryBoundP_prfAfterRun_muA_right_zero S b A idx (by omega)
        · exact isQueryBoundP_prfHmacSendTagArm_right_zero S b A (idx - S.N_sess_tot) (by omega)
        · exact isQueryBoundP_prfHmacBArm_right_zero S b A (idx - S.N_sess_tot - S.N_send_tot) (by omega)
        · exact isQueryBoundP_pure _ false 0
      · have hSend0 : S.N_send_tot = 0 := by
          have : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl; omega
        simp only [hS0, hSend0, Nat.mul_zero, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte]
        exact isQueryBoundP_pure _ false 0
    rw [prfHmac_eq_zero_of_right_zero P (prfHmacReductionAuthM5 S b A) hFull0]
    exact zero_le

/-- Exact `PrfHmac` advantage equality when the query budget covers all `S.N_sess_tot` sessions
    (`S.N_sess_tot ≤ b.q_total`). -/
theorem prfHmacM5_1KeyKindDslAdv_prfHmac_eq_of_le (S : Setup) (b : QueryBudget)
    (P : Primitives) (A : BoundedAdv (AuthAdversary S) b)
    (hLe : S.N_sess_tot ≤ b.q_total) :
    PrfHmac P (prfHmacReductionAuthM5 S b A) =
      PrfHmac P (prfHmacM5_1KeyKindDslAdv S b A) := by
  have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
  have hmA : intArmMA S b = S.N_sess_tot := Nat.min_eq_right hLe
  have hmS : intArmMS S b = S.N_send_tot := Nat.min_eq_right (by omega)
  have hmB : intArmMB S b = S.N_recv_tot := Nat.min_eq_right (by omega)
  have hM : intArmMA S b + intArmMS S b + intArmMB S b = 2 * S.N_sess_tot := by omega
  rcases Nat.eq_zero_or_pos S.N_sess_tot with hS0 | hSPos
  · have hFull0 : IsQueryBoundP (prfHmacReductionAuthM5 S b A).run (fun q => q.isRight = true) 0 := by
      unfold prfHmacReductionAuthM5; dsimp only
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun idx _ => ?_
      have hSend0 : S.N_send_tot = 0 := by omega
      simp only [hS0, hSend0, Nat.mul_zero, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte]
      exact isQueryBoundP_pure _ false 0
    have hClamp0 : IsQueryBoundP (prfHmacM5_1KeyKindDslAdv S b A).run (fun q => q.isRight = true) 0 := by
      change IsQueryBoundP ((prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ())
        (fun q => q.isRight = true) 0
      rw [prfHmacM5_1KeyKindProg_eval_eq]
      unfold prfHmacM5ClampedRun; dsimp only
      refine isQueryBoundP_bind_zero (isQueryBoundP_embedPrim_right _) fun idx _ => ?_
      have hSend0 : S.N_send_tot = 0 := by omega
      have hRecv0 : S.N_recv_tot = 0 := by omega
      have hR0 : intArmMA S b = 0 ∧ intArmMS S b = 0 ∧ intArmMB S b = 0 := by omega
      simp only [hR0.1, hR0.2.1, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      exact isQueryBoundP_prfHmacBArm_right_zero_of_recv_zero S hRecv0 idx A.1
    rw [prfHmac_eq_zero_of_right_zero P _ hFull0, prfHmac_eq_zero_of_right_zero P _ hClamp0]
  · have hPos : 0 < intArmMA S b + intArmMS S b + intArmMB S b := by omega
    rw [prfHmacM5_1KeyKindDslAdv_prfHmac_scale S b P A hPos, hM]
    have h2Ne0 : (2 * (S.N_sess_tot : ℝ≥0∞)) ≠ 0 := by
      have : ((2 * S.N_sess_tot : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_mul] using this
    have h2NeTop : (2 * (S.N_sess_tot : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
    rw [show ((2 * S.N_sess_tot : ℕ) : ℝ≥0∞) = 2 * (S.N_sess_tot : ℝ≥0∞) by push_cast; rfl,
      ENNReal.div_self h2Ne0 h2NeTop, one_mul]

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound
