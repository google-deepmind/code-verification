/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthGapDhHopB1 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB1
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
public import VCVio.EvalDist.Monad.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Zero-slot lemma for the clamped one-key `Auth` `KemShCr` reduction

The `KemShCr` reduction for one-key `Auth` guesses a target send slot. Every recorded
initiator KEM record has `sendIdx < sendCount`, and `sendCount` grows by at most one per game
query. For a `q_total`-bounded adversary, slots `s ≥ q_total` therefore never carry a bad
`KemShCr` record. This file proves:

* `badKemShCrProbAuthAt1Key_eq_zero_of_le`: slot `idx % N_send_tot ≥ q_total` has bad
  probability `0`;
* `sum_range_mul_div_mod_clamp`: a double-sum over `n * m` indices collapses to `n * M` when all
  slots `j ≥ M` contribute zero;
* `badKemShCrProbAuth_le_sum_clamp1Key`: the bad event is bounded by the sum over the clamped
  `N_spk_tot * min q_total N_send_tot` index range.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-- Invariant on `KemShCr` simulation states: every initiator KEM record has a send index below
the current send counter. -/
def InitRecsBelowSendCount {S : Setup} {Base : Type} (hst : ShCrState S Base) : Prop :=
  ∀ i ∈ hst.initKemRecs, i.sendIdx < hst.sendCount

private theorem liftShCrBase_countStep {S : Setup} {Base α : Type}
    (m : StateT Base ProbComp α) (hst : ShCrState S Base) (hInv : InitRecsBelowSendCount hst) :
    ∀ x ∈ support ((liftShCrBase m).run hst),
      InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  intro x hx
  simp only [liftShCrBase, StateT.run, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, _, hx⟩
  simp only [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨hInv, Nat.le_succ _⟩

private theorem runShCrInitiate4_countStep {S : Setup} {Base Resp U : Type} (P : Primitives)
    (getPrincipals : Base → List (Nat × PrincipalEntry))
    (noneResp : Resp)
    (preCheck : Base → Option U)
    (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (hst : ShCrState S Base) (hInv : InitRecsBelowSendCount hst) :
    ∀ x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run
      hst),
      InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  intro x hx
  rcases mem_support_runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase hst x
    hx with
    ⟨rfl, _⟩ | ⟨_, _, _, rfl | ⟨_, _, _, ss, kemCt, out, _, rfl⟩⟩
  · exact ⟨hInv, Nat.le_succ _⟩
  · refine ⟨fun i hi => ?_, le_rfl⟩
    exact Nat.lt_succ_of_lt (hInv i hi)
  · rcases applyShCrFinish_send sid bundle.pqspkB ss kemCt hst out with ⟨hcnt, hInit⟩
    refine ⟨fun i hi => ?_, le_of_eq hcnt⟩
    rw [hcnt]
    rcases hInit i hi with hi_old | ⟨hidx, _⟩
    · exact Nat.lt_succ_of_lt (hInv i hi_old)
    · rw [hidx]; exact Nat.lt_succ_self _

private theorem runShCrAcceptGeneric_countStep {S : Setup} {Base Resp : Type} (P : Primitives)
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (isNoneResp : Resp → Bool)
    (baseAccept : StateT Base ProbComp Resp)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr)
    (hst : ShCrState S Base) (hInv : InitRecsBelowSendCount hst) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  intro x hx
  rcases runShCrAcceptGeneric_sendStep P getBundles isNoneResp baseAccept k j hdr hst x hx with
    ⟨h1, h2⟩
  refine ⟨fun i hi => ?_, by omega⟩
  rw [h1]; rw [h2] at hi; exact hInv i hi

/-- One step of the non-embedding one-key `Auth` `KemShCr` simulator preserves
`InitRecsBelowSendCount` and increases `sendCount` by at most one. -/
theorem pqxdhAuthShCrSimImpl_false_countStep1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthShCrState S) (hInv : InitRecsBelowSendCount hst) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key false S P q).run hst),
      InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  cases q with
  | genSPK u j =>
    intro x hx
    change x ∈ support ((runShCrGenSPKGeneric false P AuthState.principals AuthState.spkBundles
      (fun st bs => { st with spkBundles := bs }) AuthResponse.noneResp AuthResponse.bundleResp u
        j).run hst) at hx
    rw [runShCrGenSPKGeneric_false_run] at hx
    exact liftShCrBase_countStep _ hst hInv x hx
  | sendOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact runShCrInitiate4_countStep P AuthState.principals AuthResponse.noneResp
        (preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1) (.sendOPK u i) bundle
        (finishAuthSimBase S P (.sendOPK u i) bundle m0 m1) hst hInv
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro x hx; subst hx; exact ⟨hInv, Nat.le_succ _⟩
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact runShCrInitiate4_countStep P AuthState.principals AuthResponse.noneResp
        (preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1) (.sendNoOPK u i) bundle
        (finishAuthSimBase S P (.sendNoOPK u i) bundle m0 m1) hst hInv
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro x hx; subst hx; exact ⟨hInv, Nat.le_succ _⟩
  | recvOPK k j o msg =>
    exact runShCrAcceptGeneric_countStep P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P (.recvOPK k j o msg)) k j msg.hdr hst hInv
  | recvNoOPK k j l msg =>
    exact runShCrAcceptGeneric_countStep P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P (.recvNoOPK k j l msg)) k j msg.hdr hst hInv
  | initPrin u => exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.initPrin u)) hst hInv
  | corruptIK u => exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.corruptIK u)) hst hInv
  | genOPK u j o => exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.genOPK u j o)) hst hInv
  | roQuery secrets =>
    exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.roQuery secrets)) hst hInv
  | roRootQuery rk dh =>
    exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.roRootQuery rk dh)) hst hInv
  | revealDhSecrets =>
    exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P .revealDhSecrets) hst hInv
  | registerKey sk =>
    exact liftShCrBase_countStep (pqxdhAuthSimImpl1Key S P (.registerKey sk)) hst hInv

/-- Running the non-embedding one-key `Auth` `KemShCr` simulator on an adversary that makes at
most `n` game queries preserves `InitRecsBelowSendCount` and increases `sendCount` by at most
`n`. -/
theorem simulateQ_pqxdhAuthShCrSimImpl_false_count1Key {S : Setup} (P : Primitives)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (n : Nat)
    (hBound : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n)
    (hst : AuthShCrState S) (hInv : InitRecsBelowSendCount hst) (x : α × AuthShCrState S)
    (hx : x ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthShCrState S) ProbComp) +
        pqxdhAuthShCrSimImpl1Key false S P) oa).run hst)) :
    InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + n := by
  induction oa using OracleComp.inductionOn generalizing n hst x with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
    exact ⟨hInv, Nat.le_add_right _ _⟩
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hBound
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      have hG : isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = false := rfl
      have hCont : OracleComp.IsQueryBoundP (k u) (fun q => isGameQuery q = true) n := by
        simpa only [hG, Bool.false_eq_true, ↓reduceIte] using hBound.2 u
      exact ih u n hCont hst hInv x hx
    | inr gq =>
      rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
      rcases pqxdhAuthShCrSimImpl_false_countStep1Key S P gq hst hInv y hy with ⟨hInvy, hCnty⟩
      have hG : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
      have hPos : 0 < n := (hBound.1).resolve_left (not_not.mpr hG)
      have hCont : OracleComp.IsQueryBoundP (k y.1) (fun q => isGameQuery q = true) (n - 1) := by
        simpa [hG] using hBound.2 y.1
      rcases ih y.1 (n - 1) hCont y.2 hInvy x hx with ⟨hInvx, hCntx⟩
      exact ⟨hInvx, by omega⟩

/-- Every initiator KEM record produced by the non-embedding one-key simulator against a
`q`-game-query-bounded adversary has send index `< q`. -/
theorem runAuthShCrSim1Key_sendIdx_lt (S : Setup) (P : Primitives) (q : Nat)
    (A : AuthAdversary S)
    (hA : OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) q)
    (t : Bool × Bool × AuthShCrState S) (ht : t ∈ support (runAuthShCrSim1Key S P A)) :
    ∀ i ∈ t.2.2.initKemRecs, i.sendIdx < q := by
  unfold runAuthShCrSim1Key at ht
  simp only [MonadAttach.mem_support_bind] at ht
  obtain ⟨secb, -, ⟨b', fh⟩, hx, ht⟩ := ht
  simp only [support_pure, Set.mem_singleton_iff] at ht
  subst ht
  have hInv0 : InitRecsBelowSendCount ({ base := AuthState.empty S secb } : AuthShCrState S) :=
    fun i hi => by simp at hi
  obtain ⟨hInv, hCnt⟩ := simulateQ_pqxdhAuthShCrSimImpl_false_count1Key P A.run q hA _ hInv0 _ hx
  have hCnt0 : ({ base := AuthState.empty S secb } : AuthShCrState S).sendCount = 0 := rfl
  rw [hCnt0, Nat.zero_add] at hCnt
  intro i hi
  have := hInv i hi
  dsimp only at this hCnt ⊢
  omega

/-- Zero-slot lemma: for an adversary making at most `q` game queries, send slots
`idx % N_send_tot ≥ q` never carry a bad `KemShCr` record. -/
theorem badKemShCrProbAuthAt1Key_eq_zero_of_le (S : Setup) (P : Primitives) (idx q : Nat)
    (A : AuthAdversary S)
    (hA : OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) q)
    (hle : q ≤ idx % S.N_send_tot) :
    badKemShCrProbAuthAt1Key S P idx A = 0 := by
  unfold badKemShCrProbAuthAt1Key
  have hZero :
      𝒟[runAuthShCrSim1Key S P A >>= fun (_, _, finalHst) =>
        (pure (hasBadKemShCrRecordsAt S P idx finalHst.initKemRecs finalHst.recvKemRecs) :
          ProbComp Bool)] =
      𝒟[runAuthShCrSim1Key S P A >>= fun _ => (pure false : ProbComp Bool)] := by
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ (fun t ht => ?_)
    have hlt := runAuthShCrSim1Key_sendIdx_lt S P q A hA t ht
    rcases t with ⟨_, _, fh⟩
    dsimp only at hlt ⊢
    rw [hasBadKemShCrRecordsAt_eq_false_of_forall_ne S P idx _ _
      (fun i hi heq => by have := hlt i hi; omega)]
  rw [hZero, OracleComp.evalDist_bind_const]
  simp [evalDist_pure]

/-- Row/column decomposition of a range of `n * m` indices. -/
theorem sum_range_mul_div_mod' (n m : Nat) (hm : 0 < m) (f : Nat → Nat → ℝ) :
    (∑ idx ∈ Finset.range (n * m), f (idx / m) (idx % m)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1; refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [Nat.add_comm (k * m) j, Nat.add_mul_div_right j k hm, Nat.div_eq_of_lt hj_lt,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]

/-- Clamped row/column decomposition: if every column `j` with `M ≤ j < m` contributes zero,
the `n * m` index sum equals the `n * M` index sum. -/
theorem sum_range_mul_div_mod_clamp (n m M : Nat) (hMm : M ≤ m) (f : Nat → Nat → ℝ)
    (hZero : ∀ i < n, ∀ j, M ≤ j → j < m → f i j = 0) :
    (∑ idx ∈ Finset.range (n * m), f (idx / m) (idx % m)) =
      ∑ idx ∈ Finset.range (n * M), f (idx / M) (idx % M) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    have hM0 : M = 0 := Nat.le_zero.mp hMm
    subst hM0; simp
  rw [sum_range_mul_div_mod' n m hm f]
  have hCol : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range m, f i j = ∑ j ∈ Finset.range M, f i j := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [← Finset.sum_range_add_sum_Ico _ hMm]
    have hIco : ∑ j ∈ Finset.Ico M m, f i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        exact hZero i hi' j h1 h2)
    rw [hIco, add_zero]
  rw [Finset.sum_congr rfl hCol]
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; simp
  · exact (sum_range_mul_div_mod' n M hMpos f).symm

/-- Clamped union bound: for a `q_total`-bounded adversary, the bad `KemShCr` event is bounded
by the sum over the clamped index range `N_spk_tot * min q_total N_send_tot`, where clamped index
`idx` targets SPK bundle `idx / M` and send slot `idx % M`. -/
theorem badKemShCrProbAuth_le_sum_clamp1Key (S : Setup) (P : Primitives) (q : Nat)
    (A : AuthAdversary S)
    (hA : OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) q) :
    badKemShCrProbAuth1Key S P A ≤
      ∑ idx ∈ Finset.range (S.N_spk_tot * min q S.N_send_tot),
        badKemShCrProbAuthAt1Key S P
          ((idx / min q S.N_send_tot) * S.N_send_tot + idx % min q S.N_send_tot) A := by
  refine (badKemShCrProbAuth_le_sum1Key S P A).trans (le_of_eq ?_)
  let f : Nat → Nat → ℝ := fun i j => badKemShCrProbAuthAt1Key S P (i * S.N_send_tot + j) A
  rcases Nat.eq_zero_or_pos S.N_send_tot with hm0 | hm
  · simp [hm0]
  have hLHS : ∀ idx, badKemShCrProbAuthAt1Key S P idx A =
      f (idx / S.N_send_tot) (idx % S.N_send_tot) := by
    intro idx; simp only [f]; rw [Nat.mul_comm, Nat.div_add_mod]
  rw [Finset.sum_congr rfl (fun idx _ => hLHS idx)]
  refine sum_range_mul_div_mod_clamp S.N_spk_tot S.N_send_tot (min q S.N_send_tot)
    (Nat.min_le_right _ _) f (fun i _ j hj1 hj2 => ?_)
  simp only [f]
  refine badKemShCrProbAuthAt1Key_eq_zero_of_le S P _ q A hA ?_
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]
  omega

end Proofs.SignalPqxdh.Security
