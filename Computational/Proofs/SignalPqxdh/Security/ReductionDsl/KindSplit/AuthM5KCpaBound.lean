/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Semantic Query Bounds and Clamped Advantage Transfer for `AuthM5KCpa`

Proves for the Audit M5 kind-split two-stage `AeadIndCpa` reduction `aeadCpaM5_1KeyKindProg`:
- `aeadCpaM5_1KeyKindAdv_bounded`: semantic query-budget compliance `(aeadCpaM5_1KeyKindAdv S b A).Bounded`,
- `aeadCpaM5_1KeyKind_le`: dead-slot clamping advantage transfer for ALL `P : Primitives`:
  `AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤ AeadIndCpa P (aeadCpaM5_1KeyKindAdv S b A)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open MeasureTheory (measure_ne_top lintegral_fintype)
open _root_.SignalPqxdh (Setup QueryBudget Bytes Primitives AuthQuery AuthResponse AuthAdversary
  BoundedAdv PrimBaseSpec authSpec isGameQuery isPrimQuery₀
  AeadIndCpaAdv aeadIndCpaExp AeadIndCpa sampleMessageKeys80 primBaseImpl
  authPrimIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security (primQueryBudget embedUnif simulateQ_embedUnif
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5CpaState AuthM5CpaPauseData AuthM5CpaAdvState
  finishPreparedSendCpaNormalPrim cpaNormalStepPrim cpaChooseStepPrim
  runCpaChooseM5 cpaDistM5Prim aeadCpaReductionAuthM5_1Key
  evalDist_bool_coin_eq_abs_sub evalDist_sampleIndexRange_bind_true)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  aeadCpaM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost (
  aeadCpaM5_1KeyKindProg_q_prim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSim (
  aeadCpaM5_1KeyKindAdv aeadCpaReductionAuthM5_1Key_clamped
  aeadCpaM5_1KeyKindProg_aeadIndCpaExp_eq)

/-! ## Section 1: Semantic Query-Budget Compliance -/

/-- Semantic query-budget compliance for `aeadCpaM5_1KeyKindAdv S b A`. -/
theorem aeadCpaM5_1KeyKindAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadCpaM5_1KeyKindAdv S b A).Bounded := by
  have hTot := aeadCpaM5_1KeyKindProg_q_prim S b
  unfold _root_.ReductionDsl.TwoStageCostedReduction.totalQueries at hTot
  have hw : ∀ g x, isPrimQuery₀ (pqAuthPrimIface.enc g x) = true →
      1 ≤ authPrimIfacePrimQueryWeight g := fun _ _ _ => Nat.le_refl 1
  have hU : ∀ n, (pqAuthPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec)
      (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)
  refine ⟨?_, fun st c? => ?_⟩
  · have h1 := (aeadCpaM5_1KeyKindProg S b).eval1_queryBound
      (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      hw hU (fun _ => A.1.run) () b.q_total false
    refine (isQueryBoundP_bind h1 fun r _ =>
      isQueryBoundP_pure (fun q => isPrimQuery₀ q = true)
        (r.1.1, r.1.2.1, r.1.2.2, r.2) 0).mono ?_
    change _ ≤ primQueryBudget S b
    generalize (aeadCpaM5_1KeyKindProg S b).init.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).handlePre.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).handlePost.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).chDone.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).resume.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).finish.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hTot ⊢
    have hMaxH : qPre ≤ max qPre qPost := le_max_left _ _
    have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
    have hMaxDR : qDone ≤ max qDone qRes := le_max_left _ _
    omega
  · have h2 := (aeadCpaM5_1KeyKindProg S b).eval2_queryBound
      (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      hw hU st c? b.q_total false
    refine h2.mono ?_
    change _ ≤ primQueryBudget S b
    generalize (aeadCpaM5_1KeyKindProg S b).init.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).handlePre.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).handlePost.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).chDone.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).resume.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hTot ⊢
    generalize (aeadCpaM5_1KeyKindProg S b).finish.queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hTot ⊢
    have hMaxH : qPost ≤ max qPre qPost := le_max_right _ _
    have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
    have hMaxDR : qRes ≤ max qDone qRes := le_max_right _ _
    omega

/-! ## Section 2: Dead-Slot Invariance for `runCpaChooseM5` -/

private theorem finishPreparedSendCpaNormalPrim_sendCount {S : Setup}
    (p : _root_.Proofs.SignalPqxdh.Security.PreparedAuthM5Send S) (s : AuthM5CpaState S)
    {r : AuthResponse × AuthM5CpaState S}
    (hr : r ∈ support (finishPreparedSendCpaNormalPrim p s)) :
    r.2.sendCount = s.sendCount + 1 := by
  unfold finishPreparedSendCpaNormalPrim at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨ckP, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; rfl

private theorem cpaNormalStepPrim_sendCount_le {S : Setup} (idx : ℕ) (q : AuthQuery S)
    (s : AuthM5CpaState S) {r : AuthResponse × AuthM5CpaState S}
    (hr : r ∈ support (cpaNormalStepPrim S idx q s)) :
    r.2.sendCount ≤ s.sendCount + 1 := by
  cases q with
  | sendOPK u i bu m0 m1 =>
    unfold cpaNormalStepPrim at hr; dsimp only at hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
      | some p => exact le_of_eq (finishPreparedSendCpaNormalPrim_sendCount p s hr)
  | sendNoOPK u i bu m0 m1 =>
    unfold cpaNormalStepPrim at hr; dsimp only at hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
      | some p => exact le_of_eq (finishPreparedSendCpaNormalPrim_sendCount p s hr)
  | recvOPK k j o msg =>
    unfold cpaNormalStepPrim at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
    cases p? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Nat.le_succ _
    | some p =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, rfl⟩; exact Nat.le_succ _
  | recvNoOPK k j l msg =>
    unfold cpaNormalStepPrim at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, _, hr⟩
    cases p? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Nat.le_succ _
    | some p =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, rfl⟩; exact Nat.le_succ _
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold cpaNormalStepPrim at hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; exact Nat.le_succ _

private theorem cpaChooseStepPrim_dead_slot {S : Setup} (idx : ℕ) (q : AuthQuery S)
    (s : AuthM5CpaState S) (hLt : s.sendCount < idx)
    {out : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)}
    (hout : out ∈ support (cpaChooseStepPrim S idx q s)) :
    ∃ resp s', out = .inl (resp, s') ∧ s'.sendCount ≤ s.sendCount + 1 := by
  have hNe : (s.sendCount == idx) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
  cases q with
  | sendOPK u i bu m0 m1 =>
    unfold cpaChooseStepPrim at hout
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hout
    rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hout
    rcases hout with ⟨r, hr, hout⟩
    rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨r.1, r.2, rfl, cpaNormalStepPrim_sendCount_le idx (.sendOPK u i bu m0 m1) s hr⟩
  | sendNoOPK u i bu m0 m1 =>
    unfold cpaChooseStepPrim at hout
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hout
    rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hout
    rcases hout with ⟨r, hr, hout⟩
    rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨r.1, r.2, rfl, cpaNormalStepPrim_sendCount_le idx (.sendNoOPK u i bu m0 m1) s hr⟩
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
  | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold cpaChooseStepPrim at hout; dsimp only at hout
    rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hout
    rcases hout with ⟨r, hr, hout⟩
    rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨r.1, r.2, rfl, cpaNormalStepPrim_sendCount_le idx _ s hr⟩

/-- If `s.sendCount + n ≤ idx`, `runCpaChooseM5` never reaches send slot `idx` and therefore
    never pauses: every leaf in its support is `([], [], [], .done secb b' mst)`. -/
private theorem runCpaChooseM5_dead_slot {S : Setup} (qTot idx : ℕ) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (n : ℕ) (hn : n ≤ qTot)
      (hB : oa.IsQueryBoundP (fun q => isGameQuery q = true) n)
      (s : AuthM5CpaState S),
      s.sendCount + n ≤ idx →
      ∀ r ∈ support (runCpaChooseM5 S qTot idx secb oa n hn hB s),
        r.1 = [] ∧ r.2.1 = [] ∧ r.2.2.1 = [] ∧
          ∃ b' mst, r.2.2.2 = .done secb b' mst := by
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro n hn hB s _ r hr
    simp only [runCpaChooseM5, construct_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, b', s.mst, rfl⟩
  | query_bind q k ih =>
    intro n hn hB s hDead r hr
    have hB' := hB; rw [isQueryBoundP_query_bind_iff] at hB'
    rcases q with uq | gq
    · change r ∈ support (embedUnif _ >>= fun u => runCpaChooseM5 S qTot idx secb (k u) n hn _ s) at hr
      rw [mem_support_bind_iff] at hr
      rcases hr with ⟨u, _, hr⟩
      exact ih u n hn _ s hDead r hr
    · have hPos : 0 < n := hB'.1.elim (fun h => False.elim (h rfl)) id
      have hLt : s.sendCount < idx := by omega
      change r ∈ support (cpaChooseStepPrim S idx gq s >>= fun res => _) at hr
      rw [mem_support_bind_iff] at hr
      rcases hr with ⟨res, hres, hr⟩
      obtain ⟨resp, s', rfl, hSC'⟩ := cpaChooseStepPrim_dead_slot idx gq s hLt hres
      exact ih resp (n - 1) (by omega) _ s' (by omega) r hr

/-! ## Section 3: Distribution & Clamping Lemmas -/

private theorem mem_support_simulateQ_probComp {ι α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) (oa : OracleComp spec α) :
    ∀ x ∈ support (simulateQ impl oa), x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa using hx
  | query_bind q k ih =>
    intro x hx
    rw [simulateQ_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hx⟩
    exact (mem_support_bind_iff ..).mpr ⟨u, mem_support_query .., ih u x hx⟩

private theorem boolBias_ne_top (mx : ProbComp Bool) : 𝒟[mx].boolBias ≠ ⊤ := by
  unfold MeasureTheory.Measure.boolBias ENNReal.absDiff
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.sub_ne_top (measure_ne_top _ _), ENNReal.sub_ne_top (measure_ne_top _ _)⟩

private theorem evalDist_coin_beq (bit : Bool) :
    𝒟[do let coin ← ($ᵗ Bool); pure (coin == bit)] = 𝒟[$ᵗ Bool] := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩
  refine MeasureTheory.Measure.ext_of_singleton fun x => ?_
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_fintype]
  cases bit <;> cases x <;>
    simp [SampleableType.evalDist_uniformSample_singleton]

/-- Clamping monotonicity for left-or-right coin-distinguishing experiments whose inner family
    `f bit i` is independent of `bit` for every dead slot `i ≥ M`. -/
private theorem boolBias_sampleIndexRange_le_clamped_eq (N M : ℕ) (hMN : M ≤ N)
    (f : Bool → ℕ → ProbComp Bool)
    (hDead : ∀ i, M ≤ i → f true i = f false i) :
    𝒟[do let bit ← $ᵗ Bool; let i ← sampleIndexRange N; let b' ← f bit i; return (b' == bit)].boolBias ≤
    𝒟[do let bit ← $ᵗ Bool; let i ← sampleIndexRange M; let b' ← f bit i; return (b' == bit)].boolBias := by
  by_cases hEq : M = N
  · subst hEq; exact le_rfl
  · have hNPos : 0 < N := by omega
    have hL :
        (𝒟[do let bit ← $ᵗ Bool; let i ← sampleIndexRange N; let b' ← f bit i; return (b' == bit)].boolBias).toReal =
        |(∑ i ∈ Finset.range N, (𝒟[f true i] {true}).toReal) / (N : ℝ) -
         (∑ i ∈ Finset.range N, (𝒟[f false i] {true}).toReal) / (N : ℝ)| := by
      have h1 := evalDist_bool_coin_eq_abs_sub (fun bit => sampleIndexRange N >>= f bit)
      simpa only [bind_assoc, evalDist_sampleIndexRange_bind_true N hNPos] using h1
    have hDiffEq :
        (∑ i ∈ Finset.range N, (𝒟[f true i] {true}).toReal) -
        (∑ i ∈ Finset.range N, (𝒟[f false i] {true}).toReal) =
        (∑ i ∈ Finset.range M, (𝒟[f true i] {true}).toReal) -
        (∑ i ∈ Finset.range M, (𝒟[f false i] {true}).toReal) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hMN]
      have hZero :
          ∑ i ∈ Finset.Ico M N, ((𝒟[f true i] {true}).toReal - (𝒟[f false i] {true}).toReal) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hDead i (Finset.mem_Ico.mp hi).1, sub_self]
      rw [hZero, add_zero]
    rw [← sub_div, hDiffEq, sub_div] at hL
    by_cases hM0 : M = 0
    · subst hM0
      simp only [Finset.range_zero, Finset.sum_empty, zero_div, sub_self, abs_zero] at hL
      have hZeroL :
          𝒟[do let bit ← $ᵗ Bool; let i ← sampleIndexRange N; let b' ← f bit i; return (b' == bit)].boolBias = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hL |>.resolve_right (boolBias_ne_top _)
      rw [hZeroL]; exact bot_le
    · have hMPos : 0 < M := Nat.pos_of_ne_zero hM0
      have hR :
          (𝒟[do let bit ← $ᵗ Bool; let i ← sampleIndexRange M; let b' ← f bit i; return (b' == bit)].boolBias).toReal =
          |(∑ i ∈ Finset.range M, (𝒟[f true i] {true}).toReal) / (M : ℝ) -
           (∑ i ∈ Finset.range M, (𝒟[f false i] {true}).toReal) / (M : ℝ)| := by
        have h1 := evalDist_bool_coin_eq_abs_sub (fun bit => sampleIndexRange M >>= f bit)
        simpa only [bind_assoc, evalDist_sampleIndexRange_bind_true M hMPos] using h1
      have hNReal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPos
      have hMReal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMPos
      have hRatioLe : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNReal).mpr (Nat.cast_le.mpr hMN)
      have hScale :
          |(∑ i ∈ Finset.range M, (𝒟[f true i] {true}).toReal) / (N : ℝ) -
           (∑ i ∈ Finset.range M, (𝒟[f false i] {true}).toReal) / (N : ℝ)| =
          ((M : ℝ) / (N : ℝ)) *
            |(∑ i ∈ Finset.range M, (𝒟[f true i] {true}).toReal) / (M : ℝ) -
             (∑ i ∈ Finset.range M, (𝒟[f false i] {true}).toReal) / (M : ℝ)| := by
        rw [← abs_of_pos (div_pos hMReal hNReal), ← abs_mul]
        congr 1
        have hMNe : (M : ℝ) ≠ 0 := ne_of_gt hMReal
        field_simp [hMNe]
      refine (ENNReal.toReal_le_toReal (boolBias_ne_top _) (boolBias_ne_top _)).mp ?_
      rw [hL, hR, hScale]
      exact mul_le_of_le_one_left (abs_nonneg _) hRatioLe

/-! ## Section 4: Exported Clamped `AeadIndCpa` Transfer Theorem -/

/-- Advantage transfer for `aeadCpaM5_1KeyKindProg` (holds for ALL `P : Primitives`). -/
theorem aeadCpaM5_1KeyKind_le (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤
      AeadIndCpa P (aeadCpaM5_1KeyKindAdv S b A) := by
  unfold AeadIndCpa
  rw [aeadCpaM5_1KeyKindProg_aeadIndCpaExp_eq P S b A]
  let f (bit : Bool) (idx : ℕ) : ProbComp Bool := do
    let mk ← sampleMessageKeys80
    let secb ← $ᵗ Bool
    let (ad, m0, m1, st) ← simulateQ (primBaseImpl P)
      (runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
        (AuthM5CpaState.empty S secb))
    if m0.length != m1.length then do let coin ← $ᵗ Bool; pure coin
    else
      let ct := P.aeadEnc mk ad (if bit then m1 else m0)
      simulateQ (primBaseImpl P) (cpaDistM5Prim S b.q_total st (some ct))
  let mkAdv (K : ℕ) : AeadIndCpaAdv :=
    { State  := AuthM5CpaAdvState S b.q_total
      choose := do
        let idx ← embedUnif (sampleIndexRange K)
        let secb ← embedUnif ($ᵗ Bool)
        runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
          (AuthM5CpaState.empty S secb)
      dist   := cpaDistM5Prim S b.q_total
      q_prim := primQueryBudget S b }
  have hExpForm : ∀ K : ℕ,
      𝒟[aeadIndCpaExp P (mkAdv K)] =
        𝒟[do let bit ← $ᵗ Bool; let idx ← sampleIndexRange K; let b' ← f bit idx; return (b' == bit)] := by
    intro K
    unfold aeadIndCpaExp
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro bit _
    have hSwap :
        𝒟[sampleMessageKeys80 >>= fun mk =>
            simulateQ (primBaseImpl P) (mkAdv K).choose >>= fun (ad, m0, m1, st) =>
            if (m0.length != m1.length) = true then do let coin ← $ᵗ Bool; pure coin
            else do
              let b' ← simulateQ (primBaseImpl P)
                ((mkAdv K).dist st (some (P.aeadEnc mk ad (if bit = true then m1 else m0))))
              pure (b' == bit)] =
        𝒟[sampleMessageKeys80 >>= fun mk =>
          sampleIndexRange K >>= fun idx =>
          ($ᵗ Bool) >>= fun secb =>
          simulateQ (primBaseImpl P)
            (runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
              (AuthM5CpaState.empty S secb)) >>= fun (ad, m0, m1, st) =>
          if (m0.length != m1.length) = true then do let coin ← $ᵗ Bool; pure coin
          else do
            let b' ← simulateQ (primBaseImpl P)
              (cpaDistM5Prim S b.q_total st (some (P.aeadEnc mk ad (if bit = true then m1 else m0))))
            pure (b' == bit)] := by
      apply OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80; intro mk _
      dsimp only [mkAdv]
      simp only [simulateQ_bind, simulateQ_embedUnif, bind_assoc]
    rw [hSwap, OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 (sampleIndexRange K)]
    apply OracleComp.evalDist_bind_congr_of_support (sampleIndexRange K); intro idx _
    dsimp only [f]
    simp only [bind_assoc]
    apply OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80; intro mk _
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
    apply OracleComp.evalDist_bind_congr_of_support _; intro ⟨ad, m0, m1, st⟩ _
    cases hLen : (m0.length != m1.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      exact (evalDist_coin_beq bit).symm
  rw [show aeadCpaReductionAuthM5_1Key S b A = mkAdv S.N_send_tot from rfl,
      show aeadCpaReductionAuthM5_1Key_clamped S b A = mkAdv (min b.q_total S.N_send_tot) from rfl,
      hExpForm S.N_send_tot, hExpForm (min b.q_total S.N_send_tot)]
  by_cases hMin : S.N_send_tot ≤ b.q_total
  · rw [Nat.min_eq_right hMin]
  · have hEqMin : min b.q_total S.N_send_tot = b.q_total := Nat.min_eq_left (by omega)
    rw [hEqMin]
    refine boolBias_sampleIndexRange_le_clamped_eq S.N_send_tot b.q_total (by omega) f ?_
    intro idx hDeadSlot
    dsimp only [f]
    refine bind_congr fun mk => ?_
    refine bind_congr fun secb => ?_
    refine bind_congr_of_forall_mem_support _ fun r hr => ?_
    have hr' := mem_support_simulateQ_probComp (primBaseImpl P) _ r hr
    obtain ⟨hAd, hM0, hM1, b', mst, hSt⟩ :=
      runCpaChooseM5_dead_slot b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
        (AuthM5CpaState.empty S secb) (by simp [AuthM5CpaState.empty]; omega) r hr'
    rcases r with ⟨ad, m0, m1, st⟩
    dsimp only at hAd hM0 hM1 hSt
    subst hAd; subst hM0; subst hM1; subst hSt
    simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, cpaDistM5Prim]

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound
