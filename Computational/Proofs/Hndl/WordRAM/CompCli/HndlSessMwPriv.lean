/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import SmFsGuarded appears in public theorem signature
public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs -- proof-setup: allow-public-import privAllGame, redFSPrivUni, redFSPrivUniCoin appear in public signature
import Computational.Proofs.CryptoGames.SM.Theorem12
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma13
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma14
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma15
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L13USend
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L14U
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L15Uni
import Computational.Proofs.Hndl.CompCli.ZeroDdhSession
import VCVio.EvalDist.Monad.Basic

/-!
# Zero-DDH Stage-2 Privacy Mixture Theorem 12 (`HndlSessMwPriv`)

Additive zero-diff re-export of `theorem12_stage2_mix_fsGuarded` for multi-wire
(`#1629` `multiWireOtcca`) zero-DDH Forward-Secrecy session bounds in `SessClasses.lean`,
keeping `0 B` diff outside `Computational/Proofs/Hndl/WordRAM/CompCli/`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (Measure)
open OracleComp OracleSpec

open Computational.Proofs.Hndl.CompCli.Defs (SmFsGuarded isSmCorrQuery)
open Computational.Proofs.Hndl.CompCli.ZeroDdhSession (cka_branch_zero_eq)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party SMScheme)
open CryptoGames.SM (Adversary AdversaryComp Config GameState canon initState
  lastLeakGuessAdmissible privAllGame privGame)
open CryptoGames.SM.Construction (Header Mode SchemeAdversary boolBias_le_add_two_mul_boolDist
  boolDist_redCKAPrivUUniAll_redFSPrivUni_le branch_redCKAPrivU_true_dEq_redPRNGPriv_true
  polUni12 privValidUni redCKAPriv redCKAPrivU redCKAPrivUUniAll
  redCKAPrivUUniAt redFSPriv redFSPrivCoin redFSPrivUni redFSPrivUniCoin redPRNGPriv runCKAUUni
  runFS runFSUni sampleT scheme)
open CryptoGames.SM.Construction.PrivL13 (privGame_dEq_redCKAPriv)
open CryptoGames.SM.Construction.PrivL13U (branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false)
open CryptoGames.SM.Construction.PrivL14 (branch_redCKAPriv_dEq_redPRNGPriv)
open CryptoGames.SM.Construction.PrivL15 (advantage_bind_sampleT_bool advantage_redFSPrivCoin
  boolBias_coin_or_win boolDist_le_of_closeBy branch_true_eq_eager closeBy_bind
  closeBy_init_after_keys evalDist_coin_or_win evalDist_game_redFSPriv evalDist_swap_three
  fsFullImpl outerFull runHM_initFS_eq runHM_initPRNG_eq simulateQ_redPRNGPriv)
open CryptoGames.SM.Engine (EState Hooks Policy abortE challE commitE corrE deliverE engRun implE
  injectE liftH transmitE)

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlSessMwPriv

section NoLeakInvariants

private theorem mem_support_simulateQ_stateT_fst {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (P : α → Prop) (hP : ∀ a ∈ support oa, P a) (s : σ)
    {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) : P z.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hP a (by simp)
  | query_bind q cont ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨u, s'⟩, _, hz'⟩
    exact ih u (fun a ha => hP a (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query q u, ha⟩)) s' hz'

private theorem epMgmt_tL_none {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (htL : s.tL = none)
    (h : s.epMgmt Δ qep P bad = some s₁) : s₁.tL = none := by
  unfold GameState.epMgmt GameState.safeCh CryptoGames.SM.healedBy at h
  simp only [htL, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> cases h <;> first | exact htL | rfl

private theorem epMgmt_tL_leaks_eq {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (htL : s.tL = none) (hleaks : s.leaks = [])
    (h : s.epMgmt Δ qep P bad = some s₁) :
    s₁.tL = none ∧ s₁.leaks = [] := by
  unfold GameState.epMgmt GameState.safeCh CryptoGames.SM.healedBy at h
  simp only [htL, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> cases h <;> first | exact ⟨htL, hleaks⟩ | exact ⟨rfl, hleaks⟩


private def flipB {St Msg C : Type} (s : GameState St Msg C) : GameState St Msg C :=
  { s with b := !s.b }

private def flipBE {VPt M C HS : Type} (es : EState VPt M C HS) : EState VPt M C HS :=
  { es with g := flipB es.g }

private theorem canon_eq_none_of_leaks_ge {St Msg C : Type} (t : ℕ) (s : GameState St Msg C)
    (hle : ∀ l ∈ s.leaks, t ≤ l) : canon t s = none := by
  unfold canon
  have hnil : s.leaks.filter (· < t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    have := hle l hl
    simp [Nat.not_lt.mpr this]
  rw [hnil]; rfl

private theorem epMgmt_epoch_mono_and_leaks_ge {St Msg C : Type} (s s₁ : GameState St Msg C)
    (Δ qep t : ℕ) (P : Party) (bad : Bool)
    (he : t ≤ max (s.epoch .A) (s.epoch .B))
    (htL : ∀ l, s.tL = some l → t ≤ l)
    (hleaks : ∀ l ∈ s.leaks, t ≤ l)
    (h : s.epMgmt Δ qep P bad = some s₁) :
    t ≤ max (s₁.epoch .A) (s₁.epoch .B) ∧
      (∀ l, s₁.tL = some l → t ≤ l) ∧
      (∀ l ∈ s₁.leaks, t ≤ l) := by
  unfold GameState.epMgmt at h
  cases hsends : P.sendsIn (s.epoch P + 1) with
  | false =>
    simp only [hsends, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hq : qep < s.epoch P
    · simp only [hq, ↓reduceIte] at h; cases h
    · simp only [hq, ↓reduceIte] at h; cases h; exact ⟨he, htL, hleaks⟩
  | true =>
    simp only [hsends, ↓reduceIte] at h
    by_cases hq : qep < s.epoch P + 1
    · simp only [hq, ↓reduceIte] at h; cases h
    · simp only [hq, ↓reduceIte] at h
      have hEpochLe : ∀ Q, s.epoch Q ≤ Function.update s.epoch P (s.epoch P + 1) Q := by
        intro Q; by_cases hQP : Q = P
        · subst hQP; simp
        · simp [Function.update_of_ne hQP]
      have hMax : t ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
          (Function.update s.epoch P (s.epoch P + 1) .B) :=
        he.trans (max_le_max (hEpochLe .A) (hEpochLe .B))
      cases hbad : (bad && !(s.safeCh Δ P)) with
      | true =>
        simp only [hbad, ↓reduceIte] at h
        cases h
        cases htLs : s.tL with
        | none =>
          exfalso
          unfold GameState.safeCh CryptoGames.SM.healedBy at hbad
          simp [htLs] at hbad
        | some l₀ =>
          have hl₀ : t ≤ l₀ := htL l₀ htLs
          have hmo : t ≤ CryptoGames.SM.maxOpt s.tL (s.epoch P + 1) := by
            simp only [CryptoGames.SM.maxOpt, htLs]; exact le_max_of_le_left hl₀
          refine ⟨hMax, fun l hl => ?_, fun l hl => ?_⟩
          · simp only [GameState.leak, Option.some.injEq] at hl; subst hl; exact hmo
          · simp only [GameState.leak, List.mem_cons] at hl
            rcases hl with rfl | hl'
            · exact hmo
            · exact hleaks l hl'
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact ⟨hMax, htL, hleaks⟩

private theorem accept_epoch_mono {St Msg C : Type} (s : GameState St Msg C)
    (P : Party) (st' : St) (pos : CryptoGames.SM.Pos) (t : ℕ)
    (he : t ≤ max (s.epoch .A) (s.epoch .B)) :
    t ≤ max ((s.accept P st' pos).epoch .A) ((s.accept P st' pos).epoch .B) := by
  have hle : ∀ Q, s.epoch Q ≤ (s.accept P st' pos).epoch Q := by
    intro Q; unfold GameState.accept GameState.delete
    by_cases hQP : Q = P
    · subst hQP; simp
    · simp [Function.update_of_ne hQP]
  exact he.trans (max_le_max (hle .A) (hle .B))

private theorem afterCorr_leaks_ge {St Msg C : Type} (s : GameState St Msg C)
    (P : Party) (t : ℕ)
    (he : t ≤ max (s.epoch .A) (s.epoch .B))
    (hleaks : ∀ l ∈ s.leaks, t ≤ l) :
    t ≤ max ((s.afterCorr P).epoch .A) ((s.afterCorr P).epoch .B) ∧
      (∀ l, (s.afterCorr P).tL = some l → t ≤ l) ∧
      (∀ l ∈ (s.afterCorr P).leaks, t ≤ l) := by
  have hmo : t ≤ CryptoGames.SM.maxOpt s.tL (max (s.epoch .A) (s.epoch .B)) := by
    cases htLs : s.tL with
    | none => simp only [CryptoGames.SM.maxOpt]; exact he
    | some l₀ => simp only [CryptoGames.SM.maxOpt]; exact le_max_of_le_right he
  refine ⟨he, fun l hl => ?_, fun l hl => ?_⟩
  · simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hl; subst hl; exact hmo
  · simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact hmo
    · exact hleaks l hl'

private theorem epMgmt_flipB {St Msg C : Type} (s : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) :
    (flipB s).epMgmt Δ qep P bad = (s.epMgmt Δ qep P bad).map flipB := by
  unfold GameState.epMgmt flipB GameState.safeCh GameState.leak
  split_ifs <;> rfl

private theorem evalDist_bool_eq_of_apply_true_eq {c₁ c₂ : ProbComp Bool}
    (h : 𝒟[c₁] {true} = 𝒟[c₂] {true}) : 𝒟[c₁] = 𝒟[c₂] := by
  classical
  have htf := CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false
  have hf : 𝒟[c₁] {false} = 𝒟[c₂] {false} := by
    have h1 := htf 𝒟[c₁]
    have h2 := htf 𝒟[c₂]
    rw [h] at h1
    exact (ENNReal.add_right_inj (MeasureTheory.measure_ne_top 𝒟[c₂] {true})).mp
      (h1.trans h2.symm)
  ext s _
  have hdec : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b; cases b <;> simp
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  rw [hdec, MeasureTheory.measure_union hdisj (by split_ifs <;> simp),
    MeasureTheory.measure_union hdisj (by split_ifs <;> simp)]
  split_ifs <;> simp [h, hf]

private theorem evalDist_uniformBool_bind_true (f : Bool → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= f] {true} =
      𝒟[f true] {true} * ((2 : ℕ) : ℝ≥0∞)⁻¹ + 𝒟[f false] {true} * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace Bool := ⊤
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
      (Measurable.of_discrete).aemeasurable,
    MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
  rw [Fintype.sum_bool]

private theorem evalDist_cond_eq_of_diff_inv {α : Type}
    (M : Bool → ProbComp α) (guess : α → Bool) (condAll condNone : α → Bool)
    (himp : ∀ a, condNone a = true → condAll a = true)
    (hinv :
      𝒟[M true >>= fun a => pure (if condAll a && !condNone a then some (guess a) else none)] =
      𝒟[M false >>= fun a => pure (if condAll a && !condNone a then some (guess a) else none)]) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => M b >>= fun a =>
        if condAll a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] =
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => M b >>= fun a =>
        if condNone a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let diff : α → Bool := fun a => condAll a && !condNone a
  let common : Bool → α → ℝ≥0∞ := fun b a =>
    if condNone a then (if (b == guess a) then 1 else 0)
    else if diff a then 0 else ((2 : ℕ) : ℝ≥0∞)⁻¹
  have hUnifTrue : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
  have hDiffMeas : ∀ b r : Bool,
      ∫⁻ a, (if diff a && (guess a == r) then (1 : ℝ≥0∞) else 0) ∂𝒟[M b] =
        𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some r} := by
    intro b r
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hd : diff a <;> cases hg : guess a <;> cases r <;> simp
  have hDiffSum : ∀ b : Bool,
      ∫⁻ a, (if diff a then ((2 : ℕ) : ℝ≥0∞)⁻¹ else 0) ∂𝒟[M b] =
        (𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some true} +
         𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some false}) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro b
    rw [← hDiffMeas b true, ← hDiffMeas b false,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hd : diff a <;> cases hg : guess a <;> simp
  have hAllB : ∀ b : Bool,
      𝒟[M b >>= fun a => if condAll a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] {true} =
        (∫⁻ a, common b a ∂𝒟[M b]) +
        𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some b} := by
    intro b
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← hDiffMeas b b, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hcn : condNone a with
    | true =>
      have hca := himp a hcn
      cases b <;> cases hg : guess a <;> simp [common, diff, hcn, hca, hg]
    | false =>
      cases hca : condAll a with
      | true =>
        cases b <;> cases guess a <;> simp [common, diff, hcn, hca]
      | false =>
        simp [common, diff, hcn, hca, hUnifTrue]
  have hNoneB : ∀ b : Bool,
      𝒟[M b >>= fun a => if condNone a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] {true} =
        (∫⁻ a, common b a ∂𝒟[M b]) +
        (𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some true} +
         𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some false}) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro b
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← hDiffSum b, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hcn : condNone a with
    | true =>
      have hca := himp a hcn
      cases b <;> cases hg : guess a <;> simp [common, diff, hcn, hca, hg]
    | false =>
      cases hca : condAll a <;> simp [common, diff, hcn, hca, hUnifTrue]
  refine evalDist_bool_eq_of_apply_true_eq ?_
  rw [evalDist_uniformBool_bind_true, evalDist_uniformBool_bind_true,
    hAllB true, hAllB false, hNoneB true, hNoneB false]
  set μT := 𝒟[M true >>= fun a => pure (if diff a then some (guess a) else none)]
  have hμF : 𝒟[M false >>= fun a => pure (if diff a then some (guess a) else none)] = μT := hinv.symm
  rw [hμF]
  have hhalf : ((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
    norm_num [ENNReal.inv_two_add_inv_two]
  calc ((∫⁻ a, common true a ∂𝒟[M true]) + μT {some true}) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        ((∫⁻ a, common false a ∂𝒟[M false]) + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹
      = (∫⁻ a, common true a ∂𝒟[M true]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (∫⁻ a, common false a ∂𝒟[M false]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (μT {some true} + μT {some false}) * 1 * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by ring
    _ = (∫⁻ a, common true a ∂𝒟[M true]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (∫⁻ a, common false a ∂𝒟[M false]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (μT {some true} + μT {some false}) * (((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by rw [hhalf]
    _ = ((∫⁻ a, common true a ∂𝒟[M true]) +
          (μT {some true} + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        ((∫⁻ a, common false a ∂𝒟[M false]) +
          (μT {some true} + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹) * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by ring

/-- Under `SmFsGuarded false`, `privAllGame` has the exact same distribution as `privGame ... none t`
for every challenge epoch `t`: any trace with `canon t s ≠ none` compromised while
`max (epoch .A) (epoch .B) < t` before `s.b` was ever read, so `b == b'` averages to `$ᵗ Bool`. -/
private theorem evalDist_privAllGame_eq_privGame_none_of_smFsGuarded {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ)
    (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    𝒟[privAllGame sm Δ qep t A] = 𝒟[privGame sm Δ qep none t A] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · unfold privAllGame privGame
    refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b =>
      evalDist_bind_congr _ _ _ fun ⟨b', s⟩ => ?_
    dsimp only
    have hc0 : canon 0 s = none := by unfold canon; simp
    rw [hc0]; simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  let impl : QueryImpl (unifSpec + CryptoGames.SM.spec St Msg Coins C)
      (StateT (GameState St Msg C) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
      CryptoGames.SM.oracleImpl sm Δ qep (Config.priv t)
  have hStepGe : ∀ q (s : GameState St Msg C),
      t ≤ max (s.epoch .A) (s.epoch .B) →
      (∀ l, s.tL = some l → t ≤ l) →
      (∀ l ∈ s.leaks, t ≤ l) →
      ∀ z ∈ support ((impl q).run s),
        t ≤ max (z.2.epoch .A) (z.2.epoch .B) ∧
        (∀ l, z.2.tL = some l → t ≤ l) ∧
        (∀ l ∈ z.2.leaks, t ≤ l) := by
    intro q s he htL hleaks z hz
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact ⟨he, htL, hleaks⟩
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨he, htL, hleaks⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz⟩
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
        rcases hlift with ⟨_, _, _, hs0⟩; subst s0
        cases hep : s.epMgmt Δ qep P bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨he, htL, hleaks⟩
        | some s₁ =>
          simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact epMgmt_epoch_mono_and_leaks_ge s s₁ Δ qep t P bad he htL hleaks hep
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hwin : s.win with
      | true =>
        simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨he, htL, hleaks⟩
      | false =>
        simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz⟩
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
        rcases hlift with ⟨_, _, _, hs0⟩; subst s0
        cases hep : s.epMgmt Δ qep P bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨he, htL, hleaks⟩
        | some s₁ =>
          simp only [hep] at hz
          by_cases hsafe : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) = true
          · simp only [hsafe, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨he, htL, hleaks⟩
          · simp only [Bool.eq_false_iff.mpr hsafe, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact epMgmt_epoch_mono_and_leaks_ge s s₁ Δ qep t P bad he htL hleaks hep
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.deliverImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨he, htL, hleaks⟩
      · cases htr : s.inTransit P.other c with
        | none =>
          simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨he, htL, hleaks⟩
        | some r =>
          simp only [htr] at hz
          cases hrec : sm.receive (s.st P) c with
          | none =>
            simp only [hrec] at hz
            split_ifs at hz <;>
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨he, htL, hleaks⟩
          | some val =>
            simp only [hrec] at hz
            split_ifs at hz <;>
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨accept_epoch_mono s P val.1 r.pos t he, htL, hleaks⟩
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.injectImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨he, htL, hleaks⟩
      · cases hrec : sm.receive (s.st P) c with
        | none =>
          simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨he, htL, hleaks⟩
        | some val =>
          simp only [hrec] at hz
          split_ifs at hz
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨he, htL, hleaks⟩
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨accept_epoch_mono s P val.1 _ t he, htL, hleaks⟩
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨he, htL, hleaks⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨he, htL, hleaks⟩
    · simp only [impl, QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨he, htL, hleaks⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact afterCorr_leaks_ge s P t he hleaks
  have hGeZero : ∀ {α β : Type} [MeasurableSpace (Option β)] [DiscreteMeasurableSpace (Option β)]
      (oa : AdversaryComp St Msg Coins C α)
      (f : α → GameState St Msg C → Option β)
      (hfNone : ∀ a s, canon t s = none → f a s = none)
      (s : GameState St Msg C),
      t ≤ max (s.epoch .A) (s.epoch .B) →
      (∀ l, s.tL = some l → t ≤ l) →
      (∀ l ∈ s.leaks, t ≤ l) →
      𝒟[((simulateQ impl oa).run s) >>= fun z => pure (f z.1 z.2)] = 𝒟[(pure none : ProbComp (Option β))] := by
    intro α β _ _ oa f hfNone
    have hSimGe : ∀ (oa : AdversaryComp St Msg Coins C α) (s : GameState St Msg C),
        t ≤ max (s.epoch .A) (s.epoch .B) →
        (∀ l, s.tL = some l → t ≤ l) →
        (∀ l ∈ s.leaks, t ≤ l) →
        ∀ z ∈ support ((simulateQ impl oa).run s), ∀ l ∈ z.2.leaks, t ≤ l := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure a =>
        intro s _ _ hle z hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hle
      | query_bind q cont ih =>
        intro s he htL hle z hz
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨u, s'⟩, h1, h2⟩
        have ⟨he', htL', hle'⟩ := hStepGe q s he htL hle _ h1
        exact ih u s' he' htL' hle' z h2
    intro s he htL hle
    refine (evalDist_bind_congr_of_support _ _ (fun _ => pure none) fun z hz => ?_).trans
      (OracleComp.evalDist_bind_const _ _)
    rw [hfNone z.1 z.2 (canon_eq_none_of_leaks_ge t z.2 (hSimGe oa s he htL hle z hz))]
  have hStepNone : ∀ q (s : GameState St Msg C), ¬ isSmCorrQuery (St := St) q = true →
      s.tL = none → s.leaks = [] →
      ∀ z ∈ support ((impl q).run s), z.2.tL = none ∧ z.2.leaks = [] := by
    intro q s hnq htL hleaks z hz'
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz'
      rcases hz' with ⟨_, _, rfl⟩; exact ⟨htL, hleaks⟩
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz'
      split_ifs at hz'
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'; subst hz'; exact ⟨htL, hleaks⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hz'
        rcases hz' with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz'⟩
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
        rcases hlift with ⟨_, _, _, hs0⟩; subst s0
        cases hep : s.epMgmt Δ qep P bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
          subst hz'; exact ⟨htL, hleaks⟩
        | some s₁ =>
          simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hz'
          subst hz'; exact epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz'
      cases hwin : s.win with
      | true =>
        simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'; exact ⟨htL, hleaks⟩
      | false =>
        simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, mem_support_bind_iff] at hz'
        rcases hz' with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz'⟩
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
        rcases hlift with ⟨_, _, _, hs0⟩; subst s0
        cases hep : s.epMgmt Δ qep P bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
          subst hz'; exact ⟨htL, hleaks⟩
        | some s₁ =>
          simp only [hep] at hz'
          by_cases hsafe : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) = true
          · simp only [hsafe, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
            subst hz'; exact ⟨htL, hleaks⟩
          · simp only [Bool.eq_false_iff.mpr hsafe, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz'
            subst hz'; exact epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.deliverImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz'
      split_ifs at hz'
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'; subst hz'; exact ⟨htL, hleaks⟩
      · cases htr : s.inTransit P.other c with
        | none =>
          simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
          subst hz'; exact ⟨htL, hleaks⟩
        | some r =>
          simp only [htr] at hz'
          cases hrec : sm.receive (s.st P) c with
          | none =>
            simp only [hrec] at hz'
            split_ifs at hz' <;>
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hz'
              subst hz'; exact ⟨htL, hleaks⟩
          | some val =>
            simp only [hrec] at hz'
            split_ifs at hz' <;>
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hz'
              subst hz'; exact ⟨htL, hleaks⟩
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.injectImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz'
      split_ifs at hz'
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'; subst hz'; exact ⟨htL, hleaks⟩
      · cases hrec : sm.receive (s.st P) c with
        | none =>
          simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
          subst hz'; exact ⟨htL, hleaks⟩
        | some val =>
          simp only [hrec] at hz'
          split_ifs at hz' <;>
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hz'
            subst hz'; exact ⟨htL, hleaks⟩
    · exact absurd rfl hnq
  have hFlipComm : ∀ q (s : GameState St Msg C),
      (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      (impl q).run (flipB s) = Prod.map id flipB <$> (impl q).run s := by
    intro q s hne
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [impl, flipB, StateT.run_monadLift, map_eq_bind_pure_comp]
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hwin : (flipB s).win = s.win := rfl
      rw [hwin]
      cases s.win with
      | true => simp [flipB]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, map_bind, bind_assoc]
        refine bind_congr fun ⟨coins, bad⟩ => ?_
        simp only [pure_bind, epMgmt_flipB]
        cases s.epMgmt Δ qep P bad with
        | none => simp
        | some s₁ => simp [flipB, GameState.record, GameState.safeCh]; rfl
    · exact absurd rfl (hne P m₀ m₁ r)
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.deliverImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hwin : (flipB s).win = s.win := rfl
      have htr : (flipB s).inTransit P.other c = s.inTransit P.other c := rfl
      have hst : (flipB s).st P = s.st P := rfl
      rw [hwin]
      cases s.win with
      | true => simp [flipB]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, htr]
        cases s.inTransit P.other c with
        | none => simp
        | some r =>
          simp only [hst]
          cases sm.receive (s.st P) c with
          | none =>
            have hm : (flipB s).mustBeCorrect sm.maxSkip P r = s.mustBeCorrect sm.maxSkip P r := rfl
            rw [hm]; split_ifs <;> simp [flipB]
          | some val =>
            rcases val with ⟨st', t', i', m'⟩
            have hm : (flipB s).mustBeCorrect sm.maxSkip P r = s.mustBeCorrect sm.maxSkip P r := rfl
            have hch : (flipB s).chall.contains r.pos = s.chall.contains r.pos := rfl
            dsimp only
            rw [hm, hch]
            cases s.chall.contains r.pos <;> (split_ifs <;> simp [flipB, GameState.accept, GameState.delete])
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.injectImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipB s).win || ((flipB s).inTransit P.other c).isSome || !((flipB s).safeInj Δ)) =
          (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ)) := rfl
      have hst : (flipB s).st P = s.st P := rfl
      rw [hcond]
      cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ)) with
      | true => simp [flipB]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hst]
        cases sm.receive (s.st P) c with
        | none => simp
        | some val =>
          rcases val with ⟨st', t', i', m'⟩
          dsimp only
          have htriv : (flipB s).trivial Δ ⟨P.other, t', i'⟩ = s.trivial Δ ⟨P.other, t', i'⟩ := rfl
          rw [htriv]
          split_ifs <;> simp [flipB, GameState.accept, GameState.delete]
    · simp only [impl, QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.corrImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipB s).win || !((flipB s).corrAllowed P)) = (s.win || !(s.corrAllowed P)) := rfl
      rw [hcond]
      cases (s.win || !(s.corrAllowed P)) with
      | true => simp [flipB]
      | false => simp [flipB, GameState.afterCorr, GameState.leak]
  have hFlip : ∀ {α β : Type} [MeasurableSpace (Option β)] [DiscreteMeasurableSpace (Option β)]
      (oa : AdversaryComp St Msg Coins C α)
      (f : α → GameState St Msg C → Option β)
      (hfFlip : ∀ a s, f a (flipB s) = f a s)
      (hfNone : ∀ a s, canon t s = none → f a s = none)
      (corr : Bool), SmFsGuarded corr oa →
      ∀ s : GameState St Msg C,
        (corr = false → s.tL = none ∧ s.leaks = [] ∧ max (s.epoch .A) (s.epoch .B) < t) →
        𝒟[((simulateQ impl oa).run s) >>= fun z => pure (f z.1 z.2)] =
        𝒟[((simulateQ impl oa).run (flipB s)) >>= fun z => pure (f z.1 z.2)] := by
    intro α β _ _ oa f hfFlip hfNone
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro corr _ s _
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, hfFlip]
    | query_bind q cont ih =>
      intro corr hoa s hpre
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind,
        bind_assoc, bind_assoc]
      rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · rw [hFlipComm (.inl u) s (by intro _ _ _ _ h; cases h), bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨r, s'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, _, hs'⟩
        subst s'
        exact ih r corr (hoa r) s hpre
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ s (by intro _ _ _ _ h; cases h), bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨res, s'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone _ s (by simp [isSmCorrQuery]) htL hleaks (res, s') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (s'.epoch .A) (s'.epoch .B) < t
        · exact ih res false (hcont res) s' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (s'.epoch .A) (s'.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero (cont res) f hfNone s' hge (fun l hl => by simp [htL'] at hl)
              (fun l hl => by simp [hleaks'] at hl),
            hGeZero (cont res) f hfNone (flipB s') hge (fun l hl => by simp [flipB, htL'] at hl)
              (fun l hl => by simp [flipB, hleaks'] at hl)]
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, hlt⟩ := hpre rfl
        have hqEq : impl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) =
            CryptoGames.SM.challImpl sm Δ qep (Config.priv t) (P, m₀, m₁, r) := rfl
        rw [hqEq]
        simp only [CryptoGames.SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hwinEq : (flipB s).win = s.win := rfl
        rw [hwinEq]
        cases hwin : s.win with
        | true =>
          simp only [↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none false (hcont none) s (fun _ => ⟨htL, hleaks, hlt⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          refine evalDist_bind_congr (CryptoGames.SM.samIfNec r) _ _ fun ⟨coins, bad⟩ => ?_
          have hfl : (flipB s).epMgmt Δ qep P bad = Option.map flipB (s.epMgmt Δ qep P bad) :=
            epMgmt_flipB s Δ qep P bad
          rw [hfl]
          cases hep : s.epMgmt Δ qep P bad with
          | none =>
            simp only [Option.map_none, StateT.run_pure, pure_bind]
            exact ih none false (hcont none) s (fun _ => ⟨htL, hleaks, hlt⟩)
          | some s₁ =>
            simp only [Option.map_some]
            have ⟨htL1, hleaks1⟩ := epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
            have hcond : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) =
                (!((flipB s₁).safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn ((flipB s₁).epoch P))) := rfl
            rw [← hcond]
            by_cases hskip : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) = true
            · simp only [hskip, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ih none false (hcont none) s (fun _ => ⟨htL, hleaks, hlt⟩)
            · have hepEq : s₁.epoch P = t := by
                have hall : (Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P) = true := by
                  cases hc : (Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P)
                  · simp [hc] at hskip
                  · rfl
                simpa [Config.priv] using hall
              have hge : t ≤ max (s₁.epoch .A) (s₁.epoch .B) := by
                cases P <;> simp [hepEq]
              simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte,
                StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              rw [hGeZero _ f hfNone _ (by simpa [GameState.record] using hge)
                  (fun l hl => by simp [GameState.record, htL1] at hl)
                  (fun l hl => by simp [GameState.record, hleaks1] at hl),
                hGeZero _ f hfNone _ (by simpa [GameState.record, flipB] using hge)
                  (fun l hl => by simp [GameState.record, flipB, htL1] at hl)
                  (fun l hl => by simp [GameState.record, flipB, hleaks1] at hl)]
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ s (by intro _ _ _ _ h; cases h), bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨res, s'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone _ s (by simp [isSmCorrQuery]) htL hleaks (res, s') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (s'.epoch .A) (s'.epoch .B) < t
        · exact ih res false (hcont res) s' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (s'.epoch .A) (s'.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero (cont res) f hfNone s' hge (fun l hl => by simp [htL'] at hl)
              (fun l hl => by simp [hleaks'] at hl),
            hGeZero (cont res) f hfNone (flipB s') hge (fun l hl => by simp [flipB, htL'] at hl)
              (fun l hl => by simp [flipB, hleaks'] at hl)]
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ s (by intro _ _ _ _ h; cases h), bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨res, s'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone _ s (by simp [isSmCorrQuery]) htL hleaks (res, s') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (s'.epoch .A) (s'.epoch .B) < t
        · exact ih res false (hcont res) s' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (s'.epoch .A) (s'.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero (cont res) f hfNone s' hge (fun l hl => by simp [htL'] at hl)
              (fun l hl => by simp [hleaks'] at hl),
            hGeZero (cont res) f hfNone (flipB s') hge (fun l hl => by simp [flipB, htL'] at hl)
              (fun l hl => by simp [flipB, hleaks'] at hl)]
      · rw [hFlipComm _ s (by intro _ _ _ _ h; cases h), bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨res, s'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        simp only [impl, QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl,
          CryptoGames.SM.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at h1
        split_ifs at h1
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, hs'⟩
          subst s'
          exact ih none corr hoa.1 s hpre
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, hs'⟩
          subst s'
          exact ih (some (s.st P)) true (hoa.2 (s.st P)) (s.afterCorr P) (fun h => by cases h)
  unfold privAllGame privGame
  have hAdmNone : lastLeakGuessAdmissible Δ none t = true := by
    simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  simp only [hAdmNone, Bool.true_and]
  refine evalDist_cond_eq_of_diff_inv
    (fun b => CryptoGames.SM.run sm Δ qep (Config.priv t) b A)
    Prod.fst
    (fun z => lastLeakGuessAdmissible Δ (canon t z.2) t)
    (fun z => canon t z.2 == none)
    (fun z hz => by
      have hc : canon t z.2 = none := by simpa using hz
      rw [hc]; exact hAdmNone)
    ?_
  unfold CryptoGames.SM.run
  rw [bind_assoc, bind_assoc]
  refine evalDist_bind_congr ($ᵗ Key) _ _ fun k => ?_
  have hInitFlip : flipB (initState sm k true) = initState sm k false := rfl
  rw [← hInitFlip]
  exact hFlip A
    (fun b' s => if lastLeakGuessAdmissible Δ (canon t s) t && !(canon t s == none) then some b' else none)
    (fun _ _ => rfl)
    (fun _ s hc => by simp [hc])
    false hfs (initState sm k true) (fun _ => ⟨rfl, rfl, by simpa [initState] using ht⟩)

/-- Under `SmFsGuarded false`, `CKA.branch ... redCKAPrivUUniAll` has the exact same distribution
as `CKA.branch ... (redCKAPrivUUniAt ... none t)` for every `t > 0`, by the same `b ↦ !b`
symmetry on traces with `canon t es.g ≠ none`. -/
private theorem evalDist_redCKAPrivUUniAll_eq_redCKAPrivUUniAt_none_of_smFsGuarded
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep t : ℕ) (ht : 0 < t)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (hfs : SmFsGuarded false A) :
    𝒟[CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAll cka prng fs lam Δcka qep t A)] =
    𝒟[CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng fs lam Δcka qep none t A)] := by
  let hk := CryptoGames.SM.Construction.hooksCKAU cka prng fs Δcka ⟨false, none, t⟩
  let π := polUni12 Δcka t
  let cfg : Config M := Config.priv t
  let Δ := 2 + Δcka
  let innerImpl := implE hk Δ qep fs.maxSkip cfg π
  have hStepGe : ∀ {os : Type}
      (outerImpl : QueryImpl (unifSpec + CryptoGames.CKA.spec Γ CCoins T I) (StateT os ProbComp))
      q es os₀,
      (es.abort = true ∨
        (t ≤ max (es.g.epoch .A) (es.g.epoch .B) ∧
         (∀ l, es.g.tL = some l → t ≤ l) ∧
         (∀ l ∈ es.g.leaks, t ≤ l))) →
      ∀ z ∈ support ((simulateQ outerImpl ((innerImpl q).run es)).run os₀),
        z.1.2.abort = true ∨
        (t ≤ max (z.1.2.g.epoch .A) (z.1.2.g.epoch .B) ∧
         (∀ l, z.1.2.g.tL = some l → t ≤ l) ∧
         (∀ l ∈ z.1.2.g.leaks, t ≤ l)) := by
    intro os outerImpl q es os₀ hpre z hz
    refine mem_support_simulateQ_stateT_fst outerImpl ((innerImpl q).run es)
      (fun u => u.2.abort = true ∨
        (t ≤ max (u.2.g.epoch .A) (u.2.g.epoch .B) ∧
         (∀ l, u.2.g.tL = some l → t ≤ l) ∧
         (∀ l ∈ u.2.g.leaks, t ≤ l))) ?_ os₀ hz
    intro u hu
    have hLiftH : ∀ {α : Type}
        (m : CryptoGames.SM.Engine.HM (CryptoGames.CKA.spec Γ CCoins T I)
          (CryptoGames.SM.Construction.CKAUState T I K) α)
        (es0 : EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
          (CryptoGames.SM.Construction.CKAUState T I K)),
        ∀ w ∈ support ((liftH m).run es0), w.2.abort = es0.abort ∧ w.2.g = es0.g := by
      intro α m es0 w hw
      unfold liftH StateT.run at hw
      rw [mem_support_bind_iff] at hw
      rcases hw with ⟨⟨_, _⟩, _, hw⟩
      rw [support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact ⟨rfl, rfl⟩
    rcases hpre with hab | ⟨he, htL, hleaks⟩
    · rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · simp only [innerImpl, implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
          StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
        rcases hu with ⟨_, _, rfl⟩; exact Or.inl hab
      · simp only [innerImpl, implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact Or.inl hab
      · simp only [innerImpl, implE, challE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact Or.inl hab
      · simp only [innerImpl, implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact Or.inl hab
      · simp only [innerImpl, implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact Or.inl hab
      · simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr,
          StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact Or.inl hab
    · rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · simp only [innerImpl, implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
          StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
        rcases hu with ⟨_, _, rfl⟩; exact Or.inr ⟨he, htL, hleaks⟩
      · simp only [innerImpl, implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hu
        split_ifs at hu
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inr ⟨he, htL, hleaks⟩
        · cases hep : es.g.epMgmt Δ qep P r.isSome with
          | none =>
            simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
            subst hu; exact Or.inr ⟨he, htL, hleaks⟩
          | some s₁ =>
            have h1' := epMgmt_epoch_mono_and_leaks_ge es.g s₁ Δ qep t P r.isSome he htL hleaks hep
            simp only [hep] at hu
            split_ifs at hu
            · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hu
              subst hu; exact Or.inl rfl
            · simp only [StateT.run_bind, mem_support_bind_iff] at hu
              rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
              cases vr with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact Or.inl rfl
              | some sc =>
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact Or.inr h1'
      · simp only [innerImpl, implE, challE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hu
        cases habort : (es.abort || es.g.win) with
        | true =>
          simp only [habort, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inr ⟨he, htL, hleaks⟩
        | false =>
          simp only [habort, Bool.false_eq_true, ↓reduceIte] at hu
          cases hep : es.g.epMgmt Δ qep P r.isSome with
          | none =>
            simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
            subst hu; exact Or.inr ⟨he, htL, hleaks⟩
          | some s₁ =>
            have h1' := epMgmt_epoch_mono_and_leaks_ge es.g s₁ Δ qep t P r.isSome he htL hleaks hep
            simp only [hep] at hu
            cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) with
            | true =>
              simp only [hskip, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
              subst hu; exact Or.inr ⟨he, htL, hleaks⟩
            | false =>
              simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu
              cases hdm : π.leakDoom es.g s₁ with
              | true =>
                simp only [hdm, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
                  StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hu
                subst hu; exact Or.inl rfl
              | false =>
                simp only [hdm, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                  mem_support_bind_iff] at hu
                rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
                cases vr with
                | none =>
                  simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2
                  subst h2; exact Or.inl rfl
                | some sc =>
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2
                  subst h2; exact Or.inr h1'
      · simp only [innerImpl, implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hu
        split_ifs at hu
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inr ⟨he, htL, hleaks⟩
        · cases htr : es.g.inTransit P.other c with
          | none =>
            simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
            subst hu; exact Or.inr ⟨he, htL, hleaks⟩
          | some r =>
            simp only [htr, StateT.run_bind, mem_support_bind_iff] at hu
            rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
            have ⟨_, hg1⟩ := hLiftH _ es _ h1
            cases vr with
            | none =>
              simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at h2
              subst h2; exact Or.inl rfl
            | some vr' =>
              cases vr' with
              | none =>
                split_ifs at h2 <;>
                · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2
                  subst h2; exact Or.inr (by rw [hg1]; exact ⟨he, htL, hleaks⟩)
              | some val =>
                simp only [commitE, StateT.run_bind, mem_support_bind_iff] at h2
                rcases h2 with ⟨⟨os1, es2⟩, hc1, hc2⟩
                rcases hc1 with ⟨⟨r', es1'⟩, h1', h2'⟩
                cases r' with
                | none =>
                  simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2'
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hc2
                  subst hc2; exact Or.inl rfl
                | some new' =>
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2'
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hc2
                  subst hc2
                  split_ifs <;> exact Or.inr ⟨accept_epoch_mono es.g P val.1 r.pos t he, htL, hleaks⟩
      · simp only [innerImpl, implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hu
        split_ifs at hu
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inr ⟨he, htL, hleaks⟩
        · simp only [StateT.run_bind, mem_support_bind_iff] at hu
          rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
          have ⟨_, hg1⟩ := hLiftH _ es _ h1
          cases vr with
          | none =>
            simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at h2
            subst h2; exact Or.inl rfl
          | some vr' =>
            cases vr' with
            | none =>
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
              subst h2; exact Or.inr (by rw [hg1]; exact ⟨he, htL, hleaks⟩)
            | some val =>
              dsimp only at h2
              split_ifs at h2
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact Or.inr (by rw [hg1]; exact ⟨he, htL, hleaks⟩)
              · simp only [commitE, StateT.run_bind, mem_support_bind_iff] at h2
                rcases h2 with ⟨⟨os1, es2⟩, hc1, hc2⟩
                rcases hc1 with ⟨⟨r', es1'⟩, h1', h2'⟩
                cases r' with
                | none =>
                  simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2'
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hc2
                  subst hc2; exact Or.inl rfl
                | some new' =>
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2'
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hc2
                  subst hc2; exact Or.inr ⟨accept_epoch_mono es.g P val.1 _ t he, htL, hleaks⟩
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact Or.inr (by rw [hg1]; exact ⟨he, htL, hleaks⟩)
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact Or.inr (by rw [hg1]; exact ⟨he, htL, hleaks⟩)
      · simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr,
          StateT.run_bind, StateT.run_get, pure_bind] at hu
        split_ifs at hu
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inr ⟨he, htL, hleaks⟩
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact Or.inl rfl
        · simp only [StateT.run_bind, mem_support_bind_iff] at hu
          rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
          cases vr with
          | none =>
            simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at h2
            subst h2; exact Or.inl rfl
          | some st =>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at h2
            subst h2; exact Or.inr (afterCorr_leaks_ge es.g P t he hleaks)
  have hGeZero : ∀ {os α β : Type} [MeasurableSpace (Option β)] [DiscreteMeasurableSpace (Option β)]
      (outerImpl : QueryImpl (unifSpec + CryptoGames.CKA.spec Γ CCoins T I) (StateT os ProbComp))
      (oa : AdversaryComp (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
      (f : α → EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K) → Option β)
      (hfNone : ∀ a es, (es.abort = true ∨ canon t es.g = none) → f a es = none)
      es os₀,
      (es.abort = true ∨
        (t ≤ max (es.g.epoch .A) (es.g.epoch .B) ∧
         (∀ l, es.g.tL = some l → t ≤ l) ∧
         (∀ l ∈ es.g.leaks, t ≤ l))) →
      𝒟[((simulateQ outerImpl ((simulateQ innerImpl oa).run es)).run os₀) >>= fun z => pure (f z.1.1 z.1.2)] =
      𝒟[(pure none : ProbComp (Option β))] := by
    intro os α β _ _ outerImpl oa f hfNone
    have hSimGe : ∀ (oa : AdversaryComp _ M CCoins (Header T × E) α) es os₀,
        (es.abort = true ∨
          (t ≤ max (es.g.epoch .A) (es.g.epoch .B) ∧
           (∀ l, es.g.tL = some l → t ≤ l) ∧
           (∀ l ∈ es.g.leaks, t ≤ l))) →
        ∀ z ∈ support ((simulateQ outerImpl ((simulateQ innerImpl oa).run es)).run os₀),
          z.1.2.abort = true ∨ canon t z.1.2.g = none := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure a =>
        intro es os₀ hpre z hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rcases hpre with hab | ⟨_, _, hle⟩
        · exact Or.inl hab
        · exact Or.inr (canon_eq_none_of_leaks_ge t es.g hle)
      | query_bind q cont ih =>
        intro es os₀ hpre z hz
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind,
          StateT.run_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨⟨u, es'⟩, os'⟩, h1, h2⟩
        have hpre' := hStepGe outerImpl q es os₀ hpre _ h1
        exact ih u es' os' hpre' z h2
    intro es os₀ hpre
    refine (evalDist_bind_congr_of_support _ _ (fun _ => pure none) fun z hz => ?_).trans
      (OracleComp.evalDist_bind_const _ _)
    rw [hfNone z.1.1 z.1.2 (hSimGe oa es os₀ hpre z hz)]
  have hStepNone : ∀ {os : Type}
      (outerImpl : QueryImpl (unifSpec + CryptoGames.CKA.spec Γ CCoins T I) (StateT os ProbComp))
      q es os₀,
      ¬ isSmCorrQuery (St := CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) q = true →
      es.g.tL = none → es.g.leaks = [] →
      ∀ z ∈ support ((simulateQ outerImpl ((innerImpl q).run es)).run os₀),
        z.1.2.g.tL = none ∧ z.1.2.g.leaks = [] := by
    intro os outerImpl q es os₀ hnq htL hleaks z hz
    refine mem_support_simulateQ_stateT_fst outerImpl ((innerImpl q).run es)
      (fun u => u.2.g.tL = none ∧ u.2.g.leaks = []) ?_ os₀ hz
    intro u hu
    have hLiftH : ∀ {α : Type}
        (m : CryptoGames.SM.Engine.HM (CryptoGames.CKA.spec Γ CCoins T I)
          (CryptoGames.SM.Construction.CKAUState T I K) α)
        (es0 : EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
          (CryptoGames.SM.Construction.CKAUState T I K)),
        ∀ w ∈ support ((liftH m).run es0), w.2.g = es0.g := by
      intro α m es0 w hw
      unfold liftH StateT.run at hw
      rw [mem_support_bind_iff] at hw
      rcases hw with ⟨⟨_, _⟩, _, hw⟩
      rw [support_pure, Set.mem_singleton_iff] at hw
      subst hw; rfl
    rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp only [innerImpl, implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
        StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
      rcases hu with ⟨_, _, rfl⟩; exact ⟨htL, hleaks⟩
    · simp only [innerImpl, implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hu
      split_ifs at hu
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact ⟨htL, hleaks⟩
      · cases hep : es.g.epMgmt Δ qep P r.isSome with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact ⟨htL, hleaks⟩
        | some s₁ =>
          have h1' := epMgmt_tL_leaks_eq es.g s₁ Δ qep P r.isSome htL hleaks hep
          simp only [hep] at hu
          split_ifs at hu
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hu
            subst hu; exact ⟨htL, hleaks⟩
          · simp only [StateT.run_bind, mem_support_bind_iff] at hu
            rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
            have hg1 := hLiftH _ es _ h1
            cases vr with
            | none =>
              simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at h2
              subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
            | some sc =>
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at h2
              subst h2; exact h1'
    · simp only [innerImpl, implE, challE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hu
      cases habort : (es.abort || es.g.win) with
      | true =>
        simp only [habort, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
        subst hu; exact ⟨htL, hleaks⟩
      | false =>
        simp only [habort, Bool.false_eq_true, ↓reduceIte] at hu
        cases hep : es.g.epMgmt Δ qep P r.isSome with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact ⟨htL, hleaks⟩
        | some s₁ =>
          have h1' := epMgmt_tL_leaks_eq es.g s₁ Δ qep P r.isSome htL hleaks hep
          simp only [hep] at hu
          cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) with
          | true =>
            simp only [hskip, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
            subst hu; exact ⟨htL, hleaks⟩
          | false =>
            simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu
            cases hdm : π.leakDoom es.g s₁ with
            | true =>
              simp only [hdm, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
                StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hu
              subst hu; exact ⟨htL, hleaks⟩
            | false =>
              simp only [hdm, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                mem_support_bind_iff] at hu
              rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
              have hg1 := hLiftH _ es _ h1
              cases vr with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
              | some sc =>
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; exact h1'
    · simp only [innerImpl, implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hu
      split_ifs at hu
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact ⟨htL, hleaks⟩
      · cases htr : es.g.inTransit P.other c with
        | none =>
          simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
          subst hu; exact ⟨htL, hleaks⟩
        | some r =>
          simp only [htr, StateT.run_bind, mem_support_bind_iff] at hu
          rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
          have hg1 := hLiftH _ es _ h1
          cases vr with
          | none =>
            simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at h2
            subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
          | some vr' =>
            cases vr' with
            | none =>
              split_ifs at h2 <;>
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2
                subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
            | some val =>
              simp only [commitE, StateT.run_bind, mem_support_bind_iff] at h2
              rcases h2 with ⟨⟨os1, es2⟩, hc1, hc2⟩
              rcases hc1 with ⟨⟨r', es1'⟩, h1', h2'⟩
              have hg2 := hLiftH _ es1 _ h1'
              cases r' with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2'
                rcases h2' with ⟨rfl, rfl⟩
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hc2
                subst hc2; rw [hg2, hg1]; exact ⟨htL, hleaks⟩
              | some new' =>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2'
                rcases h2' with ⟨rfl, rfl⟩
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hc2
                subst hc2; split_ifs <;> exact ⟨htL, hleaks⟩
    · simp only [innerImpl, implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hu
      split_ifs at hu
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact ⟨htL, hleaks⟩
      · simp only [StateT.run_bind, mem_support_bind_iff] at hu
        rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩
        have hg1 := hLiftH _ es _ h1
        cases vr with
        | none =>
          simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at h2
          subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
        | some vr' =>
          cases vr' with
          | none =>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
            subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
          | some val =>
            dsimp only at h2
            split_ifs at h2
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
              subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
            · simp only [commitE, StateT.run_bind, mem_support_bind_iff] at h2
              rcases h2 with ⟨⟨os1, es2⟩, hc1, hc2⟩
              rcases hc1 with ⟨⟨r', es1'⟩, h1', h2'⟩
              have hg2 := hLiftH _ es1 _ h1'
              cases r' with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at h2'
                rcases h2' with ⟨rfl, rfl⟩
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hc2
                subst hc2; rw [hg2, hg1]; exact ⟨htL, hleaks⟩
              | some new' =>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2'
                rcases h2' with ⟨rfl, rfl⟩
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hc2
                subst hc2; exact ⟨htL, hleaks⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at h2
              subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
              subst h2; rw [hg1]; exact ⟨htL, hleaks⟩
    · exact absurd rfl hnq
  have hLiftHFlip : ∀ {α : Type}
      (m : CryptoGames.SM.Engine.HM (CryptoGames.CKA.spec Γ CCoins T I)
        (CryptoGames.SM.Construction.CKAUState T I K) α)
      (es : EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K)),
      (liftH m).run (flipBE es) = Prod.map id flipBE <$> (liftH m).run es := by
    intro α m es
    simp [flipBE]
  have hCommitFlip : ∀ (s : GameState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E))
      P old new pos
      (es : EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K)),
      (commitE hk (flipB s) P old new pos).run (flipBE es) =
        Prod.map (Option.map flipB) flipBE <$> (commitE hk s P old new pos).run es := by
    intro s P old new pos es
    simp only [commitE, StateT.run_bind, hLiftHFlip, bind_map_left, map_bind]
    have hhk : hk.commit ((flipB s).accept P new pos) P old new =
        hk.commit (s.accept P new pos) P old new := rfl
    rw [hhk]
    refine bind_congr fun ⟨r, es1⟩ => ?_
    cases r with
    | none => simp [abortE, flipBE]
    | some new' => simp [flipB, flipBE, GameState.accept, GameState.delete]
  have hFlipComm : ∀ q (es : EState _ M _ _),
      (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      (innerImpl q).run (flipBE es) = Prod.map id flipBE <$> (innerImpl q).run es := by
    intro q es hne
    rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [innerImpl, implE, CryptoGames.SM.Engine.coinsE, flipBE, StateT.run_lift, map_eq_bind_pure_comp]
    · simp only [innerImpl, implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
      rw [hcond]
      cases (es.abort || es.g.win) with
      | true => simp [flipBE]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, flipBE, epMgmt_flipB]
        cases es.g.epMgmt Δ qep P r.isSome with
        | none => simp [flipBE]
        | some s₁ =>
          simp only [Option.map_some]
          have hdoom : π.leakDoom (flipB es.g) (flipB s₁) = π.leakDoom es.g s₁ := rfl
          simp only [hdoom]
          cases π.leakDoom es.g s₁ with
          | true => simp [abortE, flipBE]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
            have hv : CryptoGames.SM.Engine.vSend hk (flipB s₁) P ((flipB s₁).st P) m none r =
                CryptoGames.SM.Engine.vSend hk s₁ P (s₁.st P) m none r := rfl
            rw [hv]
            have hL := hLiftHFlip (CryptoGames.SM.Engine.vSend hk s₁ P (s₁.st P) m none r) es
            simp only [flipBE] at hL
            rw [hL, bind_map_left, map_bind]
            refine bind_congr fun ⟨vr, es1⟩ => ?_
            cases vr with
            | none => simp [abortE, flipBE]
            | some sc => simp [flipB, flipBE, GameState.record, GameState.safeCh]; rfl
    · exact absurd rfl (hne P m₀ m₁ r)
    · simp only [innerImpl, implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
      rw [hcond]
      cases (es.abort || es.g.win) with
      | true => simp [flipBE]
      | false =>
        have htr : (flipBE es).g.inTransit P.other c = es.g.inTransit P.other c := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, htr]
        cases es.g.inTransit P.other c with
        | none => simp [flipBE]
        | some r =>
          simp only [StateT.run_bind]
          have hv : CryptoGames.SM.Engine.vRecv hk (flipBE es).g P ((flipBE es).g.st P) c (some r) =
              CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c (some r) := rfl
          rw [hv, hLiftHFlip, bind_map_left, map_bind]
          refine bind_congr fun ⟨vr, es1⟩ => ?_
          dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
          cases vr with
          | none => simp [abortE, flipBE]
          | some vr' =>
            cases vr' with
            | none =>
              have hm : (flipBE es).g.mustBeCorrect fs.maxSkip P r = es.g.mustBeCorrect fs.maxSkip P r := rfl
              simp only [flipBE] at hm ⊢
              simp only [hm]
              split_ifs <;> simp [flipB, flipBE]
            | some val =>
              rcases val with ⟨st', t', i', m'⟩
              dsimp only
              simp only [StateT.run_bind, flipBE]
              have hst : (flipB es.g).st P = es.g.st P := rfl
              have hC := hCommitFlip es.g P (es.g.st P) st' r.pos es1
              simp only [flipBE] at hC
              rw [hst, hC, bind_map_left, map_bind]
              refine bind_congr fun ⟨os1, es2⟩ => ?_
              dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
              cases os1 with
              | none => simp [flipBE]
              | some s₁ =>
                have hm : (flipB es.g).mustBeCorrect fs.maxSkip P r = es.g.mustBeCorrect fs.maxSkip P r := rfl
                have hch : (flipB es.g).chall.contains r.pos = es.g.chall.contains r.pos := rfl
                simp only [hm, hch]; split_ifs <;> simp [flipB, flipBE]
    · simp only [innerImpl, implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win || ((flipBE es).g.inTransit P.other c).isSome || !((flipBE es).g.safeInj Δ)) =
          (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) := rfl
      rw [hcond]
      cases (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) with
      | true => simp [flipBE]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        have hv : CryptoGames.SM.Engine.vRecv hk (flipBE es).g P ((flipBE es).g.st P) c none =
            CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c none := rfl
        rw [hv, hLiftHFlip, bind_map_left, map_bind]
        refine bind_congr fun ⟨vr, es1⟩ => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        cases vr with
        | none => simp [abortE, flipBE]
        | some vr' =>
          cases vr' with
          | none => simp [flipBE]
          | some val =>
            rcases val with ⟨st', t', i', m'⟩
            dsimp only
            have htriv : (flipBE es).g.trivial Δ ⟨P.other, t', i'⟩ =
                es.g.trivial Δ ⟨P.other, t', i'⟩ := rfl
            simp only [flipBE] at htriv ⊢
            cases hqep : decide (qep + 1 < t') with
            | true =>
              simp only [decide_eq_true_eq] at hqep
              simp [hqep, flipBE]
            | false =>
              simp only [decide_eq_false_iff_not] at hqep
              simp only [hqep, ↓reduceIte, htriv]
              cases es.g.trivial Δ ⟨P.other, t', i'⟩ with
              | true =>
                simp only [↓reduceIte, StateT.run_bind]
                have hst : (flipB es.g).st P = es.g.st P := rfl
                have hC := hCommitFlip es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es1
                simp only [flipBE] at hC
                rw [hst, hC, bind_map_left, map_bind]
                refine bind_congr fun ⟨os1, es2⟩ => ?_
                dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
                cases os1 with
                | none => simp [flipBE]
                | some s₁ => simp [flipB, flipBE]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp [flipB, flipBE]
    · simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win || !((flipBE es).g.corrAllowed P)) =
          (es.abort || es.g.win || !(es.g.corrAllowed P)) := rfl
      rw [hcond]
      cases (es.abort || es.g.win || !(es.g.corrAllowed P)) with
      | true => simp [flipBE]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdoom : (π.leakDoom (flipBE es).g ((flipBE es).g.afterCorr P) || π.corrDoom (flipBE es).g P) =
            (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) := rfl
        simp only [hdoom]
        cases (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) with
        | true => simp [abortE, flipBE]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          have hv : hk.reveal (flipBE es).g P ((flipBE es).g.st P) = hk.reveal es.g P (es.g.st P) := rfl
          rw [hv, hLiftHFlip, bind_map_left, map_bind]
          refine bind_congr fun ⟨vr, es1⟩ => ?_
          dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
          cases vr with
          | none => simp [abortE, flipBE]
          | some st => simp [flipB, flipBE, GameState.afterCorr, GameState.leak]
  have hFlip : ∀ {os α β : Type} [MeasurableSpace (Option β)] [DiscreteMeasurableSpace (Option β)]
      (outerImpl : QueryImpl (unifSpec + CryptoGames.CKA.spec Γ CCoins T I) (StateT os ProbComp))
      (oa : AdversaryComp (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
      (f : α → EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K) → Option β)
      (hfFlip : ∀ a es, f a (flipBE es) = f a es)
      (hfNone : ∀ a es, (es.abort = true ∨ canon t es.g = none) → f a es = none)
      (corr : Bool), SmFsGuarded corr oa →
      ∀ es os₀,
        (corr = false → es.g.tL = none ∧ es.g.leaks = [] ∧ max (es.g.epoch .A) (es.g.epoch .B) < t) →
        𝒟[((simulateQ outerImpl ((simulateQ innerImpl oa).run es)).run os₀) >>= fun z => pure (f z.1.1 z.1.2)] =
        𝒟[((simulateQ outerImpl ((simulateQ innerImpl oa).run (flipBE es))).run os₀) >>= fun z => pure (f z.1.1 z.1.2)] := by
    intro os α β _ _ outerImpl oa f hfFlip hfNone
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro corr _ es os₀ _
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, hfFlip]
    | query_bind q cont ih =>
      intro corr hoa es os₀ hpre
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind,
        simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
        bind_assoc, bind_assoc]
      rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · rw [hFlipComm (.inl n) es (by intro _ _ _ _ h; cases h), simulateQ_map, StateT.run_map, bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨r, es'⟩, os'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have hes' : es' = es := mem_support_simulateQ_stateT_fst outerImpl _ (fun u => u.2 = es)
          (fun u hu => by
            simp only [innerImpl, implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
              StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
            rcases hu with ⟨_, _, rfl⟩; rfl) os₀ h1
        subst es'
        exact ih r corr (hoa r) es os' hpre
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ es (by intro _ _ _ _ h; cases h), simulateQ_map, StateT.run_map, bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨res, es'⟩, os'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone outerImpl _ es os₀ (by simp [isSmCorrQuery]) htL hleaks ((res, es'), os') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (es'.g.epoch .A) (es'.g.epoch .B) < t
        · exact ih res false (hcont res) es' os' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (es'.g.epoch .A) (es'.g.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero outerImpl (cont res) f hfNone es' os'
              (Or.inr ⟨hge, fun l hl => by simp [htL'] at hl, fun l hl => by simp [hleaks'] at hl⟩),
            hGeZero outerImpl (cont res) f hfNone (flipBE es') os'
              (Or.inr ⟨hge, fun l hl => by simp [flipBE, flipB, htL'] at hl,
                fun l hl => by simp [flipBE, flipB, hleaks'] at hl⟩)]
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, hlt⟩ := hpre rfl
        have hqEq : innerImpl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) =
            challE hk Δ qep cfg π (P, m₀, m₁, r) := rfl
        rw [hqEq]
        simp only [challE, StateT.run_bind, StateT.run_get, pure_bind]
        have habEq : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
        rw [habEq]
        cases hab : (es.abort || es.g.win) with
        | true =>
          simp only [↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
          exact ih none false (hcont none) es os₀ (fun _ => ⟨htL, hleaks, hlt⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, flipBE, epMgmt_flipB]
          cases hep : es.g.epMgmt Δ qep P r.isSome with
          | none =>
            simp only [Option.map_none, StateT.run_pure, simulateQ_pure, pure_bind]
            exact ih none false (hcont none) es os₀ (fun _ => ⟨htL, hleaks, hlt⟩)
          | some s₁ =>
            simp only [Option.map_some]
            have ⟨htL1, hleaks1⟩ := epMgmt_tL_leaks_eq es.g s₁ Δ qep P r.isSome htL hleaks hep
            have hskipEq : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) =
                (!((flipB s₁).safeCh Δ P) || !(cfg.challAllowedIn ((flipB s₁).epoch P))) := rfl
            rw [← hskipEq]
            by_cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) = true
            · simp only [hskip, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
              exact ih none false (hcont none) es os₀ (fun _ => ⟨htL, hleaks, hlt⟩)
            · have hepEq : s₁.epoch P = t := by
                have hall : cfg.challAllowedIn (s₁.epoch P) = true := by
                  cases hc : cfg.challAllowedIn (s₁.epoch P)
                  · simp [hc] at hskip
                  · rfl
                simpa [cfg, Config.priv] using hall
              have hge : t ≤ max (s₁.epoch .A) (s₁.epoch .B) := by
                cases P <;> simp [hepEq]
              have hdoomEq : π.leakDoom (flipB es.g) (flipB s₁) = π.leakDoom es.g s₁ := rfl
              simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte, hdoomEq]
              by_cases hdoom : π.leakDoom es.g s₁ = true
              · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
                  StateT.run_pure, pure_bind, simulateQ_pure]
                rw [hGeZero outerImpl (cont none) f hfNone { es with abort := true } os₀ (Or.inl rfl),
                  hGeZero outerImpl (cont none) f hfNone { g := flipB es.g, h := es.h, abort := true } os₀ (Or.inl rfl)]
              · simp only [Bool.eq_false_iff.mpr hdoom, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, simulateQ_bind, bind_assoc]
                refine ((evalDist_bind_congr_of_support _ _ (fun _ => pure none)
                  fun ⟨⟨vr, es1⟩, os1⟩ _ => ?_).trans (OracleComp.evalDist_bind_const _ _)).trans
                  (((evalDist_bind_congr_of_support _ _ (fun _ => pure none)
                    fun ⟨⟨vr, es1⟩, os1⟩ _ => ?_).trans (OracleComp.evalDist_bind_const _ _)).symm)
                · cases vr with
                  | none =>
                    simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                      pure_bind, simulateQ_pure]
                    exact hGeZero outerImpl (cont none) f hfNone _ os1 (Or.inl rfl)
                  | some sc =>
                    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
                      pure_bind, simulateQ_pure]
                    exact hGeZero outerImpl (cont (some sc.2)) f hfNone _ os1
                      (Or.inr ⟨hge, fun l hl => by simp [GameState.record, htL1] at hl,
                        fun l hl => by simp [GameState.record, hleaks1] at hl⟩)
                · cases vr with
                  | none =>
                    simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                      pure_bind, simulateQ_pure]
                    exact hGeZero outerImpl (cont none) f hfNone _ os1 (Or.inl rfl)
                  | some sc =>
                    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
                      pure_bind, simulateQ_pure]
                    exact hGeZero outerImpl (cont (some sc.2)) f hfNone _ os1
                      (Or.inr ⟨hge, fun l hl => by simp [GameState.record, flipB, htL1] at hl,
                        fun l hl => by simp [GameState.record, flipB, hleaks1] at hl⟩)
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ es (by intro _ _ _ _ h; cases h), simulateQ_map, StateT.run_map, bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨res, es'⟩, os'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone outerImpl _ es os₀ (by simp [isSmCorrQuery]) htL hleaks ((res, es'), os') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (es'.g.epoch .A) (es'.g.epoch .B) < t
        · exact ih res false (hcont res) es' os' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (es'.g.epoch .A) (es'.g.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero outerImpl (cont res) f hfNone es' os'
              (Or.inr ⟨hge, fun l hl => by simp [htL'] at hl, fun l hl => by simp [hleaks'] at hl⟩),
            hGeZero outerImpl (cont res) f hfNone (flipBE es') os'
              (Or.inr ⟨hge, fun l hl => by simp [flipBE, flipB, htL'] at hl,
                fun l hl => by simp [flipBE, flipB, hleaks'] at hl⟩)]
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks, _⟩ := hpre rfl
        rw [hFlipComm _ es (by intro _ _ _ _ h; cases h), simulateQ_map, StateT.run_map, bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨res, es'⟩, os'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have ⟨htL', hleaks'⟩ := hStepNone outerImpl _ es os₀ (by simp [isSmCorrQuery]) htL hleaks ((res, es'), os') h1
        dsimp only at htL' hleaks'
        by_cases hlt : max (es'.g.epoch .A) (es'.g.epoch .B) < t
        · exact ih res false (hcont res) es' os' (fun _ => ⟨htL', hleaks', hlt⟩)
        · have hge : t ≤ max (es'.g.epoch .A) (es'.g.epoch .B) := Nat.le_of_not_lt hlt
          rw [hGeZero outerImpl (cont res) f hfNone es' os'
              (Or.inr ⟨hge, fun l hl => by simp [htL'] at hl, fun l hl => by simp [hleaks'] at hl⟩),
            hGeZero outerImpl (cont res) f hfNone (flipBE es') os'
              (Or.inr ⟨hge, fun l hl => by simp [flipBE, flipB, htL'] at hl,
                fun l hl => by simp [flipBE, flipB, hleaks'] at hl⟩)]
      · rw [hFlipComm _ es (by intro _ _ _ _ h; cases h), simulateQ_map, StateT.run_map, bind_map_left]
        refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨res, es'⟩, os'⟩ h1 => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        have hres : res = none → (es'.abort = true ∨ es' = es) :=
          mem_support_simulateQ_stateT_fst outerImpl _ (fun u => u.1 = none → u.2.abort = true ∨ u.2 = es)
            (fun u hu hr => by
              simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr,
                StateT.run_bind, StateT.run_get, pure_bind] at hu
              split_ifs at hu
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
                subst hu; exact Or.inr rfl
              · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hu
                subst hu; exact Or.inl rfl
              · simp only [StateT.run_bind, mem_support_bind_iff] at hu
                rcases hu with ⟨⟨vr, es1⟩, _, h2⟩
                cases vr with
                | none =>
                  simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2
                  subst h2; exact Or.inl rfl
                | some st =>
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at h2
                  subst h2; simp at hr) os₀ h1
        cases res with
        | none =>
          rcases hres rfl with hab' | hes'
          · rw [hGeZero outerImpl (cont none) f hfNone es' os' (Or.inl hab'),
              hGeZero outerImpl (cont none) f hfNone (flipBE es') os' (Or.inl hab')]
          · subst es'
            exact ih none corr hoa.1 es os' hpre
        | some st =>
          exact ih (some st) true (hoa.2 st) es' os' (fun h => by cases h)
  unfold CryptoGames.CKA.branch redCKAPrivUUniAll redCKAPrivUUniAt
  refine evalDist_bind_congr ($ᵗ KC) _ _ fun kc => ?_
  set outerImpl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (CryptoGames.CKA.GameState Γ T) ProbComp) +
    CryptoGames.CKA.oracleImpl cka Δcka 0
  set os₀ : CryptoGames.CKA.GameState Γ T := CryptoGames.CKA.initState cka kc false
  have hOfLiftId : QueryImpl.ofLift unifSpec ProbComp = QueryImpl.id' unifSpec :=
    funext fun _ => rfl
  have hSampleT : ∀ (os : CryptoGames.CKA.GameState Γ T),
      (simulateQ outerImpl (sampleT Bool : CryptoGames.SM.Engine.TComp (CryptoGames.CKA.spec Γ CCoins T I) Bool)).run os =
        (·, os) <$> ($ᵗ Bool : ProbComp Bool) := fun os => by
    dsimp only [outerImpl]; rw [hOfLiftId]
    simp [sampleT, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, hSampleT, bind_map_left]
  have hAdmNone : lastLeakGuessAdmissible (2 + Δcka) none t = true := by
    simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  have hPostAll : ∀ (b : Bool)
      (r : Option (Bool × EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K)))
      (os1 : CryptoGames.CKA.GameState Γ T),
      ((fun x => x.1) <$>
        (simulateQ outerImpl
          (match r with
           | none => sampleT Bool
           | some (b', es) =>
             if privValidUni (2 + Δcka) t es then pure (b == b') else sampleT Bool)).run os1) =
      (if (match r with | none => false | some (_, es) => privValidUni (2 + Δcka) t es)
       then pure (b == (match r with | none => false | some (b', _) => b'))
       else ($ᵗ Bool : ProbComp Bool)) := by
    intro b r os1
    cases r with
    | none => simp [hSampleT]
    | some bes =>
      rcases bes with ⟨b', es⟩
      dsimp only
      split_ifs <;> simp [hSampleT]
  have hPostAt : ∀ (b : Bool)
      (r : Option (Bool × EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K)))
      (os1 : CryptoGames.CKA.GameState Γ T),
      ((fun x => x.1) <$>
        (simulateQ outerImpl
          (match r with
           | none => sampleT Bool
           | some (b', es) => CryptoGames.SM.Engine.privOut (2 + Δcka) ⟨false, none, t⟩ b b' es)).run os1) =
      (if (match r with | none => false | some (_, es) => !es.abort && (canon t es.g == none))
       then pure (b == (match r with | none => false | some (b', _) => b'))
       else ($ᵗ Bool : ProbComp Bool)) := by
    intro b r os1
    cases r with
    | none => simp [hSampleT]
    | some bes =>
      rcases bes with ⟨b', es⟩
      unfold CryptoGames.SM.Engine.privOut
      simp only [hAdmNone, Bool.and_true]
      split_ifs
      · simp
      · dsimp only [outerImpl]; rw [hOfLiftId]
        simp [QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  have hPostAllEq :
      (do
        let a ← ($ᵗ Bool : ProbComp Bool)
        let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
        (fun x => x.1) <$>
          (simulateQ outerImpl
            (match a_1.1 with
             | none => sampleT Bool
             | some (b', es) =>
               if privValidUni (2 + Δcka) t es then pure (a == b') else sampleT Bool)).run a_1.2) =
      (do
        let a ← ($ᵗ Bool : ProbComp Bool)
        let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
        if (match a_1.1 with | none => false | some (_, es) => privValidUni (2 + Δcka) t es)
        then pure (a == (match a_1.1 with | none => false | some (b', _) => b'))
        else ($ᵗ Bool : ProbComp Bool)) :=
    bind_congr fun a => bind_congr fun ⟨r, os1⟩ => hPostAll a r os1
  have hPostAtEq :
      (do
        let a ← ($ᵗ Bool : ProbComp Bool)
        let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
        (fun x => x.1) <$>
          (simulateQ outerImpl
            (match a_1.1 with
             | none => sampleT Bool
             | some (b', es) => CryptoGames.SM.Engine.privOut (2 + Δcka) ⟨false, none, t⟩ a b' es)).run a_1.2) =
      (do
        let a ← ($ᵗ Bool : ProbComp Bool)
        let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
        if (match a_1.1 with | none => false | some (_, es) => !es.abort && (canon t es.g == none))
        then pure (a == (match a_1.1 with | none => false | some (b', _) => b'))
        else ($ᵗ Bool : ProbComp Bool)) :=
    bind_congr fun a => bind_congr fun ⟨r, os1⟩ => hPostAt a r os1
  refine Eq.trans (congrArg evalDist hPostAllEq) (Eq.trans ?_ (congrArg evalDist hPostAtEq).symm)
  refine evalDist_cond_eq_of_diff_inv
    (fun b => (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t b A)).run os₀)
    (fun z => match z.1 with | none => false | some (b', _) => b')
    (fun z => match z.1 with | none => false | some (_, es) => privValidUni Δ t es)
    (fun z => match z.1 with | none => false | some (_, es) => !es.abort && (canon t es.g == none))
    (fun z hz => by
      cases hr : z.1 with
      | none => simp [hr] at hz
      | some bes =>
        rcases bes with ⟨b', es⟩
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at hz
        simp [privValidUni, hz.1, hz.2, Δ, hAdmNone])
    ?_
  unfold runCKAUUni engRun
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine evalDist_bind_congr _ _ _ fun ⟨⟨vs, h1⟩, os1⟩ => ?_
  cases vs with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | some p =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
      pure_bind]
    let esT : EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
        (CryptoGames.SM.Construction.CKAUState T I K) :=
      { g := { st := fun P => match P with | .A => p.1 | .B => p.2, b := true }, h := h1 }
    exact hFlip outerImpl A
      (fun b' es =>
        if privValidUni Δ t es && !(!es.abort && (canon t es.g == none)) then some b' else none)
      (fun _ _ => rfl)
      (fun _ es h => by
        rcases h with hab | hc
        · simp [privValidUni, hab]
        · simp [privValidUni, hc, Δ, hAdmNone])
      false hfs esT os1 (fun _ => ⟨rfl, rfl, by simpa [esT] using ht⟩)

end NoLeakInvariants

/-! ## 4. Zero-DDH Figure 8 Authenticity & Privacy under `SmNoCorr` -/

section Fig8NoCorr

private lemma evalDist_bind_apply_local_hndl {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (oa : ProbComp α) (f : α → ProbComp β) (s : Set β) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= f] s = ∫⁻ a, 𝒟[f a] s ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private lemma apply_le_add_boolDist_hndl (μ ν : Measure Bool) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.IsProbabilityMeasure ν] (v : Bool) : μ {v} ≤ ν {v} + μ.boolDist ν := by
  cases v
  · have h := Measure.apply_true_le_add_boolDist ν μ
    rw [Measure.boolDist_comm] at h
    have : μ {false} + μ {true} ≤ (ν {false} + μ.boolDist ν) + μ {true} :=
      calc μ {false} + μ {true} = 1 := by
            rw [add_comm]; exact CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false μ
        _ = ν {true} + ν {false} :=
            (CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false ν).symm
        _ ≤ (μ {true} + μ.boolDist ν) + ν {false} := by gcongr
        _ = (ν {false} + μ.boolDist ν) + μ {true} := by ring
    exact (ENNReal.add_le_add_iff_right (MeasureTheory.measure_ne_top μ _)).1 this
  · exact Measure.apply_true_le_add_boolDist μ ν

private lemma boolDist_bind_le_lintegral_hndl {α : Type} (oa : ProbComp α)
    (f g : α → ProbComp Bool) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= f].boolDist 𝒟[oa >>= g] ≤ ∫⁻ a, 𝒟[f a].boolDist 𝒟[g a] ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  refine Measure.boolDist_le_of_apply_le _ _ fun v => ?_
  rw [evalDist_bind_apply_local_hndl, evalDist_bind_apply_local_hndl,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono fun a => apply_le_add_boolDist_hndl _ _ v

private lemma boolBias_mix_fsCoin_eq_lintegral_hndl
    {T K SS RS M E α β : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [SampleableType K] (oa : ProbComp α)
    (fsFam : α → FSAEADScheme K SS RS (Header T) M E)
    (C : α → CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E β) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool)].boolBias =
      ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool) ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let W : α → ProbComp Bool := fun o => do
    let b ← $ᵗ Bool
    let k ← $ᵗ K
    let (_, st) ← (simulateQ (fsFullImpl (fsFam o)) (C o)).run (CryptoGames.FSAEAD.initState (fsFam o) k b)
    pure st.win
  have hgame : 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool)] =
      𝒟[(oa >>= W) >>= fun w => if w then pure true else ($ᵗ Bool : ProbComp Bool)] := by
    rw [bind_assoc]
    refine evalDist_bind_congr oa _ _ fun o => ?_
    refine CryptoGames.Lazy.DEq.evalDist_eq ?_
    unfold CryptoGames.FSAEAD.game W
    simp only [bind_assoc, pure_bind]
    refine CryptoGames.Lazy.DEq.bind_right _ fun b => CryptoGames.Lazy.DEq.bind_right _ fun k => ?_
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine CryptoGames.Lazy.DEq.bind_right _ fun z =>
      CryptoGames.SM.Construction.PrivL15.DEq.of_evalDist_eq ?_
    exact evalDist_coin_or_win (fsFam o) b z.2
  rw [hgame, boolBias_coin_or_win, evalDist_bind_apply_local_hndl]
  refine MeasureTheory.lintegral_congr fun o => ?_
  exact (advantage_bind_sampleT_bool (fs := fsFam o) (C o)).symm

/-- Zero-DDH Stage-2 mixture Theorem 12 under `SmFsGuarded false`: eliminates ALL `CKA.advantage`
terms and all `tL = some l` terms (permitting real `corr-P` Forward Secrecy), retaining only
`redPRNGPriv ... none t` and `redFSPrivUni` / `redFSPrivUniCoin`. -/
theorem theorem12_stage2_mix_fsGuarded
    {KC Γ CCoins T I KR Sig K SS RS M E α : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (lam : I) (Δcka qep : ℕ) (hc : cka.Correct) (oa : ProbComp α)
    (fsFam : α → FSAEADScheme K SS RS (Header T) M E) (t : ℕ)
    (A : α → SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hfs : ∀ o, SmFsGuarded false (A o)) :
    𝒟[oa >>= fun o => privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)].boolBias ≤
      2 * (𝒟[oa >>= fun o => PRFPRNG.branch prng true
              (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))].boolDist
            𝒟[oa >>= fun o => PRFPRNG.branch prng false
              (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))])
        + 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
            (redFSPrivUni cka prng (fsFam o) lam Δcka qep t (A o))].boolBias
        + 2 * 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
            (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o))].boolBias := by
  let _ : MeasurableSpace α := ⊤
  have hPrivEq : ∀ o,
      𝒟[privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)] =
      𝒟[privGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep none t (A o)] := fun o =>
    evalDist_privAllGame_eq_privGame_none_of_smFsGuarded _ (2 + Δcka) qep t (A o) (hfs o)
  set G0 := 𝒟[oa >>= fun o => privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)]
  set cT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 true
    (redCKAPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set cF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
    (redCKAPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set pT := 𝒟[oa >>= fun o => PRFPRNG.branch prng true
    (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set pF := 𝒟[oa >>= fun o => PRFPRNG.branch prng false
    (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set GFS := 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
    (redFSPrivUni cka prng (fsFam o) lam Δcka qep t (A o))]
  set GFSC := 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
    (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o))]
  have h13 : G0 = cF := by
    calc G0 = 𝒟[oa >>= fun o => privGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep none t (A o)] :=
          evalDist_bind_congr oa _ _ hPrivEq
      _ = cF := evalDist_bind_congr oa _ _ fun o =>
          (privGame_dEq_redCKAPriv cka prng (fsFam o) lam Δcka qep none t hc (A o)).evalDist_eq
  have hCKA0 : cT = cF := congrArg evalDist (bind_congr fun o => cka_branch_zero_eq cka Δcka _)
  have h14 : cT = pF :=
    evalDist_bind_congr oa _ _ fun o =>
      (branch_redCKAPriv_dEq_redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o)).evalDist_eq
  have hG0_pF : G0 = pF := h13.trans (hCKA0.symm.trans h14)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hpol0 : polUni12 Δcka 0 = (Mode.mk false none 0).policy := by
      unfold polUni12 Mode.policy; simp
    have hfs0 : ∀ o, redFSPrivUni cka prng (fsFam o) lam Δcka qep 0 (A o) =
        redFSPriv cka prng (fsFam o) lam Δcka qep none 0 (A o) := fun o => by
      unfold redFSPrivUni redFSPriv runFSUni runFS
      rw [hpol0]
      refine bind_congr fun r => ?_
      cases r with
      | none => rfl
      | some bes =>
        rcases bes with ⟨b', es⟩
        have hc0 : canon 0 es.g = none := by
          unfold canon; simp
        have hv : privValidUni (2 + Δcka) 0 es =
            CryptoGames.SM.Engine.privValid (2 + Δcka) ⟨false, none, 0⟩ es := by
          unfold privValidUni CryptoGames.SM.Engine.privValid
          rw [hc0]; simp
        simp [hv]
    have hfsc0 : ∀ o, redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep 0 (A o) =
        redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o) := fun o => by
      unfold redFSPrivUniCoin redFSPrivCoin runFSUni runFS
      rw [hpol0]; rfl
    have hGC : GFSC.boolBias =
        ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
          (redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o)) ∂𝒟[oa] := by
      have heq : GFSC = 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
          (redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o))] :=
        congrArg evalDist (bind_congr fun o => by rw [hfsc0 o])
      rw [heq]
      exact boolBias_mix_fsCoin_eq_lintegral_hndl oa fsFam
        (fun o => runFS cka prng (fsFam o) lam Δcka qep ⟨false, none, 0⟩ 0 false (A o))
    have h15 : pT.boolDist GFS ≤ GFSC.boolBias := by
      have heq : GFS = 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
          (redFSPriv cka prng (fsFam o) lam Δcka qep none 0 (A o))] :=
        congrArg evalDist (bind_congr fun o => by rw [hfs0 o])
      rw [hGC, heq]
      refine (boolDist_bind_le_lintegral_hndl oa _ _).trans (MeasureTheory.lintegral_mono fun o => ?_)
      rw [branch_true_eq_eager]
      simp only [simulateQ_redPRNGPriv]
      rw [evalDist_swap_three, evalDist_game_redFSPriv, advantage_redFSPrivCoin]
      refine boolDist_le_of_closeBy ?_
      refine closeBy_bind ($ᵗ Bool) fun b => closeBy_bind ($ᵗ K) fun k_fs => ?_
      simp only [runHM_initPRNG_eq, runHM_initFS_eq, bind_assoc]
      refine closeBy_bind ($ᵗ KR) fun kr => closeBy_bind ($ᵗ KC) fun kc => ?_
      exact closeBy_init_after_keys cka prng (fsFam o) lam Δcka qep none 0 (A o) rfl b k_fs kr kc
    rw [hG0_pF]
    have hp' : pF.boolBias ≤ pT.boolBias + 2 * pT.boolDist pF := by
      rw [Measure.boolDist_comm]; exact boolBias_le_add_two_mul_boolDist pF pT
    have hg : pT.boolBias ≤ GFS.boolBias + 2 * pT.boolDist GFS :=
      boolBias_le_add_two_mul_boolDist pT GFS
    calc pF.boolBias
        ≤ pT.boolBias + 2 * pT.boolDist pF := hp'
      _ ≤ (GFS.boolBias + 2 * GFSC.boolBias) + 2 * pT.boolDist pF := by
          gcongr; exact hg.trans (add_le_add le_rfl (mul_le_mul_right h15 2))
      _ = 2 * pT.boolDist pF + GFS.boolBias + 2 * GFSC.boolBias := by ring
  · set cUT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 true
      (redCKAPrivU cka prng (fsFam o) lam Δcka qep none t (A o))]
    set cUF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
      (redCKAPrivU cka prng (fsFam o) lam Δcka qep none t (A o))]
    set GU := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
      (redCKAPrivUUniAll cka prng (fsFam o) lam Δcka qep t (A o))]
    have h14U : cUT = pT :=
      evalDist_bind_congr oa _ _ fun o =>
        (branch_redCKAPrivU_true_dEq_redPRNGPriv_true cka prng (fsFam o) lam Δcka qep
          none t ht rfl (A o)).evalDist_eq
    have hCKAU0 : cUT = cUF := congrArg evalDist (bind_congr fun o => cka_branch_zero_eq cka Δcka _)
    have h13U : 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng (fsFam o) lam Δcka qep none t (A o))] = cUF :=
      evalDist_bind_congr oa _ _ fun o =>
        (branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false cka prng (fsFam o) lam Δcka qep
          hc none t ht rfl (A o)).evalDist_eq
    have hUniEq : GU = 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng (fsFam o) lam Δcka qep none t (A o))] :=
      evalDist_bind_congr oa _ _ fun o =>
        evalDist_redCKAPrivUUniAll_eq_redCKAPrivUUniAt_none_of_smFsGuarded cka prng (fsFam o) lam
          Δcka qep t ht (A o) (hfs o)
    have hpT_GU : pT = GU := h14U.symm.trans (hCKAU0.trans (h13U.symm.trans hUniEq.symm))
    have hGFSC : GFSC.boolBias =
        ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
          (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o)) ∂𝒟[oa] :=
      boolBias_mix_fsCoin_eq_lintegral_hndl oa fsFam
        (fun o => runFSUni cka prng (fsFam o) lam Δcka qep t false (A o))
    have h15U : GU.boolDist GFS ≤ GFSC.boolBias := by
      rw [hGFSC]
      exact (boolDist_bind_le_lintegral_hndl oa _ _).trans (MeasureTheory.lintegral_mono fun o =>
        boolDist_redCKAPrivUUniAll_redFSPrivUni_le cka prng (fsFam o) lam Δcka qep t ht (A o))
    rw [hG0_pF]
    have hp' : pF.boolBias ≤ pT.boolBias + 2 * pT.boolDist pF := by
      rw [Measure.boolDist_comm]; exact boolBias_le_add_two_mul_boolDist pF pT
    have hg : GU.boolBias ≤ GFS.boolBias + 2 * GU.boolDist GFS :=
      boolBias_le_add_two_mul_boolDist GU GFS
    calc pF.boolBias
        ≤ pT.boolBias + 2 * pT.boolDist pF := hp'
      _ = GU.boolBias + 2 * pT.boolDist pF := by rw [hpT_GU]
      _ ≤ (GFS.boolBias + 2 * GFSC.boolBias) + 2 * pT.boolDist pF := by
          gcongr; exact hg.trans (add_le_add le_rfl (mul_le_mul_right h15U 2))
      _ = 2 * pT.boolDist pF + GFS.boolBias + 2 * GFSC.boolBias := by ring

end Fig8NoCorr

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlSessMwPriv
