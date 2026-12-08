/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface
public import Computational.Specifications.Game.StatementPq
public import Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.KeyInd1RealReds -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.GenericGameModel
import Computational.Proofs.LibsignalCli.MainHaltedCoupling
import Mathlib.Tactic.Ring
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Multi-Session Honest-Send-Coins SPQR V1 ML-KEM Supermartingale (`bhE2EExpWithKi`)

**Checked by Lean.** Lifts the single-session honest-send-coins SPQR V1 ML-KEM failure
supermartingale (`HonestCoinsKemFailBound`) to the multi-session model-state experiment
`bhE2EExpWithKi` using an additive per-session potential:

`multiPot K δ tracks rem = (tracks.map (fun st => sessExtra K st.1)).sum + rem * δ`.

Under `TargetHonestSendCoins B` (every `transmit` / `chall` query to every promoted session passes
`r = none`, so the game draws fresh uniform 64-byte send coins `$ᵗ BitVec 512`), at most `qDR`
total DR queries across all sessions, `Encaps1Total K`, and `K.CorrectWith δ_spqr`, proves:

1. **Additive per-session supermartingale bound:**
   `Pr{bhE2EExpWithKiSessionTrackedFull}[∃ st ∈ tracks, st.1.cand.isSome = true] ≤ qDR * δ_spqr`
   (linear in `qDR`, with zero cross-session coin-log pooling and zero advice dependence).
2. **Direct coupling without `KemFailBad`:**
   `𝒟[bhE2EExpWithKi ... B].boolBias ≤ 𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker ...) ... B].boolBias + 2 * (qDR * δ_spqr)`.
3. **Model-level corollary (`composedAdvantage_le_sessionTracked_add_two_mul_qDR_mul_delta`):**
   `ModelHonestSendCoins A → TargetHonestSendCoins (modelAdvRun A)` and direct Lemma-3 coupling
   replacing `2 * ModelKemFailProb` with `2 * (qDR * δ_spqr)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound

open MeasureTheory (Measure IsProbabilityMeasure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec
open scoped ENNReal BigOperators
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey ShaCompress)
open CryptoGames.SM (ConfigR GameState RecvResult corrR deliverR initState injectR oracleImplR
  samIfNec spec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp Bytes ComposedAdvantage Encaps1Total
  ModelHonestSendCoins SampledSessionKey allTestedSessionsFresh bhDecodePreKeyMsgE
  bhDrvKiQueryOk bhE2EDrvInstClean bhE2EDrvImplWith bhE2EDrvWon bhE2EExpWithKi
  bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhE2EStepLocalSm
  bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhInitRegId bhIsBobAcceptSMResp bhIsBobRecvSMQuery
  bhKeySOf bhKiRefusedByInstMeta bhPackSmResp bhTargetGameSpec bhUnpackSmResp composedChoosesCoins
  composedExp_modelIface composedSpec compositionLocalStart configRefuseEarlyBobCorr deliverRM
  injectRM liftStateT modelAdvRun modelIface modelReassoc paramsIdsWithSpqr sessionSchemeFixedSpk
  shortCiphertext smSpecChoosesCoins wirePrekey)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  KemFailTrackState initKemFailSessionTrack initKemFailTrack stepKemFailDeliver
  stepKemFailDeliver_cand stepKemFailSend)
open Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound (TrackBOk
  boolBias_le_add_two_mul_of_boolDist_le boolDist_fst_le_prEvent_of_good_le expVal
  expVal_add_const expVal_bind expVal_congr expVal_const expVal_const_add expVal_mono
  expVal_mono_of_support expVal_pure expVal_sessExtra_nextTrack_le nextTrack prEvent_bind_eq_expVal
  prEvent_bind_pure prEvent_le_expVal sessExtra sessExtra_init sessExtra_of_cand_isSome
  sessExtra_stepKemFailDeliver_le trackBOk_init trackBOk_nextTrack trackBOk_stepKemFailDeliver
  trackBOk_stepKemFailSend)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  bhE2EDrvImplWithSessionTracked bhE2EExpWithKiSessionTracked bhE2ELocalStartSessionTracked
  bhE2EStepLocalSmSessionTracked challRSessionTracked deliverRSessionTracked
  oracleImplRSessionTracked smSchemeTrackState transmitRSessionTracked)

/-! ## 1. Target honest-send-coin predicate and `modelAdvRun` preservation -/

/-- Whether a `(unifSpec + bhTargetGameSpec S ℓ (BitVec 512))` query supplies adversary-chosen
send coins (`r = some _`) to `transmit` or `chall`. -/
@[expose] def bhTargetChoosesCoins {S : SignalPqxdh.Setup} {ℓ : ℕ} :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool
  | .inr (.inr ⟨_, sq⟩) => smSpecChoosesCoins (St := GhostState Bytes) sq
  | _ => false

/-- Honest-send-coin predicate on a model-target adversary `B`: every `transmit` and `chall` query
to every promoted session passes `r = none`. -/
@[expose] def TargetHonestSendCoins {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  B.IsQueryBoundP (fun q => bhTargetChoosesCoins q = true) 0

/-- `modelAdvRun` preserves honest send coins (`ModelHonestSendCoins A → TargetHonestSendCoins (modelAdvRun A)`). -/
theorem targetHonestSendCoins_modelAdvRun {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool}
    (hHC : ModelHonestSendCoins A) :
    TargetHonestSendCoins (modelAdvRun A) := by
  refine CryptoVerification.E2E.IsQueryBoundP.modelAdvRun
    (p := fun q => bhTargetChoosesCoins (S := S) (ℓ := ℓ) q = true) ?_
  unfold ModelHonestSendCoins CryptoVerification.E2E.ComposedHonestSendCoins at hHC
  convert hHC using 2
  rename_i t
  rcases t with ((_ | _) | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    simp [bhTargetChoosesCoins, CryptoVerification.E2E.modelReassocQuery, composedChoosesCoins,
      smSpecChoosesCoins]

/-! ## 2. Additive multi-session potential (`MultiTrackBOk`, `multiExtra`, `multiPot`) -/

/-- Every active session's SPQR V1 braid tracker satisfies `TrackBOk`. -/
@[expose] def MultiTrackBOk {F : ShaCompress} {C : Type}
    (tracks : List (KemFailSessionTrack F C)) : Prop :=
  ∀ st ∈ tracks, TrackBOk st.1

/-- Additive sum of per-session pending SPQR V1 failure potentials across all active sessions. -/
@[expose] noncomputable def multiExtra {F : ShaCompress} {C : Type} (K : MlKem)
    (tracks : List (KemFailSessionTrack F C)) : ℝ≥0∞ :=
  (tracks.map (fun st => sessExtra K st.1)).sum

/-- Multi-session supermartingale potential `multiExtra K tracks + rem * δ`. -/
@[expose] noncomputable def multiPot {F : ShaCompress} {C : Type} (K : MlKem) (δ : ℝ≥0∞)
    (tracks : List (KemFailSessionTrack F C)) (rem : ℕ) : ℝ≥0∞ :=
  multiExtra K tracks + (rem : ℝ≥0∞) * δ

private theorem multiTrackBOk_append_init {F : ShaCompress} {C : Type}
    {tracks : List (KemFailSessionTrack F C)} (hB : MultiTrackBOk tracks) (k : BitVec 256) :
    MultiTrackBOk (tracks ++ [initKemFailSessionTrack F C k]) := by
  intro st hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hB st h1
  · simp only [List.mem_singleton] at h2
    subst h2
    exact trackBOk_init F k

private theorem mem_set_elim {α : Type} {l : List α} {i : ℕ} {a x : α}
    (hx : x ∈ l.set i a) : x = a ∨ x ∈ l := by
  rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
  by_cases hji : j = i
  · left; subst hji
    exact List.getElem_set_self hj
  · right
    have hj' : j < l.length := by simpa using hj
    rw [List.getElem_set_ne (Ne.symm hji) hj]
    exact List.getElem_mem hj'

private theorem multiTrackBOk_set {F : ShaCompress} {C : Type}
    {tracks : List (KemFailSessionTrack F C)} (hB : MultiTrackBOk tracks)
    (i : ℕ) {st' : KemFailSessionTrack F C} (hst' : TrackBOk st'.1) :
    MultiTrackBOk (tracks.set i st') := by
  intro st hmem
  rcases mem_set_elim hmem with rfl | h1
  · exact hst'
  · exact hB st h1

private theorem multiExtra_append_init {F : ShaCompress} {C : Type} (K : MlKem)
    (tracks : List (KemFailSessionTrack F C)) (k : BitVec 256) :
    multiExtra K (tracks ++ [initKemFailSessionTrack F C k]) = multiExtra K tracks := by
  simp [multiExtra, initKemFailSessionTrack, sessExtra_init]

private theorem list_set_eq_take_cons_drop {α : Type} (l : List α) {i : ℕ} (hi : i < l.length)
    (x : α) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hi
      simp [ih (i := j) (by omega)]

private theorem list_eq_take_cons_drop {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hi
      simp

private theorem multiExtra_set_split {F : ShaCompress} {C : Type} (K : MlKem)
    (tracks : List (KemFailSessionTrack F C)) {i : ℕ} (hi : i < tracks.length)
    (st' : KemFailSessionTrack F C) :
    multiExtra K (tracks.set i st') =
      ((tracks.take i).map (fun st => sessExtra K st.1)).sum +
      sessExtra K st'.1 +
      ((tracks.drop (i + 1)).map (fun st => sessExtra K st.1)).sum := by
  unfold multiExtra
  rw [list_set_eq_take_cons_drop tracks hi st', List.map_append, List.map_cons,
    List.sum_append, List.sum_cons, add_assoc]

private theorem multiExtra_split {F : ShaCompress} {C : Type} (K : MlKem)
    (tracks : List (KemFailSessionTrack F C)) {i : ℕ} (hi : i < tracks.length) :
    multiExtra K tracks =
      ((tracks.take i).map (fun st => sessExtra K st.1)).sum +
      sessExtra K tracks[i].1 +
      ((tracks.drop (i + 1)).map (fun st => sessExtra K st.1)).sum := by
  unfold multiExtra
  conv_lhs => rw [list_eq_take_cons_drop tracks hi]
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons, add_assoc]

private theorem one_le_multiExtra_of_exists_cand {F : ShaCompress} {C : Type} (K : MlKem)
    {tracks : List (KemFailSessionTrack F C)}
    (h : ∃ st ∈ tracks, st.1.cand.isSome = true) :
    1 ≤ multiExtra K tracks := by
  rcases h with ⟨st, hmem, hcand⟩
  have h1 : sessExtra K st.1 = 1 := sessExtra_of_cand_isSome K hcand
  rw [← h1]
  exact List.le_sum_of_mem (List.mem_map_of_mem hmem)

/-! ## 3. Full session-tracked experiment and supermartingale step -/

/-- Session-tracked E2E model experiment returning both the Boolean game outcome and the final
list of per-session `KemFailSessionTrack` states. -/
@[expose] def bhE2EExpWithKiSessionTrackedFull {ℓ : ℕ}
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (KemFailSessionTrack C.F Bytes)) := do
  let b ← $ᵗ Bool
  let (b', σH) ←
    (simulateQ (bhE2EDrvImplWithSessionTracked (kemFailCoreTracker C.F K) P ki C K qep decT encT) B).run
      ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  let out ← if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
    else pure (b' == b || bhE2EDrvWon σH.1 b)
  return (out, σH.2)

theorem fst_bhE2EExpWithKiSessionTrackedFull {ℓ : ℕ}
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Prod.fst <$> bhE2EExpWithKiSessionTrackedFull secb S P ki C K qep decT encT B =
      bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) secb S P ki C K qep decT encT B := by
  unfold bhE2EExpWithKiSessionTrackedFull bhE2EExpWithKiSessionTracked
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
  congr 1; funext b; congr 1; funext ⟨b', σH⟩
  cases !allTestedSessionsFresh P σH.1.st <;> simp

private theorem multiPot_le_succ {F : ShaCompress} {C : Type} (K : MlKem) (δ : ℝ≥0∞)
    (tracks : List (KemFailSessionTrack F C)) (rem : ℕ) :
    multiPot K δ tracks rem ≤ multiPot K δ tracks (rem + 1) := by
  unfold multiPot; push_cast; ring_nf; exact le_add_right le_rfl

private theorem deliverRM_smSchemeTrackState_run {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C)
    (gs : GameState St Msg C) (tr : τ) :
    ((deliverRM (smSchemeTrackState (τ := τ) sm) cfg q).run gs).run tr =
      ((deliverR sm cfg q).run gs >>= fun x => pure (x, tr)) := by
  rcases q with ⟨P, c⟩
  unfold deliverRM deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  cases gs.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    have hlift : ∀ (p : ProbComp RCoins),
        (liftM p : StateT τ ProbComp RCoins).run tr = (p >>= fun a => pure (a, tr)) := fun _ => rfl
    have hliftG : ∀ (p : ProbComp RCoins),
        (liftM p : StateT (GameState St Msg C) ProbComp RCoins).run gs =
          (p >>= fun a => pure (a, gs)) := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_lift, hlift, hliftG, bind_assoc, pure_bind]
    congr 1; funext rc
    rcases sm.receive (gs.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      (dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure])

private theorem injectRM_smSchemeTrackState_run {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : Party × C) (gs : GameState St Msg C) (tr : τ) :
    ((injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg q).run gs).run tr =
      ((injectR sm Δ qep cfg q).run gs >>= fun x => pure (x, tr)) := by
  rcases q with ⟨P, c⟩
  unfold injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c))
  · have hlift : ∀ (p : ProbComp RCoins),
        (liftM p : StateT τ ProbComp RCoins).run tr = (p >>= fun a => pure (a, tr)) := fun _ => rfl
    have hliftG : ∀ (p : ProbComp RCoins),
        (liftM p : StateT (GameState St Msg C) ProbComp RCoins).run gs =
          (p >>= fun a => pure (a, gs)) := fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, hlift, hliftG,
      bind_assoc, pure_bind]
    congr 1; funext rc
    rcases sm.receive (gs.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      (dsimp only; try split_ifs) <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
  · simp [StateT.run_pure]

set_option linter.constructorNameAsVariable false in
private theorem step_transmitRSessionTracked_supermartingale
    {St Msg RCoins C : Type} [DecidableEq C]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (msg : Msg)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) :
    let m := ((transmitRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg (P, msg, none)).run gs).run (tr, hw)
    (∀ z ∈ support m, TrackBOk z.2.1) ∧
    expVal m (fun z => sessExtra K z.2.1) ≤ sessExtra K tr + δ := by
  intro m
  dsimp only [m]; unfold transmitRSessionTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
    rw [expVal_pure]; exact le_add_right le_rfl
  · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    · have hlift : ∀ (c : ProbComp (BitVec 512 × Bool)) (s : KemFailSessionTrack F C),
          (liftM c : StateT (KemFailSessionTrack F C) ProbComp (BitVec 512 × Bool)).run s =
            (c >>= fun x => pure (x, s)) := fun _ _ => rfl
      simp only [samIfNec, StateT.run_bind, StateT.run_lift, hlift, bind_assoc, pure_bind]
      cases gs.epMgmt Δ qep P false with
      | none =>
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨_, _, hz⟩
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hB
        · rw [expVal_bind]; simp_rw [StateT.run_pure, expVal_pure]; rw [expVal_const]
          exact le_add_right le_rfl
      | some s₁ =>
        have hStepEq : ∀ coins,
            ((do
              let out := sm.send (s₁.st P) msg coins
              let isBad ← StateT.lift (fun st =>
                let (b, trHalt, mkOk) := (kemFailCoreTracker F K).onSend s₁ P coins st
                pure (b, if b then trHalt else mkOk out.2))
              if isBad then pure none
              else do
                set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ false)
                pure (some out.2) :
                StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)).run gs).run (tr, hw) =
            (if (stepKemFailSend F K tr P coins).cand.isSome = true then
              pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
            else
              let out := sm.send (s₁.st P) msg coins
              pure ((some out.2,
                s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ false),
                (stepKemFailSend F K tr P coins, (out.2, P) :: hw))) := fun coins => by
          dsimp only [kemFailCoreTracker]
          have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
              ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run (tr, hw) =
                (f (tr, hw) >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
          rw [StateT.run_bind, StateT.run_bind, hliftF]
          simp only [pure_bind]
          cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
            simp [StateT.run_set, StateT.run_pure]
        simp_rw [hStepEq]
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨coins, _, hz⟩
          cases hcand : (stepKemFailSend F K tr P coins).cand.isSome with
          | true =>
            simp only [hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hB
          | false =>
            simp only [hcand, Bool.false_eq_true, ↓reduceIte, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz; exact trackBOk_stepKemFailSend hB P coins
        · rw [expVal_bind]
          have hpt : ∀ coins,
              expVal
                (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                  pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
                else
                  let out := sm.send (s₁.st P) msg coins
                  pure ((some out.2,
                    s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ false),
                    (stepKemFailSend F K tr P coins, (out.2, P) :: hw)))
                (fun z => sessExtra K z.2.1) =
                sessExtra K (nextTrack F K tr P coins) := fun coins => by
            cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
              simp [hc, expVal_pure, nextTrack]
          rw [expVal_congr _ hpt]
          exact expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P
    · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
      rw [expVal_pure]; exact le_add_right le_rfl

set_option linter.constructorNameAsVariable false in
private theorem step_challRSessionTracked_supermartingale
    {St Msg RCoins C : Type} [DecidableEq C]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (m₀ m₁ : Msg)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) :
    let m := ((challRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg (P, m₀, m₁, none)).run gs).run (tr, hw)
    (∀ z ∈ support m, TrackBOk z.2.1) ∧
    expVal m (fun z => sessExtra K z.2.1) ≤ sessExtra K tr + δ := by
  intro m
  dsimp only [m]; unfold challRSessionTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
    rw [expVal_pure]; exact le_add_right le_rfl
  · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    · have hlift : ∀ (c : ProbComp (BitVec 512 × Bool)) (s : KemFailSessionTrack F C),
          (liftM c : StateT (KemFailSessionTrack F C) ProbComp (BitVec 512 × Bool)).run s =
            (c >>= fun x => pure (x, s)) := fun _ _ => rfl
      simp only [samIfNec, StateT.run_bind, StateT.run_lift, hlift, bind_assoc, pure_bind]
      cases gs.epMgmt Δ qep P false with
      | none =>
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨_, _, hz⟩
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hB
        · rw [expVal_bind]; simp_rw [StateT.run_pure, expVal_pure]; rw [expVal_const]
          exact le_add_right le_rfl
      | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have hStepEq : ∀ coins,
              ((do
                let msg := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                let out := sm.send (s₁.st P) msg coins
                let isBad ← StateT.lift (fun st =>
                  let (b, trHalt, mkOk) := (kemFailCoreTracker F K).onSend s₁ P coins st
                  pure (b, if b then trHalt else mkOk out.2))
                if isBad then pure none
                else do
                  set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true)
                  pure (some out.2) :
                  StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)).run gs).run (tr, hw) =
              (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
              else
                let msg := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                let out := sm.send (s₁.st P) msg coins
                pure ((some out.2,
                  s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true),
                  (stepKemFailSend F K tr P coins, (out.2, P) :: hw))) := fun coins => by
            dsimp only [kemFailCoreTracker]
            have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
                ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run (tr, hw) =
                  (f (tr, hw) >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
            rw [StateT.run_bind, StateT.run_bind, hliftF]
            simp only [pure_bind]
            cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
              simp [StateT.run_set, StateT.run_pure]
          simp_rw [hStepEq]
          refine ⟨fun z hz => ?_, ?_⟩
          · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
            rcases hz with ⟨coins, _, hz⟩
            cases hcand : (stepKemFailSend F K tr P coins).cand.isSome with
            | true =>
              simp only [hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact hB
            | false =>
              simp only [hcand, Bool.false_eq_true, ↓reduceIte, support_pure,
                Set.mem_singleton_iff] at hz
              subst hz; exact trackBOk_stepKemFailSend hB P coins
          · rw [expVal_bind]
            have hpt : ∀ coins,
                expVal
                  (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                    pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
                  else
                    let msg := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                    let out := sm.send (s₁.st P) msg coins
                    pure ((some out.2,
                      s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true),
                      (stepKemFailSend F K tr P coins, (out.2, P) :: hw)))
                  (fun z => sessExtra K z.2.1) =
                  sessExtra K (nextTrack F K tr P coins) := fun coins => by
              cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
                simp [hc, expVal_pure, nextTrack]
            rw [expVal_congr _ hpt]
            exact expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P
        · refine ⟨fun z hz => ?_, ?_⟩
          · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
            rcases hz with ⟨_, _, hz⟩
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hB
          · rw [expVal_bind]; simp_rw [StateT.run_pure, expVal_pure]; rw [expVal_const]
            exact le_add_right le_rfl
    · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
      rw [expVal_pure]; exact le_add_right le_rfl

/-- 1-step `oracleImplRSessionTracked (kemFailCoreTracker C.F K)` supermartingale on a single
session tracker state `stTrack`. -/
private theorem step_oracleImplRSessionTracked_supermartingale
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain)
    (hq : smSpecChoosesCoins (St := St) q = false)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C) (hB : TrackBOk stTrack.1) :
    let m := ((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg q).run gs).run stTrack
    (∀ z ∈ support m, TrackBOk z.2.1) ∧
    expVal m (fun z => sessExtra K z.2.1) ≤ sessExtra K stTrack.1 + δ := by
  rcases stTrack with ⟨tr, hw⟩
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · have hr : r = none := by
      cases r with
      | none => rfl
      | some _ => simp [smSpecChoosesCoins] at hq
    subst hr
    exact step_transmitRSessionTracked_supermartingale hK hSpqr sm Δ qep cfg P msg gs tr hw hB
  · have hr : r = none := by
      cases r with
      | none => rfl
      | some _ => simp [smSpecChoosesCoins] at hq
    subst hr
    exact step_challRSessionTracked_supermartingale hK hSpqr sm Δ qep cfg P m₀ m₁ gs tr hw hB
  · have hRun :
        (((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg (.inl (.inl (.inr (Q, w))))).run gs).run (tr, hw)) =
        ((deliverR sm cfg (Q, w)).run gs >>= fun x =>
          pure (x, (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K).onDeliver gs Q w x.1 (tr, hw))) := by
      change ((deliverRSessionTracked (kemFailCoreTracker F K) sm cfg (Q, w)).run gs).run (tr, hw) = _
      unfold deliverRSessionTracked
      have hliftU : ∀ (f : KemFailSessionTrack F C → ProbComp (PUnit × KemFailSessionTrack F C))
          (s : GameState St Msg C) (st : KemFailSessionTrack F C),
          ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) PUnit).run s).run st =
            (f st >>= fun p => pure ((p.1, s), p.2)) := fun _ _ _ => rfl
      simp only [StateT.run_bind, StateT.run_get, pure_bind, deliverRM_smSchemeTrackState_run,
        bind_assoc, hliftU, StateT.run_pure]
    have hOnDel : ∀ res,
        TrackBOk ((kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K).onDeliver gs Q w res (tr, hw)).1 ∧
        sessExtra K ((kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K).onDeliver gs Q w res (tr, hw)).1 ≤
          sessExtra K tr := fun res => by
      dsimp only [kemFailCoreTracker]
      cases res with
      | none => exact ⟨hB, le_rfl⟩
      | some rr =>
        cases rr with
        | rejected => exact ⟨hB, le_rfl⟩
        | accepted _ _ _ =>
          cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
          | none => exact ⟨hB, le_rfl⟩
          | some j => exact ⟨trackBOk_stepKemFailDeliver hB Q j, sessExtra_stepKemFailDeliver_le K tr Q j⟩
    dsimp only
    rw [hRun]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨res, gs'⟩, _, rfl⟩
      exact (hOnDel res).1
    · rw [expVal_bind]
      simp_rw [expVal_pure]
      calc expVal ((deliverR sm cfg (Q, w)).run gs) _
          ≤ expVal ((deliverR sm cfg (Q, w)).run gs) (fun _ => sessExtra K tr + δ) :=
            expVal_mono _ fun x => (hOnDel x.1).2.trans (le_add_right le_rfl)
        _ = sessExtra K tr + δ := expVal_const _ _
  · have hRun :
        (((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg (.inl (.inr (Q, w)))).run gs).run (tr, hw)) =
        ((injectR sm Δ qep cfg (Q, w)).run gs >>= fun x => pure (x, (tr, hw))) :=
      injectRM_smSchemeTrackState_run sm Δ qep cfg (Q, w) gs (tr, hw)
    dsimp only
    rw [hRun]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hB
    · rw [expVal_bind]; simp_rw [expVal_pure]; rw [expVal_const]
      exact le_add_right le_rfl
  · have hRun :
        (((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg (.inr P)).run gs).run (tr, hw)) =
        ((corrR cfg P).run gs >>= fun a => pure (a, (tr, hw))) := rfl
    dsimp only
    rw [hRun]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hB
    · rw [expVal_bind]; simp_rw [expVal_pure]; rw [expVal_const]
      exact le_add_right le_rfl

private theorem step_runTr_supermartingale
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {RCoins : Type} [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
    (qep : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack F Bytes))
    (hB : MultiTrackBOk tracks) (i : ℕ)
    (d : CryptoVerification.E2E.BHModelInst S ℓ) (im : CryptoVerification.E2E.ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hq' : smSpecChoosesCoins (St := GhostState Bytes) q' = false) (rem : ℕ) :
    let tr₀ := (tracks[i]?).getD
      ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) F K).init default)
    let step : ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack F Bytes))) := do
      let ((r, gs'), tr') ←
        ((oracleImplRSessionTracked (kemFailCoreTracker F K) sm (2 + 1) qep cfg q').run gs).run tr₀
      let accepted := bhIsBobAcceptSMResp q' r
      let im' := if !im.bobAccepted && accepted then
          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
        else im
      let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                         instMeta := σ.instMeta.set i im' }
      return (bhPackSmResp q' r, (σ1, tracks.set i tr'))
    (∀ z ∈ support step, MultiTrackBOk z.2.2) ∧
    expVal step (fun z => multiPot K δ z.2.2 rem) ≤ multiPot K δ tracks (rem + 1) := by
  intro tr₀ step
  have htr₀_B : TrackBOk tr₀.1 := by
    dsimp only [tr₀]
    cases hti : tracks[i]? with
    | none =>
      dsimp only [Option.getD, kemFailCoreTracker, initKemFailSessionTrack]
      exact trackBOk_init F (default : SampledSessionKey).2.2
    | some st =>
      dsimp only [Option.getD]
      exact hB st (List.mem_of_getElem? hti)
  obtain ⟨hStepB, hStepInt⟩ := step_oracleImplRSessionTracked_supermartingale
    (δ := δ) hK hSpqr sm (2 + 1) qep cfg q' hq' gs tr₀ htr₀_B
  refine ⟨fun z hz => ?_, ?_⟩
  · dsimp only [step] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact multiTrackBOk_set hB i (hStepB w hw)
  · dsimp only [step]
    rw [expVal_bind]
    simp_rw [expVal_pure]
    by_cases hi : i < tracks.length
    · have htr₀_eq : tr₀ = tracks[i] := by simp [tr₀, List.getElem?_eq_getElem hi]
      let pre : ℝ≥0∞ := ((tracks.take i).map (fun st => sessExtra K st.1)).sum
      let post : ℝ≥0∞ := ((tracks.drop (i + 1)).map (fun st => sessExtra K st.1)).sum
      have hsplit : ∀ w : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q' ×
          GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack F Bytes,
          multiPot K δ (tracks.set i w.2) rem =
            pre + (sessExtra K w.2.1 + (post + (rem : ℝ≥0∞) * δ)) := fun w => by
        unfold multiPot
        rw [multiExtra_set_split K tracks hi w.2]
        dsimp only [pre, post]; ac_rfl
      rw [expVal_congr _ hsplit, expVal_const_add, expVal_add_const]
      have hle :
          pre + (expVal (((oracleImplRSessionTracked (kemFailCoreTracker F K) sm
              (2 + 1) qep cfg q').run gs).run tr₀) (fun w => sessExtra K w.2.1) +
            (post + (rem : ℝ≥0∞) * δ)) ≤
          pre + ((sessExtra K tr₀.1 + δ) + (post + (rem : ℝ≥0∞) * δ)) :=
        add_le_add le_rfl (add_le_add hStepInt le_rfl)
      refine hle.trans (le_of_eq ?_)
      unfold multiPot
      rw [multiExtra_split K tracks hi, htr₀_eq]
      dsimp only [pre, post]; push_cast; ring
    · have hset : ∀ tr', tracks.set i tr' = tracks := fun tr' =>
        List.set_eq_of_length_le (Nat.le_of_not_lt hi)
      simp_rw [hset]
      rw [expVal_const]
      exact multiPot_le_succ K δ tracks rem

/-- 1-step multi-session supermartingale for `bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K)`. -/
private theorem step_bhE2EStepLocalSmSessionTracked_supermartingale
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {C : Crypto} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))
    (hB : MultiTrackBOk σH.2) (i : ℕ)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hsq : smSpecChoosesCoins (St := GhostState Bytes) sq = false) (rem : ℕ) :
    let m := bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K) C K qep decT encT σH i sq
    (∀ z ∈ support m, MultiTrackBOk z.2.2) ∧
    expVal m (fun z => multiPot K δ z.2.2 rem) ≤ multiPot K δ σH.2 (rem + 1) := by
  intro m
  rcases σH with ⟨σ, tracks⟩
  have hnoop :
      ∀ (r : BHE2ESmResp ℓ) (σ' : BHE2EDrvState S ℓ),
        (∀ z ∈ support (pure (r, (σ', tracks)) : ProbComp _), MultiTrackBOk z.2.2) ∧
        expVal (pure (r, (σ', tracks)) : ProbComp _) (fun z => multiPot K δ z.2.2 rem) ≤
          multiPot K δ tracks (rem + 1) := fun r σ' => by
    refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
    rw [expVal_pure]; exact multiPot_le_succ K δ tracks rem
  dsimp only [m]; unfold bhE2EStepLocalSmSessionTracked; dsimp only
  split
  · exact hnoop _ _
  · cases σ.insts[i]? with
    | none => exact hnoop _ _
    | some d =>
      cases σ.instMeta[i]? with
      | none => exact hnoop _ _
      | some im =>
        dsimp only
        split
        · exact hnoop _ _
        · cases d.gs with
          | none => exact hnoop _ _
          | some gs =>
            dsimp only
            let spqr := spqrV1SessionUniformCoins C.F K
            let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
            let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
            have hrunTr := fun q' hq' => step_runTr_supermartingale (δ := δ) hK hSpqr sch qep cfg
              σ tracks hB i d im gs q' hq' rem
            rcases sq with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
            · exact hrunTr _ hsq
            · exact hrunTr _ hsq
            · cases Q
              · dsimp only; split
                · exact hnoop _ _
                · exact hrunTr _ rfl
              · dsimp only; split
                · cases bhDecodePreKeyMsgE w with
                  | none => exact hnoop _ _
                  | some mm => dsimp only; split <;> [exact hrunTr _ rfl; exact hnoop _ _]
                · cases bhDecodePreKeyMsgE w with
                  | none => exact hrunTr _ rfl
                  | some mm => dsimp only; split <;> [exact hrunTr _ rfl; exact hnoop _ _]
            · cases Q
              · dsimp only; split
                · exact hnoop _ _
                · exact hrunTr _ rfl
              · dsimp only; split
                · exact hnoop _ _
                · cases bhDecodePreKeyMsgE w with
                  | none => exact hrunTr _ rfl
                  | some mm => dsimp only; split <;> [exact hrunTr _ rfl; exact hnoop _ _]
            · exact hrunTr _ hsq

private theorem expVal_multiExtra_simulateQ_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {α : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    {qDR : ℕ}
    (hDR : oa.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) qDR)
    (hHC : oa.IsQueryBoundP (fun q => bhTargetChoosesCoins q = true) 0)
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))
    (hB : MultiTrackBOk σH.2) :
    let impl := bhE2EDrvImplWithSessionTracked (kemFailCoreTracker C.F K) P ki C K qep decT encT
    expVal ((simulateQ impl oa).run σH) (fun z => multiExtra K z.2.2) ≤
      multiPot K δ σH.2 qDR := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing qDR σH with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, expVal_pure]
    unfold multiPot; exact le_add_right le_rfl
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hDR hHC
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have ht_no : bhTargetChoosesCoins t = false := by
      rcases hHC.1 with hnot | hpos
      · exact Bool.eq_false_iff.mpr hnot
      · exact absurd hpos (by omega)
    have hHC_cont : ∀ u, (cont u).IsQueryBoundP (fun x => bhTargetChoosesCoins x = true) 0 := fun u => by
      simpa [ht_no] using hHC.2 u
    rcases t with n | ((kq | cq) | ⟨i, sq⟩)
    · -- unifSpec
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          qDR := fun u => by
        have h := hDR.2 u
        have hf : bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
            (fun _ => false) (fun _ => false) (fun _ => true) (.inl n) = false := rfl
        rw [hf] at h; simpa using h
      change expVal ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v =>
          (simulateQ impl (cont v)).run σH) (fun z => multiExtra K z.2.2) ≤ multiPot K δ σH.2 qDR
      rw [expVal_bind]
      calc _ ≤ expVal (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
            (fun _ => multiPot K δ σH.2 qDR) :=
          expVal_mono _ fun v => ih v (hDR_cont v) (hHC_cont v) σH hB
        _ = multiPot K δ σH.2 qDR := expVal_const _ _
    · -- keyInd
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          qDR := fun u => by
        have h := hDR.2 u
        have hf : bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
            (fun _ => false) (fun _ => false) (fun _ => true) (.inr (.inl (.inl kq))) = false := rfl
        rw [hf] at h; simpa using h
      have hKiTracks : ∀ x ∈ support ((impl (.inr (.inl (.inl kq)))).run σH), x.2.2 = σH.2 := by
        intro x hx
        have hliftM : ∀ {β : Type} (c : ProbComp β)
            (s : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
            (liftM c : StateT _ ProbComp β).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
        dsimp only [impl, bhE2EDrvImplWithSessionTracked] at hx
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
        split at hx
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
          subst hx; rfl
        · split at hx
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; rfl
          · simp only [StateT.run_bind, hliftM, StateT.run_set, StateT.run_pure, bind_assoc,
              pure_bind, support_bind, Set.mem_iUnion, exists_prop, support_pure,
              Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, rfl⟩; rfl
      rw [expVal_bind]
      calc expVal ((impl (.inr (.inl (.inl kq)))).run σH) _
          ≤ expVal ((impl (.inr (.inl (.inl kq)))).run σH) (fun _ => multiPot K δ σH.2 qDR) :=
            expVal_mono_of_support _ fun x hx => by
              have heq := hKiTracks x hx
              rw [← heq]
              exact ih x.1 (hDR_cont x.1) (hHC_cont x.1) x.2 (by rw [heq]; exact hB)
        _ = multiPot K δ σH.2 qDR := expVal_const _ _
    · -- startDR
      cases cq with
      | startDR sid =>
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          qDR := fun u => by
        have h := hDR.2 u
        have hf : bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
            (fun _ => false) (fun _ => false) (fun _ => true) (.inr (.inl (.inr (.startDR sid)))) =
            false := rfl
        rw [hf] at h; simpa using h
      have hStartInv : ∀ x ∈ support ((impl (.inr (.inl (.inr (.startDR sid))))).run σH),
          MultiTrackBOk x.2.2 ∧ multiExtra K x.2.2 = multiExtra K σH.2 := by
        intro x hx
        have hliftM : ∀ {β : Type} (c : ProbComp β)
            (s : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
            (liftM c : StateT _ ProbComp β).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
        dsimp only [impl, bhE2EDrvImplWithSessionTracked] at hx
        simp only [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, support_bind, Set.mem_iUnion, exists_prop,
          support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨idx?, σH'⟩, hst, rfl⟩
        unfold bhE2ELocalStartSessionTracked at hst
        cases hG : bhE2EGuard σH.1 sid with
        | none =>
          simp only [hG, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
          rcases hst with ⟨_, rfl⟩
          exact ⟨hB, rfl⟩
        | some v =>
          rcases v with ⟨_, _, ⟨u, j⟩⟩
          simp only [hG, support_bind, Set.mem_iUnion, exists_prop] at hst
          rcases hst with ⟨⟨kr1, st1⟩, _, hst⟩
          cases kr1 with
          | drKeyResp dk =>
            simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hst
            rcases hst with ⟨⟨kr2, st2⟩, _, ac, _, _, hσH'⟩
            dsimp only; rw [hσH']
            dsimp only [kemFailCoreTracker]
            cases (bhE2EFinishStartSpk C K (some σH.1.b) { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 ac).1
            · exact ⟨hB, rfl⟩
            · exact ⟨multiTrackBOk_append_init hB _, multiExtra_append_init K σH.2 _⟩
          | _ =>
            simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
            rcases hst with ⟨_, hσH'⟩
            dsimp only; rw [hσH']; exact ⟨hB, rfl⟩
      rw [expVal_bind]
      calc expVal ((impl (.inr (.inl (.inr (.startDR sid))))).run σH) _
          ≤ expVal ((impl (.inr (.inl (.inr (.startDR sid))))).run σH)
              (fun _ => multiPot K δ σH.2 qDR) :=
            expVal_mono_of_support _ fun x hx => by
              obtain ⟨hBx, hEx⟩ := hStartInv x hx
              have hPotEq : multiPot K δ x.2.2 qDR = multiPot K δ σH.2 qDR := by
                unfold multiPot; rw [hEx]
              rw [← hPotEq]
              exact ih x.1 (hDR_cont x.1) (hHC_cont x.1) x.2 hBx
        _ = multiPot K δ σH.2 qDR := expVal_const _ _
    · -- sm (i, sq)
      have hq_pos : 0 < qDR := hDR.1.resolve_left (by simp [bhClassifyTarget, MainHaltedPrefixCore.bhClassifyTargetOnly])
      obtain ⟨rem, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos)
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          rem := fun u => by
        have h := hDR.2 u
        have ht : bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
            (fun _ => false) (fun _ => false) (fun _ => true) (.inr (.inr ⟨i, sq⟩)) = true := rfl
        rw [ht] at h; simpa using h
      have hsq_no : smSpecChoosesCoins (St := GhostState Bytes) sq = false := ht_no
      have hStep := step_bhE2EStepLocalSmSessionTracked_supermartingale (δ := δ) hK hSpqr
        qep decT encT σH hB i sq hsq_no rem
      have hImplRun :
          (impl (.inr (.inr ⟨i, sq⟩))).run σH =
            (bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K) C K qep decT encT σH i sq >>=
              fun z => pure (bhUnpackSmResp sq z.1, z.2)) := by
        have hliftM : ∀ {β : Type} (c : ProbComp β)
            (s : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
            (liftM c : StateT _ ProbComp β).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
        dsimp only [impl, bhE2EDrvImplWithSessionTracked]
        simp [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set]
      rw [hImplRun, bind_assoc]
      simp only [pure_bind]
      rw [expVal_bind]
      calc expVal (bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K) C K qep decT encT σH i sq) _
          ≤ expVal (bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K) C K qep decT encT σH i sq)
              (fun z => multiPot K δ z.2.2 rem) :=
            expVal_mono_of_support _ fun z hz =>
              ih (bhUnpackSmResp sq z.1) (hDR_cont _) (hHC_cont _) z.2 (hStep.1 z hz)
        _ ≤ multiPot K δ σH.2 (rem + 1) := hStep.2

/-- **Additive per-session supermartingale bound:** under `TargetHonestSendCoins B`, at most `qDR`
DR queries total, `Encaps1Total K`, and `K.CorrectWith δ`, the probability that ANY active session
triggers a SPQR V1 ML-KEM failure is at most `qDR * δ`. -/
theorem prEvent_bhE2EExpWithKiSessionTrackedFull_cand_le
    {ℓ : ℕ} (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) {qDR : ℕ}
    (hDR : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) qDR)
    (hHC : TargetHonestSendCoins B) :
    Pr{let z ← bhE2EExpWithKiSessionTrackedFull secb S P ki C K qep decT encT B}[
      ∃ st ∈ z.2, st.1.cand.isSome = true] ≤ (qDR : ℝ≥0∞) * δ := by
  unfold bhE2EExpWithKiSessionTrackedFull
  rw [prEvent_bind_eq_expVal]
  calc expVal ($ᵗ Bool : ProbComp Bool) _
      ≤ expVal ($ᵗ Bool : ProbComp Bool) (fun _ => (qDR : ℝ≥0∞) * δ) := by
        refine expVal_mono _ fun b => ?_
        rw [prEvent_bind_eq_expVal]
        have hinner : ∀ x : Bool × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
            Pr{let z ← (do
                let out ← if !allTestedSessionsFresh P x.2.1.st then $ᵗ Bool
                  else pure (x.1 == b || bhE2EDrvWon x.2.1 b)
                pure (out, x.2.2))}[∃ st ∈ z.2, st.1.cand.isSome = true] ≤
              multiExtra K x.2.2 := fun x => by
          by_cases hex : ∃ st ∈ x.2.2, st.1.cand.isSome = true
          · exact (prEvent_le_one _).trans (one_le_multiExtra_of_exists_cand K hex)
          · have hz : Pr{let z ← (do
                let out ← if !allTestedSessionsFresh P x.2.1.st then $ᵗ Bool
                  else pure (x.1 == b || bhE2EDrvWon x.2.1 b)
                pure (out, x.2.2))}[∃ st ∈ z.2, st.1.cand.isSome = true] = 0 := by
              refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
              cases hfr : (!allTestedSessionsFresh P x.2.1.st)
              · simp only [hfr, Bool.false_eq_true, ↓reduceIte, pure_bind, support_pure,
                  Set.mem_singleton_iff] at hz
                subst hz; exact hex
              · simp only [hfr, ↓reduceIte, support_bind, Set.mem_iUnion, exists_prop, support_pure,
                  Set.mem_singleton_iff] at hz
                rcases hz with ⟨_, _, rfl⟩; exact hex
            rw [hz]; exact bot_le
        calc _ ≤ expVal ((simulateQ (bhE2EDrvImplWithSessionTracked (kemFailCoreTracker C.F K) P ki C K
                    qep decT encT) B).run ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, []))
                  (fun x => multiExtra K x.2.2) :=
              expVal_mono _ hinner
          _ ≤ multiPot K δ ([] : List (KemFailSessionTrack C.F Bytes)) qDR :=
              expVal_multiExtra_simulateQ_le P ki C K hK hSpqr qep decT encT B hDR hHC _
                (fun _ h => nomatch h)
          _ = (qDR : ℝ≥0∞) * δ := by simp [multiPot, multiExtra]
    _ = (qDR : ℝ≥0∞) * δ := expVal_const _ _

/-! ## 4. Direct coupling `bhE2EExpWithKi` ↔ `bhE2EExpWithKiSessionTracked` (no `KemFailBad`) -/

/-- Unhalted ghost-track counterpart of `kemFailCoreTracker`: tracks the exact same per-session
`KemFailSessionTrack` states but never halts sends (`onSend.1 = false`). -/
@[expose] def kemFailGhostTracker {St Msg C : Type} [DecidableEq C] (F : ShaCompress) (K : MlKem) :
    SessionHaltTracker St Msg (BitVec 512) C SampledSessionKey (KemFailSessionTrack F C) where
  init k := initKemFailSessionTrack F C k.2.2
  onSend _ P coins st :=
    let tr' := stepKemFailSend F K st.1 P coins
    (false, (tr', st.2), fun ct => (tr', (ct, P) :: st.2))
  onDeliver := (kemFailCoreTracker F K).onDeliver

@[expose] def bhE2EExpWithKiGhostTrackFull {ℓ : ℕ}
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (KemFailSessionTrack C.F Bytes)) := do
  let b ← $ᵗ Bool
  let (b', σH) ←
    (simulateQ (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT) B).run
      ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  let out ← if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
    else pure (b' == b || bhE2EDrvWon σH.1 b)
  return (out, σH.2)

private theorem fst_oracleImplRSessionTracked_ghost {St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain)
    (gs : GameState St Msg C) (tr : KemFailSessionTrack F C) :
    Prod.fst <$> ((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg q).run gs).run tr =
      (oracleImplR sm Δ qep cfg q).run gs := by
  have hliftM : ∀ {σ α : Type} (c : ProbComp α) (s : σ),
      (liftM c : StateT σ ProbComp α).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change Prod.fst <$> ((transmitRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
        (P, msg, r)).run gs).run tr = (CryptoGames.SM.transmitR sm Δ qep cfg (P, msg, r)).run gs
    unfold transmitRSessionTracked CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_lift, hliftM, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    congr 1; funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp
    | some s₁ =>
      have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
          ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run tr =
            (f tr >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
      rw [StateT.run_bind, StateT.run_bind, hliftF]
      dsimp only [kemFailGhostTracker, SMSchemeR.sendPart]
      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure]
  · change Prod.fst <$> ((challRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
        (P, m₀, m₁, r)).run gs).run tr = (CryptoGames.SM.challR sm Δ qep cfg (P, m₀, m₁, r)).run gs
    unfold challRSessionTracked CryptoGames.SM.challR CryptoGames.SM.challImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_lift, hliftM, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    congr 1; funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
            ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run tr =
              (f tr >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
        rw [StateT.run_bind, StateT.run_bind, hliftF]
        dsimp only [kemFailGhostTracker, SMSchemeR.sendPart]
        simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure]
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
  · change Prod.fst <$> ((deliverRSessionTracked (kemFailGhostTracker F K) sm cfg
        (Q, w)).run gs).run tr = (deliverR sm cfg (Q, w)).run gs
    unfold deliverRSessionTracked
    have hliftU : ∀ (f : KemFailSessionTrack F C → ProbComp (PUnit × KemFailSessionTrack F C))
        (s : GameState St Msg C) (st : KemFailSessionTrack F C),
        ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) PUnit).run s).run st =
          (f st >>= fun p => pure ((p.1, s), p.2)) := fun _ _ _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, deliverRM_smSchemeTrackState_run,
      hliftU, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
    exact bind_pure _
  · change Prod.fst <$> ((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run tr =
      (injectR sm Δ qep cfg (Q, w)).run gs
    rw [injectRM_smSchemeTrackState_run]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact bind_pure _
  · have hrun : (((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg (.inr P)).run gs).run tr) =
        ((corrR cfg P).run gs >>= fun x => pure (x, tr)) := rfl
    rw [hrun]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact bind_pure _

private theorem fst_bhE2EStepLocalSmSessionTracked_ghost
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes)) (i : ℕ)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (fun z : BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) =>
        (z.1, z.2.1)) <$>
      bhE2EStepLocalSmSessionTracked (kemFailGhostTracker C.F K) C K qep decT encT (σ, tracks) i sq =
      bhE2EStepLocalSm C K qep decT encT σ i sq := by
  unfold bhE2EStepLocalSmSessionTracked bhE2EStepLocalSm
  dsimp only
  split
  · simp
  · cases σ.insts[i]? with
    | none => simp
    | some d =>
      cases σ.instMeta[i]? with
      | none => simp
      | some im =>
        dsimp only
        split
        · simp
        · cases d.gs with
          | none => simp
          | some gs =>
            dsimp only
            have hrun : ∀ q',
                let spqr := spqrV1SessionUniformCoins C.F K
                let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                let tr₀ := (tracks[i]?).getD
                  ((kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default)
                (fun z : BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) =>
                    (z.1, z.2.1)) <$>
                  (do
                    let ((r, gs'), tr') ←
                      ((oracleImplRSessionTracked (kemFailGhostTracker C.F K) sch (2 + 1) qep cfg q').run gs).run tr₀
                    let accepted := bhIsBobAcceptSMResp q' r
                    let im' := if !im.bobAccepted && accepted then
                        { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                      else im
                    let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                       instMeta := σ.instMeta.set i im' }
                    return (bhPackSmResp q' r, (σ1, tracks.set i tr'))) =
                (do
                  let (r, gs') ← (oracleImplR sch (2 + 1) qep cfg q').run gs
                  let accepted := bhIsBobAcceptSMResp q' r
                  let im' := if !im.bobAccepted && accepted then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                    else im
                  let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                     instMeta := σ.instMeta.set i im' }
                  return (bhPackSmResp q' r, σ1)) := by
              intro q' spqr sch cfg tr₀
              rw [← fst_oracleImplRSessionTracked_ghost C.F K sch (2 + 1) qep cfg q' gs tr₀]
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            rcases sq with (((_ | _) | ⟨Q, w⟩) | ⟨Q, w⟩) | _
            · exact hrun _
            · exact hrun _
            · cases Q
              · dsimp only; split <;> [simp; exact hrun _]
              · dsimp only; split
                · cases bhDecodePreKeyMsgE w with
                  | none => simp
                  | some mm => dsimp only; split <;> [exact hrun _; simp]
                · cases bhDecodePreKeyMsgE w with
                  | none => exact hrun _
                  | some mm => dsimp only; split <;> [exact hrun _; simp]
            · cases Q
              · dsimp only; split <;> [simp; exact hrun _]
              · dsimp only; split
                · simp
                · cases bhDecodePreKeyMsgE w with
                  | none => exact hrun _
                  | some mm => dsimp only; split <;> [exact hrun _; simp]
            · exact hrun _

private theorem fst_simulateQ_ghost_eq_bhE2EDrvImplWith
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {α : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes)) :
    (fun z : α × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) => (z.1, z.2.1)) <$>
      (simulateQ (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT) oa).run
        (σ, tracks) =
      (simulateQ (bhE2EDrvImplWith P ki C K qep decT encT) oa).run σ := by
  induction oa using OracleComp.inductionOn generalizing σ tracks with
  | pure a => simp [simulateQ_pure]
  | query_bind t cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hstep :
        (fun z : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range t ×
            (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) => (z.1, z.2.1)) <$>
          (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT t).run (σ, tracks) =
        (bhE2EDrvImplWith P ki C K qep decT encT t).run σ := by
      have hliftM : ∀ {σ₀ β : Type} (c : ProbComp β) (s : σ₀),
          (liftM c : StateT σ₀ ProbComp β).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
      rcases t with n | ((kq | cq) | ⟨i, sq⟩)
      · change (fun z => (z.1, z.2.1)) <$>
            ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, (σ, tracks))) =
            ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σ))
        simp [map_eq_bind_pure_comp, bind_assoc]
      · dsimp only [bhE2EDrvImplWithSessionTracked, bhE2EDrvImplWith]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split
        · simp only [StateT.run_pure, map_pure]
        · split
          · simp only [StateT.run_pure, map_pure]
          · simp only [StateT.run_bind, hliftM, StateT.run_set, StateT.run_pure,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      · cases cq with
        | startDR sid =>
        dsimp only [bhE2EDrvImplWithSessionTracked, bhE2EDrvImplWith]
        simp only [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set,
          StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        unfold bhE2ELocalStartSessionTracked compositionLocalStart
        dsimp only
        cases bhE2EGuard σ sid with
        | none => simp
        | some v =>
          rcases v with ⟨_, _, ⟨u, j⟩⟩
          simp only [bind_assoc]
          congr 1; funext ⟨kr1, st1⟩
          cases kr1 <;> simp
      · dsimp only [bhE2EDrvImplWithSessionTracked, bhE2EDrvImplWith]
        simp only [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rw [← fst_bhE2EStepLocalSmSessionTracked_ghost C K qep decT encT σ tracks i sq]
        simp [map_eq_bind_pure_comp, bind_assoc]
    let implG := bhE2EDrvImplWithSessionTracked (ℓ := ℓ) (kemFailGhostTracker C.F K) P ki C K qep decT encT
    let implR := bhE2EDrvImplWith (ℓ := ℓ) P ki C K qep decT encT
    calc (fun z : α × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) => (z.1, z.2.1)) <$>
          ((implG t).run (σ, tracks) >>= fun x => (simulateQ implG (cont x.1)).run x.2)
        = (implG t).run (σ, tracks) >>=
            fun x => (fun z : α × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) =>
              (z.1, z.2.1)) <$> (simulateQ implG (cont x.1)).run x.2 := by
          simp [map_eq_bind_pure_comp, bind_assoc]
      _ = (implG t).run (σ, tracks) >>=
            fun x => (simulateQ implR (cont x.1)).run x.2.1 := by
          congr 1; funext ⟨u, σ', tracks'⟩; exact ih u σ' tracks'
      _ = ((fun z => (z.1, z.2.1)) <$> (implG t).run (σ, tracks)) >>=
            fun x => (simulateQ implR (cont x.1)).run x.2 := by
          simp [map_eq_bind_pure_comp, bind_assoc]
      _ = _ := by rw [hstep]

theorem fst_bhE2EExpWithKiGhostTrackFull
    {ℓ : ℕ} (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Prod.fst <$> bhE2EExpWithKiGhostTrackFull secb S P ki C K qep decT encT B =
      bhE2EExpWithKi secb S P ki C K ℓ qep decT encT B := by
  unfold bhE2EExpWithKiGhostTrackFull bhE2EExpWithKi
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1; funext b
  rw [← fst_simulateQ_ghost_eq_bhE2EDrvImplWith P ki C K qep decT encT B
    { b := b, st := SignalPqxdh.KeyIndState.empty S secb } []]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1; funext ⟨b', σH⟩
  cases !allTestedSessionsFresh P σH.1.st <;> simp

private abbrev drvInv {S : SignalPqxdh.Setup} {ℓ : ℕ} {F : ShaCompress}
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack F Bytes)) : Prop :=
  σH.2.length = σH.1.insts.length

private abbrev drvGood {S : SignalPqxdh.Setup} {ℓ : ℕ} {F : ShaCompress}
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack F Bytes)) : Prop :=
  ∀ st ∈ σH.2, st.1.cand = none

private structure AgreeM {σ α : Type} (inv good : σ → Prop)
    (m₁ m₂ : StateT σ ProbComp α) : Prop where
  inv₁ : ∀ s, inv s → ∀ z ∈ support (m₁.run s), inv z.2
  inv₂ : ∀ s, inv s → ∀ z ∈ support (m₂.run s), inv z.2
  pres₁ : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m₁.run s), ¬ good z.2
  pres₂ : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m₂.run s), ¬ good z.2
  agree : ∀ s, inv s → good s → ∀ p : α × σ → Prop,
    Pr{let z ← m₁.run s}[p z ∧ good z.2] = Pr{let z ← m₂.run s}[p z ∧ good z.2]

private theorem agreeM_pure {σ α : Type} (inv good : σ → Prop) (a : α) :
    AgreeM inv good (pure a : StateT σ ProbComp α) (pure a) where
  inv₁ _ hs _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hs
  inv₂ _ hs _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hs
  pres₁ _ _ hb _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hb
  pres₂ _ _ hb _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hb
  agree _ _ _ _ := rfl

private theorem agreeM_bind {σ α β : Type} {inv good : σ → Prop}
    {m₁ m₂ : StateT σ ProbComp α} {k₁ k₂ : α → StateT σ ProbComp β}
    (hm : AgreeM inv good m₁ m₂) (hk : ∀ a, AgreeM inv good (k₁ a) (k₂ a)) :
    AgreeM inv good (m₁ >>= k₁) (m₂ >>= k₂) where
  inv₁ s hs z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩; exact (hk x.1).inv₁ x.2 (hm.inv₁ s hs x hx) z hz
  inv₂ s hs z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩; exact (hk x.1).inv₂ x.2 (hm.inv₂ s hs x hx) z hz
  pres₁ s hs hb z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1).pres₁ x.2 (hm.inv₁ s hs x hx) (hm.pres₁ s hs hb x hx) z hz
  pres₂ s hs hb z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1).pres₂ x.2 (hm.inv₂ s hs x hx) (hm.pres₂ s hs hb x hx) z hz
  agree s hs hg p := by
    simp only [StateT.run_bind]
    let : MeasurableSpace (α × σ) := ⊤
    let G : Set (α × σ) := {x | inv x.2 ∧ good x.2}
    let F (k : α → StateT σ ProbComp β) (x : α × σ) : ℝ≥0∞ :=
      Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2]
    have hFG : G.indicator (F k₁) = G.indicator (F k₂) := funext fun x => by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact (hk x.1).agree x.2 hx.1 hx.2 p
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hae : ∀ (c : ProbComp (α × σ)) (k : α → StateT σ ProbComp β),
        (∀ x : α × σ, x ∈ support c → inv x.2) →
        (∀ x : α × σ, inv x.2 → ¬ good x.2 → ∀ z ∈ support ((k x.1).run x.2), ¬ good z.2) →
        ∀ᵐ x ∂𝒟[c], F k x = G.indicator (F k) x := fun c k hinv hpres => by
      rw [MeasureTheory.ae_iff]
      have hsub : {x : α × σ | ¬ F k x = G.indicator (F k) x} ⊆ (support c)ᶜ := by
        intro x hne hsupp
        change ¬ F k x = G.indicator (F k) x at hne
        have hix := hinv x hsupp
        by_cases hgx : good x.2
        · exact hne (Set.indicator_of_mem (s := G) ⟨hix, hgx⟩ (F k)).symm
        · have hxG : x ∉ G := fun h => hgx h.2
          rw [Set.indicator_of_notMem hxG] at hne
          exact hne (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, hgz⟩ =>
            hpres x hix hgx z hz hgz)
      have hnull : (𝒟[c]) (support c)ᶜ = 0 := by
        change (𝒟[c]) {x | x ∉ support c} = 0
        rw [← prEvent_eq_evalDist_of_discrete]
        exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ hx hnot => hnot hx
      exact MeasureTheory.measure_mono_null hsub hnull
    have hrestrict : (𝒟[m₁.run s]).restrict G = (𝒟[m₂.run s]).restrict G :=
      Measure.ext fun A hA => by
        have hAG : A ∩ G = {z | (z ∈ A ∧ inv z.2) ∧ good z.2} :=
          Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hAG,
          ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
        exact hm.agree s hs hg (fun z => z ∈ A ∧ inv z.2)
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    change ∫⁻ x, F k₁ x ∂𝒟[m₁.run s] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s]
    calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run s]
        = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run s] := by
            rw [← hFG]
            exact MeasureTheory.lintegral_congr_ae
              (hae _ _ (hm.inv₁ s hs) fun x => (hk x.1).pres₁ x.2)
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₁.run s]).restrict G) := lintegral_indicator MeasurableSet.of_discrete _
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₂.run s]).restrict G) := by rw [hrestrict]
      _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run s] :=
            (lintegral_indicator MeasurableSet.of_discrete _).symm
      _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s] :=
            (MeasureTheory.lintegral_congr_ae
              (hae _ _ (hm.inv₂ s hs) fun x => (hk x.1).pres₂ x.2)).symm

private theorem agreeM_simulateQ {ι σ : Type} {ospec : OracleSpec ι} {inv good : σ → Prop}
    (impl₁ impl₂ : QueryImpl ospec (StateT σ ProbComp))
    (himpl : ∀ q, AgreeM inv good (impl₁ q) (impl₂ q)) {α : Type} (oa : OracleComp ospec α) :
    AgreeM inv good (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact agreeM_pure inv good a
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact agreeM_bind (himpl q) ih

private theorem stepKemFailSend_cand_ne_none {F : ShaCompress} (K : MlKem)
    {tr : KemFailTrackState F} (h : tr.cand ≠ none) (Q : Party) (r : BitVec 512) :
    (stepKemFailSend F K tr Q r).cand ≠ none := by
  cases hc : tr.cand with
  | none => exact absurd hc h
  | some p =>
    unfold stepKemFailSend
    cases (tr.st Q).send K (coinBytes r) <;> simp [hc]

private theorem oracleImplRSessionTracked_cand_sticky {St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (_K : MlKem)
    (T : SessionHaltTracker St Msg (BitVec 512) C SampledSessionKey (KemFailSessionTrack F C))
    (hT_send : ∀ s₁ P coins st, st.1.cand ≠ none →
      (T.onSend s₁ P coins st).2.1.1.cand ≠ none ∧
      ∀ ct, ((T.onSend s₁ P coins st).2.2 ct).1.cand ≠ none)
    (hT_del : ∀ s₀ P c res st, st.1.cand ≠ none → (T.onDeliver s₀ P c res st).1.cand ≠ none)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain)
    (gs : GameState St Msg C) (st : KemFailSessionTrack F C) (hbad : st.1.cand ≠ none) :
    ∀ z ∈ support (((oracleImplRSessionTracked T sm Δ qep cfg q).run gs).run st),
      z.2.1.cand ≠ none := by
  have hliftM : ∀ {σ α : Type} (c : ProbComp α) (s : σ),
      (liftM c : StateT σ ProbComp α).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · intro z hz
    change z ∈ support (((transmitRSessionTracked T sm Δ qep cfg (P, msg, r)).run gs).run st) at hz
    unfold transmitRSessionTracked at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    revert hz
    cases cfg.sendOK gs P <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff]
    · intro hz; rcases hz with ⟨_, rfl⟩; exact hbad
    · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff]
      · intro hz
        simp only [StateT.run_bind, StateT.run_lift, hliftM, bind_assoc, pure_bind,
          support_bind, Set.mem_iUnion, exists_prop] at hz
        rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
        cases hep : gs.epMgmt Δ qep P bad with
        | none =>
          rw [hep] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hbad
        | some s₁ =>
          rw [hep] at hz; dsimp only at hz
          obtain ⟨h1, h2⟩ := hT_send s₁ P coins st hbad
          have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
              ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run st =
                (f st >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
          rw [StateT.run_bind, StateT.run_bind, hliftF] at hz
          simp only [pure_bind] at hz
          cases hb : (T.onSend s₁ P coins st).1 <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
          · subst hz; exact h2 _
          · subst hz; exact h1
      · intro hz; rcases hz with ⟨_, rfl⟩; exact hbad
  · intro z hz
    change z ∈ support (((challRSessionTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run st) at hz
    unfold challRSessionTracked at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    revert hz
    cases cfg.sendOK gs P <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff]
    · intro hz; rcases hz with ⟨_, rfl⟩; exact hbad
    · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff]
      · intro hz
        simp only [StateT.run_bind, StateT.run_lift, hliftM, bind_assoc, pure_bind,
          support_bind, Set.mem_iUnion, exists_prop] at hz
        rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
        cases hep : gs.epMgmt Δ qep P bad with
        | none =>
          rw [hep] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hbad
        | some s₁ =>
          rw [hep] at hz; dsimp only at hz
          split at hz
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hbad
          · obtain ⟨h1, h2⟩ := hT_send s₁ P coins st hbad
            have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
                ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run st =
                  (f st >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
            rw [StateT.run_bind, StateT.run_bind, hliftF] at hz
            simp only [pure_bind] at hz
            cases hb : (T.onSend s₁ P coins st).1 <;>
              simp only [hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
            · subst hz; exact h2 _
            · subst hz; exact h1
      · intro hz; rcases hz with ⟨_, rfl⟩; exact hbad
  · intro z hz
    change z ∈ support (((deliverRSessionTracked T sm cfg (Q, w)).run gs).run st) at hz
    unfold deliverRSessionTracked at hz
    have hliftU : ∀ (f : KemFailSessionTrack F C → ProbComp (PUnit × KemFailSessionTrack F C))
        (s : GameState St Msg C) (st0 : KemFailSessionTrack F C),
        ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) PUnit).run s).run st0 =
          (f st0 >>= fun p => pure ((p.1, s), p.2)) := fun _ _ _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, deliverRM_smSchemeTrackState_run,
      hliftU, StateT.run_pure, bind_assoc, support_bind, Set.mem_iUnion, exists_prop,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨res, gs'⟩, _, rfl⟩
    exact hT_del gs Q w res st hbad
  · intro z hz
    change z ∈ support (((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run st) at hz
    rw [injectRM_smSchemeTrackState_run] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hbad
  · intro z hz
    have hrun : (((oracleImplRSessionTracked T sm Δ qep cfg (.inr P)).run gs).run st) =
        ((corrR cfg P).run gs >>= fun x => pure (x, st)) := rfl
    rw [hrun] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hbad

private theorem agreeM_oracleImplRSessionTracked_ghost_core
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain)
    (gs : GameState St Msg C) (st : KemFailSessionTrack F C)
    (p : ((spec St Msg (BitVec 512) C).Range q × GameState St Msg C) ×
        KemFailSessionTrack F C → Prop) :
    Pr{let z ← ((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg q).run gs).run st}[
        p z ∧ z.2.1.cand = none] =
      Pr{let z ← ((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg q).run gs).run st}[
        p z ∧ z.2.1.cand = none] := by
  have hliftM : ∀ {σ α : Type} (c : ProbComp α) (s : σ),
      (liftM c : StateT σ ProbComp α).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change Pr{let z ← ((transmitRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
        (P, msg, r)).run gs).run st}[p z ∧ z.2.1.cand = none] =
      Pr{let z ← ((transmitRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg
        (P, msg, r)).run gs).run st}[p z ∧ z.2.1.cand = none]
    unfold transmitRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases gs.win
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, hliftM,
          bind_assoc, pure_bind]
        let : MeasurableSpace (BitVec 512 × Bool) := ⊤
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
        refine lintegral_congr fun ⟨coins, bad⟩ => ?_
        cases gs.epMgmt Δ qep P bad with
        | none => rfl
        | some s₁ =>
          dsimp only [kemFailGhostTracker, kemFailCoreTracker]
          have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
              ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run st =
                (f st >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
          simp only [StateT.run_bind, hliftF, pure_bind]
          by_cases hc : (stepKemFailSend F K st.1 P coins).cand.isSome = true
          · have hne : (stepKemFailSend F K st.1 P coins).cand ≠ none :=
              Option.isSome_iff_ne_none.mp hc
            simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
            rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
                simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2),
              prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
                simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2)]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
      · rfl
  · change Pr{let z ← ((challRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
        (P, m₀, m₁, r)).run gs).run st}[p z ∧ z.2.1.cand = none] =
      Pr{let z ← ((challRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg
        (P, m₀, m₁, r)).run gs).run st}[p z ∧ z.2.1.cand = none]
    unfold challRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases gs.win
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, hliftM,
          bind_assoc, pure_bind]
        let : MeasurableSpace (BitVec 512 × Bool) := ⊤
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
        refine lintegral_congr fun ⟨coins, bad⟩ => ?_
        cases gs.epMgmt Δ qep P bad with
        | none => rfl
        | some s₁ =>
          dsimp only
          cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [kemFailGhostTracker, kemFailCoreTracker]
            have hliftF : ∀ (f : KemFailSessionTrack F C → ProbComp (Bool × KemFailSessionTrack F C)),
                ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) Bool).run gs).run st =
                  (f st >>= fun p => pure ((p.1, gs), p.2)) := fun _ => rfl
            simp only [StateT.run_bind, hliftF, pure_bind]
            by_cases hc : (stepKemFailSend F K st.1 P coins).cand.isSome = true
            · have hne : (stepKemFailSend F K st.1 P coins).cand ≠ none :=
                Option.isSome_iff_ne_none.mp hc
              simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind]
              rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
                  simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2),
                prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
                  simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2)]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind]
          · rfl
      · rfl
  · change Pr{let z ← ((deliverRSessionTracked (kemFailGhostTracker F K) sm cfg (Q, w)).run gs).run st}[
        p z ∧ z.2.1.cand = none] =
      Pr{let z ← ((deliverRSessionTracked (kemFailCoreTracker F K) sm cfg (Q, w)).run gs).run st}[
        p z ∧ z.2.1.cand = none]
    unfold deliverRSessionTracked; dsimp only [kemFailGhostTracker]
  · have hG : ((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
          (.inl (.inr (Q, w)))).run gs).run st =
        ((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run st := rfl
    have hC : ((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg
          (.inl (.inr (Q, w)))).run gs).run st =
        ((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run st := rfl
    rw [hG, hC]
  · have hG : ((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg
          (.inr P)).run gs).run st =
        ((corrR cfg P).run gs >>= fun x => pure (x, st)) := rfl
    have hC : ((oracleImplRSessionTracked (kemFailCoreTracker F K) sm Δ qep cfg
          (.inr P)).run gs).run st =
        ((corrR cfg P).run gs >>= fun x => pure (x, st)) := rfl
    rw [hG, hC]

private theorem agreeM_bhE2EDrvImplWithSessionTracked
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    AgreeM (drvInv (S := S) (ℓ := ℓ) (F := C.F)) (drvGood (S := S) (ℓ := ℓ) (F := C.F))
      (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT q)
      (bhE2EDrvImplWithSessionTracked (kemFailCoreTracker C.F K) P ki C K qep decT encT q) := by
  have hGhostSend : ∀ s₁ P coins (st : KemFailSessionTrack C.F Bytes), st.1.cand ≠ none →
      ((kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onSend s₁ P coins st).2.1.1.cand ≠ none ∧
      ∀ ct, (((kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onSend s₁ P coins st).2.2 ct).1.cand ≠ none :=
    fun _ P coins _ hb => ⟨stepKemFailSend_cand_ne_none K hb P coins,
      fun _ => stepKemFailSend_cand_ne_none K hb P coins⟩
  have hCoreSend : ∀ s₁ P coins (st : KemFailSessionTrack C.F Bytes), st.1.cand ≠ none →
      ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onSend s₁ P coins st).2.1.1.cand ≠ none ∧
      ∀ ct, (((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onSend s₁ P coins st).2.2 ct).1.cand ≠ none :=
    fun _ P coins _ hb => ⟨stepKemFailSend_cand_ne_none K hb P coins,
      fun _ => stepKemFailSend_cand_ne_none K hb P coins⟩
  have hDel : ∀ s₀ Q w res (st : KemFailSessionTrack C.F Bytes), st.1.cand ≠ none →
      ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onDeliver s₀ Q w res st).1.cand ≠ none := by
    intro _ Q w res ⟨tr, hw⟩ hb
    dsimp only [kemFailCoreTracker]
    split
    · simpa [stepKemFailDeliver_cand] using hb
    · exact hb
  have hliftM : ∀ {β : Type} (c : ProbComp β)
      (s : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
      (liftM c : StateT _ ProbComp β).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
  rcases q with n | ((kq | cq) | ⟨i, sq⟩)
  · -- unifSpec
    refine
      { inv₁ := fun σH hinv z hz => by
          change z ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σH)) at hz
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hinv
        inv₂ := fun σH hinv z hz => by
          change z ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σH)) at hz
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hinv
        pres₁ := fun σH _ hb z hz => by
          change z ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σH)) at hz
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hb
        pres₂ := fun σH _ hb z hz => by
          change z ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σH)) at hz
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hb
        agree := fun _ _ _ _ => rfl }
  · -- keyInd (identical on both, preserves insts and tracks)
    have hKi : ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
            SampledSessionKey (KemFailSessionTrack C.F Bytes))
        (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) z,
        z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
          (.inr (.inl (.inl kq)))).run σH) →
        z.2.1.insts = σH.1.insts ∧ z.2.2 = σH.2 := by
      intro T σH z hz
      dsimp only [bhE2EDrvImplWithSessionTracked] at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨rfl, rfl⟩
      · split at hz
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨rfl, rfl⟩
        · simp only [StateT.run_bind, hliftM, StateT.run_set, StateT.run_pure, bind_assoc,
            pure_bind, support_bind, Set.mem_iUnion, exists_prop, support_pure,
            Set.mem_singleton_iff] at hz
          rcases hz with ⟨⟨kr, st'⟩, _, rfl⟩
          refine ⟨?_, rfl⟩
          unfold bhE2EMirror; cases kq <;> cases kr <;> rfl
    refine
      { inv₁ := fun σH hinv z hz => by
          obtain ⟨h1, h2⟩ := hKi _ σH z hz; unfold drvInv at hinv ⊢; rw [h1, h2]; exact hinv
        inv₂ := fun σH hinv z hz => by
          obtain ⟨h1, h2⟩ := hKi _ σH z hz; unfold drvInv at hinv ⊢; rw [h1, h2]; exact hinv
        pres₁ := fun σH _ hb z hz => by
          obtain ⟨_, h2⟩ := hKi _ σH z hz; unfold drvGood at hb ⊢; rw [h2]; exact hb
        pres₂ := fun σH _ hb z hz => by
          obtain ⟨_, h2⟩ := hKi _ σH z hz; unfold drvGood at hb ⊢; rw [h2]; exact hb
        agree := fun _ _ _ _ => by dsimp only [bhE2EDrvImplWithSessionTracked] }
  · -- startDR (identical on both, preserves drvInv and ¬ drvGood)
    cases cq with
    | startDR sid =>
    have hStart :
        ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey
            (KemFailSessionTrack C.F Bytes))
        (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) z,
        z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
          (.inr (.inl (.inr (.startDR sid))))).run σH) →
        (drvInv σH → drvInv z.2) ∧ (¬ drvGood σH → ¬ drvGood z.2) := by
      intro T σH z hz
      dsimp only [bhE2EDrvImplWithSessionTracked] at hz
      simp only [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, support_bind, Set.mem_iUnion, exists_prop,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨idx?, σH'⟩, hst, rfl⟩
      unfold bhE2ELocalStartSessionTracked at hst
      cases hG : bhE2EGuard σH.1 sid with
      | none =>
        simp only [hG, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
        rcases hst with ⟨_, rfl⟩; exact ⟨id, id⟩
      | some v =>
        rcases v with ⟨hdr, bnd, ⟨u, j⟩⟩
        simp only [hG, support_bind, Set.mem_iUnion, exists_prop] at hst
        rcases hst with ⟨⟨kr1, st1⟩, _, hst⟩
        cases kr1 with
        | drKeyResp dk =>
          simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hst
          rcases hst with ⟨⟨kr2, st2⟩, _, ac, _, _, hσH'⟩
          dsimp only; rw [hσH']
          dsimp only [bhE2EFinishStartSpk]
          cases hG2 : bhE2EGuard { σH.1 with st := st2 } sid with
          | none => exact ⟨id, id⟩
          | some v2 =>
            rcases v2 with ⟨hdr2, bnd2, ⟨u2, j2⟩⟩
            cases kr2 <;> try exact ⟨id, id⟩
            rename_i spkSk
            dsimp only
            split_ifs
            · refine ⟨fun hinv => ?_, fun hb hgood => hb fun st hmem =>
                  hgood st (List.mem_append_left _ hmem)⟩
              unfold drvInv at hinv ⊢
              simp [hinv]
            · exact ⟨id, id⟩
        | _ =>
          simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
          rcases hst with ⟨_, hσH'⟩
          dsimp only; rw [hσH']; exact ⟨id, id⟩
    refine
      { inv₁ := fun σH hinv z hz => (hStart _ σH z hz).1 hinv
        inv₂ := fun σH hinv z hz => (hStart _ σH z hz).1 hinv
        pres₁ := fun σH _ hb z hz => (hStart _ σH z hz).2 hb
        pres₂ := fun σH _ hb z hz => (hStart _ σH z hz).2 hb
        agree := fun _ _ _ _ => by
          dsimp only [bhE2EDrvImplWithSessionTracked, bhE2ELocalStartSessionTracked,
            kemFailGhostTracker]; rfl }
  · -- sm (i, sq)
    have hStepInvPres :
        ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey
            (KemFailSessionTrack C.F Bytes)),
          (∀ s₁ P coins st, st.1.cand ≠ none →
            (T.onSend s₁ P coins st).2.1.1.cand ≠ none ∧
            ∀ ct, ((T.onSend s₁ P coins st).2.2 ct).1.cand ≠ none) →
          (∀ s₀ P c res st, st.1.cand ≠ none → (T.onDeliver s₀ P c res st).1.cand ≠ none) →
          ∀ σH, drvInv σH →
          (∀ z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
              (.inr (.inr ⟨i, sq⟩))).run σH), drvInv z.2) ∧
          (¬ drvGood σH → ∀ z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
              (.inr (.inr ⟨i, sq⟩))).run σH), ¬ drvGood z.2) := by
      intro T hTs hTd ⟨σ, tracks⟩ hinv
      have hImpl :
          (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run (σ, tracks) =
            (bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, tracks) i sq >>=
              fun z => pure (bhUnpackSmResp sq z.1, z.2)) := by
        dsimp only [bhE2EDrvImplWithSessionTracked]
        simp [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set]
      rw [hImpl]
      have hNoop : ∀ (r : BHE2ESmResp ℓ) (σ' : BHE2EDrvState S ℓ) (hEq : σ'.insts = σ.insts),
          (∀ z ∈ support ((pure (r, (σ', tracks)) : ProbComp _) >>=
              fun z => pure (bhUnpackSmResp sq z.1, z.2)), drvInv z.2) ∧
          (¬ drvGood (σ, tracks) → ∀ z ∈ support ((pure (r, (σ', tracks)) : ProbComp _) >>=
              fun z => pure (bhUnpackSmResp sq z.1, z.2)), ¬ drvGood z.2) := fun r σ' hEq => by
        refine ⟨fun z hz => ?_, fun hb z hz => ?_⟩
        · simp at hz; rcases hz with ⟨_, rfl⟩; unfold drvInv at hinv ⊢; rw [hEq]; exact hinv
        · simp at hz; rcases hz with ⟨_, rfl⟩; exact hb
      unfold bhE2EStepLocalSmSessionTracked; dsimp only
      split
      · exact hNoop _ _ rfl
      · cases hInst : σ.insts[i]? with
        | none => exact hNoop _ _ rfl
        | some d =>
          cases hMeta : σ.instMeta[i]? with
          | none => exact hNoop _ _ rfl
          | some im =>
            dsimp only
            split
            · exact hNoop _ _ rfl
            · cases hGs : d.gs with
              | none => exact hNoop _ _ rfl
              | some gs =>
                dsimp only
                have hi_lt : i < tracks.length := by
                  have := (List.getElem?_eq_some_iff.mp hInst).1
                  unfold drvInv at hinv; dsimp only at hinv; omega
                have hrun : ∀ q',
                    let spqr := spqrV1SessionUniformCoins C.F K
                    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                    let tr₀ := (tracks[i]?).getD (T.init default)
                    let m : ProbComp _ :=
                      (do
                        let ((r, gs'), tr') ←
                          ((oracleImplRSessionTracked T sch (2 + 1) qep cfg q').run gs).run tr₀
                        let accepted := bhIsBobAcceptSMResp q' r
                        let im' := if !im.bobAccepted && accepted then
                            { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                          else im
                        let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                           instMeta := σ.instMeta.set i im' }
                        return (bhPackSmResp q' r, (σ1, tracks.set i tr'))) >>=
                      fun z => pure (bhUnpackSmResp sq z.1, z.2)
                    (∀ z ∈ support m, drvInv z.2) ∧
                    (¬ drvGood (σ, tracks) → ∀ z ∈ support m, ¬ drvGood z.2) := by
                  intro q' spqr sch cfg tr₀ m
                  refine ⟨fun z hz => ?_, fun hb z hz => ?_⟩
                  · dsimp only [m] at hz
                    simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
                      support_pure, Set.mem_singleton_iff] at hz
                    rcases hz with ⟨_, _, rfl⟩
                    unfold drvInv at hinv ⊢; simp [hinv]
                  · dsimp only [m] at hz
                    simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
                      support_pure, Set.mem_singleton_iff] at hz
                    rcases hz with ⟨w, hw, rfl⟩
                    intro hgood
                    apply hb
                    intro st hmem
                    rcases List.getElem_of_mem hmem with ⟨j, hj, rfl⟩
                    by_cases hji : j = i
                    · subst hji
                      have htr₀_eq : tr₀ = tracks[j] := by simp [tr₀, List.getElem?_eq_getElem hi_lt]
                      by_contra hne
                      have hne0 : tr₀.1.cand ≠ none := by rw [htr₀_eq]; exact hne
                      have hw_bad := oracleImplRSessionTracked_cand_sticky C.F K T hTs hTd
                        sch (2 + 1) qep cfg q' gs tr₀ hne0 w hw
                      have hmem_set : w.2 ∈ tracks.set j w.2 := by
                        have hlt : j < (tracks.set j w.2).length := by simp [hi_lt]
                        exact List.mem_of_getElem (List.getElem_set_self (a := w.2) hlt)
                      exact hw_bad (hgood w.2 hmem_set)
                    · have hlt : j < (tracks.set i w.2).length := by simp [hj]
                      have hmem_set : tracks[j] ∈ tracks.set i w.2 :=
                        List.mem_of_getElem (List.getElem_set_ne (a := w.2) (Ne.symm hji) hlt)
                      exact hgood tracks[j] hmem_set
                rcases sq with (((_ | _) | ⟨Q, w⟩) | ⟨Q, w⟩) | _
                · exact hrun _
                · exact hrun _
                · cases Q
                  · dsimp only; split <;> [exact hNoop _ _ rfl; exact hrun _]
                  · dsimp only; split
                    · cases bhDecodePreKeyMsgE w with
                      | none => exact hNoop _ _ rfl
                      | some mm => dsimp only; split <;> [exact hrun _; exact hNoop _ _ rfl]
                    · cases bhDecodePreKeyMsgE w with
                      | none => exact hrun _
                      | some mm => dsimp only; split <;> [exact hrun _; exact hNoop _ _ rfl]
                · cases Q
                  · dsimp only; split <;> [exact hNoop _ _ rfl; exact hrun _]
                  · dsimp only; split
                    · exact hNoop _ _ rfl
                    · cases bhDecodePreKeyMsgE w with
                      | none => exact hrun _
                      | some mm => dsimp only; split <;> [exact hrun _; exact hNoop _ _ rfl]
                · exact hrun _
    refine
      { inv₁ := fun σH hinv => (hStepInvPres (kemFailGhostTracker C.F K) hGhostSend hDel σH hinv).1
        inv₂ := fun σH hinv => (hStepInvPres (kemFailCoreTracker C.F K) hCoreSend hDel σH hinv).1
        pres₁ := fun σH hinv => (hStepInvPres (kemFailGhostTracker C.F K) hGhostSend hDel σH hinv).2
        pres₂ := fun σH hinv => (hStepInvPres (kemFailCoreTracker C.F K) hCoreSend hDel σH hinv).2
        agree := fun ⟨σ, tracks⟩ hinv hgood p => ?_ }
    have hImpl : ∀ T,
        (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run (σ, tracks) =
          (bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, tracks) i sq >>=
            fun z => pure (bhUnpackSmResp sq z.1, z.2)) := fun T => by
      dsimp only [bhE2EDrvImplWithSessionTracked]
      simp [StateT.run_bind, StateT.run_get, hliftM, StateT.run_set]
    rw [hImpl, hImpl]
    unfold bhE2EStepLocalSmSessionTracked; dsimp only
    split
    · rfl
    · cases hInst : σ.insts[i]? with
      | none => rfl
      | some d =>
        cases hMeta : σ.instMeta[i]? with
        | none => rfl
        | some im =>
          dsimp only
          split
          · rfl
          · cases hGs : d.gs with
            | none => rfl
            | some gs =>
              dsimp only
              have hi_lt : i < tracks.length := by
                have := (List.getElem?_eq_some_iff.mp hInst).1
                unfold drvInv at hinv; dsimp only at hinv; omega
              have hGoodSetIff : ∀ tr' : KemFailSessionTrack C.F Bytes,
                  (∀ st ∈ tracks.set i tr', st.1.cand = none) ↔ tr'.1.cand = none := fun tr' => by
                constructor
                · intro h
                  have hlt : i < (tracks.set i tr').length := by simp [hi_lt]
                  exact h tr' (List.mem_of_getElem (List.getElem_set_self (a := tr') hlt))
                · intro htr' st hmem
                  rcases mem_set_elim hmem with rfl | h0
                  · exact htr'
                  · exact hgood st h0
              have hInitEq :
                  (kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default =
                  (kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default := rfl
              have hrunAgree : ∀ q',
                  let spqr := spqrV1SessionUniformCoins C.F K
                  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                  let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                  let tr₀ := (tracks[i]?).getD
                    ((kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default)
                  let tr₀' := (tracks[i]?).getD
                    ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default)
                  Pr{let z ← (do
                        let ((r, gs'), tr') ←
                          ((oracleImplRSessionTracked (kemFailGhostTracker C.F K) sch (2 + 1) qep cfg q').run gs).run tr₀
                        let accepted := bhIsBobAcceptSMResp q' r
                        let im' := if !im.bobAccepted && accepted then
                            { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                          else im
                        let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                           instMeta := σ.instMeta.set i im' }
                        pure (bhPackSmResp q' r, (σ1, tracks.set i tr'))) >>=
                      fun z => pure (bhUnpackSmResp sq z.1, z.2)}[p z ∧ drvGood z.2] =
                  Pr{let z ← (do
                        let ((r, gs'), tr') ←
                          ((oracleImplRSessionTracked (kemFailCoreTracker C.F K) sch (2 + 1) qep cfg q').run gs).run tr₀'
                        let accepted := bhIsBobAcceptSMResp q' r
                        let im' := if !im.bobAccepted && accepted then
                            { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                          else im
                        let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                           instMeta := σ.instMeta.set i im' }
                        pure (bhPackSmResp q' r, (σ1, tracks.set i tr'))) >>=
                      fun z => pure (bhUnpackSmResp sq z.1, z.2)}[p z ∧ drvGood z.2] := by
                intro q' spqr sch cfg tr₀ tr₀'
                have htrEq : tr₀' = tr₀ := by dsimp only [tr₀, tr₀']; rw [hInitEq]
                rw [htrEq]
                simp only [bind_assoc, pure_bind, prEvent_bind_pure]
                have hcongr : ∀ w : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q' ×
                    GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes,
                    (let r := w.1.1; let gs' := w.1.2; let tr' := w.2
                     let accepted := bhIsBobAcceptSMResp q' r
                     let im' := if !im.bobAccepted && accepted then
                         { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                       else im
                     let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                        instMeta := σ.instMeta.set i im' }
                     p (bhUnpackSmResp sq (bhPackSmResp q' r), (σ1, tracks.set i tr')) ∧
                       drvGood (σ1, tracks.set i tr')) ↔
                    ((let r := w.1.1; let gs' := w.1.2; let tr' := w.2
                      let accepted := bhIsBobAcceptSMResp q' r
                      let im' := if !im.bobAccepted && accepted then
                          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                        else im
                      let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                         instMeta := σ.instMeta.set i im' }
                      p (bhUnpackSmResp sq (bhPackSmResp q' r), (σ1, tracks.set i tr'))) ∧
                      w.2.1.cand = none) := fun w => and_congr_right fun _ => hGoodSetIff w.2
                rw [prEvent_congr _ _ _ hcongr, prEvent_congr _ _ _ hcongr]
                exact agreeM_oracleImplRSessionTracked_ghost_core C.F K sch (2 + 1) qep cfg q' gs tr₀ _
              rcases sq with (((_ | _) | ⟨Q, w⟩) | ⟨Q, w⟩) | _
              · exact hrunAgree _
              · exact hrunAgree _
              · cases Q
                · dsimp only; split <;> [rfl; exact hrunAgree _]
                · dsimp only; split
                  · cases bhDecodePreKeyMsgE w with
                    | none => rfl
                    | some mm => dsimp only; split <;> [exact hrunAgree _; rfl]
                  · cases bhDecodePreKeyMsgE w with
                    | none => exact hrunAgree _
                    | some mm => dsimp only; split <;> [exact hrunAgree _; rfl]
              · cases Q
                · dsimp only; split <;> [rfl; exact hrunAgree _]
                · dsimp only; split
                  · rfl
                  · cases bhDecodePreKeyMsgE w with
                    | none => exact hrunAgree _
                    | some mm => dsimp only; split <;> [exact hrunAgree _; rfl]
              · exact hrunAgree _

theorem bhE2EExpWithKiSessionTrackedFull_good_eq_ghost
    {ℓ : ℕ} (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (p : Bool → Prop) :
    Pr{let z ← bhE2EExpWithKiSessionTrackedFull secb S P ki C K qep decT encT B}[
        p z.1 ∧ ∀ st ∈ z.2, st.1.cand = none] =
      Pr{let z ← bhE2EExpWithKiGhostTrackFull secb S P ki C K qep decT encT B}[
        p z.1 ∧ ∀ st ∈ z.2, st.1.cand = none] := by
  unfold bhE2EExpWithKiSessionTrackedFull bhE2EExpWithKiGhostTrackFull
  let : MeasurableSpace Bool := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun b => ?_
  let finish : Bool → StateT (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) ProbComp Bool :=
    fun b' σH =>
      (if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
       else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)
  have hFinishAgree : ∀ b',
      AgreeM (drvInv (S := S) (ℓ := ℓ) (F := C.F)) (drvGood (S := S) (ℓ := ℓ) (F := C.F))
        (finish b') (finish b') := fun b' =>
    { inv₁ := fun σH hinv z hz => by
        change z ∈ support ((if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
          else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)) at hz
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hinv
      inv₂ := fun σH hinv z hz => by
        change z ∈ support ((if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
          else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)) at hz
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hinv
      pres₁ := fun σH _ hb z hz => by
        change z ∈ support ((if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
          else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)) at hz
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
      pres₂ := fun σH _ hb z hz => by
        change z ∈ support ((if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
          else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)) at hz
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
      agree := fun _ _ _ _ => rfl }
  have hAgree := agreeM_bind
    (agreeM_simulateQ _ _ (agreeM_bhE2EDrvImplWithSessionTracked P ki C K qep decT encT) B)
    hFinishAgree
  have hEq := hAgree.agree
    ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, []) rfl (fun _ h => nomatch h)
    (fun z => p z.1)
  have hRewrite : ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
      SampledSessionKey (KemFailSessionTrack C.F Bytes)),
      Pr{let z ← (do
          let (b', σH) ← (simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
            ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
          let out ← if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
            else pure (b' == b || bhE2EDrvWon σH.1 b)
          pure (out, σH.2))}[p z.1 ∧ ∀ st ∈ z.2, st.1.cand = none] =
      Pr{let z ← ((simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B >>= finish).run
          ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, []))}[p z.1 ∧ drvGood z.2] := fun T => by
    have hmap :
        (do
          let (b', σH) ← (simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
            ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
          let out ← if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
            else pure (b' == b || bhE2EDrvWon σH.1 b)
          pure (out, σH.2)) =
        (fun z : Bool × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) => (z.1, z.2.2)) <$>
          ((simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B >>= finish).run
            ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])) := by
      simp only [StateT.run_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
      congr 1; funext ⟨b', σH⟩
      dsimp only [finish]
      cases hfr : (!allTestedSessionsFresh P σH.1.st) <;>
        simp [StateT.run, hfr, map_eq_bind_pure_comp]
    rw [hmap, prEvent_map]
  rw [hRewrite, hRewrite]
  exact hEq.symm

/-! ## 5. Headline multi-session coupling theorems (`bhE2EExpWithKi` and `ComposedAdvantage`) -/

/-- **Multi-session honest-send-coins SPQR V1 coupling (`bhE2EExpWithKi` → `bhE2EExpWithKiSessionTracked`):**
replaces `2 * Pr[KemFailBad]` with the linear, advice-independent `2 * (qDR * δ_spqr)`. -/
theorem boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta
    {ℓ : ℕ} (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) {qDR : ℕ}
    (hDR : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) qDR)
    (hHC : TargetHonestSendCoins B) :
    𝒟[bhE2EExpWithKi secb S P ki C K ℓ qep decT encT B].boolBias ≤
      𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) secb S P ki C K qep decT encT
          B].boolBias +
        2 * ((qDR : ℝ≥0∞) * δ) := by
  have hdist :
      (𝒟[bhE2EExpWithKi secb S P ki C K ℓ qep decT encT B]).boolDist
          (𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) secb S P ki C K qep decT encT
            B]) ≤
        (qDR : ℝ≥0∞) * δ := by
    rw [Measure.boolDist_comm, ← fst_bhE2EExpWithKiSessionTrackedFull]
    refine (boolDist_fst_le_prEvent_of_good_le
      (bhE2EExpWithKiSessionTrackedFull secb S P ki C K qep decT encT B)
      (bhE2EExpWithKi secb S P ki C K ℓ qep decT encT B)
      (fun z => ∃ st ∈ z.2, st.1.cand.isSome = true) fun b => ?_).trans
      (prEvent_bhE2EExpWithKiSessionTrackedFull_cand_le secb S P ki C K hK hSpqr qep decT encT B
        hDR hHC)
    have hnot : ∀ z : Bool × List (KemFailSessionTrack C.F Bytes),
        (z.1 = b ∧ ¬ ∃ st ∈ z.2, st.1.cand.isSome = true) ↔
          (z.1 = b ∧ ∀ st ∈ z.2, st.1.cand = none) := fun z => by
      refine and_congr_right fun _ => ?_
      simp only [not_exists, not_and]
      refine forall₂_congr fun st _ => ?_
      cases st.1.cand <;> simp
    rw [prEvent_congr _ _ _ hnot,
      bhE2EExpWithKiSessionTrackedFull_good_eq_ghost secb S P ki C K qep decT encT B (fun x => x = b),
      ← fst_bhE2EExpWithKiGhostTrackFull secb S P ki C K qep decT encT B, prEvent_map]
    exact prEvent_mono _ _ _ fun _ hz => hz.1
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hdist

/-- **Model-level honest-send-coins SPQR V1 coupling (Lemma 3):** bounds
`ComposedAdvantage (modelIface ...) A` by the `kemFailCoreTracker`-halted model bias plus
`2 * (qDR * δ_spqr)`, eliminating `ModelKemFailProb`. -/
theorem composedAdvantage_le_sessionTracked_add_two_mul_qDR_mul_delta {Pt : Type}
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) {qDR : ℕ}
    (hDR : (modelAdvRun A).IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) qDR)
    (hHC : ModelHonestSendCoins A) :
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A ≤
      𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT
          (modelAdvRun A)].boolBias +
        2 * ((qDR : ℝ≥0∞) * δ) := by
  intro ki
  have hAdv : ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A =
      𝒟[bhE2EExpWithKi true S P ki C K ℓ qep decT encT (modelAdvRun A)].boolBias := by
    unfold ComposedAdvantage
    rw [composedExp_modelIface]
  rw [hAdv]
  exact boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta
    true S P ki C K hK hSpqr qep decT encT (modelAdvRun A) hDR
    (targetHonestSendCoins_modelAdvRun hHC)

end Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
