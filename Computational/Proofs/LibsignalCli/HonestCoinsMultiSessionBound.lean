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
import Computational.Proofs.E2E.BhPrefixCouplingV1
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

open scoped ENNReal
open Computational.Proofs.LibsignalCli.MainHaltedCoupling (
  deliverRM_eq_liftStateT_of_pure_receive injectRM_eq_liftStateT_of_pure_receive
  prEvent_bind_eq_of_inv_good
)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (
  SessionHaltTracker bhClassifyTarget bhClassifyTargetOnly bhE2EDrvImplWithSessionTracked
  bhE2EExpWithKiSessionTracked bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked
  bhE2EStepLocalSmSessionTracked_eq_filter bhFilterSmQuery deliverRSessionTracked
  oracleImplRSessionTracked smSchemeTrackState stateT_run_liftM
)
open Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound (
  TrackBOk boolBias_le_add_two_mul_of_boolDist_le boolDist_fst_le_prEvent_of_good_le expVal
  expVal_add_const expVal_bind expVal_congr expVal_const expVal_const_add expVal_mono
  expVal_mono_of_support expVal_pure expVal_sessExtra_nextTrack_le nextTrack prEvent_bind_eq_expVal
  prEvent_bind_pure sessExtra sessExtra_init sessExtra_of_cand_isSome
  sessExtra_stepKemFailDeliver_le trackBOk_init trackBOk_stepKemFailDeliver
  trackBOk_stepKemFailSend
)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (
  KemFailSessionTrack KemFailTrackState initKemFailSessionTrack stepKemFailDeliver_cand
  stepKemFailSend
)
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey ShaCompress)
open CryptoGames.SM (ConfigR GameState corrR deliverR injectR oracleImplR samIfNec spec)
open CryptoVerification.E2E (
  BHE2EDrvState BHE2ESmResp BHModelInst Bytes ComposedAdvantage Encaps1Total ModelDriverInstanceMeta
  ModelHonestSendCoins SampledSessionKey allTestedSessionsFresh bhE2EDrvImplWith bhE2EDrvInstClean
  bhE2EDrvWon bhE2EExpWithKi bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EStepLocalSm
  bhE2EStepLocalSm_eq_filter bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhPackSmResp bhTargetGameSpec
  bhUnpackSmResp composedChoosesCoins composedExp_modelIface composedSpec compositionLocalStart
  configRefuseEarlyBobCorr deliverRM injectRM modelAdvRun modelIface paramsIdsWithSpqr
  sessionSchemeFixedSpk smSpecChoosesCoins
)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open MeasureTheory (Measure lintegral_congr)
open OracleComp (isQueryBoundP_query_bind_iff)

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

private theorem multiExtra_set_split {F : ShaCompress} {C : Type} (K : MlKem)
    (tracks : List (KemFailSessionTrack F C)) {i : ℕ} (hi : i < tracks.length)
    (st' : KemFailSessionTrack F C) :
    multiExtra K (tracks.set i st') =
      ((tracks.take i).map (fun st => sessExtra K st.1)).sum +
      sessExtra K st'.1 +
      ((tracks.drop (i + 1)).map (fun st => sessExtra K st.1)).sum := by
  have hset : tracks.set i st' = tracks.take i ++ st' :: tracks.drop (i + 1) := by
    induction tracks generalizing i with
    | nil => simp at hi
    | cons a tl ih =>
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.length_cons] at hi
        simp [ih (i := j) (by omega)]
  unfold multiExtra
  rw [hset, List.map_append, List.map_cons, List.sum_append, List.sum_cons, add_assoc]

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
  congr 1
  funext b
  congr 1
  funext ⟨b', σH⟩
  cases !allTestedSessionsFresh P σH.1.st
  · simp
  · simp

private theorem multiPot_le_succ {F : ShaCompress} {C : Type} (K : MlKem) (δ : ℝ≥0∞)
    (tracks : List (KemFailSessionTrack F C)) (rem : ℕ) :
    multiPot K δ tracks rem ≤ multiPot K δ tracks (rem + 1) := by
  unfold multiPot
  push_cast
  ring_nf
  exact le_add_right le_rfl

private theorem liftM_state_pure {τ α : Type} (a : α) :
    (liftM (pure a : ProbComp α) : StateT τ ProbComp α) = pure a := by
  funext tr
  change ((pure a : ProbComp α) >>= fun x => pure (x, tr)) = pure (a, tr)
  rw [pure_bind]

private theorem liftM_state_bind {τ α β : Type} (c : ProbComp α) (f : α → ProbComp β) :
    (liftM (c >>= f) : StateT τ ProbComp β) = liftM c >>= fun a => liftM (f a) := by
  funext tr
  change ((c >>= f) >>= fun b => pure (b, tr)) =
    ((c >>= fun a => pure (a, tr)) >>= fun p => f p.1 >>= fun b => pure (b, p.2))
  simp only [bind_assoc, pure_bind]

private theorem stateT_run_lift_run {σ₁ σ₂ α : Type}
    (f : σ₂ → ProbComp (α × σ₂)) (s₁ : σ₁) (s₂ : σ₂) :
    ((StateT.lift f : StateT σ₁ (StateT σ₂ ProbComp) α).run s₁).run s₂ =
      (f s₂ >>= fun p => pure ((p.1, s₁), p.2)) := rfl

private theorem deliverRSessionTracked_run_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C)
    (Q : Party) (w : C) (gs : GameState St Msg C) (st : τ) :
    ((deliverRSessionTracked T sm cfg (Q, w)).run gs).run st =
      ((deliverR sm cfg (Q, w)).run gs >>= fun x => pure (x, T.onDeliver gs Q w x.1 st)) := by
  have hDelRun :
      ((deliverRM (smSchemeTrackState (τ := τ) sm) cfg (Q, w)).run gs).run st =
        ((deliverR sm cfg (Q, w)).run gs >>= fun x => pure (x, st)) :=
    congrArg (fun m => (m.run gs).run st)
      (deliverRM_eq_liftStateT_of_pure_receive liftM_state_pure liftM_state_bind sm
        (smSchemeTrackState sm) (fun _ _ _ => rfl) cfg (Q, w))
  unfold deliverRSessionTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hDelRun, bind_assoc,
    stateT_run_lift_run, StateT.run_pure]

private theorem injectRM_track_run_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (Q : Party) (w : C) (gs : GameState St Msg C) (st : τ) :
    ((injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg (Q, w)).run gs).run st =
      ((injectR sm Δ qep cfg (Q, w)).run gs >>= fun x => pure (x, st)) :=
  congrArg (fun m => (m.run gs).run st)
    (injectRM_eq_liftStateT_of_pure_receive liftM_state_pure liftM_state_bind sm
      (smSchemeTrackState sm) (fun _ _ _ => rfl) Δ qep cfg (Q, w))

private theorem smSpecChoosesCoins_of_bhFilterSmQuery {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {d : BHModelInst S ℓ} {im : ModelDriverInstanceMeta S}
    {sq q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain}
    (h : bhFilterSmQuery d im sq = some q')
    (hsq : smSpecChoosesCoins (St := GhostState Bytes) sq = false) :
    smSpecChoosesCoins (St := GhostState Bytes) q' = false := by
  unfold bhFilterSmQuery at h
  split at h
  · split_ifs at h
    cases Option.some.inj h
    rfl
  · split_ifs at h
    cases Option.some.inj h
    rfl
  · split_ifs at h
    · split at h
      · split_ifs at h
        cases Option.some.inj h
        rfl
      · cases h
    · split at h
      · split_ifs at h
        cases Option.some.inj h
        rfl
      · cases Option.some.inj h
        rfl
  · split_ifs at h
    split at h
    · split_ifs at h
      cases Option.some.inj h
      rfl
    · cases Option.some.inj h
      rfl
  · cases Option.some.inj h
    exact hsq

private theorem bhE2EStepLocalSm_cases {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (∃ σ' : BHE2EDrvState S ℓ, σ'.insts = σ.insts ∧
      bhE2EStepLocalSm C K qep decT encT σ i sq = pure ((none, none, none), σ') ∧
      ∀ {τ : Type}
        (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
          SampledSessionKey τ)
        (tracks : List τ),
        bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, tracks) i sq =
          pure ((none, none, none), (σ', tracks))) ∨
    (∃ (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
        (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
        (q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain),
      σ.insts[i]? = some d ∧ bhFilterSmQuery d im sq = some q' ∧
      let sch := sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let mkOut (r : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q')
          (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes) :=
        let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
            { im with
              bobAccepted := true
              ikACorrAtAccept := bhE2EInstIkACorr σ d }
          else im
        let σ1 :=
          { σ with
            insts := σ.insts.set i { d with gs := some gs' }
            instMeta := σ.instMeta.set i im' }
        (bhPackSmResp q' r, σ1)
      bhE2EStepLocalSm C K qep decT encT σ i sq =
        ((oracleImplR sch (2 + 1) qep cfg q').run gs >>= fun w => pure (mkOut w.1 w.2)) ∧
      ∀ {τ : Type}
        (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
          SampledSessionKey τ)
        (tracks : List τ),
        bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, tracks) i sq =
          ((((oracleImplRSessionTracked T sch (2 + 1) qep cfg q').run gs).run
              ((tracks[i]?).getD (T.init default))) >>= fun w =>
            let res := mkOut w.1.1 w.1.2
            pure (res.1, (res.2, tracks.set i w.2)))) := by
  by_cases hClean : !bhE2EDrvInstClean σ i
  · refine .inl ⟨σ, rfl, ?_, fun T tracks => ?_⟩
    · rw [bhE2EStepLocalSm_eq_filter]
      simp [hClean]
    · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
      simp [hClean]
  · cases hInst : σ.insts[i]? with
    | none =>
      refine .inl ⟨σ, rfl, ?_, fun T tracks => ?_⟩
      · rw [bhE2EStepLocalSm_eq_filter]
        simp [hClean, hInst]
      · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
        simp [hClean, hInst]
    | some d =>
      cases hMeta : σ.instMeta[i]? with
      | none =>
        refine .inl ⟨σ, rfl, ?_, fun T tracks => ?_⟩
        · rw [bhE2EStepLocalSm_eq_filter]
          simp [hClean, hInst, hMeta]
        · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
          simp [hClean, hInst, hMeta]
      | some im =>
        by_cases hCorr : !im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d
        · let imCorr : ModelDriverInstanceMeta S :=
            { im with
              bobAccepted := true
              ikACorrAtAccept := true }
          let σ' : BHE2EDrvState S ℓ := { σ with instMeta := σ.instMeta.set i imCorr }
          refine .inl ⟨σ', rfl, ?_, fun T tracks => ?_⟩
          · rw [bhE2EStepLocalSm_eq_filter]
            simp [hClean, hInst, hMeta, hCorr, σ', imCorr]
          · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
            simp [hClean, hInst, hMeta, hCorr, σ', imCorr]
        · cases hGs : d.gs with
          | none =>
            refine .inl ⟨σ, rfl, ?_, fun T tracks => ?_⟩
            · rw [bhE2EStepLocalSm_eq_filter]
              simp [hClean, hInst, hMeta, hCorr, hGs]
            · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
              simp [hClean, hInst, hMeta, hCorr, hGs]
          | some gs =>
            have hFiltEq : bhFilterSmQuery d im sq = CryptoVerification.E2E.bhFilterSmQuery d im sq := rfl
            cases hFilt : bhFilterSmQuery d im sq with
            | none =>
              refine .inl ⟨σ, rfl, ?_, fun T tracks => ?_⟩
              · rw [bhE2EStepLocalSm_eq_filter]
                simp [hClean, hInst, hMeta, hCorr, hGs, ← hFiltEq, hFilt]
              · rw [bhE2EStepLocalSmSessionTracked_eq_filter]
                simp [hClean, hInst, hMeta, hCorr, hGs, hFilt]
            | some q' =>
              refine .inr ⟨d, im, gs, q', rfl, hFilt, ?_, ?_⟩
              · rw [bhE2EStepLocalSm_eq_filter]
                simp [hClean, hInst, hMeta, hCorr, hGs, ← hFiltEq, hFilt]
              · intro τ T tracks
                rw [bhE2EStepLocalSmSessionTracked_eq_filter]
                simp [hClean, hInst, hMeta, hCorr, hGs, hFilt]

private theorem drvImpl_ki_support {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (kq : SignalPqxdh.KeyIndQuery S) (σH : BHE2EDrvState S ℓ × List τ)
    {z : SignalPqxdh.KeyIndResponse × (BHE2EDrvState S ℓ × List τ)}
    (hz : z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
      (.inr (.inl (.inl kq)))).run σH)) :
    z.2.1.insts = σH.1.insts ∧ z.2.2 = σH.2 := by
  dsimp only [bhE2EDrvImplWithSessionTracked] at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  · split at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
    · simp only [StateT.run_bind, stateT_run_liftM, StateT.run_set, StateT.run_pure, bind_assoc,
        pure_bind, support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨_, _⟩, _, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem drvImpl_startDR_support {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (sid : SignalPqxdh.SessionId S) (σH : BHE2EDrvState S ℓ × List τ)
    {z : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hz : z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
      (.inr (.inl (.inr (.startDR sid))))).run σH)) :
    (z.2.1.insts = σH.1.insts ∧ z.2.2 = σH.2) ∨
      (z.2.1.insts.length = σH.1.insts.length + 1 ∧ ∃ k, z.2.2 = σH.2 ++ [T.init k]) := by
  dsimp only [bhE2EDrvImplWithSessionTracked] at hz
  simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
    pure_bind, bind_assoc, support_bind, Set.mem_iUnion, exists_prop, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨⟨idx?, σH'⟩, hst, rfl⟩
  unfold bhE2ELocalStartSessionTracked at hst
  cases hG : bhE2EGuard σH.1 sid with
  | none =>
    simp only [hG, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
    rcases hst with ⟨_, rfl⟩
    exact .inl ⟨rfl, rfl⟩
  | some v =>
    rcases v with ⟨_, _, ⟨u, j⟩⟩
    simp only [hG, support_bind, Set.mem_iUnion, exists_prop] at hst
    rcases hst with ⟨⟨kr1, st1⟩, _, hst⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hst
      rcases hst with ⟨⟨kr2, st2⟩, _, ac, _, _, hσH'⟩
      dsimp only
      rw [hσH']
      dsimp only [bhE2EFinishStartSpk]
      cases hG2 : bhE2EGuard { σH.1 with st := st2 } sid with
      | none => exact .inl ⟨rfl, rfl⟩
      | some v2 =>
        rcases v2 with ⟨_, _, ⟨_, _⟩⟩
        cases kr2 with
        | spkSkResp spkSk =>
          dsimp only
          split_ifs
          · refine .inr ⟨?_, _, rfl⟩
            simp
          · exact .inl ⟨rfl, rfl⟩
        | _ => exact .inl ⟨rfl, rfl⟩
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
      rcases hst with ⟨_, hσH'⟩
      dsimp only
      rw [hσH']
      exact .inl ⟨rfl, rfl⟩

private def sendGuardTracked {St Msg RCoins C τ : Type}
    (T : SessionHaltTracker St Msg (BitVec 512) C SampledSessionKey τ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (P : Party) (r : Option (BitVec 512))
    (extraSkip : GameState St Msg C → Bool)
    (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool) :
    StateT (GameState St Msg C) (StateT τ ProbComp) (Option C) := do
  let s ← get
  if !(cfg.sendOK s P) then return none
  if s.win then return none
  let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
  match s.epMgmt Δ qep P bad with
  | none => return none
  | some s₁ =>
    if extraSkip s₁ then return none
    let msg := chooseMsg s s₁
    let out := sm.send (s₁.st P) msg coins
    let isBad ← StateT.lift (fun st =>
      let (b, trHalt, mkOk) := T.onSend s₁ P coins st
      pure (b, if b then trHalt else mkOk out.2))
    if isBad then return none
    else
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ isCh)
      return some out.2

private theorem sendGuardTracked_run_eq {St Msg RCoins C τ : Type}
    (T : SessionHaltTracker St Msg (BitVec 512) C SampledSessionKey τ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (P : Party) (r : Option (BitVec 512))
    (extraSkip : GameState St Msg C → Bool)
    (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
    (gs : GameState St Msg C) (st : τ) :
    ((sendGuardTracked T sm Δ qep cfg P r extraSkip chooseMsg isCh).run gs).run st =
      if !(cfg.sendOK gs P) || gs.win then pure ((none, gs), st)
      else samIfNec r >>= fun ⟨coins, bad⟩ =>
        match gs.epMgmt Δ qep P bad with
        | none => pure ((none, gs), st)
        | some s₁ =>
          if extraSkip s₁ then pure ((none, gs), st)
          else
            let msg := chooseMsg gs s₁
            let out := sm.send (s₁.st P) msg coins
            let (isBad, trHalt, mkOk) := T.onSend s₁ P coins st
            if isBad then pure ((none, gs), trHalt)
            else
              pure ((some out.2,
                s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ isCh),
                mkOk out.2) := by
  unfold sendGuardTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
    cases gs.win
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        stateT_run_liftM, bind_assoc, pure_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_
      cases gs.epMgmt Δ qep P bad with
      | none => rfl
      | some s₁ =>
        cases hsk : extraSkip s₁
        · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
          rw [StateT.run_bind, StateT.run_bind, stateT_run_lift_run]
          simp only [pure_bind]
          cases (T.onSend s₁ P coins st).1
          · rfl
          · rfl
        · simp only [hsk, ↓reduceIte, StateT.run_pure]
    · rfl

set_option linter.constructorNameAsVariable false in
private theorem step_sendGuard_supermartingale
    {St Msg RCoins C : Type} [DecidableEq C]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr)
    (extraSkip : GameState St Msg C → Bool)
    (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool) :
    let m := ((sendGuardTracked (kemFailCoreTracker F K) sm Δ qep cfg P none
      extraSkip chooseMsg isCh).run gs).run (tr, hw)
    (∀ z ∈ support m, TrackBOk z.2.1) ∧
    expVal m (fun z => sessExtra K z.2.1) ≤ sessExtra K tr + δ := by
  intro m
  dsimp only [m]
  rw [sendGuardTracked_run_eq]
  cases (!cfg.sendOK gs P || gs.win)
  · simp only [Bool.false_eq_true, ↓reduceIte, samIfNec, bind_assoc, pure_bind]
    cases gs.epMgmt Δ qep P false with
    | none =>
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
          Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact hB
      · rw [expVal_bind]
        simp_rw [expVal_pure]
        rw [expVal_const]
        exact le_add_right le_rfl
    | some s₁ =>
      cases hsk : extraSkip s₁
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        dsimp only [kemFailCoreTracker]
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          exact hz.elim fun coins h => by
            have hz' := h.2
            cases hcand : (stepKemFailSend F K tr P coins).cand.isSome with
            | true =>
              simp only [hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz'
              subst hz'
              exact hB
            | false =>
              simp only [hcand, Bool.false_eq_true, ↓reduceIte, support_pure,
                Set.mem_singleton_iff] at hz'
              subst hz'
              exact trackBOk_stepKemFailSend hB P coins
        · rw [expVal_bind]
          refine (expVal_congr _ fun coins => ?_).trans_le
            (expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P)
          by_cases hc : (stepKemFailSend F K tr P coins).cand.isSome = true
          · simp [hc, expVal_pure, nextTrack]
          · simp [hc, expVal_pure, nextTrack]
      · simp only [hsk, ↓reduceIte]
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
            Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact hB
        · rw [expVal_bind]
          simp_rw [expVal_pure]
          rw [expVal_const]
          exact le_add_right le_rfl
  · refine ⟨fun z hz => ?_, ?_⟩
    · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hB
    · simp only [↓reduceIte, expVal_pure]
      exact le_add_right le_rfl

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
  have hLiftNoop : ∀ {α : Type} (c : ProbComp α),
      (∀ z ∈ support (c >>= fun x => pure (x, (tr, hw))), TrackBOk z.2.1) ∧
      expVal (c >>= fun x => pure (x, (tr, hw))) (fun z => sessExtra K z.2.1) ≤
        sessExtra K tr + δ := fun c => by
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact hB
    · rw [expVal_bind]
      simp_rw [expVal_pure]
      rw [expVal_const]
      exact le_add_right le_rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · cases r with
    | some _ => simp [smSpecChoosesCoins] at hq
    | none =>
      have hStep := step_sendGuard_supermartingale (δ := δ) hK hSpqr sm Δ qep cfg P gs tr hw hB
        (fun _ => false) (fun _ _ => msg) false
      simp only [sendGuardTracked, Bool.false_eq_true, ↓reduceIte] at hStep
      exact hStep
  · cases r with
    | some _ => simp [smSpecChoosesCoins] at hq
    | none =>
      exact step_sendGuard_supermartingale (δ := δ) hK hSpqr sm Δ qep cfg P gs tr hw hB
        (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true
  · have hRun := deliverRSessionTracked_run_eq (kemFailCoreTracker F K) sm cfg Q w gs (tr, hw)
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
    change (∀ z ∈ support (((deliverRSessionTracked (kemFailCoreTracker F K) sm cfg (Q, w)).run gs).run (tr, hw)),
        TrackBOk z.2.1) ∧
      expVal (((deliverRSessionTracked (kemFailCoreTracker F K) sm cfg (Q, w)).run gs).run (tr, hw))
        (fun z => sessExtra K z.2.1) ≤ sessExtra K tr + δ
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
  · change (∀ z ∈ support (((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run (tr, hw)),
        TrackBOk z.2.1) ∧
      expVal (((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run (tr, hw))
        (fun z => sessExtra K z.2.1) ≤ sessExtra K tr + δ
    rw [injectRM_track_run_eq sm Δ qep cfg Q w gs (tr, hw)]
    exact hLiftNoop _
  · exact hLiftNoop ((corrR cfg P).run gs)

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
  dsimp only [m]
  rcases bhE2EStepLocalSm_cases C K qep decT encT σ i sq with
    ⟨σ', _, _, hT⟩ | ⟨d, im, gs, q', _, hf, _, hT⟩
  · rw [hT]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hB
    · rw [expVal_pure]
      exact multiPot_le_succ K δ tracks rem
  · rw [hT]
    let sch := sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let tr₀ := (tracks[i]?).getD
      ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).init default)
    have htr₀_B : TrackBOk tr₀.1 := by
      dsimp only [tr₀]
      cases hti : tracks[i]? with
      | none => exact trackBOk_init C.F (default : SampledSessionKey).2.2
      | some st => exact hB st (List.mem_of_getElem? hti)
    obtain ⟨hStepB, hStepInt⟩ := step_oracleImplRSessionTracked_supermartingale
      (δ := δ) hK hSpqr sch (2 + 1) qep cfg q'
      (smSpecChoosesCoins_of_bhFilterSmQuery hf hsq) gs tr₀ htr₀_B
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩
      intro st hmem
      rcases List.mem_or_eq_of_mem_set hmem with h1 | rfl
      · exact hB st h1
      · exact hStepB w hw
    · rw [expVal_bind]
      simp_rw [expVal_pure]
      by_cases hi : i < tracks.length
      · have htr₀_eq : tr₀ = tracks[i] := by simp [tr₀, List.getElem?_eq_getElem hi]
        let pre : ℝ≥0∞ := ((tracks.take i).map (fun st => sessExtra K st.1)).sum
        let post : ℝ≥0∞ := ((tracks.drop (i + 1)).map (fun st => sessExtra K st.1)).sum
        have hsplit : ∀ w : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q' ×
            GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes,
            multiPot K δ (tracks.set i w.2) rem =
              pre + (sessExtra K w.2.1 + (post + (rem : ℝ≥0∞) * δ)) := fun w => by
          unfold multiPot
          rw [multiExtra_set_split K tracks hi w.2]
          dsimp only [pre, post]
          ac_rfl
        rw [expVal_congr _ hsplit, expVal_const_add, expVal_add_const]
        have hle :
            pre + (expVal (((oracleImplRSessionTracked (kemFailCoreTracker C.F K) sch
                (2 + 1) qep cfg q').run gs).run tr₀) (fun w => sessExtra K w.2.1) +
              (post + (rem : ℝ≥0∞) * δ)) ≤
            pre + ((sessExtra K tr₀.1 + δ) + (post + (rem : ℝ≥0∞) * δ)) :=
          add_le_add le_rfl (add_le_add hStepInt le_rfl)
        refine hle.trans (le_of_eq ?_)
        unfold multiPot
        have hSplit0 := multiExtra_set_split K tracks hi tracks[i]
        rw [List.set_getElem_self] at hSplit0
        rw [hSplit0, htr₀_eq]
        dsimp only [pre, post]
        push_cast
        ring
      · have hset : ∀ tr', tracks.set i tr' = tracks := fun _ =>
          List.set_eq_of_length_le (Nat.le_of_not_lt hi)
        simp_rw [hset]
        rw [expVal_const]
        exact multiPot_le_succ K δ tracks rem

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
    unfold multiPot
    exact le_add_right le_rfl
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hDR hHC
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have ht_no : bhTargetChoosesCoins t = false := by
      rcases hHC.1 with hnot | hpos
      · exact Bool.eq_false_iff.mpr hnot
      · exact absurd hpos (by omega)
    have hHC_cont : ∀ u, (cont u).IsQueryBoundP (fun x => bhTargetChoosesCoins x = true) 0 :=
      fun u => by simpa [ht_no] using hHC.2 u
    have hNonDR :
        bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
          (fun _ => false) (fun _ => false) (fun _ => true) t = false →
        (∀ x ∈ support ((impl t).run σH),
          MultiTrackBOk x.2.2 ∧ multiExtra K x.2.2 = multiExtra K σH.2) →
        expVal ((impl t).run σH >>= fun x => (simulateQ impl (cont x.1)).run x.2)
          (fun z => multiExtra K z.2.2) ≤ multiPot K δ σH.2 qDR := by
      intro hf hInv
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          qDR := fun u => by simpa [hf] using hDR.2 u
      rw [expVal_bind]
      calc expVal ((impl t).run σH) _
          ≤ expVal ((impl t).run σH) (fun _ => multiPot K δ σH.2 qDR) :=
            expVal_mono_of_support _ fun x hx => by
              obtain ⟨hBx, hEx⟩ := hInv x hx
              have hPotEq : multiPot K δ x.2.2 qDR = multiPot K δ σH.2 qDR := by
                unfold multiPot
                rw [hEx]
              rw [← hPotEq]
              exact ih x.1 (hDR_cont x.1) (hHC_cont x.1) x.2 hBx
        _ = multiPot K δ σH.2 qDR := expVal_const _ _
    rcases t with n | ((kq | cq) | ⟨i, sq⟩)
    · -- unifSpec
      exact hNonDR rfl fun x hx => by
        change x ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
          fun v => pure (v, σH)) at hx
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
          Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, rfl⟩
        exact ⟨hB, rfl⟩
    · -- keyInd
      exact hNonDR rfl fun x hx => by
        have hEq := (drvImpl_ki_support (kemFailCoreTracker C.F K) P ki C K qep decT encT kq σH hx).2
        rw [hEq]
        exact ⟨hB, rfl⟩
    · -- startDR
      cases cq with
      | startDR sid =>
        exact hNonDR rfl fun x hx => by
          rcases drvImpl_startDR_support (kemFailCoreTracker C.F K) P ki C K qep decT encT sid σH hx with
            ⟨_, hEq⟩ | ⟨_, k, hEq⟩
          · rw [hEq]
            exact ⟨hB, rfl⟩
          · rw [hEq]
            refine ⟨fun st hmem => ?_, ?_⟩
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact hB st h1
              · simp only [List.mem_singleton] at h2
                subst h2
                exact trackBOk_init C.F _
            · simp [multiExtra, kemFailCoreTracker, initKemFailSessionTrack, sessExtra_init]
    · -- sm (i, sq)
      have hq_pos : 0 < qDR :=
        hDR.1.resolve_left (by simp [bhClassifyTarget, bhClassifyTargetOnly])
      obtain ⟨rem, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos)
      have hDR_cont : ∀ u, (cont u).IsQueryBoundP
          (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
          rem := fun u => by
        have h := hDR.2 u
        have ht : bhClassifyTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
            (fun _ => false) (fun _ => false) (fun _ => true) (.inr (.inr ⟨i, sq⟩)) = true := rfl
        rw [ht] at h
        simpa using h
      have hStep := step_bhE2EStepLocalSmSessionTracked_supermartingale (δ := δ) hK hSpqr
        qep decT encT σH hB i sq ht_no rem
      have hImplRun :
          (impl (.inr (.inr ⟨i, sq⟩))).run σH =
            (bhE2EStepLocalSmSessionTracked (kemFailCoreTracker C.F K) C K qep decT encT σH i sq >>=
              fun z => pure (bhUnpackSmResp sq z.1, z.2)) := by
        dsimp only [impl, bhE2EDrvImplWithSessionTracked]
        simp [StateT.run_bind, StateT.run_get, StateT.run_set]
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
        let post (x : Bool × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) :
            ProbComp (Bool × List (KemFailSessionTrack C.F Bytes)) := do
          let out ← if !allTestedSessionsFresh P x.2.1.st then $ᵗ Bool
            else pure (x.1 == b || bhE2EDrvWon x.2.1 b)
          pure (out, x.2.2)
        have hinner : ∀ x,
            Pr{let z ← post x}[∃ st ∈ z.2, st.1.cand.isSome = true] ≤
              multiExtra K x.2.2 := fun x => by
          by_cases hex : ∃ st ∈ x.2.2, st.1.cand.isSome = true
          · rcases hex with ⟨st, hmem, hcand⟩
            refine (prEvent_le_one _).trans ?_
            rw [← sessExtra_of_cand_isSome K hcand]
            exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
          · have hz : Pr{let z ← post x}[∃ st ∈ z.2, st.1.cand.isSome = true] = 0 := by
              refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
              dsimp only [post] at hz
              cases hfr : (!allTestedSessionsFresh P x.2.1.st)
              · simp only [hfr, Bool.false_eq_true, ↓reduceIte, pure_bind, support_pure,
                  Set.mem_singleton_iff] at hz
                subst hz
                exact hex
              · simp only [hfr, ↓reduceIte, support_bind, Set.mem_iUnion, exists_prop, support_pure,
                  Set.mem_singleton_iff] at hz
                rcases hz with ⟨_, _, rfl⟩
                exact hex
            rw [hz]
            exact bot_le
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
  have hSend : ∀ (P : Party) (r : Option (BitVec 512)) (extraSkip : GameState St Msg C → Bool)
      (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool),
      Prod.fst <$> ((sendGuardTracked (kemFailGhostTracker F K) sm Δ qep cfg P r
          extraSkip chooseMsg isCh).run gs).run tr =
        (do
          let s ← get
          if !(cfg.sendOK s P) then return none
          let s ← get
          if s.win then return none
          let (coins, bad) ← liftM (samIfNec r : ProbComp (BitVec 512 × Bool))
          match s.epMgmt Δ qep P bad with
          | none => return none
          | some s₁ =>
            if extraSkip s₁ then return none
            let msg := chooseMsg s s₁
            let out := sm.send (s₁.st P) msg coins
            set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ isCh)
            return some out.2 :
          StateT (GameState St Msg C) ProbComp (Option C)).run gs := fun P r extraSkip chooseMsg isCh => by
    rw [sendGuardTracked_run_eq]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, StateT.run_pure, map_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases gs.win
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_run_liftM,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        refine bind_congr fun ⟨coins, bad⟩ => ?_
        cases gs.epMgmt Δ qep P bad with
        | none => simp
        | some s₁ =>
          cases hsk : extraSkip s₁
          · simp [hsk, kemFailGhostTracker]
          · simp [hsk]
      · simp only [↓reduceIte, StateT.run_pure, map_pure]
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · have hStep := hSend P r (fun _ => false) (fun _ _ => msg) false
    simp only [sendGuardTracked, Bool.false_eq_true, ↓reduceIte] at hStep
    exact hStep
  · exact hSend P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true
  · change Prod.fst <$> ((deliverRSessionTracked (kemFailGhostTracker F K) sm cfg
        (Q, w)).run gs).run tr = (deliverR sm cfg (Q, w)).run gs
    rw [deliverRSessionTracked_run_eq]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact bind_pure _
  · change Prod.fst <$> ((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run tr =
      (injectR sm Δ qep cfg (Q, w)).run gs
    rw [injectRM_track_run_eq]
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
  rcases bhE2EStepLocalSm_cases C K qep decT encT σ i sq with
    ⟨σ', _, hU, hT⟩ | ⟨d, im, gs, q', _, _, hU, hT⟩
  · rw [hT, hU]
    simp
  · rw [hT, hU, ← fst_oracleImplRSessionTracked_ghost C.F K _ (2 + 1) qep _ q' gs]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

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
          · simp only [StateT.run_bind, stateT_run_liftM, StateT.run_set, StateT.run_pure,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      · cases cq with
        | startDR sid =>
          dsimp only [bhE2EDrvImplWithSessionTracked, bhE2EDrvImplWith]
          simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
            StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          unfold bhE2ELocalStartSessionTracked compositionLocalStart
          dsimp only
          cases bhE2EGuard σ sid with
          | none => simp
          | some v =>
            rcases v with ⟨_, _, ⟨u, j⟩⟩
            simp only [bind_assoc]
            congr 1
            funext ⟨kr1, st1⟩
            cases kr1 with
            | drKeyResp dk => simp
            | _ => simp
      · dsimp only [bhE2EDrvImplWithSessionTracked, bhE2EDrvImplWith]
        simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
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
          congr 1
          funext ⟨u, σ', tracks'⟩
          exact ih u σ' tracks'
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
  congr 1
  funext b
  rw [← fst_simulateQ_ghost_eq_bhE2EDrvImplWith P ki C K qep decT encT B
    { b := b, st := SignalPqxdh.KeyIndState.empty S secb } []]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1
  funext ⟨b', σH⟩
  cases !allTestedSessionsFresh P σH.1.st
  · simp
  · simp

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

private theorem agreeM_refl {σ α : Type} {inv good : σ → Prop} {m : StateT σ ProbComp α}
    (hinv : ∀ s, inv s → ∀ z ∈ support (m.run s), inv z.2)
    (hpres : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m.run s), ¬ good z.2) :
    AgreeM inv good m m :=
  ⟨hinv, hinv, hpres, hpres, fun _ _ _ _ => rfl⟩

private theorem agreeM_bind {σ α β : Type} {inv good : σ → Prop}
    {m₁ m₂ : StateT σ ProbComp α} {k₁ k₂ : α → StateT σ ProbComp β}
    (hm : AgreeM inv good m₁ m₂) (hk : ∀ a, AgreeM inv good (k₁ a) (k₂ a)) :
    AgreeM inv good (m₁ >>= k₁) (m₂ >>= k₂) where
  inv₁ s hs z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1).inv₁ x.2 (hm.inv₁ s hs x hx) z hz
  inv₂ s hs z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩
    exact (hk x.1).inv₂ x.2 (hm.inv₂ s hs x hx) z hz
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
    exact prEvent_bind_eq_of_inv_good
      (inv := fun x : α × σ => inv x.2)
      (good := fun x : α × σ => good x.2)
      (good' := fun z : β × σ => good z.2)
      (hm.inv₁ s hs) (hm.inv₂ s hs)
      (fun x hx hgx => (hk x.1).pres₁ x.2 hx hgx)
      (fun x hx hgx => (hk x.1).pres₂ x.2 hx hgx)
      (hm.agree s hs hg)
      (fun x hx hgx => (hk x.1).agree x.2 hx hgx p)

private theorem agreeM_simulateQ {ι σ : Type} {ospec : OracleSpec ι} {inv good : σ → Prop}
    (impl₁ impl₂ : QueryImpl ospec (StateT σ ProbComp))
    (himpl : ∀ q, AgreeM inv good (impl₁ q) (impl₂ q)) {α : Type} (oa : OracleComp ospec α) :
    AgreeM inv good (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    exact agreeM_refl
      (fun _ hs _ hz => by
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hs)
      (fun _ _ hb _ hz => by
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb)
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
  have hSend : ∀ (P : Party) (r : Option (BitVec 512)) (extraSkip : GameState St Msg C → Bool)
      (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
      {z : (Option C × GameState St Msg C) × KemFailSessionTrack F C},
      z ∈ support (((sendGuardTracked T sm Δ qep cfg P r
          extraSkip chooseMsg isCh).run gs).run st) → z.2.1.cand ≠ none := by
    intro P r extraSkip chooseMsg isCh z hz
    rw [sendGuardTracked_run_eq] at hz
    cases hok : (!cfg.sendOK gs P || gs.win)
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, support_bind, Set.mem_iUnion,
        exists_prop] at hz
      rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
      cases hep : gs.epMgmt Δ qep P bad with
      | none =>
        simp only [hep, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hbad
      | some s₁ =>
        simp only [hep] at hz
        cases hsk : extraSkip s₁
        · obtain ⟨h1, h2⟩ := hT_send s₁ P coins st hbad
          cases hb : (T.onSend s₁ P coins st).1
          · simp only [hsk, hb, Bool.false_eq_true, ↓reduceIte, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact h2 _
          · simp only [hsk, hb, Bool.false_eq_true, ↓reduceIte, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact h1
        · simp only [hsk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hbad
    · simp only [hok, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hbad
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · intro z hz
    have hStep := @hSend P r (fun _ => false) (fun _ _ => msg) false z
    simp only [sendGuardTracked, Bool.false_eq_true, ↓reduceIte] at hStep
    exact hStep hz
  · intro z hz
    exact @hSend P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true z hz
  · intro z hz
    change z ∈ support (((deliverRSessionTracked T sm cfg (Q, w)).run gs).run st) at hz
    rw [deliverRSessionTracked_run_eq] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨res, gs'⟩, _, rfl⟩
    exact hT_del gs Q w res st hbad
  · intro z hz
    change z ∈ support (((injectRM (smSchemeTrackState sm) Δ qep cfg (Q, w)).run gs).run st) at hz
    rw [injectRM_track_run_eq] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact hbad
  · intro z hz
    have hrun : (((oracleImplRSessionTracked T sm Δ qep cfg (.inr P)).run gs).run st) =
        ((corrR cfg P).run gs >>= fun x => pure (x, st)) := rfl
    rw [hrun] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact hbad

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
  have hSend : ∀ (P : Party) (r : Option (BitVec 512)) (extraSkip : GameState St Msg C → Bool)
      (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
      (p' : (Option C × GameState St Msg C) × KemFailSessionTrack F C → Prop),
      Pr{let z ← ((sendGuardTracked (kemFailGhostTracker F K) sm Δ qep cfg P r
          extraSkip chooseMsg isCh).run gs).run st}[p' z ∧ z.2.1.cand = none] =
      Pr{let z ← ((sendGuardTracked (kemFailCoreTracker F K) sm Δ qep cfg P r
          extraSkip chooseMsg isCh).run gs).run st}[p' z ∧ z.2.1.cand = none] :=
      fun P r extraSkip chooseMsg isCh p' => by
    rw [sendGuardTracked_run_eq, sendGuardTracked_run_eq]
    cases (!cfg.sendOK gs P || gs.win)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let _ : MeasurableSpace (BitVec 512 × Bool) := ⊤
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      refine lintegral_congr fun ⟨coins, bad⟩ => ?_
      cases gs.epMgmt Δ qep P bad with
      | none => rfl
      | some s₁ =>
        cases hsk : extraSkip s₁
        · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
          dsimp only [kemFailGhostTracker, kemFailCoreTracker]
          by_cases hc : (stepKemFailSend F K st.1 P coins).cand.isSome = true
          · simp [hc, Option.isSome_iff_ne_none.mp hc]
          · simp [hc]
        · simp only [hsk, ↓reduceIte]
    · rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · have hStep := hSend P r (fun _ => false) (fun _ _ => msg) false p
    simp only [sendGuardTracked, Bool.false_eq_true, ↓reduceIte] at hStep
    exact hStep
  · exact hSend P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true p
  · dsimp only [oracleImplRSessionTracked, QueryImpl.add_apply, deliverRSessionTracked,
      kemFailGhostTracker]
  · dsimp only [oracleImplRSessionTracked, QueryImpl.add_apply]
  · dsimp only [oracleImplRSessionTracked, QueryImpl.add_apply]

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
  have hSendCand : ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
        SampledSessionKey (KemFailSessionTrack C.F Bytes)),
      (T = kemFailGhostTracker C.F K ∨ T = kemFailCoreTracker C.F K) →
      ∀ s₁ Q coins (st : KemFailSessionTrack C.F Bytes), st.1.cand ≠ none →
        (T.onSend s₁ Q coins st).2.1.1.cand ≠ none ∧
        ∀ ct, ((T.onSend s₁ Q coins st).2.2 ct).1.cand ≠ none := by
    rintro T (rfl | rfl) _ Q coins _ hb
    · exact ⟨stepKemFailSend_cand_ne_none K hb Q coins,
        fun _ => stepKemFailSend_cand_ne_none K hb Q coins⟩
    · exact ⟨stepKemFailSend_cand_ne_none K hb Q coins,
        fun _ => stepKemFailSend_cand_ne_none K hb Q coins⟩
  have hDel : ∀ s₀ Q w res (st : KemFailSessionTrack C.F Bytes), st.1.cand ≠ none →
      ((kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K).onDeliver s₀ Q w res st).1.cand ≠ none := by
    intro _ Q w res ⟨tr, hw⟩ hb
    dsimp only [kemFailCoreTracker]
    split
    · simpa [stepKemFailDeliver_cand] using hb
    · exact hb
  rcases q with n | ((kq | cq) | ⟨i, sq⟩)
  · -- unifSpec
    have hUnif : ∀ σH z, z ∈ support ((bhE2EDrvImplWithSessionTracked (ℓ := ℓ)
        (kemFailGhostTracker C.F K) P ki C K qep decT encT (.inl n)).run σH) →
        z.2 = σH := fun σH z hz => by
      change z ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun v => pure (v, σH)) at hz
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩
      rfl
    exact agreeM_refl
      (fun σH hinv z hz => hUnif σH z hz ▸ hinv)
      (fun σH _ hb z hz => hUnif σH z hz ▸ hb)
  · -- keyInd (identical on both, preserves insts and tracks)
    exact agreeM_refl
      (fun σH hinv z hz => by
        obtain ⟨h1, h2⟩ := drvImpl_ki_support _ P ki C K qep decT encT kq σH hz
        unfold drvInv at hinv ⊢
        rw [h1, h2]
        exact hinv)
      (fun σH _ hb z hz => by
        have h2 := (drvImpl_ki_support _ P ki C K qep decT encT kq σH hz).2
        unfold drvGood at hb ⊢
        rw [h2]
        exact hb)
  · -- startDR (identical on both, preserves drvInv and ¬ drvGood)
    cases cq with
    | startDR sid =>
      exact agreeM_refl
        (fun σH hinv z hz => by
          rcases drvImpl_startDR_support _ P ki C K qep decT encT sid σH hz with
            ⟨h1, h2⟩ | ⟨h1, k, h2⟩
          · unfold drvInv at hinv ⊢
            rw [h1, h2]
            exact hinv
          · unfold drvInv at hinv ⊢
            rw [h1, h2]
            simp [hinv])
        (fun σH _ hb z hz => by
          rcases drvImpl_startDR_support _ P ki C K qep decT encT sid σH hz with
            ⟨_, h2⟩ | ⟨_, k, h2⟩
          · unfold drvGood at hb ⊢
            rw [h2]
            exact hb
          · intro hgood
            apply hb
            intro st hmem
            exact hgood st (h2 ▸ List.mem_append_left _ hmem))
  · -- sm (i, sq)
    have hImpl : ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
          SampledSessionKey (KemFailSessionTrack C.F Bytes)) σH,
        (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run σH =
          (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq >>=
            fun z => pure (bhUnpackSmResp sq z.1, z.2)) := fun T σH => by
      dsimp only [bhE2EDrvImplWithSessionTracked]
      simp [StateT.run_bind, StateT.run_get, StateT.run_set]
    have hStepInvPres :
        ∀ (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey
            (KemFailSessionTrack C.F Bytes)),
          (T = kemFailGhostTracker C.F K ∨ T = kemFailCoreTracker C.F K) →
          ∀ σH, drvInv σH →
          (∀ z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
              (.inr (.inr ⟨i, sq⟩))).run σH), drvInv z.2) ∧
          (¬ drvGood σH → ∀ z ∈ support ((bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT
              (.inr (.inr ⟨i, sq⟩))).run σH), ¬ drvGood z.2) := by
      intro T hT ⟨σ, tracks⟩ hinv
      rw [hImpl]
      rcases bhE2EStepLocalSm_cases C K qep decT encT σ i sq with
        ⟨σ', hInsts, _, hTr⟩ | ⟨d, im, gs, q', hInst, _, _, hTr⟩
      · rw [hTr]
        refine ⟨fun z hz => ?_, fun hb z hz => ?_⟩
        · simp at hz
          rcases hz with ⟨_, rfl⟩
          unfold drvInv at hinv ⊢
          rw [hInsts]
          exact hinv
        · simp at hz
          rcases hz with ⟨_, rfl⟩
          exact hb
      · rw [hTr]
        have hi_lt : i < tracks.length := by
          have := (List.getElem?_eq_some_iff.mp hInst).1
          unfold drvInv at hinv
          dsimp only at hinv
          omega
        have hTd : ∀ s₀ Q w res st, st.1.cand ≠ none →
            (T.onDeliver s₀ Q w res st).1.cand ≠ none := by
          rcases hT with rfl | rfl
          · exact hDel
          · exact hDel
        refine ⟨fun z hz => ?_, fun hb z hz => ?_⟩
        · simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
            support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          unfold drvInv at hinv ⊢
          simp [hinv]
        · simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
            support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          intro hgood
          apply hb
          intro st hmem
          rcases List.getElem_of_mem hmem with ⟨j, hj, rfl⟩
          by_cases hji : j = i
          · subst hji
            have htr₀_eq : (tracks[j]?).getD (T.init default) = tracks[j] := by
              simp [List.getElem?_eq_getElem hi_lt]
            by_contra hne
            have hne0 : ((tracks[j]?).getD (T.init default)).1.cand ≠ none := by
              rw [htr₀_eq]
              exact hne
            have hw_bad := oracleImplRSessionTracked_cand_sticky C.F K T (hSendCand T hT)
              hTd _ (2 + 1) qep _ q' gs _ hne0 w hw
            have hmem_set : w.2 ∈ tracks.set j w.2 := by
              have hlt : j < (tracks.set j w.2).length := by simp [hi_lt]
              exact List.mem_of_getElem (List.getElem_set_self (a := w.2) hlt)
            exact hw_bad (hgood w.2 hmem_set)
          · have hlt : j < (tracks.set i w.2).length := by simp [hj]
            have hmem_set : tracks[j] ∈ tracks.set i w.2 :=
              List.mem_of_getElem (List.getElem_set_ne (a := w.2) (Ne.symm hji) hlt)
            exact hgood tracks[j] hmem_set
    refine
      { inv₁ := fun σH hinv => (hStepInvPres _ (.inl rfl) σH hinv).1
        inv₂ := fun σH hinv => (hStepInvPres _ (.inr rfl) σH hinv).1
        pres₁ := fun σH hinv => (hStepInvPres _ (.inl rfl) σH hinv).2
        pres₂ := fun σH hinv => (hStepInvPres _ (.inr rfl) σH hinv).2
        agree := fun ⟨σ, tracks⟩ hinv hgood p => ?_ }
    rw [hImpl, hImpl]
    rcases bhE2EStepLocalSm_cases C K qep decT encT σ i sq with
      ⟨σ', _, _, hTr⟩ | ⟨d, im, gs, q', hInst, _, _, hTr⟩
    · rw [hTr, hTr]
    · rw [hTr, hTr]
      have hi_lt : i < tracks.length := by
        have := (List.getElem?_eq_some_iff.mp hInst).1
        unfold drvInv at hinv
        dsimp only at hinv
        omega
      have hGoodSetIff : ∀ tr' : KemFailSessionTrack C.F Bytes,
          (∀ st ∈ tracks.set i tr', st.1.cand = none) ↔ tr'.1.cand = none := fun tr' => by
        constructor
        · intro h
          have hlt : i < (tracks.set i tr').length := by simp [hi_lt]
          exact h tr' (List.mem_of_getElem (List.getElem_set_self (a := tr') hlt))
        · intro htr' st hmem
          rcases List.mem_or_eq_of_mem_set hmem with h0 | rfl
          · exact hgood st h0
          · exact htr'
      simp only [bind_assoc, pure_bind, prEvent_bind_pure]
      let mkOut (w : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q' ×
          GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes) :=
        let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' w.1.1 then
            { im with
              bobAccepted := true
              ikACorrAtAccept := bhE2EInstIkACorr σ d }
          else im
        let σ1 :=
          { σ with
            insts := σ.insts.set i { d with gs := some w.1.2 }
            instMeta := σ.instMeta.set i im' }
        (bhUnpackSmResp sq (bhPackSmResp q' w.1.1), (σ1, tracks.set i w.2))
      have hcongr : ∀ w,
          (p (mkOut w) ∧ drvGood (mkOut w).2) ↔ (p (mkOut w) ∧ w.2.1.cand = none) :=
        fun w => and_congr_right fun _ => hGoodSetIff w.2
      rw [prEvent_congr _ _ _ hcongr, prEvent_congr _ _ _ hcongr]
      exact agreeM_oracleImplRSessionTracked_ghost_core C.F K _ (2 + 1) qep _ q' gs _ _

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
  let _ : MeasurableSpace Bool := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun b => ?_
  let finish : Bool → StateT (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) ProbComp Bool :=
    fun b' σH =>
      (if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
       else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)
  have hFinishAgree : ∀ b',
      AgreeM (drvInv (S := S) (ℓ := ℓ) (F := C.F)) (drvGood (S := S) (ℓ := ℓ) (F := C.F))
        (finish b') (finish b') := fun b' => by
    have hSupp : ∀ σH z, z ∈ support ((finish b').run σH) → z.2 = σH := fun σH z hz => by
      change z ∈ support ((if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
        else pure (b' == b || bhE2EDrvWon σH.1 b)) >>= fun out => pure (out, σH)) at hz
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩
      rfl
    exact agreeM_refl
      (fun σH hinv z hz => hSupp σH z hz ▸ hinv)
      (fun σH _ hb z hz => hSupp σH z hz ▸ hb)
  have hAgree := agreeM_bind
    (agreeM_simulateQ _ _ (agreeM_bhE2EDrvImplWithSessionTracked P ki C K qep decT encT) B)
    hFinishAgree
  let s₀ : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes) :=
    ({ b := b
       st := SignalPqxdh.KeyIndState.empty S secb }, [])
  have hEq := hAgree.agree s₀ rfl (fun _ h => nomatch h) (fun z => p z.1)
  let body (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
      SampledSessionKey (KemFailSessionTrack C.F Bytes)) :
      ProbComp (Bool × List (KemFailSessionTrack C.F Bytes)) := do
    let (b', σH) ← (simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B).run s₀
    let out ← if !allTestedSessionsFresh P σH.1.st then $ᵗ Bool
      else pure (b' == b || bhE2EDrvWon σH.1 b)
    pure (out, σH.2)
  have hRewrite : ∀ T,
      Pr{let z ← body T}[p z.1 ∧ ∀ st ∈ z.2, st.1.cand = none] =
      Pr{let z ← ((simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B >>=
          finish).run s₀)}[p z.1 ∧ drvGood z.2] := fun T => by
    have hmap :
        body T =
        (fun z : Bool × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) => (z.1, z.2.2)) <$>
          ((simulateQ (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT) B >>= finish).run
            s₀) := by
      dsimp only [body]
      simp only [StateT.run_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
      congr 1
      funext ⟨b', σH⟩
      dsimp only [finish]
      cases hfr : (!allTestedSessionsFresh P σH.1.st)
      · simp [StateT.run, hfr, map_eq_bind_pure_comp]
      · simp [StateT.run, hfr, map_eq_bind_pure_comp]
    rw [hmap, prEvent_map]
  change Pr{let z ← body _}[_] = Pr{let z ← body _}[_]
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
      cases st.1.cand with
      | none => simp
      | some _ => simp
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
